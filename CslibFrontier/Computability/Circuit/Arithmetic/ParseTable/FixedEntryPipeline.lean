/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.EntryPipeline
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.RegisterLoad

/-!
# Running the public torus entry test from a memory header

A single exact program takes a pointer to six words. It loads the installer,
decoder and evaluator registers before any of the three stages writes to memory.
The decoder base and raw frame base each serve two stages, so two copies suffice
after the six reads. The clock includes the complete setup.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM

-- The installer needs words 0, 1 and 2, the decoder 1 and 3 and the evaluator 3, 4 and 5.
private def targets : Fin 5 → Fin 8 := ![0, 1, 2, 4, 6]

private def setup {r : ℕ} (ptr one : Fin r) (dst : Fin 8 → Fin r) : Code .exact r :=
  .seq (.op (.const one 1))
    (.seq (RegisterLoad.code ptr one (dst ∘ targets))
      (.seq (.op (.load (dst 7) ptr))
        (.seq (.op (.copy (dst 3) (dst 1))) (.op (.copy (dst 5) (dst 4))))))

private theorem setup_exec {r w : ℕ} (ptr one : Fin r) (dst : Fin 8 → Fin r) (x : Data r)
    (hp : ptr < one) (ho : one < dst 0) (hd : StrictMono dst)
    (room : Fits w (x.regs ptr + 5)) :
    ∃ y, ExecWithin w (setup ptr one dst) x y 15 ∧ y.mem = x.mem ∧
      ∀ i : Fin 8, y.regs (dst i) = x.mem (x.regs ptr + ![0, 1, 2, 1, 3, 3, 4, 5] i) := by
  let a := x.set one 1
  have init : ExecWithin w (.op (.const one 1) : Code .exact r) x a 1 :=
    ExecWithin.const (room.of_le (by omega))
  have ptrEq : a.regs ptr = x.regs ptr := by simp [a, hp.ne]
  have above (i : Fin 5) : one < dst (targets i) :=
    ho.trans_le (hd.monotone (Fin.zero_le _))
  have inc : StrictMono targets := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> decide
  obtain ⟨b, load, mem, atEnd, words, _⟩ := RegisterLoad.exec ptr one (dst ∘ targets) a
    (hd.comp inc).injective (fun i => (hp.trans (above i)).ne') (fun i => (above i).ne')
    hp.ne (by simp [a]) (by rwa [ptrEq])
  rw [ptrEq] at atEnd words
  let c := b.set (dst 7) (b.mem (b.regs ptr))
  let d := c.set (dst 3) (c.regs (dst 1))
  let e := d.set (dst 5) (d.regs (dst 4))
  have last : ExecWithin w (.op (.load (dst 7) ptr) : Code .exact r) b c 1 := .load
  have first : ExecWithin w (.op (.copy (dst 3) (dst 1)) : Code .exact r) c d 1 := .copy
  have second : ExecWithin w (.op (.copy (dst 5) (dst 4)) : Code .exact r) d e 1 := .copy
  refine ⟨e, init.seq (load.seq (last.seq (first.seq second))), mem, fun i => ?_⟩
  have h0 : b.regs (dst 0) = x.mem (x.regs ptr) := words 0
  have h1 : b.regs (dst 1) = x.mem (x.regs ptr + 1) := words 1
  have h2 : b.regs (dst 2) = x.mem (x.regs ptr + 2) := words 2
  have h3 : b.regs (dst 4) = x.mem (x.regs ptr + 3) := words 3
  have h4 : b.regs (dst 6) = x.mem (x.regs ptr + 4) := words 4
  fin_cases i <;> simp [e, d, c, hd.injective.eq_iff, atEnd, mem, h0, h1, h2, h3, h4, a]

/-- One fixed exact program checks a public torus entry using a pointer to the header
`[start, d, sd n, raw, e, se (U n)]`. The caller supplies the frame and fitting endpoints.
All six words are read before any memory change. -/
theorem exists_fixed_publicTorusEntry_pipeline :
    ∃ (r : ℕ) (code : Code .exact r) (cfgReg out : Fin r) (T sd se U : ℕ → ℕ),
      PolynomiallyBounded T ∧ PolynomiallyBounded sd ∧ PolynomiallyBounded se ∧
      PolynomiallyBounded U ∧
      ∀ (a : PublicTorusEntry) w start cfg (x : Data r),
        let n := (encPublicTorusEntry a).length
        let S := entryReservation n (sd n) (U n) (se (U n))
        let input := (encPublicTorusEntry a).map Bool.toNat
        Fits w (start + S) → Fits w (cfg + 5) →
        x.regs cfgReg = cfg →
        x.mem cfg = start →
        x.mem (cfg + 1) = entryDecodeBase start n →
        x.mem (cfg + 2) = sd n →
        x.mem (cfg + 3) = entryRawBase start n (sd n) →
        x.mem (cfg + 4) = entryEvalBase start n (sd n) (U n) →
        x.mem (cfg + 5) = se (U n) →
        (∀ j ≤ n, x.mem (start + j) = (Data.init input : Data r).mem j) →
        ∃ y, ExecWithin w code x y (T n) ∧ y.regs out = a.raw.accepts.toNat ∧
          (encRawTorusEntry a.raw).length ≤ U n ∧
          ∀ j, j < start ∨ start + S ≤ j → y.mem j = x.mem j := by
  obtain ⟨rd, re, decode, evaluate, out, td, sd, te, se, U, htd, hsd, hte, hse, hU, run⟩ :=
    exists_publicTorusEntry_stages
  let D := rd + 2 + 9
  let E := re + 2 + 8
  let r := 2 + (8 + (D + E))
  let cfgReg : Fin r := Fin.castAdd (8 + (D + E)) 0
  let tmpReg : Fin r := Fin.castAdd (8 + (D + E)) 1
  let bankI : Fin 8 → Fin r := fun j => Fin.natAdd 2 (Fin.castAdd (D + E) j)
  let bankD : Fin D → Fin r := fun j => Fin.natAdd 2 (Fin.natAdd 8 (Fin.castAdd E j))
  let bankE : Fin E → Fin r := fun j => Fin.natAdd 2 (Fin.natAdd 8 (Fin.natAdd D j))
  let dBase := OutputFrame.tapeBank rd ExactMemoryWindow.base
  let dDest := OutputFrame.exportBank rd OutputFrame.dst
  let eSource := ExactMemoryWindow.installerBank re ScratchInput.source
  let eDest := ExactMemoryWindow.installerBank re ScratchInput.dest
  let eSize := ExactMemoryWindow.installerBank re ScratchInput.size
  let dst : Fin 8 → Fin r := ![bankI ScratchInput.source, bankI ScratchInput.dest,
    bankI ScratchInput.size, bankD dBase, bankD dDest, bankE eSource, bankE eDest, bankE eSize]
  let T (n : ℕ) := 15 + ((9 * sd n + 5) + (td n + te (U n)))
  let code := (setup cfgReg tmpReg dst).seq ((ScratchInput.program.rename bankI).seq
    ((decode.rename bankD).seq (evaluate.rename bankE)))
  refine ⟨r, code, cfgReg, bankE out, T, sd, se, U, by unfold T; fun_prop, hsd, hse, hU, ?_⟩
  intro a w start cfg x n S input hfit hcfgFit hcfgReg hc0 hc1 hc2 hc3 hc4 hc5 hin
  obtain ⟨hlen, installed, decoded, _, _, install, fill, calcEntry⟩ :=
    run a w start x.mem hfit hin
  have order : StrictMono dst := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> simp [dst, bankI, bankD, bankE, dBase, dDest, eSource, eDest, eSize,
      OutputFrame.exportBank, OutputFrame.dst,
      ExactMemoryWindow.installerBank, ScratchInput.source, ScratchInput.dest, ScratchInput.size,
      Fin.lt_def, D, E] <;> omega
  obtain ⟨u, init, mem, word⟩ :=
    setup_exec cfgReg tmpReg dst x (Nat.zero_lt_succ _) (Nat.lt_succ_self 1)
      order (by rwa [hcfgReg])
  rw [hcfgReg] at word
  have hbankI : Function.Injective bankI :=
    (Fin.natAdd_injective _ 2).comp (Fin.castAdd_injective 8 _)
  have hbankD : Function.Injective bankD :=
    (Fin.natAdd_injective _ 2).comp
      ((Fin.natAdd_injective (D + E) 8).comp (Fin.castAdd_injective D E))
  have hbankE : Function.Injective bankE :=
    (Fin.natAdd_injective _ 2).comp
      ((Fin.natAdd_injective (D + E) 8).comp (Fin.natAdd_injective E D))
  obtain ⟨y, hy, installedY, keepI⟩ := ExecWithin.rename_post hbankI
    (install (u.comap bankI) mem ((word 0).trans hc0) ((word 1).trans hc1) ((word 2).trans hc2))
  have kept (i : Fin 8) (hi : 3 ≤ i) : y.regs (dst i) = u.regs (dst i) := by
    apply keepI
    intro k
    have h : bankI k < dst 3 := by
      change 2 + k.val < 2 + (8 + rd)
      omega
    exact (h.trans_le (order.monotone hi)).ne
  obtain ⟨v, hv, decodedV, keepD⟩ := ExecWithin.rename_post hbankD
    (fill (y.comap bankD) installedY ((kept 3 (by decide)).trans ((word 3).trans hc1))
      ((kept 4 (by decide)).trans ((word 4).trans hc3)))
  have last (i : Fin 8) (hi : 5 ≤ i) : v.regs (dst i) = u.regs (dst i) := by
    refine Eq.trans (keepD _ fun k => ?_) (kept i (le_trans (by decide) hi))
    have h : bankD k < dst 5 := by
      change 2 + (8 + k.val) < 2 + (8 + (D + (re + 2 + 0)))
      omega
    exact (h.trans_le (order.monotone hi)).ne
  obtain ⟨q, hq, ⟨hout, frame⟩, _⟩ := ExecWithin.rename_post hbankE
    (calcEntry (v.comap bankE) decodedV ((last 5 (by decide)).trans ((word 5).trans hc3))
      ((last 6 (by decide)).trans ((word 6).trans hc4))
      ((last 7 (by decide)).trans ((word 7).trans hc5)))
  exact ⟨q, init.seq (hy.seq (hv.seq hq)), hout, hlen, frame⟩

end Cslib.Circuits.Arithmetic.ParseTable
