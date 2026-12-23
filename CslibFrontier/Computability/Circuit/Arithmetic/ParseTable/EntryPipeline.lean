/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.RawEntryFrame
public import CslibFrontier.Computability.WordRAM.OfTuring.OutputFrame
public import CslibFrontier.Computability.WordRAM.ExactMemoryWindow.BoolFrame

/-!
# The native torus entry pipeline

The public input, decoder scratch, decoded frame, and entry scratch use
four consecutive intervals. A caller may put its own description and
compressor workspace below the beginning of this reservation.

`exists_publicTorusEntry_stages` composes the memory contracts of three separate
programs. The caller still sets each bank's base and size registers. The clocks
include installation of both framed inputs, but exclude this register setup.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable

open Cslib.WordRAM Turing.MultiTapeTM

/-- The decoder's scratch base after the public length and payload. -/
abbrev entryDecodeBase (start n : ℕ) : ℕ := start + n + 1

/-- The raw entry frame follows the entire decoder scratch interval. -/
abbrev entryRawBase (start n decodeSpan : ℕ) : ℕ :=
  entryDecodeBase start n + decodeSpan

/-- The exact evaluator's scratch starts after the reserved raw frame. -/
abbrev entryEvalBase (start n decodeSpan rawBudget : ℕ) : ℕ :=
  entryRawBase start n decodeSpan + rawBudget + 1

/-- Total number of words reserved, including the two frame headers. -/
abbrev entryReservation (n decodeSpan rawBudget evalSpan : ℕ) : ℕ :=
  n + 1 + decodeSpan + rawBudget + 1 + evalSpan

/-- Clock of the packed Cartier entry: `17 * len + 14` steps load a bit frame of `len` words,
and `14 * n + 17` steps load `n` native guesses before a test with clock `T` runs. -/
abbrev cartierEntryClock (T : ℕ → ℕ) (len n : ℕ) : ℕ :=
  17 * len + 14 + (14 * n + 17 + T n)

/-- The three register banks have a common memory contract. Installation and
decoding each establish the next bank's precondition and preserve the caller's
memory outside the reservation, including any configuration table. -/
theorem exists_publicTorusEntry_stages :
    ∃ (rd re : ℕ) (decode : Code .exact (rd + 2 + 9)) (evaluate : Code .exact (re + 2 + 8))
      (out : Fin (re + 2 + 8)) (td sd te se U : ℕ → ℕ),
      PolynomiallyBounded td ∧ PolynomiallyBounded sd ∧ PolynomiallyBounded te ∧
      PolynomiallyBounded se ∧ PolynomiallyBounded U ∧
      ∀ (a : PublicTorusEntry) (w start : ℕ) (mem : ℕ → ℕ),
        let n := (encPublicTorusEntry a).length
        let input := (encPublicTorusEntry a).map Bool.toNat
        let S := entryReservation n (sd n) (U n) (se (U n))
        let d := entryDecodeBase start n
        let raw := entryRawBase start n (sd n)
        let e := entryEvalBase start n (sd n) (U n)
        let frame := fun m : ℕ → ℕ => ∀ j, j < start ∨ start + S ≤ j → m j = mem j
        Fits w (start + S) →
        (∀ j ≤ n, mem (start + j) = (Data.init input : Data 8).mem j) →
        (encRawTorusEntry a.raw).length ≤ U n ∧
        ∃ installed decoded : (ℕ → ℕ) → Prop,
          (∀ m, installed m → frame m) ∧ (∀ m, decoded m → frame m) ∧
          (∀ x : Data 8, x.mem = mem → x.regs ScratchInput.source = start →
            x.regs ScratchInput.dest = d → x.regs ScratchInput.size = sd n →
            ∃ y, ExecWithin w ScratchInput.program x y (9 * sd n + 5) ∧ installed y.mem) ∧
          (∀ x : Data (rd + 2 + 9), installed x.mem →
            x.regs (OutputFrame.tapeBank rd ExactMemoryWindow.base) = d →
            x.regs (OutputFrame.exportBank rd OutputFrame.dst) = raw →
            ∃ y, ExecWithin w decode x y (td n) ∧ decoded y.mem) ∧
          (∀ x : Data (re + 2 + 8), decoded x.mem →
            x.regs (ExactMemoryWindow.installerBank re ScratchInput.source) = raw →
            x.regs (ExactMemoryWindow.installerBank re ScratchInput.dest) = e →
            x.regs (ExactMemoryWindow.installerBank re ScratchInput.size) = se (U n) →
            ∃ y, ExecWithin w evaluate x y (te (U n)) ∧
              y.regs out = a.raw.accepts.toNat ∧ frame y.mem) := by
  obtain ⟨rd, decode, td, sd, htd, hsd, hsdPos, hdecode⟩ :=
    computableInPolyTime_publicTorusEntry.exists_exactWordRAM_outputFrame
  obtain ⟨re, evaluate, out, te, se, hte, hse, _, heval⟩ :=
    computableInPolyTime_RawTorusEntry_accepts.exists_exactWordRAM_bool_from_frame
  obtain ⟨U, hU, hrawLen⟩ := computableInPolyTime_publicTorusEntry.polyBounded_length
  refine ⟨rd, re, decode, evaluate, out, td, sd, te, se, U, htd, hsd, hte, hse, hU, ?_⟩
  intro a w start mem n input S d raw e frame hfit hin
  let output := (encRawTorusEntry a.raw).map Bool.toNat
  have hEnd : start + S = e + se (U n) := by
    simp only [S, e, entryRawBase, entryDecodeBase, Nat.add_assoc]
  have hdRaw : d + sd n = raw := rfl
  have hRawEval : raw + U n + 1 = e := rfl
  have hStart : start + n < d := Nat.lt_succ_self _
  have hB : output.length ≤ U n := by simpa only [output, List.length_map] using hrawLen a
  have hInput : input.length = n := List.length_map _
  have hD : Fits w (d + sd n) := hfit.of_le (by omega)
  have hR : Fits w (raw + output.length) := hfit.of_le (by omega)
  have hE : Fits w (e + se (U n)) := hEnd ▸ hfit
  let ready (p : ℕ) (bits : List ℕ) (limit : ℕ) (m : ℕ → ℕ) :=
    (∀ j < limit, m (p + j) = (Data.init bits : Data 8).mem j) ∧ frame m
  refine ⟨hrawLen a, ready d input (sd n), ready raw output (output.length + 1),
    fun _ h => h.2, fun _ h => h.2, ?_, ?_, ?_⟩
  · intro x hm hs hd hn
    have hbits : ∀ v ∈ input, Fits w v := by
      intro v hv
      obtain ⟨bit, _, rfl⟩ := List.mem_map.mp hv
      exact hD.of_le ((Bool.toNat_le bit).trans (by omega))
    have run := ScratchInput.exec (w := w) x input
    simp only [hs, hd, hn, hm, hInput] at run
    obtain ⟨y, hy, hym, _⟩ := run (hD.of_le (by omega)) hD hbits (hsdPos n)
      (Or.inl (by omega)) hin
    refine ⟨y, hy, ?_, ?_⟩
    · intro j hj
      rw [hym, ScratchInput.installPrefix_read hj]
    · intro j hj
      rw [hym]
      exact ScratchInput.installPrefix_outside (by omega)
  · intro x hx hd hr
    have run := hdecode a w x
    dsimp only at run
    rw [hd, hr] at run
    have fits : Fits w (raw + (encRawTorusEntry a.raw).length) := by
      simpa only [output, List.length_map] using hR
    obtain ⟨y, hy, hym, hframe⟩ := run hD fits (Or.inr hdRaw.le) hx.1
    refine ⟨y, hy, ?_, ?_⟩
    · intro j hj
      exact hym j (by simpa only [output, List.length_map, Nat.lt_succ_iff] using hj)
    · intro j hj
      have len : (encRawTorusEntry a.raw).length ≤ U n := hrawLen a
      have outside : j < d ∨ d + sd n ≤ j := by omega
      have after : j < raw ∨ raw + (encRawTorusEntry a.raw).length < j := by omega
      exact (hframe j outside after).trans (hx.2 j hj)
  · intro x hx hr he hs
    have run := heval a.raw (U n) w x (hrawLen a) hs
    simp only [hr, he] at run
    obtain ⟨y, hy, hout, hframe⟩ := run hR hE
      (Or.inl (show raw + output.length < e by omega))
      (fun j hj => hx.1 j (Nat.lt_succ_of_le hj))
    exact ⟨y, hy, hout, fun j hj => (hframe j (by omega)).trans (hx.2 j hj)⟩

end Cslib.Circuits.Arithmetic.ParseTable

end
