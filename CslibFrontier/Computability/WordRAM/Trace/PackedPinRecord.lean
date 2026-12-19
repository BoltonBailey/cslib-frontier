/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Trace.CheckerPinBits
public import CslibFrontier.Computability.WordRAM.Trace.PackedAddress
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Tactic.StrideOmega

/-!
# Native literal pin writing at the physical checker word addresses

The fixed code first computes the selected checker processor and its record
offset. It then writes the live tag and truth table directly at the corresponding
flat addresses of the physical processor words.

## Main definitions

* `pinAddress` locates a literal pin. `packedVertexInitial` initializes `packedVertexCode`.

## Main results

* `pinAddress_fits` bounds the nine addresses within the checker words.
* `packedVertexCode_exec` proves the writes and memory frame within 88 instructions.
-/

public section

namespace Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins

open PackedAddress

/-- Flat native address of one pin in the concatenated physical n-bit checker words. -/
@[expose] def pinAddress (base n head vertex field : ℕ) : ℕ :=
  let p := address n head vertex field
  base + p.1 * n + p.2

/-- All nine literal record pins are contiguous starting at the first packed field. -/
theorem pinAddress_add (base n head vertex j : ℕ) :
    pinAddress base n head vertex j = pinAddress base n head vertex 0 + j := by
  simp [pinAddress, Nat.add_assoc]

open scoped Nat in
/-- The end of the literal record lies inside the allocated physical checker words. -/
theorem pinAddress_fits (w base n head count : ℕ) (v : Fin count)
    (hn : 24 ≤ n) (hh : 2 * (head + 1) ≤ n)
    (hf : Fits w (base + (count ⌈/⌉ (n / 24)) * n)) :
    Fits w (pinAddress base n head v.val 0 + 9) := by
  have hcap : 0 < n / 24 := by omega
  have hq : v.val / (n / 24) < count ⌈/⌉ (n / 24) :=
    (Nat.div_lt_iff_lt_mul hcap).mpr (v.isLt.trans_le (by
      simpa [Nat.nsmul_eq_mul, Nat.mul_comm] using le_smul_ceilDiv hcap (b := count)))
  have hmod := Nat.mod_lt v.val hcap
  apply hf.of_le
  simp only [pinAddress, address_fst, address_snd, Nat.add_zero]
  stride_omega

private abbrev addrBank : Fin 10 ↪ Fin 31 := Fin.castAddEmb 21
private abbrev emitBank : Fin 18 ↪ Fin 31 :=
  (Fin.castAddEmb 3).trans (Fin.natAddEmb 10)
private abbrev width : Fin 31 := 28
private abbrev start : Fin 31 := 29
private abbrev scratch : Fin 31 := 30
private abbrev vertexCursor : Fin 18 := Emit.vertexCursor

private def locate : Code .exact 31 :=
  .seq (.op (.exactBin .mul scratch (addrBank AddressReg.processor) width)) <|
    .seq (.op (.exactBin .add scratch start scratch))
      (.op (.exactBin .add (emitBank vertexCursor) scratch (addrBank AddressReg.slot)))

/-- Native assignment of all literal pins of a selected vertex to its actual packed word. -/
def packedVertexCode : Code .exact 31 :=
  .seq (pinCode.rename addrBank) (.seq locate (Emit.vertexCode.rename emitBank))

private def addressInitial (n head vertex : ℕ) (m : ℕ → ℕ) : Data 10 :=
  ⟨![0, n / 24, head, 3, 12, 9, vertex, 0, 0, 0], m⟩

/-- Start the fixed pin program with the selected local check and physical layout. -/
def packedVertexInitial (k : Kind) (base n head vertex : ℕ) (m : ℕ → ℕ) : Data 31 :=
  ⟨Fin.append (addressInitial n head vertex m).regs
    (Fin.append (Emit.vertexInitial k 0 m).regs ![n, base, 0]), m⟩

private theorem initial_addr (k : Kind) (base n head vertex : ℕ) (m : ℕ → ℕ) :
    (packedVertexInitial k base n head vertex m).comap addrBank =
      addressInitial n head vertex m := by
  ext i : 2
  · simp [packedVertexInitial, addrBank, Fin.castAddEmb]
  · rfl

private theorem initial_emit (k : Kind) (base n head vertex : ℕ) (m : ℕ → ℕ) :
    (packedVertexInitial k base n head vertex m).comap emitBank =
      Emit.vertexInitial k 0 m := by
  ext i : 2
  · exact (Fin.append_right _ _ (Fin.castAdd 3 i)).trans (Fin.append_left _ _ i)
  · simp [packedVertexInitial]

private theorem bank_addr_out (i : Fin 10) (j : Fin 31) (hj : 10 ≤ j.val) :
    addrBank i ≠ j := by
  intro he
  have hv : i.val = j.val := congrArg Fin.val he
  omega

private def locateData (x : Data 31) (base n processor slot : ℕ) : Data 31 :=
  ((x.set scratch (processor * n)).set scratch (base + processor * n)).set
    (emitBank vertexCursor) (base + processor * n + slot)

private theorem locate_exec (w : ℕ) (x : Data 31) (base n processor slot : ℕ)
    (hb : x.regs start = base) (hn : x.regs width = n)
    (hp : x.regs (addrBank AddressReg.processor) = processor)
    (hs : x.regs (addrBank AddressReg.slot) = slot)
    (hf : Fits w (base + processor * n + slot)) :
    Exec w locate x (locateData x base n processor slot) 3 := by
  refine WP.Exact.exec ?_
  wram_exec [locate, hb, hn, hp, hs, hf, (by fits : Fits w (processor * n)),
    (by fits : Fits w (base + processor * n))]
  rfl

private theorem locate_comap (x : Data 31) (k : Kind) (base n processor slot : ℕ)
    (h : x.comap emitBank = Emit.vertexInitial k 0 x.mem) :
    (locateData x base n processor slot).comap emitBank =
      Emit.vertexInitial k (base + processor * n + slot) x.mem := by
  have hdisj (j : Fin 18) : emitBank j ≠ scratch := by
    intro he
    have hv : 10 + j.val = 30 := congrArg Fin.val he
    omega
  rw [locateData, Data.comap_set emitBank.injective,
    Data.comap_set_of_forall_ne _ _ _ hdisj, Data.comap_set_of_forall_ne _ _ _ hdisj, h,
    Emit.vertexInitial_set]

/-- One fixed native program writes each literal pin in the actual flat physical checker
slots and changes no address outside the record's first nine fields. -/
theorem packedVertexCode_exec (w : ℕ) (k : Kind) (base n head vertex : ℕ) (m : ℕ → ℕ)
    (hn : 24 ≤ n) (hh : 2 * (head + 1) ≤ n) (hw : Fits w n)
    (hmask : Fits w 255) (hf : Fits w (pinAddress base n head vertex 0 + 9)) :
    ∃ result, ExecWithin w packedVertexCode (packedVertexInitial k base n head vertex m) result
      88 ∧ result.mem (pinAddress base n head vertex 0) = 1 ∧
      (∀ j : Fin 8, result.mem (pinAddress base n head vertex (1 + j.val)) =
        (vertexTable k.test j).toNat) ∧
      ∀ a, a < pinAddress base n head vertex 0 ∨ pinAddress base n head vertex 0 + 9 ≤ a →
        result.mem a = m a := by
  have hv : Fits w vertex := by
    have hmul := Nat.mul_le_mul_right (vertex / (n / 24)) (Nat.div_le_self n 24)
    apply hf.of_le
    simp only [pinAddress, address_fst, address_snd, Nat.add_zero]
    stride_omega
  let x := packedVertexInitial k base n head vertex m
  let q := (address n head vertex 0).1
  let s := (address n head vertex 0).2
  let p := pinAddress base n head vertex 0
  obtain ⟨u, hu, hq, hs, hm⟩ := pinCode_exec w n (addressInitial n head vertex m) rfl rfl
    hn hh (show 0 < 12 by decide) hv hw
  let y := u.extend addrBank x
  let z := locateData y base n q s
  have hframe (r : Fin 31) (hr : 10 ≤ r.val) : y.regs r = x.regs r :=
    Function.extend_apply' _ _ _ (fun ⟨j, he⟩ => bank_addr_out j r hr he)
  have hymem : y.mem = m := hm
  have hview : y.comap emitBank = Emit.vertexInitial k 0 y.mem := by
    ext j : 2
    · rw [Data.comap_regs, hframe _ (show 10 ≤ 10 + j.val by omega), hymem]
      exact congrArg (fun d : Data 18 => d.regs j) (initial_emit k base n head vertex m)
    · simp [y]
  obtain ⟨result, he, htag, hbits, hout⟩ := Emit.vertexCode_exec w k p m hmask hf
  have h₁ : ExecWithin w (pinCode.rename addrBank) x y 5 :=
    ExecWithin.rename addrBank.injective (initial_addr k base n head vertex m ▸ hu.within)
  have h₂ := (locate_exec w y base n q s ((hframe start (by decide)).trans rfl)
    ((hframe width (by decide)).trans rfl) ((addrBank.injective.extend_apply _ _ _).trans hq)
    ((addrBank.injective.extend_apply _ _ _).trans hs)
    (by fits [show base + q * n + s = pinAddress base n head vertex 0 from rfl])).within
  have hz : z.comap emitBank = Emit.vertexInitial k p m := by
    have hloc := locate_comap y k base n q s hview
    rwa [hymem] at hloc
  have h₃ : ExecWithin w (Emit.vertexCode.rename emitBank) z (result.extend emitBank z) 80 :=
    ExecWithin.rename emitBank.injective (hz.symm ▸ he)
  refine ⟨result.extend emitBank z, h₁.seq (h₂.seq h₃), htag, fun j => ?_, hout⟩
  rw [pinAddress_add, ← Nat.add_assoc]
  exact hbits j

end Cslib.WordRAM.RegisterTrace.Jobs.CheckerPins
