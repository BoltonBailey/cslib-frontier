/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeColumnGuess
public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeBoundaryDescription
public import CslibFrontier.Computability.WordRAM.RegisterBanks
import CslibFrontier.Computability.WordRAM.CheckedChoice

/-!
# The validated guess and copy path

The fixed program checks a materialized guess. It rejects malformed indices or
degree overflow and copies the description only on a valid guess. The original
target stays outside the guessed and copied intervals.

## Main results

* `verify` gives the verdict, the original memory on rejection and both input
  views needed for the compressor and entry test on success.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 17][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.NativeColumnGuessCopy

open Cslib.WordRAM Cslib.WordRAM.GuessFrame CartierRow
open NativeBoundary
open NativeColumnGuess (Raw RawValid rawIndex rawExponents words choicesEquiv)

/-- Result at the caller boundary, also the branch condition for the copy. -/
abbrev verdict : Fin 53 := Fin.castAdd 21 NativeColumnGuess.verdict

/-- Validate the raw words and copy the description only on acceptance. -/
def code : Code .exact 53 :=
  CheckedChoice.writer NativeColumnGuess.code NativeColumnGuess.verdict
    DescriptionCopy.Append.code 3

/-- The copy arguments for adjacent index and exponent intervals at the guess base. -/
@[expose] def layout {r w : ℕ} (D : Stored r w) (h source base dest : ℕ) :
    DescriptionCopy.Append.Layout :=
  NativeBoundary.layout D h source base (base + (h + 2)) dest

/-- The copy and checker registers are initialized from the same physical layout. -/
@[expose] def initial (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) : Data 53 :=
  (NativeColumnGuess.initial h b H L base mem).banks (DescriptionCopy.Append.initial P mem).regs

/-- Deterministic continuation cost after writing the guesses. -/
@[expose] def ticks (h : ℕ) (P : DescriptionCopy.Append.Layout) : ℕ :=
  NativeColumnGuess.ticks h + DescriptionCopy.Append.ticks P + 1

/-- Installing guesses does not change the verifier or copier registers. -/
theorem initial_replace_mem (h b H L base : ℕ) (P : DescriptionCopy.Append.Layout)
    (mem new : ℕ → ℕ) :
    (⟨(initial h b H L base P mem).regs, new⟩ : Data 53) = initial h b H L base P new := by
  unfold initial
  rw [← NativeColumnGuess.initial_replace_mem h b H L base mem new]
  rfl

/-- The verifier and copy layout initialize a bounded native register file. -/
theorem initial_bounded {w h b H L base reserved : ℕ} (P : DescriptionCopy.Append.Layout)
    (mem : ℕ → ℕ) (hm : ∀ j, Fits w (mem j)) (valid : P.Valid w reserved)
    (hfit : Fits w (base + (h + 2))) (hH : Fits w (2 * H)) (hb : b ≤ 2 ^ w)
    (hL : Fits w L) :
    (initial h b H L base P mem).Bounded w :=
  let hcheck := NativeColumnGuess.initial_bounded mem hfit hH hb hL hm
  ⟨(Data.banks_fits_iff _ _).mpr
    ⟨hcheck.1, (DescriptionCopy.Append.initial_bounded valid mem hm).1⟩, hcheck.2⟩

section Source

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r w dw h b H L : ℕ}

private theorem source_image (D : Stored r dw) (param : ι ≃ Fin h) (target : Index ι (Fin b) H)
    (src base : ℕ) (mem : ℕ → ℕ) (raw : Raw w h)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w) (hr : RawValid b H L raw)
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      mem (src + j) = (description D param target)[j]?.getD 0) :
    let chosen := choicesEquiv param hH hb hL ⟨raw, hr⟩
    let dense := chosen.2.val
    SourceImage D param target chosen.1 (fun j => dense (param j)) src base (base + (h + 2))
      (PackedWords.install mem base raw) := by
  intro chosen dense
  refine ⟨fun j hj => by
      rw [PackedWords.install_outside _ _ _ (.inl (by
        rw [description, List.length_append, List.length_ofFn] at hj; omega))]
      exact hDesc j hj,
    fun j => by
      have eq : PackedWords.install mem base raw (base + j.val) =
          (Cslib.BitString.equivFin w (rawIndex raw j)).val :=
        PackedWords.install_read mem base raw (Fin.castAdd h j)
      have hh : (indexBitsEquiv param (Equiv.refl _) w hH hb chosen.1).val = rawIndex raw :=
        congrArg Subtype.val ((indexBitsEquiv param (Equiv.refl _) w hH hb).apply_symm_apply
          ⟨rawIndex raw, hr.1⟩)
      rw [← hh] at eq
      simpa only [indexBitsEquiv_apply] using eq,
    fun j => by
      have eq : PackedWords.install mem base raw (base + (h + 2) + j.val) =
          (Cslib.BitString.equivFin w (rawExponents raw j)).val := by
        simpa only [Fin.val_natAdd, Nat.add_assoc, rawExponents] using
          PackedWords.install_read mem base raw (Fin.natAdd (h + 2) j)
      have hh : (exponentBitsEquiv L w hL chosen.2).val = rawExponents raw :=
        congrArg Subtype.val ((exponentBitsEquiv L w hL).apply_symm_apply ⟨rawExponents raw, hr.2⟩)
      rw [← hh] at eq
      simpa only [dense, Equiv.apply_symm_apply, exponentBitsEquiv, Equiv.coe_fn_mk] using eq⟩

/-- Invalid arrays complete with zero. Valid arrays complete with the precise native
description for their uniquely decoded source index and exponent. -/
theorem verify {reserved : ℕ} (D : Stored r dw) (param : ι ≃ Fin h)
    (target : Index ι (Fin b) H) (src base dest : ℕ) (mem : ℕ → ℕ) (raw : Raw w h)
    (hH : 2 * H < 2 ^ w) (hb : b ≤ 2 ^ w) (hL : L < 2 ^ w)
    (valid : (layout D h src base dest).Valid w reserved) (hm : ∀ j, Fits w (mem j))
    (hOld : src + D.serialize.length + (h + 2) ≤ base)
    (hDesc : ∀ j < (description D param target).length,
      mem (src + j) = (description D param target)[j]?.getD 0) :
    let P := layout D h src base dest
    let loaded := PackedWords.install mem base raw
    ∃ y, ExecWithin w code (initial h b H L base P loaded) y (ticks h P) ∧
      y.regs verdict = (decide (RawValid b H L raw)).toNat ∧
      ((¬ RawValid b H L raw) → y.mem = loaded) ∧
      ∀ hr : RawValid b H L raw,
        let chosen := choicesEquiv param hH hb hL ⟨raw, hr⟩
        let dense := chosen.2.val
        Prepared D param target chosen.1 (fun j => dense (param j)) P loaded y.mem := by
  intro P loaded
  have hEnd : base + words h ≤ dest := by
    have := valid.exponentBefore
    change base + (h + 2) + h ≤ dest at this
    unfold words
    omega
  have hDst : Fits w (dest + reserved) := valid.end_fits
  have hfit : Fits w (base + words h) := hDst.of_le (by omega)
  obtain ⟨c, hc, _, hcmem, hcv⟩ := NativeColumnGuess.exec (h := h) (b := b) (H := H) loaded hfit
    (Nat.zero_lt_of_lt target.2.isLt) hL hH hb
    (PackedWords.install_fits le_rfl mem base raw hm)
  let regs := (DescriptionCopy.Append.initial P loaded).regs
  let choice : Option (PLift (RawValid b H L raw)) :=
    if hr : RawValid b H L raw then some ⟨hr⟩ else none
  have hv : c.regs NativeColumnGuess.verdict = choice.isSome.toNat := by
    rw [hcv, NativeColumnGuess.valid_install]
    by_cases hr : RawValid b H L raw <;> simp [choice, hr]
  let post (ok : PLift (RawValid b H L raw)) (y : Data 21) :=
    let chosen := choicesEquiv param hH hb hL ⟨raw, ok.down⟩
    Prepared D param target chosen.1 (fun j => chosen.2.val (param j)) P loaded y.mem
  have write (ok : PLift (RawValid b H L raw)) (_ : choice = some ok) :
      ∃ y, ExecWithin w DescriptionCopy.Append.code ⟨regs, c.mem⟩ y
        (DescriptionCopy.Append.ticks P) ∧ post ok y := by
    rw [hcmem]
    exact NativeBoundary.exec D param target _ _ src base (base + (h + 2)) dest loaded
      (source_image D param target src base mem raw hH hb hL ok.down hOld hDesc) valid (by omega)
  obtain ⟨y, hy, hvy, reject, accept⟩ :=
    CheckedChoice.exec_writer NativeColumnGuess.verdict 3 regs hc rfl choice hv post write
  refine ⟨y, hy.mono ?_, ?_, ?_, fun hr => accept ⟨hr⟩ (by simp [choice, hr])⟩
  · unfold ticks DescriptionCopy.Append.ticks
    split <;> omega
  · rw [show y.regs verdict = choice.isSome.toNat from hvy]
    by_cases hr : RawValid b H L raw <;> simp [choice, hr]
  · intro hr
    rw [reject (by simp [choice, hr])]
    exact hcmem

end Source

end Cslib.Circuits.Arithmetic.ParseTable.NativeColumnGuessCopy
