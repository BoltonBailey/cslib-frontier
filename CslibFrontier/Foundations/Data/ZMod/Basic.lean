/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Data/ZMod/Basic.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.ZMod.Units
public import Mathlib.Data.ZMod.ValMinAbs

/-!
# Properties of `ZMod` residues

Elementary properties of finite residues `ZMod m` for `[NeZero m]`: valuation preservation
under `ZMod.finEquiv`, residue subtraction on values without truncated subtraction below zero,
equivalence of list range sums with residue sums, and recovery of a unit from its residue
(`ZMod.unitOfCoprime_val`).

The centered representative `ZMod.valMinAbs` minimizes absolute value among the integer
representatives of a residue. This module records the comparison with an arbitrary chosen
integer representative and the resulting triangle inequalities.

## Main results

* `ZMod.val_finEquiv`: valuation preservation under `ZMod.finEquiv`.
* `ZMod.finEquiv_eq_natCast`: `ZMod.finEquiv m i = (i.val : ZMod m)`.
* `ZMod.val_finEquiv_symm`: valuation preservation under `(ZMod.finEquiv m).symm`.
* `ZMod.val_sub_eq_mod`: residue subtraction on values.
* `ZMod.toNat_emod_eq_val`: nonnegative integer remainder `(z % (m : ℤ)).toNat` equals
  `(z : ZMod m).val`.
* `ZMod.sum_range_eq_sum_zmod`: a sum over `List.range m` is a sum over `ZMod m`.
* `ZMod.unitOfCoprime_val`: recovery of a unit from its canonical residue.
* `ZMod.abs_valMinAbs_intCast_le`, `Cslib.ForMathlib.ZMod.valMinAbs_intCast_of_two_mul_abs_lt`,
  `Cslib.ForMathlib.ZMod.abs_valMinAbs_sub_le`, `Cslib.ForMathlib.ZMod.abs_valMinAbs_sum_le`:
  the centered representative of an integer modulo `q` has no greater magnitude than that integer,
  recovers integers with `2 * |x| < n`, and satisfies difference and finite-sum triangle
  inequalities.

## References

The centered-representative bounds are derived from Mathlib's minimality and range API for
`ZMod.valMinAbs`.
-/

assert_not_exists Real

public section

namespace ZMod

variable {m : ℕ} [NeZero m]

/-- Valuation is preserved under the ring equivalence `ZMod.finEquiv`. -/
lemma val_finEquiv (i : Fin m) : (ZMod.finEquiv m i).val = i.val := by
  cases m with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => rfl

/-- The equivalence from `Fin m` sends an index to its natural-number cast. -/
lemma finEquiv_eq_natCast (i : Fin m) : ZMod.finEquiv m i = (i.val : ZMod m) := by
  rw [← val_finEquiv i, natCast_zmod_val]

/-- `(ZMod.finEquiv m).symm` preserves the underlying natural-number value. -/
lemma val_finEquiv_symm (z : ZMod m) :
    ((ZMod.finEquiv m).symm z).val = z.val := by
  rw [← val_finEquiv, RingEquiv.apply_symm_apply]

/-- A sum over `List.range m` is a sum over the residues modulo `m`. -/
lemma sum_range_eq_sum_zmod {A : Type*} [AddCommMonoid A] (m : ℕ) [NeZero m] (f : ℕ → A) :
    ((List.range m).map f).sum = ∑ z : ZMod m, f z.val := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun i => congrArg f (val_finEquiv i).symm

/-- Residue subtraction on values, without truncated subtraction below zero. -/
lemma val_sub_eq_mod (u v : ZMod m) :
    (u - v).val = (u.val + m - v.val) % m := by
  have hv := v.val_lt
  rw [← ZMod.val_natCast, Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_self,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, add_zero]

/-- The nonnegative integer remainder `(z % (m : ℤ)).toNat` equals the canonical residue
`(z : ZMod m).val`. -/
lemma toNat_emod_eq_val (z : ℤ) :
    (z % (m : ℤ)).toNat = (z : ZMod m).val := by
  rw [← ZMod.val_intCast, Int.toNat_natCast]

/-- `ZMod.unitOfCoprime` recovers a unit from its canonical residue: the rewriting form of
`ZMod.unitsEquivCoprime.left_inv`. -/
lemma unitOfCoprime_val (u : (ZMod m)ˣ) :
    unitOfCoprime (u : ZMod m).val (val_coe_unit_coprime u) = u :=
  unitsEquivCoprime.left_inv u

/-- The centered representative of an integer modulo `q` has no greater magnitude than the
chosen integer representative. -/
theorem abs_valMinAbs_intCast_le {q : ℕ} [NeZero q] (z : ℤ) :
    |((z : ZMod q).valMinAbs)| ≤ |z| := by
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
  exact Nat.cast_le.mpr <| natAbs_min_of_le_div_two q ((z : ZMod q).valMinAbs) z
    (coe_valMinAbs _) (natAbs_valMinAbs_le _)

end ZMod

namespace Cslib.ForMathlib.ZMod

/-- If `2 * |x| < n`, then the centered representative `(x : ZMod n).valMinAbs` equals `x`. -/
theorem valMinAbs_intCast_of_two_mul_abs_lt {n : ℕ} {x : ℤ} (hx : 2 * |x| < (n : ℤ)) :
    (x : ZMod n).valMinAbs = x := by
  have : NeZero n := ⟨by have := abs_nonneg x; omega⟩
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, Set.mem_Ioc.mpr ?_⟩
  rcases le_or_gt 0 x with h | h
  · rw [abs_of_nonneg h] at hx
    omega
  · rw [abs_of_neg h] at hx
    omega

/-- Difference triangle inequality for centered `ℓ_∞` representatives in `ZMod q`. -/
theorem abs_valMinAbs_sub_le {q : ℕ} (a b : ZMod q) :
    |(a - b).valMinAbs| ≤ |a.valMinAbs| + |b.valMinAbs| := by
  calc |(a - b).valMinAbs|
      = |(((a.valMinAbs - b.valMinAbs : ℤ) : ZMod q)).valMinAbs| := by
        rw [Int.cast_sub, ZMod.coe_valMinAbs, ZMod.coe_valMinAbs]
    _ ≤ |a.valMinAbs - b.valMinAbs| := by
        cases q with
        | zero => exact le_rfl
        | succ _ => exact ZMod.abs_valMinAbs_intCast_le _
    _ ≤ |a.valMinAbs| + |b.valMinAbs| := abs_sub _ _

/-- Finite-sum triangle inequality for centered `ℓ_∞` representatives in `ZMod q`. -/
theorem abs_valMinAbs_sum_le {q : ℕ} {ι : Type*} (s : Finset ι) (f : ι → ZMod q) :
    |(∑ i ∈ s, f i).valMinAbs| ≤ ∑ i ∈ s, |(f i).valMinAbs| := by
  calc |(∑ i ∈ s, f i).valMinAbs|
      = |(((∑ i ∈ s, (f i).valMinAbs : ℤ) : ZMod q)).valMinAbs| := by
        rw [Int.cast_sum]
        congr 2
        exact Finset.sum_congr rfl fun i _ => (ZMod.coe_valMinAbs (f i)).symm
    _ ≤ |∑ i ∈ s, (f i).valMinAbs| := by
        cases q with
        | zero => exact le_rfl
        | succ _ => exact ZMod.abs_valMinAbs_intCast_le _
    _ ≤ ∑ i ∈ s, |(f i).valMinAbs| := Finset.abs_sum_le_sum_abs _ _

end Cslib.ForMathlib.ZMod
