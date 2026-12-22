/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
public import CslibFrontier.Foundations.Data.BitString.Affine

/-!
# Parity of low-degree functions on affine families

If a binary polynomial has degree at most `d`, its values sum to zero over
an affine family indexed by more than `2 ^ d` elements of an elementary
abelian 2-group. Indices count with multiplicity. The affine map may
identify points and its output coordinates may belong to an infinite type.

## Main results

* `Cslib.BitString.agreement_mem_lowDegree` bounds the degree of a pattern indicator.
* `Cslib.BitString.sum_comp_affine_eq_zero` gives the parity identity.

## References

* The degree convention is the monomial span in
  `CslibFrontier.Foundations.BooleanAnalysis.LowDegree`.
  The proof pairs indices by a translation preserving each monomial.
-/

namespace Cslib.BitString

open Finset

/-- Testing a prescribed pattern of Boolean answers costs at most the sum of the degrees. -/
public theorem agreement_mem_lowDegree {α ι : Type*} (s : Finset α)
    (p : α → (ι → Bool) → Bool) (d : α → ℕ) (b : α → Bool)
    (hp : ∀ i ∈ s, p i ∈ lowDegree Bool ι (d i)) :
    (fun y => if ∀ i ∈ s, p i y = b i then (1 : Bool) else 0) ∈
      lowDegree Bool ι (∑ i ∈ s, d i) := by
  classical
  let f (i : α) : (ι → Bool) → Bool := if b i then p i else 1 - p i
  have hf (i) (hi : i ∈ s) : f i ∈ lowDegree Bool ι (d i) := by
    unfold f
    split
    · exact hp i hi
    · exact one_sub_mem_lowDegree (hp i hi)
  convert prod_mem_lowDegree_sum s hf using 1
  funext y
  simp only [Finset.prod_fn]
  split
  · next h =>
      symm
      refine prod_eq_one fun i hi => ?_
      cases hb : b i <;> simp [f, h i hi, hb] <;> rfl
  · next h =>
      push Not at h
      obtain ⟨i, hi, hne⟩ := h
      symm
      refine prod_eq_zero hi ?_
      cases hb : b i <;> cases hy : p i y <;> simp [f, hb, hy] at hne ⊢ <;> rfl

variable {α ι : Type*} [AddCommGroup α] [Fintype α] {d : ℕ}

private theorem sum_monomial_affine_eq_zero (twice : ∀ z : α, z + z = 0)
    {a : α → ι → Bool} (ha : IsAffine a)
    (S : Finset ι) (hS : 2 ^ S.card < Fintype.card α) :
    ∑ t, monomial Bool S (a t) = 0 := by
  classical
  let read (t : α) (i : S) := a t i
  have small : Fintype.card (S → Bool) < Fintype.card α := by
    simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe] using hS
  obtain ⟨u, v, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt read small
  refine Finset.sum_involution (fun t _ => u + v + t) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · intro t _
    have same : monomial Bool S (a (u + v + t)) = monomial Bool S (a t) := by
      rw [ha]
      refine Finset.prod_congr rfl fun i hi => ?_
      have ei : a u i = a v i := congrFun eq ⟨i, hi⟩
      simp only [Pi.add_apply, ei, BooleanRing.add_self, zero_add]
    rw [same, BooleanRing.add_self]
  · intro t _ _ bad
    have zero : u + v = 0 := add_right_cancel (bad.trans (zero_add t).symm)
    exact ne (add_right_cancel (zero.trans (twice v).symm))
  · intro t _
    rw [← add_assoc, twice, zero_add]

/-- On an affine family with more than `2 ^ d` indices in an elementary abelian 2-group,
a Boolean function of degree at most `d` has even parity, counting repeated values. -/
public theorem sum_comp_affine_eq_zero (twice : ∀ z : α, z + z = 0)
    {a : α → ι → Bool} (ha : IsAffine a)
    {p : (ι → Bool) → Bool} (hp : p ∈ lowDegree Bool ι d) (hd : 2 ^ d < Fintype.card α) :
    ∑ t, p (a t) = 0 := by
  induction hp using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨S, hs, rfl⟩ := hf
    exact sum_monomial_affine_eq_zero twice ha S
      (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) hs) hd)
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply, Finset.sum_add_distrib, hf, hg, add_zero]
  | smul c f _ hf => simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hf, mul_zero]

end Cslib.BitString
