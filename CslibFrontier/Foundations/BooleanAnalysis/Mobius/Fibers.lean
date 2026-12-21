/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.Data.Finset.Preimage

/-!
# Subset Möbius transforms on disjoint coordinates

The row in Lemma D.2 of [OpenAI2026ETH] (p. 56) evaluates a product of factors on
(test, variable) pairs. Each factor reads only the fiber of its own test. The Möbius
coefficient of the product is therefore the product of the coefficients on these fibers.
-/

public section

namespace Cslib.ForMathlib.Finset

open _root_.Finset

variable {ι κ : Type*}

/-- The second coordinates paired with `i` in a finite relation. -/
noncomputable abbrev prodFiber (S : Finset (ι × κ)) (i : ι) : Finset κ :=
  S.preimage (Prod.mk i) (Prod.mk_right_injective i).injOn

/-- Inserting `(i, x)` inserts `x` into the `i`-fiber and leaves all other fibers unchanged. -/
theorem prodFiber_insert [DecidableEq ι] [DecidableEq κ] (S : Finset (ι × κ)) (i j : ι) (x : κ) :
    prodFiber (insert (i, x) S) j =
      if j = i then insert x (prodFiber S j) else prodFiber S j := by
  ext y
  by_cases h : j = i <;> simp [prodFiber, h]

end Cslib.ForMathlib.Finset

namespace Cslib.BitString

open Finset Cslib.ForMathlib.Finset

/-- The Möbius coefficient of a product of functions on disjoint fibers is the product
of the fiber coefficients. Every first coordinate in the chosen set must index a factor. -/
theorem subsetMobius_prod_fibers {ι κ R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → Finset κ → R) (S : Finset (ι × κ)) (hS : ∀ p ∈ S, p.1 ∈ s) :
    subsetMobius (fun T => ∏ i ∈ s, f i (prodFiber T i)) S =
      ∏ i ∈ s, subsetMobius (f i) (prodFiber S i) := by
  classical
  induction S using Finset.induction_on generalizing f with
  | empty => simp [subsetMobius, prodFiber]
  | insert p S hp ih =>
    obtain ⟨a, x⟩ := p
    have ha := hS (a, x) (mem_insert_self ..)
    have hx : x ∉ prodFiber S a := fun h => hp (mem_preimage.mp h)
    let g (i : ι) (U : Finset κ) := if i = a then f i (insert x U) - f i U else f i U
    have hd (T : Finset (ι × κ)) :
        (∏ i ∈ s, f i (prodFiber (insert (a, x) T) i)) - (∏ i ∈ s, f i (prodFiber T i)) =
          ∏ i ∈ s, g i (prodFiber T i) := by
      conv_lhs => rw [← s.mul_prod_erase _ ha, ← s.mul_prod_erase (fun i => f i (prodFiber T i)) ha]
      rw [← s.mul_prod_erase (fun i => g i (prodFiber T i)) ha]
      simp only [prodFiber_insert, ite_true, g, sub_mul]
      have he (i : ι) (hi : i ∈ s.erase a) := ne_of_mem_erase hi
      simp [prod_congr rfl (fun i hi => ite_eq_right (he i hi)),
        prod_congr rfl (fun i hi => congrArg (f i) (ite_eq_right (he i hi)))]
    rw [subsetMobius_insert _ hp]
    simp_rw [hd]
    rw [ih g (fun p h => hS p (mem_insert_of_mem h))]
    refine prod_congr rfl fun i _ => ?_
    rw [prodFiber_insert]
    by_cases h : i = a
    · subst i
      simp [g, subsetMobius_insert _ hx]
    · simp [g, h]

end Cslib.BitString
