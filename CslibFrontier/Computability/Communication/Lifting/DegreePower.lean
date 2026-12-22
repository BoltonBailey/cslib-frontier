/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Communication.Lifting.Multilinear
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Foundations.BooleanAnalysis.FourierEntropy

/-!
# Amplifying a degree gap over disjoint blocks

Suppose a multilinear polynomial has nonzero top coefficient and agrees on the inputs
admitting each answer with a polynomial of degree at least `d` below full degree.
Solving `k` independent copies gives a gap of `k * d`: take products of the witnesses
on disjoint blocks. The support of each monomial splits into fibers over the blocks.
-/

public section

namespace Cslib.Communication.Lifting

open Finset Cslib.BitString

/-- Multiplying witnesses on disjoint blocks adds the gaps in their degrees. -/
theorem exists_degree_gap_power {ι I F : Type*} [Fintype ι] [Field F]
    {d : ℕ} (k : ℕ) (c : Finset ι → F) (e : I → Finset ι → F) (r : (ι → Bool) → I → Prop)
    (hc : c univ ≠ 0) (he : ∀ i S, Fintype.card ι < S.card + d → e i S = 0)
    (hr : ∀ z i, r z i → evalMultilinear c z = evalMultilinear (e i) z) :
    ∃ (c' : Finset (Fin k × ι) → F) (e' : (Fin k → I) → Finset (Fin k × ι) → F),
      c' univ ≠ 0 ∧
      (∀ i S, Fintype.card (Fin k × ι) < S.card + k * d → e' i S = 0) ∧
      ∀ z i, (∀ l, r (fun v => z (l, v)) (i l)) →
        evalMultilinear c' z = evalMultilinear (e' i) z := by
  classical
  let W (f : Fin k → Finset ι → F) (S : Finset (Fin k × ι)) :=
    ∏ l : Fin k, f l (fiberSnd S l)
  have hmul (f : Fin k → Finset ι → F) (z : Fin k × ι → Bool) :
      evalMultilinear (W f) z = ∏ l, evalMultilinear (f l) (fun v => z (l, v)) := by
    unfold evalMultilinear
    rw [Fintype.prod_sum]
    apply Fintype.sum_equiv finsetProdEquivFibers
    intro S
    rw [prod_mul_distrib]
    refine congrArg (W f S * ·) ?_
    have hS : S = ofFibers (fiberSnd S) := (finsetProdEquivFibers.left_inv S).symm
    conv_lhs => rw [hS]
    rw [ofFibers, prod_filter, Fintype.prod_prod_type]
    refine prod_congr rfl fun l _ => ?_
    dsimp only
    rw [prod_ite_mem, univ_inter]
    rfl
  refine ⟨W (fun _ => c), fun i => W (fun l => e (i l)), ?_, ?_, ?_⟩
  · refine prod_ne_zero_iff.mpr fun l _ => ?_
    simpa [fiberSnd] using hc
  · intro i S hs
    by_contra h
    have hh (l : Fin k) : #(fiberSnd S l) + d ≤ Fintype.card ι := by
      by_contra! hl
      exact h (prod_eq_zero (mem_univ l) (he (i l) _ hl))
    have hsum := sum_le_sum (s := univ) (fun l _ => hh l)
    have hS : ofFibers (fiberSnd S) = S := finsetProdEquivFibers.left_inv S
    rw [sum_add_distrib, ← card_ofFibers, hS] at hsum
    exact hs.not_ge (by
      simpa only [sum_const, card_univ, Fintype.card_fin, Fintype.card_prod, smul_eq_mul]
        using hsum)
  · intro z i h
    rw [hmul, hmul]
    exact prod_congr rfl fun l _ => hr _ _ (h l)

end Cslib.Communication.Lifting
