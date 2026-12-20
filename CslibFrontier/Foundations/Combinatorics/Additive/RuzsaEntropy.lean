/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
public import CslibFrontier.Probability.Additive.RuzsaTriangle
public import CslibFrontier.Probability.Collision
public import Mathlib.Combinatorics.Additive.Energy
import CslibFrontier.Probability.Divergence
import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-!
# Additive Energy, Combinatorial and Entropic Ruzsa Distance, and the Gowers `U²` Bridge

This module unifies additive energy (`Finset.addEnergy` from Mathlib), the Gowers `U²` uniformity
norm (`Cslib.Fourier.gowersNorm`), combinatorial Ruzsa distance `combRuzsaDist`, and the
discrete entropic Ruzsa distance `Cslib.Probability.RuzsaTriangle.ruzsaDist` (using
`Cslib.Probability.PMF.entropy` and `Cslib.Probability.PMF.collisionProbability`).

## Main definitions

* `Cslib.Combinatorics.Additive.combRuzsaDist`: combinatorial Ruzsa distance
  `d(A, B) = log₂(|A - B| / √(|A| · |B|))` between finite subsets of an additive group.
* `Cslib.Combinatorics.Additive.convSub`: independent difference convolution of discrete `PMF`s on
  an additive group.

## Main results

* **Additive energy & Gowers `U²` bridge:**
  * `addEnergy_eq_sum_sub_sq`: difference-representation energy identity
    `E[A, B] = ∑ d ∈ A - B, r_{A - B}(d)²`.
  * `addEnergy_le_card_mul_card_mul_min`: exact upper bound `E[A, B] ≤ |A| · |B| · min(|A|, |B|)`.
  * `le_card_sub_mul_addEnergy`: Cauchy–Schwarz difference-set bound
    `|A|² |B|² ≤ |A - B| · E[A, B]`.
  * `addEnergy_subgroup_left`, `addEnergy_subgroup`: exact subgroup energy `E[H, A] = |H| · |A|²`
    and `E[H, H] = |H|³`.
  * `addEnergy_eq_card_cube_mul_gowersNormPow_two`, `gowersNorm_two_indicator_pow_four`: exact
    Gowers `U²` identity `‖1_A‖_{U²}⁴ = E[A, A] / |G|³` [Gowers2001].
* **Combinatorial Ruzsa distance:**
  * `combRuzsaDist_nonneg`, `combRuzsaDist_comm`, `combRuzsaDist_vadd`,
    `combRuzsaDist_triangle`, `combRuzsaDist_subgroup`, `combRuzsaDist_self_eq_zero_iff`.
* **Collision entropy & entropic Ruzsa translation:**
  * `neg_logb_collisionProbability_le_entropy`: collision-entropy (Rényi-2) lower bound
    `-log₂(∑ p(x)²) ≤ H(p)`.
  * `ruzsaDist_translate`: left-translation invariance `d[c + X; d + Y] = d[X; Y]` for
    `Cslib.Probability.RuzsaTriangle.ruzsaDist`.
* **Energy–Gowers–Entropy–Ruzsa bridges:**
  * `collisionProbability_convSub_uniformOfFinset`:
    `collisionProbability(U_A - U_B) = E[A, B] / (|A|² |B|²)`.
  * `ruzsaDist_uniformOfFinset_le_combRuzsaDist`: `d[U_A; U_B] ≤ d(A, B)`.
  * `logb_addEnergy_le_ruzsaDist_uniformOfFinset` and
    `logb_gowersNorm_two_le_ruzsaDist`: energy and Gowers `U²` lower bounds on
    `d[U_A; U_B]` and `d[U_A; U_A]`, tight on every finite subgroup.

## References

* [T. M. Cover and J. A. Thomas, *Elements of Information Theory*][CoverThomas2006], Chapter 2.
* [W. T. Gowers, *A New Proof of Szemerédi's Theorem*][Gowers2001], Section 3.
* I. Z. Ruzsa, *Sums of finite sets*, Number Theory: New York Seminar 1991–1995, Springer, 1996.
* T. Tao, *Sumset and inverse sumset theory for Shannon entropy*, Combinatorics, Probability and
  Computing 19(4):603–639, 2010.
* W. T. Gowers, B. Green, F. Manners, T. Tao, *On a conjecture of Marton*, Ann. of Math.
  201(2):515–549, 2025, Section 2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.Combinatorics.Additive

open Finset Cslib.Fourier
open Cslib.Probability.PMF (entropy entropy_eq_sum entropy_map_of_injective
  entropy_uniformOfFinset entropy_le_logb_card_of_support_subset
  collisionProbability collisionProbability_eq_sum sum_toReal
  uniformOfFinset uniformOfFinset_apply mem_support_uniformOfFinset_iff)
open Cslib.Probability.RuzsaTriangle (ruzsaDist)
open scoped BigOperators Pointwise _root_.Combinatorics.Additive ENNReal

/-! ### Part 1. Additive Energy Bounds, Subgroup Exactness & Gowers `U²` Bridge -/

section AdditiveEnergy

variable {G : Type*}

/-- Negating the right argument preserves additive energy in an abelian group. -/
theorem addEnergy_neg_right [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    E[A, -B] = E[A, B] := by
  have hneg (a : G) : a ∈ -B ↔ -a ∈ B :=
    ⟨fun h ↦ neg_neg B ▸ neg_mem_neg h, fun h ↦ neg_neg a ▸ neg_mem_neg h⟩
  refine card_nbij' (fun x ↦ ((x.1.1, x.1.2), (-x.2.2, -x.2.1)))
    (fun x ↦ ((x.1.1, x.1.2), (-x.2.2, -x.2.1))) ?_ ?_
    (fun _ _ ↦ by simp only [neg_neg]) (fun _ _ ↦ by simp only [neg_neg])
  · intro x hx
    simp only [mem_coe, mem_filter, mem_product, hneg] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩,
      by rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]; exact hx.2⟩
  · intro x hx
    simp only [mem_coe, mem_filter, mem_product, hneg, neg_neg] at hx ⊢
    exact ⟨⟨hx.1.1, hx.1.2.2, hx.1.2.1⟩,
      by rw [← sub_eq_add_neg, ← sub_eq_add_neg, sub_eq_sub_iff_add_eq_add]; exact hx.2⟩

/-- Translating the left argument preserves additive energy in an abelian group. -/
theorem addEnergy_vadd_left [AddCommGroup G] [DecidableEq G] (x : G) (A B : Finset G) :
    E[x +ᵥ A, B] = E[A, B] := by
  refine card_nbij' (fun p ↦ ((p.1.1 - x, p.1.2 - x), p.2))
    (fun p ↦ ((x + p.1.1, x + p.1.2), p.2)) ?_ ?_
    (fun _ _ ↦ by simp only [add_sub_cancel]) (fun _ _ ↦ by simp only [add_sub_cancel_left])
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, ← neg_vadd_mem_iff, vadd_eq_add,
      neg_add_eq_sub] at hp ⊢
    exact ⟨hp.1, by rw [sub_add_eq_add_sub, sub_add_eq_add_sub, hp.2]⟩
  · intro p hp
    simp only [mem_coe, mem_filter, mem_product, ← neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub,
      add_sub_cancel_left] at hp ⊢
    exact ⟨hp.1, by rw [add_assoc, add_assoc, hp.2]⟩

/-- Translating the right argument preserves additive energy in an abelian group. -/
theorem addEnergy_vadd_right [AddCommGroup G] [DecidableEq G] (A : Finset G) (y : G)
    (B : Finset G) : E[A, y +ᵥ B] = E[A, B] := by
  rw [Finset.addEnergy_comm, addEnergy_vadd_left, Finset.addEnergy_comm]

/-- Difference-representation formula for additive energy:
`E[A, B] = ∑ d ∈ A - B, #{p ∈ A ×ˢ B | p.1 - p.2 = d}²`. -/
theorem addEnergy_eq_sum_sub_sq [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    E[A, B] = ∑ d ∈ A - B, #{p ∈ A ×ˢ B | p.1 - p.2 = d} ^ 2 := by
  have hneg (a : G) : a ∈ -B ↔ -a ∈ B :=
    ⟨fun h ↦ neg_neg B ▸ neg_mem_neg h, fun h ↦ neg_neg a ▸ neg_mem_neg h⟩
  rw [← addEnergy_neg_right A B, Finset.addEnergy_eq_sum_sq', ← sub_eq_add_neg]
  refine sum_congr rfl fun d _ ↦ congrArg (· ^ 2) ?_
  refine card_nbij' (fun p ↦ (p.1, -p.2)) (fun p ↦ (p.1, -p.2))
    (fun p hp ↦ by
      simpa only [mem_coe, mem_filter, mem_product, hneg, sub_eq_add_neg, neg_neg] using hp)
    (fun p hp ↦ by
      simpa only [mem_coe, mem_filter, mem_product, hneg, neg_neg, ← sub_eq_add_neg] using hp)
    (fun _ _ ↦ by simp only [neg_neg]) (fun _ _ ↦ by simp only [neg_neg])

private lemma addEnergy_eq_sum_sub_sq_fintype [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    E[A, B] = ∑ d : G, #{p ∈ A ×ˢ B | p.1 - p.2 = d} ^ 2 := by
  rw [addEnergy_eq_sum_sub_sq]
  refine sum_subset (subset_univ _) fun d _ hd ↦ by
    simp only [sq_eq_zero_iff, card_eq_zero, filter_eq_empty_iff, mem_product]
    exact fun p hp hsub ↦ hd (hsub ▸ sub_mem_sub hp.1 hp.2)

/-- Exact upper bound on additive energy in any additive group:
`E[A, B] ≤ |A| · |B| · min(|A|, |B|)`. -/
theorem addEnergy_le_card_mul_card_mul_min [AddGroup G] [DecidableEq G] (A B : Finset G) :
    E[A, B] ≤ #A * #B * min #A #B := by
  have hfib (s : G) : #{p ∈ A ×ˢ B | p.1 + p.2 = s} ≤ min #A #B :=
    le_min
      (card_le_card_of_injOn Prod.fst (by simp +contextual [Set.MapsTo]) fun p₁ hp₁ p₂ hp₂ h ↦
        Prod.ext h (add_left_cancel (a := p₁.1) ((mem_filter.mp hp₁).2.trans
          (h ▸ (mem_filter.mp hp₂).2).symm)))
      (card_le_card_of_injOn Prod.snd (by simp +contextual [Set.MapsTo]) fun p₁ hp₁ p₂ hp₂ h ↦
        Prod.ext (add_right_cancel (b := p₁.2) ((mem_filter.mp hp₁).2.trans
          (h ▸ (mem_filter.mp hp₂).2).symm)) h)
  calc E[A, B] = ∑ s ∈ A + B, #{p ∈ A ×ˢ B | p.1 + p.2 = s} ^ 2 := Finset.addEnergy_eq_sum_sq' A B
    _ ≤ ∑ s ∈ A + B, #{p ∈ A ×ˢ B | p.1 + p.2 = s} * min #A #B :=
      sum_le_sum fun s _ ↦ by simpa only [sq] using Nat.mul_le_mul_left _ (hfib s)
    _ = #A * #B * min #A #B := by
      rw [← sum_mul, sum_card_fiberwise_eq_card_filter,
        filter_eq_self.mpr fun p hp ↦ add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2,
        card_product]

/-- Cauchy–Schwarz difference-set energy inequality:
`|A|² |B|² ≤ |A - B| · E[A, B]`. -/
theorem le_card_sub_mul_addEnergy [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    #A ^ 2 * #B ^ 2 ≤ #(A - B) * E[A, B] := by
  have h := Finset.le_card_add_mul_addEnergy A (-B)
  rwa [← sub_eq_add_neg, Finset.card_neg, addEnergy_neg_right] at h

/-- Additive energy between a finite subgroup `H` and any subset `A ⊆ H` equals `|H| · |A|²`. -/
theorem addEnergy_subgroup_left [AddGroup G] [DecidableEq G] (H : AddSubgroup G)
    {s A : Finset G} (hs : (s : Set G) = (H : Set G)) (hA : (A : Set G) ⊆ (H : Set G)) :
    E[s, A] = #s * #A ^ 2 := by
  have hmem_s : ∀ g : G, g ∈ s ↔ g ∈ H := fun g ↦ by rw [← mem_coe, hs, SetLike.mem_coe]
  rw [show #s * #A ^ 2 = #(s ×ˢ (A ×ˢ A)) by simp only [card_product]; ring]
  refine card_nbij' (fun x ↦ (x.1.1, (x.2.1, x.2.2)))
    (fun y ↦ ((y.1, y.1 + y.2.1 - y.2.2), (y.2.1, y.2.2)))
    (by simp +contextual [Set.MapsTo]) (fun y hy ↦ ?_) (fun x hx ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [coe_product, coe_filter, mem_product, Set.mem_prod, mem_coe,
      Set.mem_ofPred_eq] at hy ⊢
    exact ⟨⟨⟨hy.1, (hmem_s _).mpr (H.sub_mem (H.add_mem ((hmem_s _).mp hy.1) (hA hy.2.1))
      (hA hy.2.2))⟩, hy.2⟩, (sub_add_cancel _ _).symm⟩
  · simp only [coe_filter, Set.mem_ofPred_eq] at hx
    exact Prod.ext (Prod.ext rfl (eq_sub_of_add_eq hx.2.symm).symm) rfl

/-- Additive energy of a finite subgroup `H` equals `|H|³`. -/
theorem addEnergy_subgroup [AddGroup G] [DecidableEq G] (H : AddSubgroup G)
    {s : Finset G} (hs : (s : Set G) = (H : Set G)) :
    E[s, s] = #s ^ 3 := by
  rw [addEnergy_subgroup_left H hs hs.subset]
  ring

private lemma sum_mulDeriv_indicator_eq [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) (d : G) :
    ∑ x : G, mulDeriv d (Set.indicator (A : Set G) (1 : G → ℂ)) x =
      (#{p ∈ A ×ˢ A | p.1 - p.2 = d} : ℂ) := by
  have hterm (x : G) : mulDeriv d (Set.indicator (A : Set G) (1 : G → ℂ)) x =
      if x + d ∈ A ∧ x ∈ A then (1 : ℂ) else 0 := by
    simp only [mulDeriv_apply, Set.indicator_apply, mem_coe, Pi.one_apply]
    by_cases h1 : x + d ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2]
  simp_rw [hterm, sum_boole]
  congr 1
  refine card_nbij' (fun x ↦ (x + d, x)) Prod.snd
    (fun x hx ↦ by
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hx ⊢
      exact ⟨hx, add_sub_cancel_left x d⟩)
    (fun p hp ↦ by
      simp only [mem_coe, mem_filter, mem_univ, true_and, mem_product] at hp ⊢
      exact ⟨(add_comm p.2 d ▸ sub_eq_iff_eq_add.mp hp.2) ▸ hp.1.1, hp.1.2⟩)
    (fun _ _ ↦ rfl)
    (fun p hp ↦ Prod.ext ((add_comm p.2 d).trans (sub_eq_iff_eq_add.mp (mem_filter.mp hp).2).symm)
      rfl)

/-- **Exact Gowers `U²`–additive energy bridge** [Gowers2001]: for any subset `A` of a finite
abelian group `G`, `E[A, A] = |G|³ · ‖1_A‖_{U²}⁴` (at the `gowersNormPow 2` level). -/
theorem addEnergy_eq_card_cube_mul_gowersNormPow_two [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    (E[A, A] : ℂ) =
      (Fintype.card G : ℂ) ^ 3 * gowersNormPow 2 (Set.indicator (A : Set G) 1) := by
  have hcardC : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [gowersNormPow_succ_eq_expect_norm_sq 1 (Set.indicator (A : Set G) 1)]
  have hsum :
      (∑ h : Fin 1 → G,
          ‖(∑ x : G, iterMulDeriv h (Set.indicator (A : Set G) 1) x) /
            (Fintype.card G : ℂ)‖ ^ 2) =
        (E[A, A] : ℝ) / (Fintype.card G : ℝ) ^ 2 := by
    rw [Fintype.sum_equiv (Equiv.funUnique (Fin 1) G) _
      (fun d : G ↦ ((#{p ∈ A ×ˢ A | p.1 - p.2 = d} : ℝ) ^ 2) / (Fintype.card G : ℝ) ^ 2)
      fun h ↦ by
        simp_rw [iterMulDeriv_succ, iterMulDeriv_zero]
        rw [sum_mulDeriv_indicator_eq, norm_div, Complex.norm_natCast, Complex.norm_natCast,
          div_pow, Equiv.funUnique_apply]
        rfl,
      ← sum_div]
    congr 1
    exact_mod_cast (addEnergy_eq_sum_sub_sq_fintype A A).symm
  rw [hsum, pow_one, div_div, ← pow_succ]
  push_cast
  field_simp [hcardC]

/-- Exact real-valued Gowers `U²` fourth-power identity:
`‖1_A‖_{U²}⁴ = E[A, A] / |G|³`. -/
theorem gowersNorm_two_indicator_pow_four [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 =
      (E[A, A] : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  have hcard_ne : (Fintype.card G : ℝ) ^ 3 ≠ 0 :=
    pow_ne_zero 3 (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have h := congrArg norm (addEnergy_eq_card_cube_mul_gowersNormPow_two A)
  rw [Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast,
    ← show gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 = _ from
      gowersNorm_pow_two_pow 2 (Set.indicator (A : Set G) 1)] at h
  rw [eq_div_iff hcard_ne, mul_comm]
  exact h.symm

/-- Cauchy–Schwarz lower bound on the Gowers `U²` norm of an indicator from its doubling:
`|A|⁴ / (|A + A| · |G|³) ≤ ‖1_A‖_{U²}⁴`. -/
theorem card_pow_four_div_le_gowersNorm_two_indicator_pow_four [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    (#A : ℝ) ^ 4 / ((#(A + A) : ℝ) * (Fintype.card G : ℝ) ^ 3) ≤
      gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 := by
  rw [gowersNorm_two_indicator_pow_four]
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · simp
  have hAA_pos : (0 : ℝ) < #(A + A) := Nat.cast_pos.mpr (hAne.add hAne).card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 3 := by positivity
  rw [div_le_div_iff₀ (mul_pos hAA_pos hG_pos) hG_pos]
  have hcs : (#A : ℝ) ^ 2 * (#A : ℝ) ^ 2 ≤ #(A + A) * (E[A, A] : ℝ) := by
    exact_mod_cast Finset.le_card_add_mul_addEnergy A A
  nlinarith

end AdditiveEnergy

/-! ### Part 2. Combinatorial Ruzsa Distance -/

section CombinatorialRuzsa

variable {G : Type*}

private lemma card_sub_comm_aux [AddGroup G] [DecidableEq G] (A B : Finset G) :
    #(A - B) = #(B - A) := by
  rw [← card_neg, neg_sub]

/-- Combinatorial Ruzsa distance between two finite subsets of an additive group:
`d(A, B) = log₂(|A - B| / √(|A| · |B|))`. On empty inputs Lean's `Real.logb 2 0 = 0` yields `0`;
nonnegativity and metric-like theorems explicitly require `A.Nonempty`, `B.Nonempty`. -/
noncomputable def combRuzsaDist [Sub G] [DecidableEq G] (A B : Finset G) : ℝ :=
  Real.logb 2 ((#(A - B) : ℝ) / Real.sqrt ((#A : ℝ) * (#B : ℝ)))

/-- Definitional unfolding of `combRuzsaDist`. -/
theorem combRuzsaDist_eq [Sub G] [DecidableEq G] (A B : Finset G) :
    combRuzsaDist A B = Real.logb 2 ((#(A - B) : ℝ) / Real.sqrt ((#A : ℝ) * (#B : ℝ))) := by
  rfl

/-- Logarithm-difference form of combinatorial Ruzsa distance for nonempty sets:
`d(A, B) = log₂ |A - B| - (log₂ |A| + log₂ |B|) / 2`. -/
theorem combRuzsaDist_eq_sub [AddGroup G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    combRuzsaDist A B =
      Real.logb 2 (#(A - B) : ℝ) - (Real.logb 2 (#A : ℝ) + Real.logb 2 (#B : ℝ)) / 2 := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hABpos : (0 : ℝ) < #(A - B) := Nat.cast_pos.mpr (hA.sub hB).card_pos
  rw [combRuzsaDist, Real.logb_div hABpos.ne' (by positivity), Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos (mul_pos hApos hBpos), Real.logb_mul hApos.ne' hBpos.ne']
  ring

/-- Symmetry of combinatorial Ruzsa distance: `d(A, B) = d(B, A)`. -/
theorem combRuzsaDist_comm [AddGroup G] [DecidableEq G] (A B : Finset G) :
    combRuzsaDist A B = combRuzsaDist B A := by
  rw [combRuzsaDist, combRuzsaDist, card_sub_comm_aux A B, mul_comm (#A : ℝ)]

/-- Cardinality comparison bound from combinatorial Ruzsa distance:
`|log₂ |A| - log₂ |B|| ≤ 2 · d(A, B)`. -/
theorem abs_logb_card_sub_le_two_mul_combRuzsaDist [AddGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    |Real.logb 2 (#A : ℝ) - Real.logb 2 (#B : ℝ)| ≤ 2 * combRuzsaDist A B := by
  have hlogA : Real.logb 2 (#A : ℝ) ≤ Real.logb 2 (#(A - B) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hA.card_pos)
      (Nat.cast_le.mpr (card_le_card_sub_right hB))
  have hlogB : Real.logb 2 (#B : ℝ) ≤ Real.logb 2 (#(A - B) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr hB.card_pos)
      (Nat.cast_le.mpr (card_le_card_sub_left hA))
  rw [combRuzsaDist_eq_sub hA hB, abs_le]
  constructor <;> linarith

/-- Nonnegativity of combinatorial Ruzsa distance for nonempty subsets: `0 ≤ d(A, B)`. -/
theorem combRuzsaDist_nonneg [AddGroup G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    0 ≤ combRuzsaDist A B := by
  linarith [abs_nonneg (Real.logb 2 (#A : ℝ) - Real.logb 2 (#B : ℝ)),
    abs_logb_card_sub_le_two_mul_combRuzsaDist hA hB]

/-- Translation invariance of combinatorial Ruzsa distance under left translates in any additive
group: `d(c + A, d + B) = d(A, B)`. -/
theorem combRuzsaDist_vadd [AddGroup G] [DecidableEq G] (c d : G) (A B : Finset G) :
    combRuzsaDist (c +ᵥ A) (d +ᵥ B) = combRuzsaDist A B := by
  have heq : (c +ᵥ A) - (d +ᵥ B) = (A - B).image fun x ↦ c + x - d :=
    (image_image₂_distrib (f := (· - ·)) (g := fun x ↦ c + x - d) (f' := (· - ·))
      (g₁ := (c +ᵥ ·)) (g₂ := (d +ᵥ ·)) fun _ _ ↦ by
        simp only [vadd_eq_add, sub_eq_add_neg, neg_add_rev, add_assoc]).symm
  rw [combRuzsaDist, combRuzsaDist, heq,
    card_image_of_injective _ (fun _ _ h ↦ add_left_cancel (sub_left_inj.mp h)),
    card_vadd_finset, card_vadd_finset]

/-- **Combinatorial Ruzsa triangle inequality**: for nonempty finite subsets `A, B, C` of any
additive group, `d(A, C) ≤ d(A, B) + d(B, C)`. -/
theorem combRuzsaDist_triangle [AddGroup G] [DecidableEq G] {A B C : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    combRuzsaDist A C ≤ combRuzsaDist A B + combRuzsaDist B C := by
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hACpos : (0 : ℝ) < #(A - C) := Nat.cast_pos.mpr (hA.sub hC).card_pos
  have hABpos : (0 : ℝ) < #(A - B) := Nat.cast_pos.mpr (hA.sub hB).card_pos
  have hBCpos : (0 : ℝ) < #(B - C) := Nat.cast_pos.mpr (hB.sub hC).card_pos
  have hnat : (#B : ℝ) * (#(A - C) : ℝ) ≤ (#(A - B) : ℝ) * (#(B - C) : ℝ) := by
    have h := Finset.ruzsa_triangle_inequality_sub_sub_sub A B C
    rw [mul_comm #(A - C), card_sub_comm_aux C B] at h
    exact_mod_cast h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (mul_pos hBpos hACpos) hnat
  rw [Real.logb_mul hBpos.ne' hACpos.ne', Real.logb_mul hABpos.ne' hBCpos.ne'] at hlog
  rw [combRuzsaDist_eq_sub hA hC, combRuzsaDist_eq_sub hA hB, combRuzsaDist_eq_sub hB hC]
  linarith

/-- Any finite subgroup `H` has zero self-Ruzsa distance: `d(H, H) = 0`. -/
theorem combRuzsaDist_subgroup [AddGroup G] [DecidableEq G] (H : AddSubgroup G)
    {s : Finset G} (hs : (s : Set G) = (H : Set G)) :
    combRuzsaDist s s = 0 := by
  have hmem : ∀ g : G, g ∈ s ↔ g ∈ H := fun g ↦ by rw [← mem_coe, hs, SetLike.mem_coe]
  have hne : s.Nonempty := ⟨0, (hmem 0).mpr H.zero_mem⟩
  have hsub : s - s = s := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ mem_sub.mpr ⟨x, hx, 0, (hmem 0).mpr H.zero_mem, sub_zero x⟩⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sub.mp hx
    exact (hmem _).mpr (H.sub_mem ((hmem _).mp ha) ((hmem _).mp hb))
  rw [combRuzsaDist_eq_sub hne hne, hsub]
  ring

/-- Combinatorial Ruzsa distance from a singleton `{a}` to a nonempty subset `B` equals
`log₂(|B|) / 2`. -/
theorem combRuzsaDist_singleton_left [AddGroup G] [DecidableEq G] (a : G) {B : Finset G}
    (hB : B.Nonempty) :
    combRuzsaDist {a} B = Real.logb 2 (#B : ℝ) / 2 := by
  rw [combRuzsaDist_eq_sub (singleton_nonempty a) hB, singleton_sub,
    card_image_of_injective _ sub_right_injective, card_singleton, Nat.cast_one, Real.logb_one]
  ring

/-- Combinatorial Ruzsa distance between two singletons is `0`. -/
theorem combRuzsaDist_singleton_singleton [AddGroup G] [DecidableEq G] (a b : G) :
    combRuzsaDist {a} {b} = 0 := by
  rw [combRuzsaDist_singleton_left a (Finset.singleton_nonempty b), Finset.card_singleton,
    Nat.cast_one, Real.logb_one, zero_div]

/-- Self-Ruzsa distance vanishes for a nonempty subset `A` iff `|A - A| = |A|`. -/
theorem combRuzsaDist_self_eq_zero_iff [AddGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) :
    combRuzsaDist A A = 0 ↔ #(A - A) = #A := by
  rw [combRuzsaDist_eq_sub hA hA, show Real.logb 2 (#(A - A) : ℝ) -
      (Real.logb 2 (#A : ℝ) + Real.logb 2 (#A : ℝ)) / 2 =
      Real.logb 2 (#(A - A) : ℝ) - Real.logb 2 (#A : ℝ) by ring, sub_eq_zero,
    Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) (Nat.cast_pos.mpr (hA.sub hA).card_pos),
    Real.rpow_logb (by norm_num) (by norm_num) (Nat.cast_pos.mpr hA.card_pos), eq_comm]
  exact Nat.cast_inj (R := ℝ)

end CombinatorialRuzsa

/-! ### Part 3. Collision Entropy, Difference Convolution & Translation Invariance -/

section EntropyTools

variable {α : Type*}

/-- **Collision-entropy (Rényi-2) lower bound on Shannon entropy**:
`-log₂(collisionProbability p) ≤ entropy p` for every discrete distribution on a finite type. -/
theorem neg_logb_collisionProbability_le_entropy [Finite α] (p : PMF α) :
    -Real.logb 2 (collisionProbability p) ≤ entropy p := by
  classical
  let := Fintype.ofFinite α
  let supp : Finset α := univ.filter fun a ↦ p a ≠ 0
  have hsupp (f : α → ℝ) (hf : ∀ a, p a = 0 → f a = 0) : ∑ a ∈ supp, f a = ∑ a, f a :=
    sum_subset (subset_univ _) fun a _ ha ↦ hf a (by simpa [supp] using ha)
  have hjensen : ∑ a ∈ supp, (p a).toReal * Real.log (p a).toReal ≤
      Real.log (∑ a ∈ supp, (p a).toReal * (p a).toReal) := by
    simpa only [smul_eq_mul] using
      strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := supp)
        (w := fun a ↦ (p a).toReal) (p := fun a ↦ (p a).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg)
        ((hsupp _ fun a h ↦ by simp [h]).trans (sum_toReal p))
        (fun a ha ↦ ENNReal.toReal_pos (mem_filter.mp ha).2 (p.apply_ne_top a))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hsupp _ (fun a h ↦ by simp [h]), hsupp _ (fun a h ↦ by simp [h]),
    show ∑ a : α, (p a).toReal * (p a).toReal = collisionProbability p by
      rw [collisionProbability_eq_sum]; simp_rw [sq]] at hjensen
  rw [Real.logb, ← neg_div, div_le_iff₀ hlog2_pos, entropy_eq_sum, div_mul_cancel₀ _ hlog2_pos.ne']
  simp only [Real.negMulLog, neg_mul, sum_neg_distrib]
  linarith

end EntropyTools

section EntropicRuzsa

variable {G : Type*}

/-- Independent difference convolution `X - Y` of two discrete distributions on `G`. -/
noncomputable def convSub [Sub G] (μ ν : PMF G) : PMF G :=
  μ.bind fun x => ν.map fun y => x - y

/-- Pointwise mass formula for independent difference convolution. -/
theorem convSub_apply [Sub G] [DecidableEq G] (μ ν : PMF G) (z : G) :
    convSub μ ν z = ∑' x : G, μ x * ∑' y : G, if z = x - y then ν y else 0 := by
  simp only [convSub, PMF.bind_apply, PMF.map_apply]
  exact tsum_congr fun x => congrArg _ (tsum_congr fun y => by split_ifs <;> rfl)

/-- `convSub μ ν` equals pushing the independent product distribution forward along subtraction. -/
theorem convSub_eq_map_prod [Sub G] (μ ν : PMF G) :
    convSub μ ν = (μ.bind fun x => ν.map (x, ·)).map fun p => p.1 - p.2 := by
  simp only [convSub, PMF.map_bind, PMF.map_comp, Function.comp_def]

/-- Support characterization of independent difference convolution. -/
theorem mem_support_convSub_iff [Sub G] (μ ν : PMF G) (z : G) :
    z ∈ (convSub μ ν).support ↔ ∃ x ∈ μ.support, ∃ y ∈ ν.support, x - y = z := by
  simp only [convSub, PMF.mem_support_bind_iff, PMF.mem_support_map_iff]

/-- Exact probability mass of the difference of two independent uniform subset draws:
`Pr[U_A - U_B = z] = #{(a, b) ∈ A × B | a - b = z} / (|A| · |B|)`. -/
theorem convSub_uniformOfFinset_apply [AddGroup G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (z : G) :
    convSub (uniformOfFinset A hA) (uniformOfFinset B hB) z =
      (#{p ∈ A ×ˢ B | p.1 - p.2 = z} : ℝ≥0∞) / ((#A : ℝ≥0∞) * (#B : ℝ≥0∞)) := by
  have hsub (x y : G) : x - y = z ↔ y = -z + x := by
    rw [sub_eq_iff_eq_add, eq_comm, ← eq_neg_add_iff_add_eq]
  rw [convSub_apply]
  simp_rw [eq_comm (a := z), hsub, tsum_ite_eq, uniformOfFinset_apply]
  rw [tsum_eq_sum (s := A) fun x hx ↦ by simp [hx]]
  trans ∑ x ∈ A, if -z + x ∈ B then (#A : ℝ≥0∞)⁻¹ * (#B : ℝ≥0∞)⁻¹ else 0
  · exact sum_congr rfl fun x hx ↦ by simp only [hx, ↓reduceIte, mul_ite, mul_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, div_eq_mul_inv,
    ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hA.card_ne_zero))
      (Or.inl (ENNReal.natCast_ne_top _))]
  congr 2
  refine card_nbij' (fun x ↦ (x, -z + x)) Prod.fst
    (fun x hx ↦ by
      simp only [mem_coe, mem_filter, mem_product] at hx ⊢
      exact ⟨hx, trivial⟩)
    (fun p hp ↦ by
      simp only [mem_coe, mem_filter, mem_product] at hp ⊢
      exact ⟨hp.1.1, hp.2 ▸ hp.1.2⟩)
    (fun _ _ ↦ rfl)
    (fun p hp ↦ Prod.ext rfl (mem_filter.mp hp).2.symm)

/-- The support of `convSub U_A U_B` is precisely the difference set `A - B`. -/
theorem support_convSub_uniformOfFinset [Sub G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    (convSub (uniformOfFinset A hA) (uniformOfFinset B hB)).support =
      ((A - B : Finset G) : Set G) := by
  ext z
  rw [mem_support_convSub_iff, Finset.mem_coe, Finset.mem_sub]
  simp only [mem_support_uniformOfFinset_iff]

/-- Translation invariance of entropic Ruzsa distance under deterministic left shifts in any
finite additive group: `d[c + X; d + Y] = d[X; Y]`. -/
theorem ruzsaDist_translate [AddGroup G] [Finite G] (μ ν : PMF G) (c d : G) :
    ruzsaDist (μ.map (c + ·)) (ν.map (d + ·)) = ruzsaDist μ ν := by
  have hconv : convSub (μ.map (c + ·)) (ν.map (d + ·)) =
      (convSub μ ν).map fun w ↦ c + w - d := by
    simp only [convSub, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def,
      sub_eq_add_neg, neg_add_rev, add_assoc]
  rw [ruzsaDist, ruzsaDist, ← convSub_eq_map_prod, ← convSub_eq_map_prod, hconv,
    entropy_map_of_injective _ (fun _ _ h ↦ add_left_cancel (sub_left_inj.mp h)),
    entropy_map_of_injective μ (add_right_injective c),
    entropy_map_of_injective ν (add_right_injective d)]

end EntropicRuzsa

/-! ### Part 4. Bridges: Energy, Gowers `U²`, Entropic Ruzsa, and Combinatorial Ruzsa -/

section Bridges

variable {G : Type*}

/-- The collision probability of `U_A - U_B` equals the normalized additive energy
`E[A, B] / (|A|² |B|²)`. -/
theorem collisionProbability_convSub_uniformOfFinset [AddCommGroup G] [DecidableEq G] [Finite G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    collisionProbability (convSub (uniformOfFinset A hA) (uniformOfFinset B hB)) =
      (E[A, B] : ℝ) / ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2) := by
  let := Fintype.ofFinite G
  rw [collisionProbability_eq_sum]
  simp_rw [convSub_uniformOfFinset_apply hA hB, ENNReal.toReal_div, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, div_pow, mul_pow, ← sum_div]
  congr 1
  exact_mod_cast (addEnergy_eq_sum_sub_sq_fintype A B).symm

/-- **Entropic-to-combinatorial Ruzsa bridge**: for any nonempty finite subsets `A, B` of a
finite additive group `G`, `d[U_A; U_B] ≤ d(A, B)`. -/
theorem ruzsaDist_uniformOfFinset_le_combRuzsaDist [AddGroup G] [DecidableEq G] [Finite G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    ruzsaDist (uniformOfFinset A hA) (uniformOfFinset B hB) ≤
      combRuzsaDist A B := by
  rw [ruzsaDist, ← convSub_eq_map_prod, combRuzsaDist_eq_sub hA hB,
    entropy_uniformOfFinset A hA, entropy_uniformOfFinset B hB]
  linarith [entropy_le_logb_card_of_support_subset _
    (support_convSub_uniformOfFinset hA hB).subset]

/-- **Additive-energy lower bound on entropic Ruzsa distance**:
`log₂(|A| · |B| · √(|A| · |B|) / E[A, B]) ≤ d[U_A; U_B]`. -/
theorem logb_addEnergy_le_ruzsaDist_uniformOfFinset [AddCommGroup G] [DecidableEq G]
    [Finite G] {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    Real.logb 2 (((#A : ℝ) * (#B : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ))) / (E[A, B] : ℝ)) ≤
      ruzsaDist (uniformOfFinset A hA) (uniformOfFinset B hB) := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hBpos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hEpos : (0 : ℝ) < E[A, B] := Nat.cast_pos.mpr (addEnergy_pos hA hB)
  have hcol := neg_logb_collisionProbability_le_entropy
    (convSub (uniformOfFinset A hA) (uniformOfFinset B hB))
  rw [collisionProbability_convSub_uniformOfFinset hA hB,
    Real.logb_div hEpos.ne' (by positivity), Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow] at hcol
  rw [ruzsaDist, ← convSub_eq_map_prod, entropy_uniformOfFinset A hA,
    entropy_uniformOfFinset B hB, Real.logb_div (by positivity) hEpos.ne',
    Real.logb_mul (by positivity) (by positivity), Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos (mul_pos hApos hBpos),
    Real.logb_mul hApos.ne' hBpos.ne']
  push_cast at hcol
  linarith

/-- **Gowers `U²` lower bound on entropic self-Ruzsa distance**:
`log₂((|A| / |G|)³ / ‖1_A‖_{U²}⁴) ≤ d[U_A; U_A]`, which together with
`ruzsaDist_uniformOfFinset_le_combRuzsaDist` sandwiches `d[U_A; U_A]` between the Gowers
`U²` norm and combinatorial Ruzsa distance (with equality at all three points for subgroups). -/
theorem logb_gowersNorm_two_le_ruzsaDist [AddCommGroup G] [Fintype G]
    {A : Finset G} (hA : A.Nonempty) :
    Real.logb 2 (((#A : ℝ) / (Fintype.card G : ℝ)) ^ 3 /
        gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4) ≤
      ruzsaDist (uniformOfFinset A hA) (uniformOfFinset A hA) := by
  classical
  have hGne : (Fintype.card G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hEne : (E[A, A] : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (addEnergy_self_pos hA).ne'
  have heq : ((#A : ℝ) / (Fintype.card G : ℝ)) ^ 3 /
        gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 =
      (#A : ℝ) * (#A : ℝ) * Real.sqrt ((#A : ℝ) * (#A : ℝ)) / (E[A, A] : ℝ) := by
    rw [gowersNorm_two_indicator_pow_four, div_pow, Real.sqrt_mul_self (Nat.cast_nonneg _)]
    field_simp [hGne, hEne]
  rw [heq]
  exact logb_addEnergy_le_ruzsaDist_uniformOfFinset hA hA

end Bridges

end Cslib.Combinatorics.Additive
