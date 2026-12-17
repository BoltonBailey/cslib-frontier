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
  unfold Finset.addEnergy
  refine Finset.card_bij (fun x _ => ((x.1.1, x.1.2), (-x.2.2, -x.2.1))) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product, mem_neg] at hx ⊢
    rcases hx with ⟨⟨ha, ⟨b₁, hb₁, h₁⟩, ⟨b₂, hb₂, h₂⟩⟩, heq⟩
    refine ⟨⟨ha, by simpa [← h₂] using hb₂, by simpa [← h₁] using hb₁⟩, ?_⟩
    calc x.1.1 + -x.2.2 = (x.1.1 + x.2.1) - x.2.1 - x.2.2 := by abel
      _ = (x.1.2 + x.2.2) - x.2.1 - x.2.2 := by rw [heq]
      _ = x.1.2 + -x.2.1 := by abel
  · intro x₁ _ x₂ _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext (Prod.ext h.1.1 h.1.2) (Prod.ext h.2.2 h.2.1)
  · intro y hy
    simp only [mem_filter, mem_product] at hy
    refine ⟨((y.1.1, y.1.2), (-y.2.2, -y.2.1)), ?_, by simp⟩
    simp only [mem_filter, mem_product, mem_neg]
    refine ⟨⟨hy.1.1, ⟨y.2.2, hy.1.2.2, rfl⟩, ⟨y.2.1, hy.1.2.1, rfl⟩⟩, ?_⟩
    calc y.1.1 + -y.2.2 = (y.1.1 + y.2.1) - y.2.1 - y.2.2 := by abel
      _ = (y.1.2 + y.2.2) - y.2.1 - y.2.2 := by rw [hy.2]
      _ = y.1.2 + -y.2.1 := by abel

/-- Translating the left argument preserves additive energy in an abelian group. -/
theorem addEnergy_vadd_left [AddCommGroup G] [DecidableEq G] (x : G) (A B : Finset G) :
    E[x +ᵥ A, B] = E[A, B] := by
  unfold Finset.addEnergy
  refine Finset.card_bij (fun p _ => ((p.1.1 - x, p.1.2 - x), p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_vadd_finset] at hp ⊢
    rcases hp with ⟨⟨⟨⟨a₁, ha₁, h₁⟩, ⟨a₂, ha₂, h₂⟩⟩, hb⟩, heq⟩
    refine ⟨⟨⟨?_, ?_⟩, hb⟩, ?_⟩
    · simpa [← h₁, vadd_eq_add] using ha₁
    · simpa [← h₂, vadd_eq_add] using ha₂
    · calc p.1.1 - x + p.2.1 = (p.1.1 + p.2.1) - x := by abel
        _ = (p.1.2 + p.2.2) - x := by rw [heq]
        _ = p.1.2 - x + p.2.2 := by abel
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq, sub_left_inj] at h
    exact Prod.ext (Prod.ext h.1.1 h.1.2) h.2
  · intro q hq
    simp only [mem_filter, mem_product] at hq
    refine ⟨((x + q.1.1, x + q.1.2), q.2), ?_, by simp⟩
    simp only [mem_filter, mem_product, mem_vadd_finset]
    refine ⟨⟨⟨⟨q.1.1, hq.1.1.1, rfl⟩, ⟨q.1.2, hq.1.1.2, rfl⟩⟩, hq.1.2⟩, ?_⟩
    calc x + q.1.1 + q.2.1 = x + (q.1.1 + q.2.1) := by abel
      _ = x + (q.1.2 + q.2.2) := by rw [hq.2]
      _ = x + q.1.2 + q.2.2 := by abel

/-- Translating the right argument preserves additive energy in an abelian group. -/
theorem addEnergy_vadd_right [AddCommGroup G] [DecidableEq G] (A : Finset G) (y : G)
    (B : Finset G) : E[A, y +ᵥ B] = E[A, B] := by
  rw [Finset.addEnergy_comm, addEnergy_vadd_left, Finset.addEnergy_comm]

/-- Difference-representation formula for additive energy:
`E[A, B] = ∑ d ∈ A - B, #{p ∈ A ×ˢ B | p.1 - p.2 = d}²`. -/
theorem addEnergy_eq_sum_sub_sq [AddCommGroup G] [DecidableEq G] (A B : Finset G) :
    E[A, B] = ∑ d ∈ A - B, #{p ∈ A ×ˢ B | p.1 - p.2 = d} ^ 2 := by
  rw [← addEnergy_neg_right A B, Finset.addEnergy_eq_sum_sq', ← sub_eq_add_neg]
  refine Finset.sum_congr rfl fun d _ => ?_
  congr 1
  refine Finset.card_bij (fun p _ => (p.1, -p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product, mem_neg] at hp ⊢
    rcases hp with ⟨⟨ha, ⟨b, hb, hbp⟩⟩, hsum⟩
    exact ⟨⟨ha, by simpa [← hbp] using hb⟩, by simpa [sub_eq_add_neg] using hsum⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq, neg_inj] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    simp only [mem_filter, mem_product] at hq
    refine ⟨(q.1, -q.2), ?_, by simp⟩
    simp only [mem_filter, mem_product, mem_neg]
    exact ⟨⟨hq.1.1, ⟨q.2, hq.1.2, rfl⟩⟩, by simpa [sub_eq_add_neg] using hq.2⟩

private lemma addEnergy_eq_sum_sub_sq_fintype [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A B : Finset G) :
    E[A, B] = ∑ d : G, #{p ∈ A ×ˢ B | p.1 - p.2 = d} ^ 2 := by
  rw [addEnergy_eq_sum_sub_sq]
  refine Finset.sum_subset (Finset.subset_univ _) fun d _ hd => ?_
  rw [sq_eq_zero_iff, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp hsub
  exact hd (Finset.mem_sub.mpr ⟨p.1, (Finset.mem_product.mp hp).1, p.2,
    (Finset.mem_product.mp hp).2, hsub⟩)

/-- Exact upper bound on additive energy in any additive group:
`E[A, B] ≤ |A| · |B| · min(|A|, |B|)`. -/
theorem addEnergy_le_card_mul_card_mul_min [AddGroup G] [DecidableEq G] (A B : Finset G) :
    E[A, B] ≤ #A * #B * min #A #B := by
  have hfib : ∀ s : G, #{p ∈ A ×ˢ B | p.1 + p.2 = s} ≤ min #A #B := fun s =>
    le_min
      (Finset.card_le_card_of_injOn Prod.fst
        (fun _ hp => (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).1)
        (fun p₁ hp₁ p₂ hp₂ hfst => Prod.ext hfst (add_left_cancel (a := p₁.1)
          ((mem_filter.mp (mem_coe.mp hp₁)).2.trans
            (hfst ▸ (mem_filter.mp (mem_coe.mp hp₂)).2).symm))))
      (Finset.card_le_card_of_injOn Prod.snd
        (fun _ hp => (mem_product.mp (mem_filter.mp (mem_coe.mp hp)).1).2)
        (fun p₁ hp₁ p₂ hp₂ hsnd => Prod.ext (add_right_cancel (b := p₁.2)
          ((mem_filter.mp (mem_coe.mp hp₁)).2.trans
            (hsnd ▸ (mem_filter.mp (mem_coe.mp hp₂)).2).symm)) hsnd))
  calc
    E[A, B] = ∑ s ∈ A + B, #{p ∈ A ×ˢ B | p.1 + p.2 = s} ^ 2 := Finset.addEnergy_eq_sum_sq' A B
    _ ≤ ∑ s ∈ A + B, #{p ∈ A ×ˢ B | p.1 + p.2 = s} * min #A #B := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (hfib s)
    _ = (∑ s ∈ A + B, #{p ∈ A ×ˢ B | p.1 + p.2 = s}) * min #A #B := (Finset.sum_mul ..).symm
    _ = #A * #B * min #A #B := by
      rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_eq_self.mpr, card_product]
      intro p hp
      exact Finset.add_mem_add (mem_product.mp hp).1 (mem_product.mp hp).2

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
  have hmem_s : ∀ g : G, g ∈ s ↔ g ∈ H := fun g => by
    rw [← Finset.mem_coe, hs, SetLike.mem_coe]
  have hmem_A : ∀ g ∈ A, g ∈ H := fun g hg => hA (Finset.mem_coe.mpr hg)
  rw [show #s * #A ^ 2 = #(s ×ˢ (A ×ˢ A)) by
    simp only [card_product]
    ring]
  unfold Finset.addEnergy
  refine Finset.card_bij (fun x _ => (x.1.1, (x.2.1, x.2.2))) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_product] at hx ⊢
    exact ⟨hx.1.1.1, hx.1.2⟩
  · intro x₁ hx₁ x₂ hx₂ h
    simp only [mem_filter] at hx₁ hx₂
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨h11, h21, h22⟩
    have h12 : x₁.1.2 = x₂.1.2 := add_right_cancel (by rw [← hx₁.2, h11, h21, hx₂.2, h22])
    exact Prod.ext (Prod.ext h11 h12) (Prod.ext h21 h22)
  · intro y hy
    simp only [mem_product] at hy
    refine ⟨((y.1, y.1 + y.2.1 - y.2.2), (y.2.1, y.2.2)), ?_, rfl⟩
    simp only [mem_filter, mem_product]
    have ha₂ : y.1 + y.2.1 - y.2.2 ∈ s :=
      (hmem_s _).mpr (H.sub_mem (H.add_mem ((hmem_s _).mp hy.1) (hmem_A _ hy.2.1))
        (hmem_A _ hy.2.2))
    exact ⟨⟨⟨hy.1, ha₂⟩, hy.2⟩, (sub_add_cancel (y.1 + y.2.1) y.2.2).symm⟩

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
  have hterm : ∀ x : G,
      mulDeriv d (Set.indicator (A : Set G) (1 : G → ℂ)) x =
        if x + d ∈ A ∧ x ∈ A then (1 : ℂ) else 0 := by
    intro x
    simp only [mulDeriv_apply, Set.indicator_apply, Finset.mem_coe, Pi.one_apply]
    by_cases h1 : x + d ∈ A <;> by_cases h2 : x ∈ A <;> simp [h1, h2]
  simp_rw [hterm, Finset.sum_boole]
  congr 1
  refine Finset.card_bij (fun x _ => (x + d, x)) ?_ ?_ ?_
  · intro x hx
    simp only [mem_filter, mem_univ, true_and, mem_product] at hx ⊢
    exact ⟨hx, add_sub_cancel_left x d⟩
  · intro x₁ _ x₂ _ h
    exact (Prod.mk.injEq _ _ _ _).mp h |>.2
  · intro p hp
    simp only [mem_filter, mem_product] at hp
    refine ⟨p.2, ?_, Prod.ext (by rw [← hp.2]; abel_nf) rfl⟩
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨by simpa [← hp.2, add_comm, sub_add_cancel] using hp.1.1, hp.1.2⟩

/-- **Exact Gowers `U²`–additive energy bridge** [Gowers2001]: for any subset `A` of a finite
abelian group `G`, `E[A, A] = |G|³ · ‖1_A‖_{U²}⁴` (at the `gowersNormPow 2` level). -/
theorem addEnergy_eq_card_cube_mul_gowersNormPow_two [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    (E[A, A] : ℂ) =
      (Fintype.card G : ℂ) ^ 3 * gowersNormPow 2 (Set.indicator (A : Set G) 1) := by
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := G)).ne'
  rw [gowersNormPow_succ_eq_expect_norm_sq 1 (Set.indicator (A : Set G) 1)]
  have hsum :
      (∑ h : Fin 1 → G,
          ‖(∑ x : G, iterMulDeriv h (Set.indicator (A : Set G) 1) x) /
            (Fintype.card G : ℂ)‖ ^ 2) =
        (E[A, A] : ℝ) / (Fintype.card G : ℝ) ^ 2 := by
    have hreidx := Fintype.sum_equiv (Equiv.funUnique (Fin 1) G)
      (fun h : Fin 1 → G =>
        ‖(∑ x : G, iterMulDeriv h (Set.indicator (A : Set G) 1) x) /
          (Fintype.card G : ℂ)‖ ^ 2)
      (fun d : G => ((#{p ∈ A ×ˢ A | p.1 - p.2 = d} : ℝ) ^ 2) / (Fintype.card G : ℝ) ^ 2)
      (fun h => by
        have hit : ∀ x : G,
            iterMulDeriv h (Set.indicator (A : Set G) 1) x =
              mulDeriv (h 0) (Set.indicator (A : Set G) 1) x := fun x => by
          rw [iterMulDeriv_succ, iterMulDeriv_zero]
        simp_rw [hit]
        rw [sum_mulDeriv_indicator_eq A (h 0), norm_div, Complex.norm_natCast,
          Complex.norm_natCast, div_pow, Equiv.funUnique_apply]
        rfl)
    rw [hreidx, ← Finset.sum_div]
    congr 1
    exact_mod_cast (addEnergy_eq_sum_sub_sq_fintype A A).symm
  rw [hsum, pow_one, div_div, ← pow_succ]
  have hcardC : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast hcard_ne
  push_cast
  field_simp [hcardC]

/-- Exact real-valued Gowers `U²` fourth-power identity:
`‖1_A‖_{U²}⁴ = E[A, A] / |G|³`. -/
theorem gowersNorm_two_indicator_pow_four [AddCommGroup G] [Fintype G] [DecidableEq G]
    (A : Finset G) :
    gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 =
      (E[A, A] : ℝ) / (Fintype.card G : ℝ) ^ 3 := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 3 := by
    have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    positivity
  have h := congrArg norm (addEnergy_eq_card_cube_mul_gowersNormPow_two A)
  rw [Complex.norm_natCast, norm_mul, norm_pow, Complex.norm_natCast] at h
  have h4 : gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 =
      ‖gowersNormPow 2 (Set.indicator (A : Set G) 1)‖ := by
    simpa using gowersNorm_pow_two_pow 2 (Set.indicator (A : Set G) 1)
  rw [h4, eq_div_iff hcard_pos.ne', mul_comm]
  exact h.symm

/-- Cauchy–Schwarz lower bound on the Gowers `U²` norm of an indicator from its doubling:
`|A|⁴ / (|A + A| · |G|³) ≤ ‖1_A‖_{U²}⁴`. -/
theorem card_pow_four_div_le_gowersNorm_two_indicator_pow_four [AddCommGroup G] [Fintype G]
    [DecidableEq G] (A : Finset G) :
    (#A : ℝ) ^ 4 / ((#(A + A) : ℝ) * (Fintype.card G : ℝ) ^ 3) ≤
      gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 := by
  rw [gowersNorm_two_indicator_pow_four]
  by_cases hA : A = ∅
  · subst hA
    simp
  have hAne : A.Nonempty := Finset.ne_empty_iff_nonempty.mp hA
  have hAA_pos : (0 : ℝ) < #(A + A) := by
    exact_mod_cast (hAne.add hAne).card_pos
  have hG_pos : (0 : ℝ) < (Fintype.card G : ℝ) ^ 3 := by
    have hpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
    positivity
  rw [div_le_div_iff₀ (mul_pos hAA_pos hG_pos) hG_pos]
  have hcs : ((#A : ℝ) ^ 2 * (#A : ℝ) ^ 2) ≤ (#(A + A) : ℝ) * (E[A, A] : ℝ) := by
    exact_mod_cast Finset.le_card_add_mul_addEnergy A A
  nlinarith [hG_pos]

end AdditiveEnergy

/-! ### Part 2. Combinatorial Ruzsa Distance -/

section CombinatorialRuzsa

variable {G : Type*}

private lemma card_sub_comm_aux [AddGroup G] [DecidableEq G] (A B : Finset G) :
    #(A - B) = #(B - A) := by
  refine Finset.card_bij (fun x _ => -x) ?_ ?_ ?_
  · intro x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
    exact Finset.mem_sub.mpr ⟨b, hb, a, ha, (neg_sub a b).symm⟩
  · intro _ _ _ _ h
    exact neg_injective h
  · intro y hy
    obtain ⟨b, hb, a, ha, rfl⟩ := Finset.mem_sub.mp hy
    exact ⟨a - b, Finset.mem_sub.mpr ⟨a, ha, b, hb, rfl⟩, neg_sub a b⟩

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
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hABpos : (0 : ℝ) < #(A - B) := by exact_mod_cast (hA.sub hB).card_pos
  have hsqrt_ne : Real.sqrt ((#A : ℝ) * (#B : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos hApos hBpos)).ne'
  rw [combRuzsaDist, Real.logb_div hABpos.ne' hsqrt_ne, Real.sqrt_eq_rpow,
    Real.logb_rpow_eq_mul_logb_of_pos (mul_pos hApos hBpos),
    Real.logb_mul hApos.ne' hBpos.ne']
  ring

/-- Symmetry of combinatorial Ruzsa distance: `d(A, B) = d(B, A)`. -/
theorem combRuzsaDist_comm [AddGroup G] [DecidableEq G] (A B : Finset G) :
    combRuzsaDist A B = combRuzsaDist B A := by
  rw [combRuzsaDist, combRuzsaDist, card_sub_comm_aux A B, mul_comm (#A : ℝ)]

/-- Nonnegativity of combinatorial Ruzsa distance for nonempty subsets: `0 ≤ d(A, B)`. -/
theorem combRuzsaDist_nonneg [AddGroup G] [DecidableEq G] {A B : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    0 ≤ combRuzsaDist A B := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hleA : (#A : ℝ) ≤ #(A - B) := by exact_mod_cast Finset.card_le_card_sub_right hB
  have hleB : (#B : ℝ) ≤ #(A - B) := by exact_mod_cast Finset.card_le_card_sub_left hA
  have hlogA : Real.logb 2 (#A : ℝ) ≤ Real.logb 2 (#(A - B) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hApos hleA
  have hlogB : Real.logb 2 (#B : ℝ) ≤ Real.logb 2 (#(A - B) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hBpos hleB
  rw [combRuzsaDist_eq_sub hA hB]
  linarith

/-- Translation invariance of combinatorial Ruzsa distance under left translates in any additive
group: `d(c + A, d + B) = d(A, B)`. -/
theorem combRuzsaDist_vadd [AddGroup G] [DecidableEq G] (c d : G) (A B : Finset G) :
    combRuzsaDist (c +ᵥ A) (d +ᵥ B) = combRuzsaDist A B := by
  have hcard : #((c +ᵥ A) - (d +ᵥ B)) = #(A - B) := by
    refine Finset.card_bij (fun x _ => -c + x + d) ?_ ?_ ?_
    · intro x hx
      obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_sub.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_vadd_finset.mp ha'
      obtain ⟨b, hb, rfl⟩ := Finset.mem_vadd_finset.mp hb'
      refine Finset.mem_sub.mpr ⟨a, ha, b, hb, ?_⟩
      simp only [vadd_eq_add, sub_eq_add_neg, neg_add_rev, add_assoc, neg_add_cancel_left]
      rw [neg_add_cancel, add_zero]
    · intro x₁ _ x₂ _ h
      exact add_left_cancel (add_right_cancel h)
    · intro y hy
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hy
      refine ⟨(c +ᵥ a) - (d +ᵥ b), Finset.mem_sub.mpr
        ⟨c +ᵥ a, Finset.vadd_mem_vadd_finset ha, d +ᵥ b, Finset.vadd_mem_vadd_finset hb, rfl⟩, ?_⟩
      simp only [vadd_eq_add, sub_eq_add_neg, neg_add_rev, add_assoc, neg_add_cancel_left]
      rw [neg_add_cancel, add_zero]
  have hcard_vadd : ∀ (x : G) (S : Finset G), #(x +ᵥ S) = #S := fun x S => by
    have hmap : x +ᵥ S = S.image (x + ·) := rfl
    rw [hmap, Finset.card_image_of_injective S (add_right_injective x)]
  rw [combRuzsaDist, combRuzsaDist, hcard, hcard_vadd, hcard_vadd]

/-- **Combinatorial Ruzsa triangle inequality**: for nonempty finite subsets `A, B, C` of any
additive group, `d(A, C) ≤ d(A, B) + d(B, C)`. -/
theorem combRuzsaDist_triangle [AddGroup G] [DecidableEq G] {A B C : Finset G}
    (hA : A.Nonempty) (hB : B.Nonempty) (hC : C.Nonempty) :
    combRuzsaDist A C ≤ combRuzsaDist A B + combRuzsaDist B C := by
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hACpos : (0 : ℝ) < #(A - C) := by exact_mod_cast (hA.sub hC).card_pos
  have hABpos : (0 : ℝ) < #(A - B) := by exact_mod_cast (hA.sub hB).card_pos
  have hBCpos : (0 : ℝ) < #(B - C) := by exact_mod_cast (hB.sub hC).card_pos
  have hnat : (#B : ℝ) * (#(A - C) : ℝ) ≤ (#(A - B) : ℝ) * (#(B - C) : ℝ) := by
    have h := Finset.ruzsa_triangle_inequality_sub_sub_sub A B C
    rw [mul_comm #(A - C), card_sub_comm_aux C B] at h
    exact_mod_cast h
  have hlog : Real.logb 2 ((#B : ℝ) * (#(A - C) : ℝ)) ≤
      Real.logb 2 ((#(A - B) : ℝ) * (#(B - C) : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (mul_pos hBpos hACpos) hnat
  rw [Real.logb_mul hBpos.ne' hACpos.ne', Real.logb_mul hABpos.ne' hBCpos.ne'] at hlog
  rw [combRuzsaDist_eq_sub hA hC, combRuzsaDist_eq_sub hA hB, combRuzsaDist_eq_sub hB hC]
  linarith

/-- Any finite subgroup `H` has zero self-Ruzsa distance: `d(H, H) = 0`. -/
theorem combRuzsaDist_subgroup [AddGroup G] [DecidableEq G] (H : AddSubgroup G)
    {s : Finset G} (hs : (s : Set G) = (H : Set G)) :
    combRuzsaDist s s = 0 := by
  have hmem : ∀ g : G, g ∈ s ↔ g ∈ H := fun g => by
    rw [← Finset.mem_coe, hs, SetLike.mem_coe]
  have hne : s.Nonempty := ⟨0, (hmem 0).mpr H.zero_mem⟩
  have hsub : s - s = s := by
    ext x
    constructor
    · intro hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_sub.mp hx
      exact (hmem _).mpr (H.sub_mem ((hmem _).mp ha) ((hmem _).mp hb))
    · intro hx
      exact Finset.mem_sub.mpr ⟨x, hx, 0, (hmem 0).mpr H.zero_mem, sub_zero x⟩
  rw [combRuzsaDist_eq_sub hne hne, hsub]
  ring

/-- Combinatorial Ruzsa distance from a singleton `{a}` to a nonempty subset `B` equals
`log₂(|B|) / 2`. -/
theorem combRuzsaDist_singleton_left [AddGroup G] [DecidableEq G] (a : G) {B : Finset G}
    (hB : B.Nonempty) :
    combRuzsaDist {a} B = Real.logb 2 (#B : ℝ) / 2 := by
  have hcard : #({a} - B) = #B := by
    refine Finset.card_bij (fun x _ => -x + a) ?_ ?_ ?_
    · intro x hx
      obtain ⟨u, hu, b, hb, rfl⟩ := Finset.mem_sub.mp hx
      rw [Finset.mem_singleton.mp hu]
      simpa [neg_sub, sub_add_cancel] using hb
    · intro x₁ _ x₂ _ h
      exact neg_injective (add_right_cancel h)
    · intro b hb
      refine ⟨a - b, Finset.mem_sub.mpr ⟨a, Finset.mem_singleton_self a, b, hb, rfl⟩, ?_⟩
      rw [neg_sub, sub_add_cancel]
  rw [combRuzsaDist_eq_sub (Finset.singleton_nonempty a) hB, hcard, Finset.card_singleton,
    Nat.cast_one, Real.logb_one]
  ring

/-- Combinatorial Ruzsa distance between two singletons is `0`. -/
theorem combRuzsaDist_singleton_singleton [AddGroup G] [DecidableEq G] (a b : G) :
    combRuzsaDist {a} {b} = 0 := by
  rw [combRuzsaDist_singleton_left a (Finset.singleton_nonempty b), Finset.card_singleton,
    Nat.cast_one, Real.logb_one, zero_div]

/-- Cardinality comparison bound from combinatorial Ruzsa distance:
`|log₂ |A| - log₂ |B|| ≤ 2 · d(A, B)`. -/
theorem abs_logb_card_sub_le_two_mul_combRuzsaDist [AddGroup G] [DecidableEq G]
    {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    |Real.logb 2 (#A : ℝ) - Real.logb 2 (#B : ℝ)| ≤ 2 * combRuzsaDist A B := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hlogA : Real.logb 2 (#A : ℝ) ≤ Real.logb 2 (#(A - B) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hApos (by exact_mod_cast Finset.card_le_card_sub_right hB)
  have hlogB : Real.logb 2 (#B : ℝ) ≤ Real.logb 2 (#(A - B) : ℝ) :=
    Real.logb_le_logb_of_le (by norm_num) hBpos (by exact_mod_cast Finset.card_le_card_sub_left hA)
  rw [combRuzsaDist_eq_sub hA hB, abs_le]
  constructor <;> linarith

/-- Self-Ruzsa distance vanishes for a nonempty subset `A` iff `|A - A| = |A|`. -/
theorem combRuzsaDist_self_eq_zero_iff [AddGroup G] [DecidableEq G]
    {A : Finset G} (hA : A.Nonempty) :
    combRuzsaDist A A = 0 ↔ #(A - A) = #A := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hAApos : (0 : ℝ) < #(A - A) := by exact_mod_cast (hA.sub hA).card_pos
  rw [combRuzsaDist_eq_sub hA hA]
  have heq : Real.logb 2 (#(A - A) : ℝ) - (Real.logb 2 (#A : ℝ) + Real.logb 2 (#A : ℝ)) / 2 =
      Real.logb 2 (#(A - A) : ℝ) - Real.logb 2 (#A : ℝ) := by ring
  rw [heq, sub_eq_zero, Real.logb_eq_iff_rpow_eq (by norm_num) (by norm_num) hAApos,
    Real.rpow_logb (by norm_num) (by norm_num) hApos, eq_comm]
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
  let supp : Finset α := Finset.univ.filter fun a => p a ≠ 0
  have hsupp_sum : ∑ a ∈ supp, (p a).toReal = 1 := by
    rw [← sum_toReal p]
    refine Finset.sum_subset (Finset.subset_univ supp) fun a _ ha => ?_
    simp only [supp, mem_filter, mem_univ, true_and, not_not] at ha
    simp [ha]
  have hsupp_sq : ∑ a ∈ supp, (p a).toReal * (p a).toReal = collisionProbability p := by
    rw [collisionProbability_eq_sum]
    simp_rw [sq]
    refine Finset.sum_subset (Finset.subset_univ supp) fun a _ ha => ?_
    simp only [supp, mem_filter, mem_univ, true_and, not_not] at ha
    simp [ha]
  have hjensen :
      ∑ a ∈ supp, (p a).toReal * Real.log (p a).toReal ≤
        Real.log (∑ a ∈ supp, (p a).toReal * (p a).toReal) := by
    simpa only [smul_eq_mul] using
      ConcaveOn.le_map_sum (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi) (t := supp)
        (w := fun a => (p a).toReal) (p := fun a => (p a).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) hsupp_sum
        (fun a ha => ENNReal.toReal_pos (Finset.mem_filter.mp ha).2 (p.apply_ne_top a))
  have hent_eq :
      ∑ a ∈ supp, (p a).toReal * Real.log (p a).toReal =
        -(entropy p * Real.log 2) := by
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    rw [entropy_eq_sum, div_mul_cancel₀ _ hlog2_ne]
    simp only [Real.negMulLog, neg_mul, Finset.sum_neg_distrib, neg_neg]
    have hsub : ∑ a ∈ supp, (p a).toReal * Real.log (p a).toReal =
        ∑ a : α, (p a).toReal * Real.log (p a).toReal := by
      refine Finset.sum_subset (Finset.subset_univ supp) fun a _ ha => ?_
      simp only [supp, mem_filter, mem_univ, true_and, not_not] at ha
      simp [ha]
    rw [hsub]
  rw [hent_eq, hsupp_sq] at hjensen
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, ← neg_div, div_le_iff₀ hlog2_pos]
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
  rw [convSub_apply]
  have hinner : ∀ x : G,
      (∑' y : G, if z = x - y then uniformOfFinset B hB y else 0) =
        if -z + x ∈ B then (#B : ℝ≥0∞)⁻¹ else 0 := by
    intro x
    have hxz : x - (-z + x) = z := by
      rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_neg_cancel_left]
    rw [tsum_eq_single (-z + x)]
    · simp [hxz, uniformOfFinset_apply]
    · intro y hy
      rw [ite_eq_right_iff]
      intro hzx
      exact False.elim (hy (by rw [eq_add_of_sub_eq hzx.symm, neg_add_cancel_left]))
  simp_rw [hinner]
  rw [tsum_eq_sum (s := A)]
  swap
  · intro x hx
    simp [uniformOfFinset_apply, hx]
  have hterm : ∀ x ∈ A,
      uniformOfFinset A hA x * (if -z + x ∈ B then (#B : ℝ≥0∞)⁻¹ else 0) =
        if -z + x ∈ B then (#A : ℝ≥0∞)⁻¹ * (#B : ℝ≥0∞)⁻¹ else 0 := by
    intro x hx
    simp only [uniformOfFinset_apply, hx, ↓reduceIte]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : #{x ∈ A | -z + x ∈ B} = #{p ∈ A ×ˢ B | p.1 - p.2 = z} := by
    refine Finset.card_bij (fun x _ => (x, -z + x)) ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_product] at hx ⊢
      refine ⟨hx, ?_⟩
      rw [sub_eq_add_neg, neg_add_rev, neg_neg, add_neg_cancel_left]
    · intro _ _ _ _ h
      exact (Prod.mk.injEq _ _ _ _).mp h |>.1
    · intro p hp
      simp only [mem_filter, mem_product] at hp
      have hpeq : -z + p.1 = p.2 := by
        rw [← hp.2, neg_sub, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      refine ⟨p.1, Finset.mem_filter.mpr ⟨hp.1.1, ?_⟩, Prod.ext rfl hpeq⟩
      simpa [hpeq] using hp.1.2
  rw [hcard, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr hA.card_ne_zero))
    (Or.inl (ENNReal.natCast_ne_top _))]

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
      (convSub μ ν).map fun w => c + w - d := by
    simp only [convSub, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
    refine congrArg μ.bind (funext fun x => congrArg ν.map (funext fun y => ?_))
    simp only [sub_eq_add_neg, neg_add_rev, add_assoc]
  have hinj : Function.Injective (fun w : G => c + w - d) := fun w₁ w₂ h =>
    add_left_cancel (sub_left_inj.mp h)
  rw [ruzsaDist, ruzsaDist, ← convSub_eq_map_prod, ← convSub_eq_map_prod, hconv,
    entropy_map_of_injective _ hinj,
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
  have hterm : ∀ z : G,
      ((convSub (uniformOfFinset A hA) (uniformOfFinset B hB) z).toReal) ^ 2 =
        ((#{p ∈ A ×ˢ B | p.1 - p.2 = z} : ℝ) ^ 2) / ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2) := by
    intro z
    rw [convSub_uniformOfFinset_apply hA hB z, ENNReal.toReal_div, ENNReal.toReal_mul,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_pow, mul_pow]
  simp_rw [hterm, ← Finset.sum_div]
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
  have hle : entropy (convSub (uniformOfFinset A hA) (uniformOfFinset B hB)) ≤
      Real.logb 2 (#(A - B) : ℝ) :=
    entropy_le_logb_card_of_support_subset _ (support_convSub_uniformOfFinset hA hB).subset
  linarith

/-- **Additive-energy lower bound on entropic Ruzsa distance**:
`log₂(|A| · |B| · √(|A| · |B|) / E[A, B]) ≤ d[U_A; U_B]`. -/
theorem logb_addEnergy_le_ruzsaDist_uniformOfFinset [AddCommGroup G] [DecidableEq G]
    [Finite G] {A B : Finset G} (hA : A.Nonempty) (hB : B.Nonempty) :
    Real.logb 2 (((#A : ℝ) * (#B : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ))) / (E[A, B] : ℝ)) ≤
      ruzsaDist (uniformOfFinset A hA) (uniformOfFinset B hB) := by
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hBpos : (0 : ℝ) < #B := by exact_mod_cast hB.card_pos
  have hEpos : (0 : ℝ) < E[A, B] := by exact_mod_cast Finset.addEnergy_pos hA hB
  have hcol := neg_logb_collisionProbability_le_entropy
    (convSub (uniformOfFinset A hA) (uniformOfFinset B hB))
  rw [collisionProbability_convSub_uniformOfFinset hA hB] at hcol
  rw [ruzsaDist, ← convSub_eq_map_prod, entropy_uniformOfFinset A hA, entropy_uniformOfFinset B hB]
  have hsqrt_pos : 0 < Real.sqrt ((#A : ℝ) * (#B : ℝ)) := Real.sqrt_pos.mpr (mul_pos hApos hBpos)
  have h1 : -Real.logb 2 ((E[A, B] : ℝ) / ((#A : ℝ) ^ 2 * (#B : ℝ) ^ 2)) =
      2 * Real.logb 2 (#A : ℝ) + 2 * Real.logb 2 (#B : ℝ) - Real.logb 2 (E[A, B] : ℝ) := by
    rw [Real.logb_div hEpos.ne' (by positivity),
      Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_pow]
    push_cast
    ring
  have h2 :
      Real.logb 2 (((#A : ℝ) * (#B : ℝ) * Real.sqrt ((#A : ℝ) * (#B : ℝ))) / (E[A, B] : ℝ)) =
        (3 / 2 : ℝ) * (Real.logb 2 (#A : ℝ) + Real.logb 2 (#B : ℝ)) -
          Real.logb 2 (E[A, B] : ℝ) := by
    rw [Real.logb_div (by positivity) hEpos.ne',
      Real.logb_mul (by positivity) hsqrt_pos.ne',
      Real.logb_mul hApos.ne' hBpos.ne',
      Real.sqrt_eq_rpow,
      Real.logb_rpow_eq_mul_logb_of_pos (mul_pos hApos hBpos),
      Real.logb_mul hApos.ne' hBpos.ne']
    ring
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
  have hApos : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hGpos : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hEpos : (0 : ℝ) < E[A, A] := by exact_mod_cast Finset.addEnergy_self_pos hA
  have hbase := logb_addEnergy_le_ruzsaDist_uniformOfFinset hA hA
  have hsqrt : (#A : ℝ) * (#A : ℝ) * Real.sqrt ((#A : ℝ) * (#A : ℝ)) = (#A : ℝ) ^ 3 := by
    rw [Real.sqrt_mul_self hApos.le]
    ring
  have heq : ((#A : ℝ) / (Fintype.card G : ℝ)) ^ 3 /
        gowersNorm 2 (Set.indicator (A : Set G) 1) ^ 4 =
      (#A : ℝ) ^ 3 / (E[A, A] : ℝ) := by
    rw [gowersNorm_two_indicator_pow_four, div_pow]
    field_simp [hGpos.ne', hEpos.ne']
  rw [heq, ← hsqrt]
  exact hbase

end Bridges

end Cslib.Combinatorics.Additive
