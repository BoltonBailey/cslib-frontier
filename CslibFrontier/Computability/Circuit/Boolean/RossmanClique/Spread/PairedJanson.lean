/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.RossmanClique.Spread.Basic
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Positivity

/-!
# Moment-method paired Janson lemma

This module proves the paired Janson lemma for Rossman's `k`-clique lower bound [Rossman2008].
Given a uniform-size petal family `B` with bounded nonempty extension sums and `(p, γ)`-spread
negative guards `D P` disjoint from each petal `P ∈ B`, it splits negative terms into `heavyTerms`
(appearing in at least a `τ`-fraction of petals) and light terms, bounding the probability that no
heavy term holds while every active petal is killed by a light term via an extended Janson lower
tail combined with an `m`-th moment peeling bound valid simultaneously on `G ∪ E_X`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.heavyTerms`: negative terms appearing in at least a
  `τ`-fraction of petals.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.isSpread_heavyTerms`: `heavyTerms` preserves spreadness up
  to a factor `1 / τ`.
* `Cslib.Circuits.Boolean.RossmanClique.bernProb_pairJanson_bad_le`: moment-method paired Janson
  bound for `G ∪ E_X`.
* `Cslib.Circuits.Boolean.RossmanClique.bernProb_heavy_witness_bad_le`: lower-tail witness bound
  for each heavy negative term.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

variable {n : ℕ}

/-- Heavy negative terms appearing in at least a `τ`-fraction of the petals `P ∈ B`. -/
@[expose] noncomputable def heavyTerms (B : PosDNF n) (D : Finset (Edge n) → PosDNF n)
    (τ : ℝ) : PosDNF n :=
  (B.biUnion D).filter fun B₀ => τ * (B.card : ℝ) ≤ ((B.filter fun P => B₀ ∈ D P).card : ℝ)

/-- Light negative terms appearing in strictly fewer than a `τ`-fraction of the petals `P ∈ B`. -/
private noncomputable def lightTerms (B : PosDNF n) (D : Finset (Edge n) → PosDNF n)
    (τ : ℝ) : PosDNF n :=
  (B.biUnion D).filter fun B₀ => ((B.filter fun P => B₀ ∈ D P).card : ℝ) < τ * (B.card : ℝ)

/-- Heavy terms preserve spreadness up to a factor `1 / τ`. -/
theorem isSpread_heavyTerms {p γ τ : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ) (hτ : 0 < τ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hD : ∀ P ∈ B, IsSpread p γ (D P)) :
    IsSpread p (γ / τ) (heavyTerms B D τ) := fun S => by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp [heavyTerms, extSum, div_nonneg hγ hτ.le]
  · rw [extSum, le_div_iff₀ hτ]
    refine le_of_mul_le_mul_right (((mul_assoc ..).trans_le <| (sum_mul ..).trans_le <|
      ((sum_le_sum fun _ hB₀ => mul_le_mul_of_nonneg_left
        (mem_filter.mp (mem_filter.mp hB₀).1).2 (pow_nonneg hp0 _)).trans_eq
        (c := ∑ P ∈ B, ∑ B₀ ∈ (heavyTerms B D τ).filter (S ⊂ ·),
          if B₀ ∈ D P then p ^ (B₀ \ S).card else 0) (by
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => by
            simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
              mul_sum, mul_ite, mul_one, mul_zero])).trans
        ((sum_le_sum fun P _ => by
          rw [← sum_filter, extSum]
          exact sum_le_sum_of_subset_of_nonneg
            (fun _ h => mem_filter.mpr
              ⟨(mem_filter.mp h).2, (mem_filter.mp (mem_filter.mp h).1).2⟩)
            fun _ _ _ => pow_nonneg hp0 _).trans
          ((sum_le_card_nsmul _ _ γ fun P hP => hD P hP S).trans_eq (nsmul_eq_mul _ _)))).trans_eq
        (mul_comm _ _)) (Nat.cast_pos.mpr hB.card_pos)

/-- Partial-overlap petal sum bound in paired Janson peeling. -/
private theorem lightBad_peel_mid {p M_lo : ℝ} (hp0 : 0 ≤ p) (hM0 : 0 ≤ M_lo)
    {B : PosDNF n} (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B.filter (fun P => ¬P ⊆ F' ∧ ¬Disjoint P F'), p ^ (P \ F').card ≤
      (2 : ℝ) ^ F'.card * M_lo :=
  sum_pow_sdiff_le_two_pow_mul hp0 hM0 (fun _ hP => (mem_filter.mp hP).2.1) fun S _ ⟨_, hP⟩ =>
    (extSum_mono_left hp0 (filter_subset _ _) S).trans <| hBlo S <|
      ne_empty_iff_nonempty.mp fun h => (mem_filter.mp (mem_filter.mp hP).1).2.2
        (disjoint_iff_inter_eq_empty.mpr ((mem_filter.mp hP).2.trans h))

/-- Subcase `¬P ⊆ F', B₀ ⊆ F'` of `lightBad_peel_le`. -/
private theorem lightBad_peel_sub_B0 {p M_lo τ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card *
      ∑ B₀ ∈ ((D P).filter (· ∈ lightTerms B D τ)).filter (· ⊆ F'), p ^ (B₀ \ F').card ≤
      (2 : ℝ) ^ F'.card * (τ * ((B.card : ℝ) * p ^ e)) + (2 : ℝ) ^ (2 * F'.card) * M_lo := by
  set L := lightTerms B D τ
  rw [← sum_filter_add_sum_filter_not (B.filter (fun P => ¬P ⊆ F')) (fun P => Disjoint P F')]
  refine add_le_add ?_ ?_
  · refine ((sum_le_sum (g := fun P => p ^ e * ∑ B₀ ∈ F'.powerset.filter (· ∈ L),
        if B₀ ∈ D P then (1 : ℝ) else 0) fun P hP => by
        obtain ⟨hPf, hdisj⟩ := mem_filter.mp hP
        rw [hdisj.sdiff_eq_left, he P (mem_filter.mp hPf).1, ← sum_filter]
        exact mul_le_mul_of_nonneg_left ((sum_congr rfl fun _ h => by
          rw [sdiff_eq_empty_iff_subset.mpr (mem_filter.mp h).2, card_empty, pow_zero]).trans_le
          (sum_le_sum_of_subset_of_nonneg (fun _ h => by
            simp only [mem_filter, mem_powerset] at h ⊢
            exact ⟨⟨h.2, h.1.2⟩, h.1.1⟩) fun _ _ _ => zero_le_one)) (pow_nonneg hp0 _)).trans
        (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (filter_subset _ _))
          fun _ _ _ => mul_nonneg (pow_nonneg hp0 _)
            (sum_nonneg fun _ _ => by split_ifs <;> norm_num))).trans ?_
    rw [← mul_sum, sum_comm]
    exact ((mul_le_mul_of_nonneg_left ((sum_congr rfl fun _ _ => by simp).trans_le
        ((sum_le_card_nsmul _ _ (τ * (B.card : ℝ)) fun _ h =>
          (mem_filter.mp (mem_filter.mp h).2).2.le).trans_eq (nsmul_eq_mul _ _)))
        (pow_nonneg hp0 _)).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast (card_filter_le _ _).trans_eq (card_powerset F') :
            ((F'.powerset.filter (· ∈ L)).card : ℝ) ≤ (2 : ℝ) ^ F'.card) (by positivity))
        (pow_nonneg hp0 _))).trans_eq (by ring)
  · rw [filter_filter]
    exact (((sum_le_sum fun P _ => mul_le_mul_of_nonneg_left
      (sum_pow_sdiff_filter_subset_le p ((D P).filter (· ∈ L)) F') (pow_nonneg hp0 _)).trans_eq
      (sum_mul ..).symm).trans
      (mul_le_mul_of_nonneg_right (lightBad_peel_mid hp0 hM0 hBlo F') (by positivity))).trans_eq
      (by
        rw [two_mul, pow_add]
        ring)

/-- Sub-bound for the `¬P ⊆ F', ¬B₀ ⊆ F'` piece of `lightBad_peel_le`. -/
private theorem lightBad_peel_nsub_B0 {p γ M_lo τ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hM0 : 0 ≤ M_lo)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (he : ∀ P ∈ B, P.card = e)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card *
        ∑ B₀ ∈ ((D P).filter (· ∈ lightTerms B D τ)).filter (fun B₀ => ¬B₀ ⊆ F'),
          p ^ (B₀ \ F').card ≤
      ((B.card : ℝ) * p ^ e + (2 : ℝ) ^ F'.card * M_lo) * ((2 : ℝ) ^ F'.card * γ) := by
  have hPsum : ∑ P ∈ B.filter (fun P => ¬P ⊆ F'), p ^ (P \ F').card ≤
      (B.card : ℝ) * p ^ e + (2 : ℝ) ^ F'.card * M_lo := by
    rw [← sum_filter_add_sum_filter_not (B.filter (fun P => ¬P ⊆ F')) (fun P => Disjoint P F')]
    simp only [filter_filter]
    refine add_le_add ?_ (lightBad_peel_mid hp0 hM0 hBlo F')
    rw [sum_congr (g := fun _ => p ^ e) rfl fun P hP => by
      rw [(mem_filter.mp hP).2.2.sdiff_eq_left, he P (mem_filter.mp hP).1]]
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun _ _ _ => pow_nonneg hp0 _).trans_eq (by rw [sum_const, nsmul_eq_mul])
  refine ((sum_le_sum fun P hP => mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
      fun _ _ _ => pow_nonneg hp0 _).trans (sum_sdiff_not_subset_le hp0 (hD P (mem_filter.mp hP).1)
      F')) (pow_nonneg hp0 _)).trans_eq (sum_mul ..).symm).trans (by gcongr)

/-- Helper peeling bound for the light-witness `m`-th moment in paired Janson. -/
private theorem lightBad_peel_le {p γ M_lo τ θ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ) (hθ : 0 ≤ θ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (he : ∀ P ∈ B, P.card = e)
    (hdisj : ∀ P ∈ B, ∀ B₀ ∈ D P, Disjoint B₀ P)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (hμ_inv : 1 ≤ θ * ((B.card : ℝ) * p ^ e))
    (hM_ratio : M_lo ≤ θ * ((B.card : ℝ) * p ^ e))
    (hγθ : γ ≤ θ) (hτθ : τ ≤ θ)
    (F' : Finset (Edge n)) :
    ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ lightTerms B D τ),
        p ^ ((P ∪ B₀) \ F').card ≤
      ((B.card : ℝ) * p ^ e) * (2 : ℝ) ^ (2 * F'.card + 3) * θ := by
  set μ : ℝ := (B.card : ℝ) * p ^ e
  set L := lightTerms B D τ
  set K : ℝ := (2 : ℝ) ^ F'.card
  have hμ0 : 0 ≤ μ := by positivity
  have hK1 : 1 ≤ K := one_le_pow₀ (by norm_num)
  rw [sum_congr (g := fun P => p ^ (P \ F').card *
      ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ (B₀ \ F').card) rfl fun P hP => by
    rw [mul_sum]
    exact sum_congr rfl fun B₀ hB₀ => by
      rw [union_sdiff_distrib, card_union_of_disjoint
        ((hdisj P hP B₀ (mem_filter.mp hB₀).1).symm.mono sdiff_subset sdiff_subset), pow_add],
    ← sum_filter_add_sum_filter_not B (· ⊆ F')]
  have hc1 : ∑ P ∈ B.filter (· ⊆ F'), p ^ (P \ F').card *
      ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ (B₀ \ F').card ≤ 2 * K ^ 2 :=
    ((sum_le_card_nsmul _ _ (K * (1 + γ)) fun P hP => by
      rw [sdiff_eq_empty_iff_subset.mpr (mem_filter.mp hP).2, card_empty, pow_zero, one_mul]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        fun _ _ _ => pow_nonneg hp0 _).trans
        (sum_sdiff_all_le hp0 (hD P (mem_filter.mp hP).1) F')).trans_eq (nsmul_eq_mul _ _)).trans
      (by nlinarith [mul_le_mul_of_nonneg_right (show ((B.filter (· ⊆ F')).card : ℝ) ≤ K by
        dsimp only [K]
        exact_mod_cast (card_le_card fun _ h => mem_powerset.mpr (mem_filter.mp h).2).trans_eq
          (card_powerset F')) (by positivity : 0 ≤ K * (1 + γ)), sq_nonneg K])
  have hc2 : ∑ P ∈ B.filter (¬· ⊆ F'), p ^ (P \ F').card *
      ∑ B₀ ∈ (D P).filter (· ∈ L), p ^ (B₀ \ F').card ≤
      (μ + K * M_lo) * (K * γ) + (K * (τ * μ) + K ^ 2 * M_lo) := by
    rw [sum_congr rfl fun _ _ => by
      rw [← sum_filter_add_sum_filter_not ((D _).filter (· ∈ L)) (· ⊆ F'), mul_add],
      sum_add_distrib, add_comm]
    exact add_le_add (lightBad_peel_nsub_B0 (τ := τ) hp0 hγ0 hM0 he hD hBlo F')
      ((show (2 : ℝ) ^ (2 * F'.card) = K ^ 2 by rw [two_mul, pow_add, sq]) ▸
        lightBad_peel_sub_B0 (D := D) hp0 hM0 hτ0 he hBlo F')
  rw [show (2 : ℝ) ^ (2 * F'.card + 3) = 8 * K ^ 2 by
    rw [pow_add, two_mul, pow_add, sq]
    ring]
  have hMγ : M_lo * γ ≤ θ * μ :=
    (mul_le_mul hM_ratio hγ1 hγ0 (mul_nonneg hθ hμ0)).trans_eq (mul_one _)
  nlinarith [mul_le_mul_of_nonneg_left hγθ (by positivity : 0 ≤ K * μ),
    mul_le_mul_of_nonneg_left hτθ (by positivity : 0 ≤ K * μ),
    mul_le_mul_of_nonneg_left hM_ratio (sq_nonneg K),
    mul_le_mul_of_nonneg_left hMγ (sq_nonneg K),
    mul_le_mul_of_nonneg_left hμ_inv (by positivity : 0 ≤ 2 * K ^ 2),
    mul_le_mul_of_nonneg_left (by nlinarith : K ≤ K ^ 2) (mul_nonneg hθ hμ0)]

/-- Moment bound for the number of petals `P ∈ B` contained in `G` that are killed by a light
negative term in `G ∪ E_X`. -/
private theorem bernExpect_lightBad_pow_le {s E_X : Finset (Edge n)} {p γ M_lo τ θ : ℝ}
    {e r_D : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ) (hθ : 0 ≤ θ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hBs : ∀ P ∈ B, P ⊆ s)
    (he : ∀ P ∈ B, P.card = e)
    (hDs : ∀ P ∈ B, ∀ B₀ ∈ D P, B₀ ⊆ s ∧ B₀.card ≤ r_D ∧ Disjoint B₀ P)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (hμ_inv : 1 ≤ θ * ((B.card : ℝ) * p ^ e))
    (hM_ratio : M_lo ≤ θ * ((B.card : ℝ) * p ^ e))
    (hγθ : γ ≤ θ) (hτθ : τ ≤ θ)
    (m : ℕ) :
    bernExpect s p (fun G =>
      (∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ lightTerms B D τ),
        if P ∪ (B₀ \ E_X) ⊆ G then (1 : ℝ) else 0) ^ m) ≤
      (((B.card : ℝ) * p ^ e) * (2 : ℝ) ^ (2 * (m * (e + r_D) + E_X.card) + 3) * θ) ^ m := by
  set L := lightTerms B D τ
  set Y : Finset (Edge n) → ℝ := fun G =>
    ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L), if P ∪ (B₀ \ E_X) ⊆ G then (1 : ℝ) else 0
  set K₀ : ℝ := ((B.card : ℝ) * p ^ e) *
    (2 : ℝ) ^ (2 * (m * (e + r_D) + E_X.card) + 3) * θ
  have haux : ∀ j : ℕ, j ≤ m → ∀ F : Finset (Edge n), F ⊆ s → F.card ≤ (m - j) * (e + r_D) →
      bernExpect s p (fun G => (if F ⊆ G then (1 : ℝ) else 0) * (Y G) ^ j) ≤
        p ^ F.card * K₀ ^ j := by
    intro j
    induction j with
    | zero =>
      intro _ F hFs _
      simpa only [pow_zero, mul_one] using
        ((bernExpect_ite_eq_bernProb _).trans (bernProb_subset hFs p)).le
    | succ j ih =>
      intro hjm F hFs hFcard
      have hrew : ∀ G, (if F ⊆ G then (1 : ℝ) else 0) * (Y G) ^ (j + 1) =
          ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L),
            (if F ∪ (P ∪ (B₀ \ E_X)) ⊆ G then (1 : ℝ) else 0) * (Y G) ^ j := fun G => by
        rw [pow_succ', ← mul_assoc]
        simp only [Y, mul_sum, sum_mul]
        exact sum_congr rfl fun P _ => sum_congr rfl fun B₀ _ => by
          by_cases h1 : F ⊆ G <;> by_cases h2 : P ∪ (B₀ \ E_X) ⊆ G <;>
            simp [h1, h2, union_subset_iff]
      simp_rw [hrew, bernExpect_sum]
      refine (sum_le_sum (g := fun P => ∑ B₀ ∈ (D P).filter (· ∈ L),
          p ^ F.card * K₀ ^ j * p ^ ((P ∪ B₀) \ (F ∪ E_X)).card)
        fun P hP => sum_le_sum fun B₀ hB₀ => ?_).trans ?_
      · have hB₀' := hDs P hP B₀ (mem_filter.mp hB₀).1
        refine (ih (by omega) _
          (union_subset hFs (union_subset (hBs P hP) (sdiff_subset.trans hB₀'.1))) (by
            rw [show m - j = m - (j + 1) + 1 by omega, Nat.add_one_mul]
            have := he P hP
            have := hB₀'.2.1
            finset_card)).trans ?_
        have hcard : F.card + ((P ∪ B₀) \ (F ∪ E_X)).card ≤ (F ∪ (P ∪ (B₀ \ E_X))).card := by
          finset_card
        exact (mul_le_mul_of_nonneg_right
          (pow_add p .. ▸ pow_le_pow_of_le_one hp0 hp1 hcard) (by positivity)).trans_eq (by ring)
      · simp_rw [← mul_sum]
        refine (mul_le_mul_of_nonneg_left ((lightBad_peel_le hp0 hγ0 hγ1 hM0 hτ0 hθ he
          (fun P hP B₀ hB₀ => (hDs P hP B₀ hB₀).2.2) hD hBlo hμ_inv hM_ratio hγθ hτθ
          (F ∪ E_X)).trans (by
            have := card_union_le F E_X
            have := Nat.mul_le_mul_right (e + r_D) (Nat.sub_le m (j + 1))
            dsimp only [K₀]
            gcongr
            · norm_num
            · omega) : _ ≤ K₀) (by positivity)).trans_eq (by
          rw [pow_succ]
          ring)
  simpa only [empty_subset, ↓reduceIte, one_mul, card_empty, pow_zero] using
    haux m le_rfl ∅ (empty_subset s) (by simp)

/-- **Paired Janson lemma**: outside a bad event of probability at most
`exp (-μ / (8 * (1 + 2^e * M_lo))) + (2 ^ (2 * c + 4) * θ) ^ m`, if no heavy term holds in
`G ∪ E_X`, then some petal `P ∈ B` satisfies `P ⊆ G` (hence `P ⊆ G ∪ E_X`) and
`¬(D P).eval (G ∪ E_X)`. -/
theorem bernProb_pairJanson_bad_le {s E_X : Finset (Edge n)} {p γ M_lo τ θ : ℝ}
    {e r_D : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hM0 : 0 ≤ M_lo) (hτ0 : 0 ≤ τ) (hθ : 0 ≤ θ)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hμ_pos : 0 < (B.card : ℝ) * p ^ e)
    (hBs : ∀ P ∈ B, P ⊆ s)
    (he : ∀ P ∈ B, P.card = e)
    (hDs : ∀ P ∈ B, ∀ B₀ ∈ D P, B₀ ⊆ s ∧ B₀.card ≤ r_D ∧ Disjoint B₀ P)
    (hD : ∀ P ∈ B, IsSpread p γ (D P))
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    (hμ_inv : 1 ≤ θ * ((B.card : ℝ) * p ^ e))
    (hM_ratio : M_lo ≤ θ * ((B.card : ℝ) * p ^ e))
    (hγθ : γ ≤ θ) (hτθ : τ ≤ θ)
    (m : ℕ) :
    bernProb s p (fun G =>
      ¬(heavyTerms B D τ).eval (G ∪ E_X) ∧
        ∀ P ∈ B, ¬(P ⊆ G ∧ ¬(D P).eval (G ∪ E_X))) ≤
      Real.exp (-((B.card : ℝ) * p ^ e) / (8 * (1 + (2 : ℝ) ^ e * M_lo))) +
        ((2 : ℝ) ^ (2 * (m * (e + r_D) + E_X.card) + 4) * θ) ^ m := by
  set μ : ℝ := (B.card : ℝ) * p ^ e
  set L := lightTerms B D τ
  set Y : Finset (Edge n) → ℝ := fun G =>
    ∑ P ∈ B, ∑ B₀ ∈ (D P).filter (· ∈ L), if P ∪ (B₀ \ E_X) ⊆ G then (1 : ℝ) else 0
  refine ((bernProb_mono hp0 hp1 fun G _ ⟨hnoH, hnoP⟩ =>
      (le_or_gt ((B.filter (· ⊆ G)).card : ℝ) (μ / 2)).imp_right fun hX => hX.le.trans <| by
        rw [card_filter, Nat.cast_sum]
        refine sum_le_sum fun P hP => ?_
        split_ifs with hPG
        · obtain ⟨B₀, hB₀, hB₀sub⟩ : (D P).eval (G ∪ E_X) := by_contra fun hn => hnoP P hP ⟨hPG, hn⟩
          have hB₀L : B₀ ∈ L := mem_filter.mpr ⟨mem_biUnion.mpr ⟨P, hP, hB₀⟩, by_contra fun hge =>
            hnoH ⟨B₀, mem_filter.mpr ⟨mem_biUnion.mpr ⟨P, hP, hB₀⟩, not_lt.mp hge⟩, hB₀sub⟩⟩
          have hsub : P ∪ (B₀ \ E_X) ⊆ G :=
            union_subset hPG (sdiff_le_iff.mpr (by simpa [union_comm] using hB₀sub))
          simpa only [Nat.cast_one, hsub, ↓reduceIte] using single_le_sum
            (f := fun B₁ => if P ∪ (B₁ \ E_X) ⊆ G then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) (mem_filter.mpr ⟨hB₀, hB₀L⟩)
        · exact (Nat.cast_zero (R := ℝ)).symm ▸
            sum_nonneg fun _ _ => by split_ifs <;> norm_num).trans
      (bernProb_or_le s hp0 hp1 _ _)).trans
    (add_le_add (bernProb_uniform_petal_le_half hp0 hp1 hM0 hBs he hBlo) <|
      ((bernProb_mono hp0 hp1 fun G _ hG => pow_le_pow_left₀ (by positivity) hG m).trans
        ((bernProb_markov hp0 hp1 (by positivity) (fun _ _ => pow_nonneg
          (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> norm_num) m)).trans
        (div_le_div_of_nonneg_right (bernExpect_lightBad_pow_le (E_X := E_X) hp0 hp1 hγ0 hγ1 hM0
          hτ0 hθ hBs he hDs hD hBlo hμ_inv hM_ratio hγθ hτθ m) (by positivity)))).trans_eq <| by
        rw [← div_pow, show 2 * (m * (e + r_D) + E_X.card) + 4 =
          (2 * (m * (e + r_D) + E_X.card) + 3) + 1 by omega, pow_succ]
        congr 1
        field_simp [hμ_pos.ne']
        ring)

/-- Lower-tail witness bound for each heavy term `B₀ ∈ heavyTerms B D τ`: some petal `P ∈ B`
carrying `B₀` appears in `G`, failing with probability at most
`exp (-(τ * μ) / (8 * (1 + 2^e * M_lo)))`. -/
theorem bernProb_heavy_witness_bad_le {s : Finset (Edge n)} {p M_lo τ : ℝ} {e : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hM0 : 0 ≤ M_lo)
    {B : PosDNF n} {D : Finset (Edge n) → PosDNF n}
    (hBs : ∀ P ∈ B, P ⊆ s) (he : ∀ P ∈ B, P.card = e)
    (hBlo : ∀ S : Finset (Edge n), S.Nonempty → extSum p B S ≤ M_lo)
    {B₀ : Finset (Edge n)} (hB₀ : B₀ ∈ heavyTerms B D τ) :
    bernProb s p (fun G => ∀ P ∈ B, B₀ ∈ D P → ¬P ⊆ G) ≤
      Real.exp (-(τ * ((B.card : ℝ) * p ^ e)) / (8 * (1 + (2 : ℝ) ^ e * M_lo))) := by
  set B' := B.filter fun P => B₀ ∈ D P
  refine (((bernProb_congr (Q := fun G => ∀ P ∈ B', ¬P ⊆ G) fun _ _ => by
      simp only [B', mem_filter, and_imp]).trans_le <|
    bernProb_uniform_petal_forall_not_subset_le hp0 hp1 hM0
      (fun P hP => hBs P (mem_filter.mp hP).1) (fun P hP => he P (mem_filter.mp hP).1)
      (fun S hS => (extSum_mono_left hp0 (filter_subset _ B) S).trans (hBlo S hS)))).trans ?_
  have hμ'_ge : τ * ((B.card : ℝ) * p ^ e) ≤ (B'.card : ℝ) * p ^ e := by
    nlinarith [(mem_filter.mp hB₀).2, pow_nonneg hp0 e]
  rw [Real.exp_le_exp, neg_div, neg_div]
  gcongr
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ e) hM0]

end Cslib.Circuits.Boolean.RossmanClique
