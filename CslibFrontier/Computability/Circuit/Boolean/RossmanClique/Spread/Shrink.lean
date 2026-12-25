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
# Vertex-subsampling shrink lemma

This module proves the vertex-subsampling shrink lemma for Rossman's `k`-clique lower
bound [Rossman2008]: under independent vertex retention `U' ⊆ V` with probability `q` and
independent graph `G ~ G(V, p)`, restricting an `M`-spread width-`r` positive DNF to `U'`
(`restrictPosDNF`) preserves exact evaluation on `Gout ∪ Gin` and shrinks every extension sum at a
surviving core `T` (`verts T ⊆ U'`) below `γ'` except with `m`-th moment peeling probability
bounded in terms of `shrinkConst m r`.

## Main definitions

* `Cslib.Circuits.Boolean.RossmanClique.restrictPosDNF`: restrict a positive DNF to a surviving
  vertex subset `U'` given fixed outside edges `Gout`.
* `Cslib.Circuits.Boolean.RossmanClique.shrinkConst`: constant factor in the vertex-subsampling
  shrink moment bound.

## Main results

* `Cslib.Circuits.Boolean.RossmanClique.eval_restrictPosDNF_iff`: exact evaluation equivalence of
  `restrictPosDNF` on disjoint `Gout ∪ Gin`.
* `Cslib.Circuits.Boolean.RossmanClique.shrink_extSum_bad_prob_le`: `m`-th moment bound on the
  probability that a surviving core `T` retains extension sum at least `γ'`.

## References

* [B. Rossman, *On the Constant-Depth Complexity of k-Clique*][Rossman2008]
-/

public section

namespace Cslib.Circuits.Boolean.RossmanClique

open Finset Cslib.BitString.Graph Cslib.Combinatorics.BernoulliSubset

variable {n : ℕ}

/-- Restrict a positive DNF to the surviving vertex subset `U'` given fixed outside edges `Gout`. -/
@[expose] def restrictPosDNF (U' : Finset (Fin n)) (Gout : Finset (Edge n))
    (D : PosDNF n) : PosDNF n :=
  (D.filter fun A => A \ cliqueEdges U' ⊆ Gout).image fun A => A ∩ cliqueEdges U'

/-- Exact restriction semantics: for `G = Gout ∪ Gin` with `Gin ⊆ cliqueEdges V'` and
`Disjoint Gout (cliqueEdges V')`, restricting matches evaluation. -/
theorem eval_restrictPosDNF_iff {Gout Gin : Finset (Edge n)} {V' : Finset (Fin n)}
    {D : PosDNF n} (hGin : Gin ⊆ cliqueEdges V') (hdisj : Disjoint Gout (cliqueEdges V')) :
    (restrictPosDNF V' Gout D).eval Gin ↔ D.eval (Gout ∪ Gin) :=
  ⟨fun ⟨_, hA', hsub⟩ => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hA'
      exact ⟨A, (mem_filter.mp hA).1, fun e he => if heV : e ∈ cliqueEdges V' then
        mem_union_right _ (hsub (mem_inter.mpr ⟨he, heV⟩))
        else mem_union_left _ ((mem_filter.mp hA).2 (mem_sdiff.mpr ⟨he, heV⟩))⟩,
    fun ⟨A, hA, hsub⟩ => ⟨A ∩ cliqueEdges V',
      mem_image.mpr ⟨A, mem_filter.mpr ⟨hA, fun e he =>
        (mem_union.mp (hsub (mem_sdiff.mp he).1)).resolve_right
          fun hI => (mem_sdiff.mp he).2 (hGin hI)⟩, rfl⟩,
      fun e he => (mem_union.mp (hsub (mem_inter.mp he).1)).resolve_left
        fun hG => disjoint_left.mp hdisj hG (mem_inter.mp he).2⟩⟩

/-- Upper-bounding witness sum used in the `m`-th moment shrink lemma. -/
private def shrinkWitness (p : ℝ) (D : PosDNF n) (T : Finset (Edge n))
    (U' : Finset (Fin n)) (G : Finset (Edge n)) : ℝ :=
  ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·),
    if verts S ⊆ U' ∧ A \ S ⊆ G then p ^ (S \ T).card else 0

private theorem extSum_restrictPosDNF_le_shrinkWitness {p : ℝ} (hp0 : 0 ≤ p)
    (D : PosDNF n) (T : Finset (Edge n)) (U' : Finset (Fin n)) (G : Finset (Edge n)) :
    extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T ≤
      shrinkWitness p D T U' G := by
  unfold extSum shrinkWitness
  have himg : (restrictPosDNF U' (G \ cliqueEdges U') D).filter (T ⊂ ·) ⊆
      (D.filter fun A => T ⊂ A ∩ cliqueEdges U' ∧ A \ cliqueEdges U' ⊆ G).image
        (· ∩ cliqueEdges U') := fun _ hA' => by
    obtain ⟨A, hA, rfl⟩ := mem_image.mp (mem_filter.mp hA').1
    exact mem_image.mpr ⟨A, mem_filter.mpr ⟨(mem_filter.mp hA).1, (mem_filter.mp hA').2,
      (mem_filter.mp hA).2.trans sdiff_subset⟩, rfl⟩
  refine ((sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => pow_nonneg hp0 _).trans
    (sum_image_le_of_nonneg fun _ _ => pow_nonneg hp0 _)).trans <|
    (sum_le_sum fun A hA => ?_).trans <| sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_filter.mpr
        ⟨(mem_filter.mp h).1, lt_of_lt_of_le (mem_filter.mp h).2.1 inter_subset_left⟩)
      fun _ _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
  obtain ⟨_, hTA, hAG⟩ := mem_filter.mp hA
  have hcond : verts (A ∩ cliqueEdges U') ⊆ U' ∧ A \ (A ∩ cliqueEdges U') ⊆ G :=
    ⟨subset_cliqueEdges_iff.mp inter_subset_right, by simpa using hAG⟩
  simpa only [hcond.1, hcond.2, and_self, ↓reduceIte] using single_le_sum
    (f := fun S₁ => if verts S₁ ⊆ U' ∧ A \ S₁ ⊆ G then p ^ (S₁ \ T).card else 0)
    (fun _ _ => by split_ifs <;> positivity)
    (mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, hTA⟩)

/-- Inner `S`-sum bound in `shrink_peel_le` for a fixed term `A`. -/
private theorem shrink_peel_inner {p q : ℝ} {r : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {A : Finset (Edge n)} (hAr : A.card ≤ r)
    (T : Finset (Edge n)) (Vprev : Finset (Fin n)) (Rprev : Finset (Edge n)) :
    ∑ S ∈ A.powerset.filter (T ⊂ ·),
      q ^ (verts S \ Vprev).card * p ^ (A \ (T ∪ ((A \ S) ∩ Rprev))).card ≤
    ∑ W ∈ Rprev.powerset,
      (2 : ℝ) ^ r *
        ((if T ∪ W ⊂ A then q * p ^ (A \ (T ∪ W)).card else 0) +
          ∑ e ∈ cliqueEdges Vprev,
            if e ∉ T ∪ W ∧ T ∪ W ∪ {e} ⊆ A then
              p * p ^ (A \ (T ∪ W ∪ {e})).card
            else 0) := by
  rw [← sum_fiberwise_of_maps_to (g := fun S => (A \ S) ∩ Rprev) (t := Rprev.powerset)
    (fun _ _ => mem_powerset.mpr inter_subset_right)]
  refine sum_le_sum fun W _ => ?_
  let f : Edge n → ℝ := fun e =>
    if e ∉ T ∪ W ∧ T ∪ W ∪ {e} ⊆ A then p * p ^ (A \ (T ∪ W ∪ {e})).card else 0
  have hf0 : ∀ e, 0 ≤ f e := fun _ => by
    dsimp only [f]
    split_ifs <;> positivity
  refine (sum_le_card_nsmul _ _ ((if T ∪ W ⊂ A then q * p ^ (A \ (T ∪ W)).card else 0) +
      ∑ e ∈ cliqueEdges Vprev, f e) fun S hS => ?_).trans ?_
  · obtain ⟨⟨hSA, hTS⟩, hW⟩ := by simpa only [mem_filter, mem_powerset] using hS
    rw [hW]
    obtain ⟨e₀, he₀S, he₀T⟩ := (sdiff_nonempty.mpr hTS.not_subset).imp fun _ => mem_sdiff.mp
    have he₀_not : e₀ ∉ T ∪ W := fun h => (mem_union.mp h).elim he₀T fun hW' =>
      disjoint_left.mp (hW ▸ disjoint_of_subset_left inter_subset_left disjoint_sdiff_self_left)
        hW' he₀S
    have hTW_ssub : T ∪ W ⊂ A := Finset.ssubset_iff_subset_ne.mpr
      ⟨union_subset (hTS.subset.trans hSA) (hW ▸ inter_subset_left.trans sdiff_subset),
        fun heq => he₀_not (heq ▸ hSA he₀S)⟩
    by_cases hv : verts S ⊆ Vprev
    · have hcard : (A \ (T ∪ W)).card = (A \ (T ∪ W ∪ {e₀})).card + 1 := by
        have := hSA he₀S
        finset_card
      have hsubA : T ∪ W ∪ {e₀} ⊆ A :=
        union_subset hTW_ssub.subset (singleton_subset_iff.mpr (hSA he₀S))
      exact le_add_of_nonneg_of_le
        ((ite_eq_left hTW_ssub).symm ▸ mul_nonneg hq0 (pow_nonneg hp0 _)) <|
        ((show q ^ (verts S \ Vprev).card * p ^ (A \ (T ∪ W)).card ≤
            p * p ^ (A \ (T ∪ W ∪ {e₀})).card by
          rw [hcard, pow_succ']
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1)
            (by positivity : 0 ≤ p * p ^ (A \ (T ∪ W ∪ {e₀})).card)).trans <| by
          simpa only [f, he₀_not, hsubA, not_false_eq_true, and_self, ↓reduceIte] using
            single_le_sum (f := f) (fun e _ => hf0 e) (mem_cliqueEdges.mpr
              ((verts_singleton e₀).symm.trans_subset
                ((verts_mono (singleton_subset_iff.mpr he₀S)).trans hv))))
    · refine le_add_of_le_of_nonneg ?_ (sum_nonneg fun e _ => hf0 e)
      simpa only [hTW_ssub, ↓reduceIte] using mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one hq0 hq1 (card_pos.mpr (sdiff_nonempty.mpr hv))).trans_eq (pow_one q))
        (pow_nonneg hp0 _)
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by
      exact_mod_cast ((card_filter_le _ _).trans (card_filter_le _ _)).trans
        ((card_powerset A).le.trans (Nat.pow_le_pow_right (by norm_num) hAr)) :
      (((A.powerset.filter (T ⊂ ·)).filter fun S => (A \ S) ∩ Rprev = W).card : ℝ) ≤ (2 : ℝ) ^ r)
      (add_nonneg (by split_ifs <;> positivity) (sum_nonneg fun e _ => hf0 e))

/-- Spread sum over supersets `U₀ ⊆ A` (allowing `A = U₀`). -/
private theorem sum_sdiff_superset_le {p M : ℝ} (hp0 : 0 ≤ p)
    {D : PosDNF n} (hs : IsSpread p M D) (U₀ : Finset (Edge n)) :
    ∑ A ∈ D.filter (U₀ ⊆ ·), p ^ (A \ U₀).card ≤ 1 + M := by
  rw [← sum_filter_add_sum_filter_not (D.filter (U₀ ⊆ ·)) (· = U₀), filter_eq']
  exact add_le_add (by split_ifs <;> simp)
    ((sum_le_sum_of_subset_of_nonneg
      (fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,
        Finset.ssubset_iff_subset_ne.mpr
          ⟨(mem_filter.mp (mem_filter.mp h).1).2, Ne.symm (mem_filter.mp h).2⟩⟩)
      fun _ _ _ => pow_nonneg hp0 _).trans (hs U₀))

/-- Peeling step for the `m`-th moment of `shrinkWitness`. -/
private theorem shrink_peel_le {p q M : ℝ} {r : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {D : PosDNF n} (hDr : ∀ A ∈ D, A.card ≤ r) (hs : IsSpread p M D)
    (T : Finset (Edge n)) (Vprev : Finset (Fin n)) (Rprev : Finset (Edge n)) :
    ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·),
        p ^ (S \ T).card * q ^ (verts S \ Vprev).card * p ^ ((A \ S) \ Rprev).card ≤
      (2 : ℝ) ^ (Rprev.card + r) * (q * M + (Vprev.card.choose 2 : ℝ) * p * (1 + M)) := by
  rw [sum_congr (g := fun A => ∑ S ∈ A.powerset.filter (T ⊂ ·),
      q ^ (verts S \ Vprev).card * p ^ (A \ (T ∪ ((A \ S) ∩ Rprev))).card) rfl
    fun A _ => sum_congr rfl fun S hS => by
      have hcard : (S \ T).card + ((A \ S) \ Rprev).card = (A \ (T ∪ ((A \ S) ∩ Rprev))).card := by
        have := mem_powerset.mp (mem_filter.mp hS).1
        have := (mem_filter.mp hS).2.subset
        finset_card
      rw [mul_right_comm, ← pow_add, hcard, mul_comm]]
  refine (sum_le_sum fun A hA => shrink_peel_inner hp0 hq0 hq1 (hDr A (mem_filter.mp hA).1)
    T Vprev Rprev).trans ?_
  rw [sum_comm]
  refine (sum_le_card_nsmul _ _ ((2 : ℝ) ^ r * (q * M + (Vprev.card.choose 2 : ℝ) * p * (1 + M)))
    fun W _ => by
      rw [← mul_sum, sum_add_distrib]
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · rw [← sum_filter, ← mul_sum]
        exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
          (fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩)
          fun _ _ _ => pow_nonneg hp0 _).trans (hs (T ∪ W))) hq0
      · rw [sum_comm]
        exact (sum_le_card_nsmul _ _ (p * (1 + M)) fun e _ => by
          rw [← sum_filter, ← mul_sum]
          exact mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
            (fun _ h => mem_filter.mpr
              ⟨(mem_filter.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2.2⟩)
            fun _ _ _ => pow_nonneg hp0 _).trans (sum_sdiff_superset_le hp0 hs (T ∪ W ∪ {e})))
            hp0).trans_eq (by
          rw [card_cliqueEdges, nsmul_eq_mul]
          ring)).trans_eq (by
      rw [card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
      ring)

/-- Constant factor for the vertex-subsampling shrink lemma. -/
@[expose] def shrinkConst (m r : ℕ) : ℝ :=
  (2 : ℝ) ^ (m * r + r) * (1 + ((2 * (m + 1) * r).choose 2 : ℝ))

/-- `shrinkConst m r` is nonnegative. -/
theorem shrinkConst_nonneg (m r : ℕ) : 0 ≤ shrinkConst m r := by
  unfold shrinkConst
  positivity

/-- `shrinkConst m r` is monotone in the width `r`. -/
theorem shrinkConst_mono {m r₁ r₂ : ℕ} (h : r₁ ≤ r₂) : shrinkConst m r₁ ≤ shrinkConst m r₂ :=
  mul_le_mul
    (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add (Nat.mul_le_mul_left m h) h))
    (add_le_add le_rfl
      (Nat.cast_le.mpr (Nat.choose_le_choose 2 (Nat.mul_le_mul_left (2 * (m + 1)) h))))
    (by positivity) (by positivity)

/-- Uniform upper bound comparing the per-step shrink peeling bound to `shrinkConst`. -/
private theorem shrink_peel_le_shrinkConst {p q M : ℝ} {r m : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hM0 : 0 ≤ M)
    {Vp : Finset (Fin n)} {Rp : Finset (Edge n)}
    (hVp_le : Vp.card ≤ 2 * (m + 1) * r) (hRp_le : Rp.card ≤ m * r) :
    (2 : ℝ) ^ (Rp.card + r) * (q * M + (Vp.card.choose 2 : ℝ) * p * (1 + M)) ≤
      shrinkConst m r * (q * M + p * (1 + M)) := by
  have hch : (Vp.card.choose 2 : ℝ) ≤ ((2 * (m + 1) * r).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_le_choose 2 hVp_le
  exact (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hRp_le r))
    (by nlinarith [mul_nonneg hq0 hM0, mul_nonneg hp0 (add_nonneg zero_le_one hM0),
      Nat.cast_nonneg (α := ℝ) ((2 * (m + 1) * r).choose 2)] :
      q * M + (Vp.card.choose 2 : ℝ) * p * (1 + M) ≤
        (1 + ((2 * (m + 1) * r).choose 2 : ℝ)) * (q * M + p * (1 + M)))
    (by positivity) (by positivity)).trans_eq (by rw [shrinkConst, ← mul_assoc])

/-- Inductive `j`-th moment bound for `shrinkWitness` conditioned on `Vp ⊆ U'` and `Rp ⊆ G`. -/
private theorem shrinkWitness_moment_le {V : Finset (Fin n)} {p q M : ℝ} {r m : ℕ}
    (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M)
    {D : PosDNF n} (hDV : ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges V) (hs : IsSpread p M D)
    (T : Finset (Edge n)) :
    ∀ j : ℕ, j ≤ m →
      ∀ (Vp : Finset (Fin n)) (Rp : Finset (Edge n)),
        Vp ⊆ V → Rp ⊆ cliqueEdges V →
        Vp.card ≤ 2 * (m - j + 1) * r → Rp.card ≤ (m - j) * r →
        bernExpect V q (fun U' => bernExpect (cliqueEdges V) p (fun G =>
          (if Vp ⊆ U' ∧ Rp ⊆ G then (1 : ℝ) else 0) * (shrinkWitness p D T U' G) ^ j)) ≤
          q ^ Vp.card * p ^ Rp.card * (shrinkConst m r * (q * M + p * (1 + M))) ^ j := by
  set W := shrinkWitness p D T
  set K₀ : ℝ := shrinkConst m r * (q * M + p * (1 + M))
  have hK₀ : 0 ≤ K₀ := mul_nonneg (shrinkConst_nonneg m r) (by positivity)
  intro j
  induction j with
  | zero =>
    intro _ Vp Rp hVp hRp _ _
    simp only [pow_zero, mul_one]
    rw [bernExpect_congr (g := fun U' => p ^ Rp.card * if Vp ⊆ U' then (1 : ℝ) else 0)
        fun U' _ => by
        by_cases hU : Vp ⊆ U' <;>
          simp [hU, bernExpect_const, bernExpect_ite_eq_bernProb, bernProb_subset hRp],
      bernExpect_mul_const, bernExpect_ite_eq_bernProb, bernProb_subset hVp, mul_comm]
  | succ j ih =>
    intro hjm Vp Rp hVp hRp hVpc hRpc
    have hrew : ∀ U' G, (if Vp ⊆ U' ∧ Rp ⊆ G then (1 : ℝ) else 0) * (W U' G) ^ (j + 1) =
        ∑ A ∈ D.filter (T ⊂ ·), ∑ S ∈ A.powerset.filter (T ⊂ ·), p ^ (S \ T).card *
          ((if Vp ∪ verts S ⊆ U' ∧ Rp ∪ (A \ S) ⊆ G then (1 : ℝ) else 0) * (W U' G) ^ j) :=
      fun U' G => by
        simp only [pow_succ', ← mul_assoc, W, shrinkWitness, mul_sum, sum_mul]
        exact sum_congr rfl fun A _ => sum_congr rfl fun S _ => by
          by_cases h1 : Vp ⊆ U' <;> by_cases h2 : Rp ⊆ G <;>
            by_cases h3 : verts S ⊆ U' <;> by_cases h4 : A \ S ⊆ G <;>
            simp only [union_subset_iff, h1, h2, h3, h4, and_self, and_false, false_and,
              ↓reduceIte, mul_one, one_mul, mul_zero, zero_mul]
    simp_rw [hrew, bernExpect_sum, bernExpect_mul_const]
    refine (sum_le_sum (g := fun A => ∑ S ∈ A.powerset.filter (T ⊂ ·), q ^ Vp.card * p ^ Rp.card *
        K₀ ^ j * (p ^ (S \ T).card * q ^ (verts S \ Vp).card * p ^ ((A \ S) \ Rp).card))
      fun A hA => sum_le_sum fun S hS => ?_).trans ?_
    · have hAD := hDV A (mem_filter.mp hA).1
      have hSA : S ⊆ A := mem_powerset.mp (mem_filter.mp hS).1
      refine (mul_le_mul_of_nonneg_left (ih (by omega) (Vp ∪ verts S) (Rp ∪ (A \ S))
        (union_subset hVp (subset_cliqueEdges_iff.mp (hSA.trans hAD.2)))
        (union_subset hRp (sdiff_subset.trans hAD.2)) (by
          have := (card_union_le Vp (verts S)).trans (Nat.add_le_add_left
            ((card_verts_le_two_mul S).trans
              (Nat.mul_le_mul_left 2 ((card_le_card hSA).trans hAD.1))) _)
          rw [show m - j = m - (j + 1) + 1 by omega]
          linarith) (by
          rw [show m - j = m - (j + 1) + 1 by omega, Nat.add_one_mul]
          have := hAD.1
          finset_card)) (pow_nonneg hp0 _)).trans_eq ?_
      rw [union_comm Vp, ← card_sdiff_add_card, union_comm Rp, ← card_sdiff_add_card,
        pow_add, pow_add]
      ring
    · simp_rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left
        ((shrink_peel_le hp0 hq0 hq1 (fun A hA => (hDV A hA).1) hs T Vp Rp).trans
          (shrink_peel_le_shrinkConst (m := m) hp0 hq0 hM0
            (hVpc.trans (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 (by omega))))
            (hRpc.trans (Nat.mul_le_mul_right r (by omega))))) (by positivity)).trans_eq
        (by rw [pow_succ, mul_assoc])

/-- **Vertex-subsampling shrink lemma**: for a width-`r`, `(p, M)`-spread positive DNF `D` on `V`,
a fixed `T ⊆ cliqueEdges V` of size at most `r`, and any target `γ' > 0` and moment `m : ℕ`,
sampling `U' ⊆ V` with probability `q` and independent `G ⊆ cliqueEdges V` with probability `p`
gives `Pr[verts T ⊆ U' ∧ γ' ≤ extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T] ≤
  (shrinkConst m r * (q * M + p * (1 + M)) / γ') ^ m`. -/
theorem shrink_extSum_bad_prob_le {V : Finset (Fin n)} {p q M γ' : ℝ} {r : ℕ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hM0 : 0 ≤ M) (hγ' : 0 < γ')
    {D : PosDNF n} (hDV : ∀ A ∈ D, A.card ≤ r ∧ A ⊆ cliqueEdges V) (hs : IsSpread p M D)
    {T : Finset (Edge n)} (hTV : T ⊆ cliqueEdges V) (hTr : T.card ≤ r) (m : ℕ) :
    bernExpect V q (fun U' => bernProb (cliqueEdges V) p (fun G =>
      verts T ⊆ U' ∧ γ' ≤ extSum p (restrictPosDNF U' (G \ cliqueEdges U') D) T)) ≤
      (shrinkConst m r * (q * M + p * (1 + M)) / γ') ^ m := by
  set W := shrinkWitness p D T
  set K₀ : ℝ := shrinkConst m r * (q * M + p * (1 + M))
  have hK₀ : 0 ≤ K₀ := mul_nonneg (shrinkConst_nonneg m r) (by positivity)
  rw [div_pow, le_div_iff₀ (pow_pos hγ' m), mul_comm, ← bernExpect_mul_const]
  refine (bernExpect_le_bernExpect
    (g := fun U' => bernExpect (cliqueEdges V) p fun G =>
      (if verts T ⊆ U' ∧ (∅ : Finset (Edge n)) ⊆ G then (1 : ℝ) else 0) * (W U' G) ^ m)
    hq0 hq1 fun U' _ => ?_).trans ?_
  · rw [bernProb, ← bernExpect_mul_const]
    refine bernExpect_le_bernExpect hp0 hp1 fun G _ => ?_
    have hW0 : 0 ≤ W U' G :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity
    split_ifs with h1 h2
    · simpa only [mul_one, one_mul] using pow_le_pow_left₀ hγ'.le
        (h1.2.trans (extSum_restrictPosDNF_le_shrinkWitness hp0 D T U' G)) m
    · exact absurd ⟨h1.1, empty_subset G⟩ h2
    · simpa only [mul_zero, one_mul] using pow_nonneg hW0 m
    · simp
  · refine (shrinkWitness_moment_le hp0 hq0 hq1 hM0 hDV hs T m le_rfl (verts T) ∅
      (subset_cliqueEdges_iff.mp hTV) (empty_subset _)
      (by simpa using (card_verts_le_two_mul T).trans (Nat.mul_le_mul_left 2 hTr))
      (by simp)).trans ?_
    simpa only [card_empty, pow_zero, mul_one, one_mul] using
      mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1) (pow_nonneg hK₀ m)

end Cslib.Circuits.Boolean.RossmanClique
