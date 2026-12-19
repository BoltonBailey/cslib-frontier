/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Basic
import CslibFrontier.Computability.BranchingProgram.ExtractorLearningLowerBound.Internal.MomentMartingale
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Three-Parameter `L₂`-Extractor Memory-Sample Lower Bound

Assembles the 4-way partition of winning walks (significant vertices, significant values, bad
edges, and surviving wins) over the truncated walk (`Internal.TruncatedWalk`) and `k`-th moment
martingale (`Internal.MomentMartingale`) to prove the full three-parameter `(k', ℓ', r')`-`L₂`-
extractor memory-sample lower bound of [GargRazTal2018, Theorem 1]
(`learningSuccProb_le_of_isL2Extractor`).

## Main results

* `Cslib.BranchingPrograms.Learning.learningSuccProb_le_of_isL2Extractor`: full three-parameter
  `(k', ℓ', r')`-`L₂`-extractor memory-sample lower bound of [GargRazTal2018, Theorem 1].

## References

* [S. Garg, R. Raz, A. Tal, *Extractor-Based Time-Space Lower Bounds for Learning*][GargRazTal2018]
-/

namespace Cslib.BranchingPrograms.Learning

open Finset Cslib.BitString Internal

/-! ### Four-way walk partition and master second-moment inequality -/

private theorem runPrefix_self {m : ℕ} {S A X : Type*} (cfg : WalkConfig m S A X)
    (x : X) (samples : Fin m → A) :
    cfg.runPrefix x samples m =
      cfg.prog.finalState (fun i => (samples i, cfg.matrix (samples i) x)) := by
  have hgen : ∀ (k : ℕ) (hk : k ≤ m),
      cfg.runPrefix x samples k =
        Fin.foldl k (fun s i => cfg.prog.step ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ s
          (samples ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩,
            cfg.matrix (samples ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩) x)) cfg.prog.start := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ k ih =>
      intro hk
      have hlt : k < m := Nat.lt_of_succ_le hk
      rw [WalkConfig.runPrefix, dite_eq_left hlt, Fin.foldl_succ_last, ih (Nat.le_of_succ_le hk)]
      rfl
  exact hgen m le_rfl

section WalkPartition

variable {m : ℕ} {S A X : Type*} [Fintype S] [Fintype A] [Fintype X]

private noncomputable def walkProb (W : Finset (X × (Fin m → A))) : ℝ :=
  (W.card : ℝ) / ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ))

private theorem walkProb_mono {W₁ W₂ : Finset (X × (Fin m → A))}
    (h : W₁ ⊆ W₂) : walkProb W₁ ≤ walkProb W₂ :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card h)) (by positivity)

private theorem walkProb_union_le [DecidableEq (X × (Fin m → A))]
    (W₁ W₂ : Finset (X × (Fin m → A))) :
    walkProb (W₁ ∪ W₂) ≤ walkProb W₁ + walkProb W₂ := by
  have hcard : ((W₁ ∪ W₂).card : ℝ) ≤ W₁.card + W₂.card := by
    exact_mod_cast Finset.card_union_le W₁ W₂
  unfold walkProb
  rw [← add_div]
  exact div_le_div_of_nonneg_right hcard (by positivity)

private theorem card_filter_prod_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (P : α → β → Prop) [∀ a, DecidablePred (P a)] :
    (#{p : α × β | P p.1 p.2} : ℝ) = ∑ a : α, (#{b : β | P a b} : ℝ) := by
  have h : #{p : α × β | P p.1 p.2} = ∑ a : α, #{b : β | P a b} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [h, Nat.cast_sum]

open Classical in
private theorem card_le_sum_layer_state (W : Finset (X × (Fin m → A)))
    (Q : Fin m → S → Prop) [∀ i s, Decidable (Q i s)]
    (R : Fin m → S → X × (Fin m → A) → Prop) [∀ i s p, Decidable (R i s p)]
    (hW : ∀ p ∈ W, ∃ i s, Q i s ∧ R i s p) :
    (W.card : ℝ) ≤ ∑ i : Fin m, ∑ s : S, if Q i s then (#{p | R i s p} : ℝ) else 0 := by
  have hsub : W ⊆ Finset.univ.biUnion fun i => Finset.univ.biUnion fun s =>
      if Q i s then Finset.univ.filter (R i s) else ∅ := by
    intro p hp
    obtain ⟨i, s, hQ, hR⟩ := hW p hp
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_biUnion.mpr
      ⟨s, Finset.mem_univ _, by
        rw [ite_eq_left hQ]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hR⟩⟩⟩
  have hnat : W.card ≤ ∑ i : Fin m, ∑ s : S, if Q i s then #{p | R i s p} else 0 :=
    (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ =>
      Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s _ => by split_ifs <;> simp)))
  simpa only [Nat.cast_sum, Nat.cast_ite, Nat.cast_zero] using (Nat.cast_le (α := ℝ)).mpr hnat

variable (cfg : WalkConfig m S A X)

open Classical in
private noncomputable def winWalks [DecidableEq X] (guess : S → X) : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => guess (cfg.runPrefix p.1 p.2 m) = p.1

open Classical in
private noncomputable def sigVertWalks : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => ∃ i : Fin m,
    cfg.survives (i.val + 1) p.1 p.2 ∧ cfg.isSigVert (i.val + 1) (cfg.runPrefix p.1 p.2 (i.val + 1))

open Classical in
private noncomputable def sigValWalks : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => ∃ i : Fin m,
    cfg.survives i.val p.1 p.2 ∧ ¬ cfg.isSigVert i.val (cfg.runPrefix p.1 p.2 i.val) ∧
    cfg.isSigVal i.val (cfg.runPrefix p.1 p.2 i.val) p.1

open Classical in
private noncomputable def badEdgeWalks : Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p => ∃ i : Fin m,
    cfg.survives i.val p.1 p.2 ∧ ¬ cfg.isSigVert i.val (cfg.runPrefix p.1 p.2 i.val) ∧
    ¬ cfg.isSigVal i.val (cfg.runPrefix p.1 p.2 i.val) p.1 ∧
    cfg.isBadEdge i.val (cfg.runPrefix p.1 p.2 i.val) (p.2 i)

open Classical in
private noncomputable def survWinWalks [DecidableEq X] (guess : S → X) :
    Finset (X × (Fin m → A)) :=
  Finset.univ.filter fun p =>
    cfg.survives m p.1 p.2 ∧ ¬ cfg.isSigVert m (cfg.runPrefix p.1 p.2 m) ∧
    guess (cfg.runPrefix p.1 p.2 m) = p.1

open Classical in
private theorem mem_sigVertWalks_of_isSigVert (hℓ₀ : 0 ≤ cfg.ℓ₀)
    {p : X × (Fin m → A)} {t : ℕ} (ht : t ≤ m)
    (hst : cfg.survives t p.1 p.2) (hsig : cfg.isSigVert t (cfg.runPrefix p.1 p.2 t)) :
    p ∈ sigVertWalks cfg := by
  rcases t with _ | t'
  · exact absurd hsig (cfg.not_isSigVert_zero hℓ₀ _)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t', ht⟩, hst, hsig⟩⟩

private theorem exists_first_not_survives {x : X} {samples : Fin m → A}
    (h : ¬ cfg.survives m x samples) :
    ∃ t < m, cfg.survives t x samples ∧ ¬ cfg.survives (t + 1) x samples := by
  by_contra hnone
  push Not at hnone
  have hall : ∀ t ≤ m, cfg.survives t x samples := by
    intro t
    induction t with
    | zero =>
      intro _
      trivial
    | succ t ih =>
      intro ht
      exact hnone t (Nat.lt_of_succ_le ht) (ih (Nat.le_of_succ_le ht))
  exact h (hall m le_rfl)

open Classical in
private theorem winWalks_subset_union [DecidableEq X] (guess : S → X)
    (hℓ₀ : 0 ≤ cfg.ℓ₀) :
    winWalks cfg guess ⊆
      sigVertWalks cfg ∪ sigValWalks cfg ∪ badEdgeWalks cfg ∪ survWinWalks cfg guess := by
  intro p hp
  have hwin : guess (cfg.runPrefix p.1 p.2 m) = p.1 := (Finset.mem_filter.mp hp).2
  simp only [Finset.mem_union]
  by_cases hsm : cfg.survives m p.1 p.2
  · by_cases hsigm : cfg.isSigVert m (cfg.runPrefix p.1 p.2 m)
    · exact Or.inl (Or.inl (Or.inl (mem_sigVertWalks_of_isSigVert cfg hℓ₀ le_rfl hsm hsigm)))
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm, hsigm, hwin⟩)
  · obtain ⟨t, ht, hst, hnst⟩ := exists_first_not_survives cfg hsm
    simp only [WalkConfig.survives, ht, ↓reduceDIte, hst, true_and, not_and_or, not_not] at hnst
    by_cases hsig : cfg.isSigVert t (cfg.runPrefix p.1 p.2 t)
    · exact Or.inl (Or.inl (Or.inl (mem_sigVertWalks_of_isSigVert cfg hℓ₀ ht.le hst hsig)))
    · by_cases hval : cfg.isSigVal t (cfg.runPrefix p.1 p.2 t) p.1
      · exact Or.inl (Or.inl (Or.inr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t, ht⟩, hst, hsig, hval⟩⟩)))
      · rcases hnst with h1 | h2 | hbad
        · exact absurd h1 hsig
        · exact absurd h2 hval
        · exact Or.inl (Or.inr
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨⟨t, ht⟩, hst, hsig, hval, hbad⟩⟩))

open Classical in
private theorem sum_nonSigVert_layer_le {t : ℕ}
    (F : S → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hzero : ∀ s : S, ¬ cfg.isSigVert t s → cfg.vProb t s = 0 → F s = 0)
    (hpos : ∀ s : S, ¬ cfg.isSigVert t s → 0 < cfg.vProb t s → F s ≤ cfg.vProb t s * B) :
    (∑ s : S, if ¬ cfg.isSigVert t s then F s else 0) ≤ B := by
  calc _ ≤ (∑ s : S, cfg.vProb t s) * B := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun s _ => ?_
        by_cases hsig : cfg.isSigVert t s
        · simp only [hsig, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (cfg.vProb_nonneg t s) hB
        · simp only [hsig, not_false_eq_true, ↓reduceIte]
          by_cases hvp0 : cfg.vProb t s = 0
          · rw [hzero s hsig hvp0, hvp0, zero_mul]
          · exact hpos s hsig (lt_of_le_of_ne (cfg.vProb_nonneg t s) (Ne.symm hvp0))
    _ ≤ 1 * B := mul_le_mul_of_nonneg_right (cfg.sum_vProb_le_one t) hB
    _ = B := one_mul B

open Classical in
private theorem prob_sigVertWalks_le [Nonempty A] [Nonempty X] {k' ℓ' : ℝ}
    (hExt : IsL2Extractor cfg.matrix k' ℓ' cfg.r') (hℓ1_def : 2 * cfg.ℓ₁ + 3 ≤ 2 * ℓ')
    (hδ : cfg.δ ≤ 1 / 2) {k : ℕ} (hk1 : 1 ≤ k) :
    let R := ((1 + (2 : ℝ) ^ (-cfg.r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - cfg.δ) ^ (k - 1)
    walkProb (sigVertWalks cfg) ≤
      (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * cfg.ℓ₀) := by
  intro R
  have hden_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ) := by positivity
  have hR_ge1 : 1 ≤ R := one_le_l2MomentRatio cfg.δ_nonneg (by linarith) k
  have hcard := card_le_sum_layer_state (sigVertWalks cfg)
    (fun i s => cfg.isSigVert (i.val + 1) s)
    (fun i s p => cfg.survives (i.val + 1) p.1 p.2 ∧ cfg.runPrefix p.1 p.2 (i.val + 1) = s)
    fun p hp => by
      obtain ⟨i, hsurv, hsig⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨i, cfg.runPrefix p.1 p.2 (i.val + 1), hsig, hsurv, rfl⟩
  calc walkProb (sigVertWalks cfg)
      ≤ ∑ i : Fin m, ∑ s : S,
          if cfg.isSigVert (i.val + 1) s then cfg.vProb (i.val + 1) s else 0 := by
        refine (div_le_div_of_nonneg_right hcard hden_pos.le).trans_eq ?_
        simp only [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
        split_ifs
        · simp only [WalkConfig.vProb, cfg.walkMass_eq_card_survives _, ← Finset.sum_div]
          congr 1
          exact card_filter_prod_eq_sum (fun x samples =>
            cfg.survives (i.val + 1) x samples ∧ cfg.runPrefix x samples (i.val + 1) = s)
        · exact zero_div _
    _ ≤ ∑ _i : Fin m, ∑ _s : S, ((m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * cfg.ℓ₀)) := by
        refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun s _ => ?_
        split_ifs with hsig
        · have hv := cfg.vProb_le_of_isSigVert hExt hℓ1_def hδ hk1 hsig
          have hle1 : ((i.val + 1 : ℕ) + 1 : ℝ) ≤ (m + 1 : ℝ) := by
            exact_mod_cast Nat.succ_le_succ i.isLt
          exact hv.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul hle1 (pow_le_pow_right₀ hR_ge1 i.isLt) (by positivity) (by positivity))
            (by positivity))
        · have hR0 : 0 ≤ R := by linarith
          positivity
    _ = (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * cfg.ℓ₀) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

open Classical in
private theorem prob_layerEvent_le [Nonempty A] [Nonempty X]
    (W : Finset (X × (Fin m → A))) (E : Fin m → S → X → (Fin m → A) → Prop)
    (F : Fin m → S → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hW : ∀ p ∈ W, ∃ i : Fin m,
      cfg.survives i.val p.1 p.2 ∧ ¬ cfg.isSigVert i.val (cfg.runPrefix p.1 p.2 i.val) ∧
      E i (cfg.runPrefix p.1 p.2 i.val) p.1 p.2)
    (hF : ∀ (i : Fin m) (s : S), ¬ cfg.isSigVert i.val s →
      (∑ x : X, (#{samples : Fin m → A |
          (cfg.survives i.val x samples ∧ cfg.runPrefix x samples i.val = s) ∧
          E i s x samples} : ℝ)) /
        ((Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ)) = F i s)
    (hzero : ∀ (i : Fin m) (s : S), ¬ cfg.isSigVert i.val s → cfg.vProb i.val s = 0 → F i s = 0)
    (hpos : ∀ (i : Fin m) (s : S), ¬ cfg.isSigVert i.val s → 0 < cfg.vProb i.val s →
      F i s ≤ cfg.vProb i.val s * B) :
    walkProb W ≤ (m : ℝ) * B := by
  have hden_pos : (0 : ℝ) < (Fintype.card X : ℝ) * (Fintype.card (Fin m → A) : ℝ) := by positivity
  have hcard := card_le_sum_layer_state W
    (fun i s => ¬ cfg.isSigVert i.val s)
    (fun i s p => (cfg.survives i.val p.1 p.2 ∧ cfg.runPrefix p.1 p.2 i.val = s) ∧ E i s p.1 p.2)
    fun p hp => by
      obtain ⟨i, hsurv, hns, hE⟩ := hW p hp
      exact ⟨i, cfg.runPrefix p.1 p.2 i.val, hns, ⟨hsurv, rfl⟩, hE⟩
  have hstep1 : walkProb W ≤
      ∑ i : Fin m, ∑ s : S, if ¬ cfg.isSigVert i.val s then F i s else 0 := by
    refine (div_le_div_of_nonneg_right hcard hden_pos.le).trans_eq ?_
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
    by_cases hsig : cfg.isSigVert i.val s
    · simp [hsig]
    · simp only [hsig, not_false_eq_true, ↓reduceIte, ← hF i s hsig]
      congr 1
      exact card_filter_prod_eq_sum (fun x samples =>
        (cfg.survives i.val x samples ∧ cfg.runPrefix x samples i.val = s) ∧ E i s x samples)
  exact hstep1.trans ((Finset.sum_le_sum fun i _ =>
    sum_nonSigVert_layer_le cfg (F i) hB (hzero i) (hpos i)).trans_eq (by simp))

open Classical in
private theorem prob_sigValWalks_le [Nonempty A] [Nonempty X] :
    walkProb (sigValWalks cfg) ≤ (m : ℝ) * (2 : ℝ) ^ (-(cfg.ℓ₁ - cfg.ℓ₀)) := by
  refine prob_layerEvent_le cfg (sigValWalks cfg)
    (fun i s x _ => cfg.isSigVal i.val s x)
    (fun i s => ∑ x : X, if cfg.isSigVal i.val s x then cfg.walkMass i.val s x else 0)
    (by positivity) (fun p hp => (Finset.mem_filter.mp hp).2) ?_ ?_ ?_
  · intro i s _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : cfg.isSigVal i.val s x
    · simp only [hx, and_true, ↓reduceIte]
      exact (cfg.walkMass_eq_card_survives i.val s x).symm
    · simp [hx]
  · intro i s _ hvp0
    have hm0 (x : X) : cfg.walkMass i.val s x = 0 := by
      rw [cfg.walkMass_eq_vProb_mul_post i.val s x, hvp0, zero_mul]
    simp [hm0]
  · intro i s hsig hvp_pos
    have hrew : (∑ x : X, if cfg.isSigVal i.val s x then cfg.walkMass i.val s x else 0) =
        cfg.vProb i.val s * ∑ x : X, if cfg.isSigVal i.val s x then cfg.post i.val s x else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs
      · exact cfg.walkMass_eq_vProb_mul_post i.val s x
      · ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left (cfg.sum_sigVal_post_le i.val s hsig) hvp_pos.le

private theorem l2_truncPost_div_le {ℓ_def : ℝ}
    (hℓ01 : 2 ≤ cfg.ℓ₁ - cfg.ℓ₀) (hℓdef : cfg.ℓ₀ + 1 ≤ ℓ_def)
    (t : ℕ) (s : S) (hpos : 0 < cfg.vProb t s) (hns : ¬ cfg.isSigVert t s) :
    let α := ∑ x : X, cfg.truncPost t s x
    (3 / 4 : ℝ) ≤ α ∧
      ∑ x : X, (cfg.truncPost t s x / α) ^ 2 ≤ (2 : ℝ) ^ ℓ_def / Fintype.card X := by
  have : Nonempty X := by
    by_contra hX
    have := not_nonempty_iff.mp hX
    simp [WalkConfig.vProb] at hpos
  intro α
  have hpow2 : (2 : ℝ) ^ (-(cfg.ℓ₁ - cfg.ℓ₀)) ≤ 1 / 4 := by real_log
  have hα_ge : (3 / 4 : ℝ) ≤ α := by linarith [cfg.sum_truncPost_ge t s hpos hns]
  refine ⟨hα_ge, ?_⟩
  have hα_pos : 0 < α := by linarith
  have hsq : ∑ x : X, (cfg.truncPost t s x / α) ^ 2 ≤ (∑ x : X, cfg.post t s x ^ 2) / α ^ 2 := by
    simp only [div_pow, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
      pow_le_pow_left₀ (cfg.truncPost_nonneg t s x) (cfg.truncPost_le_post t s x) 2) (sq_nonneg α)
  have hinv : (α ^ 2)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (sq_pos_of_pos hα_pos) (by norm_num)]
    nlinarith
  exact hsq.trans ((div_le_div_of_nonneg_right (cfg.post_l2_le_of_not_isSigVert hns)
    (sq_nonneg α)).trans (by real_log [hinv, hℓdef]))

open Classical in
private theorem card_badEdge_div_le [Nonempty A] [Nonempty X] {k' ℓ' : ℝ}
    (hExt : IsL2Extractor cfg.matrix k' ℓ' cfg.r')
    (hℓ01 : 2 ≤ cfg.ℓ₁ - cfg.ℓ₀) (hℓdef : cfg.ℓ₀ + 1 ≤ 2 * ℓ')
    (t : ℕ) (s : S) (hpos : 0 < cfg.vProb t s) (hns : ¬ cfg.isSigVert t s) :
    (#{a : A | cfg.isBadEdge t s a} : ℝ) / Fintype.card A ≤ (2 : ℝ) ^ (-k') := by
  set α := ∑ x : X, cfg.truncPost t s x
  obtain ⟨hα_ge, hq2⟩ := l2_truncPost_div_le cfg hℓ01 hℓdef t s hpos hns
  have hα_pos : 0 < α := by linarith
  have hα_le : α ≤ 1 :=
    (Finset.sum_le_sum fun x _ => cfg.truncPost_le_post t s x).trans_eq
      (cfg.sum_post_eq_one t s hpos)
  let q : X → ℝ := fun x => cfg.truncPost t s x / α
  have hq0 : ∀ x, 0 ≤ q x := fun x => div_nonneg (cfg.truncPost_nonneg t s x) hα_pos.le
  have hq1 : ∑ x, q x = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self hα_pos.ne'
  have hsub : Finset.univ.filter (cfg.isBadEdge t s) ⊆
      Finset.univ.filter (fun a : A =>
        (2 : ℝ) ^ (-cfg.r') ≤ |∑ x : X, q x * signVal (cfg.matrix a x)|) := by
    intro a ha
    have hbad : (2 : ℝ) ^ (-cfg.r') <
        |∑ x : X, cfg.truncPost t s x * signVal (cfg.matrix a x)| := (Finset.mem_filter.mp ha).2
    have hscale : ∑ x : X, cfg.truncPost t s x * signVal (cfg.matrix a x) =
        α * ∑ x : X, q x * signVal (cfg.matrix a x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by
        dsimp only [q]
        field_simp [hα_pos.ne']
    rw [hscale, abs_mul, abs_of_pos hα_pos] at hbad
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      hbad.le.trans (mul_le_of_le_one_left (abs_nonneg _) hα_le)⟩
  exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hsub))
    (Nat.cast_nonneg _)).trans (hExt q hq0 hq1 hq2)

open Classical in
private theorem prob_badEdgeWalks_le [Nonempty A] [Nonempty X] {k' ℓ' : ℝ}
    (hExt : IsL2Extractor cfg.matrix k' ℓ' cfg.r')
    (hℓ01 : 2 ≤ cfg.ℓ₁ - cfg.ℓ₀) (hℓdef : cfg.ℓ₀ + 1 ≤ 2 * ℓ') :
    walkProb (badEdgeWalks cfg) ≤ (m : ℝ) * (2 : ℝ) ^ (-k') := by
  refine prob_layerEvent_le cfg (badEdgeWalks cfg)
    (fun i s _ samples => cfg.isBadEdge i.val s (samples i))
    (fun i s => cfg.vProb i.val s * ((#{a : A | cfg.isBadEdge i.val s a} : ℝ) / Fintype.card A))
    (by positivity)
    (fun p hp => by
      obtain ⟨i, hsurv, hns, _, hbad⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨i, hsurv, hns, hbad⟩) ?_
    (fun _ _ _ hvp0 => by rw [hvp0, zero_mul])
    (fun i s hsig hvp_pos => mul_le_mul_of_nonneg_left
      (card_badEdge_div_le cfg hExt hℓ01 hℓdef i.val s hvp_pos hsig) hvp_pos.le)
  intro i s _
  simp only [Finset.sum_div, WalkConfig.vProb, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hsp := card_pi_split_pred i
    (fun samples => cfg.survives i.val x samples ∧ cfg.runPrefix x samples i.val = s)
    (fun a => cfg.isBadEdge i.val s a)
    (fun s₁ s₂ heq =>
      have hlt : ∀ j : Fin m, j.val < i.val → s₁ j = s₂ j :=
        fun j hj => heq j (Fin.ne_of_val_ne (Nat.ne_of_lt hj))
      and_congr (cfg.survives_congr_lt x hlt) (by rw [cfg.runPrefix_congr_lt x hlt]))
  rw [show (#{samples : Fin m → A |
        (cfg.survives i.val x samples ∧ cfg.runPrefix x samples i.val = s) ∧
        cfg.isBadEdge i.val s (samples i)} : ℝ) = _ from by
      simpa only [Finset.filter_congr_decidable] using hsp,
    cfg.walkMass_eq_card_survives i.val s x]
  ring

open Classical in
private theorem prob_survWinWalks_le [Nonempty A] [Nonempty X] [DecidableEq X] (guess : S → X) :
    walkProb (survWinWalks cfg guess) ≤ (2 : ℝ) ^ (cfg.ℓ₀ / 2) / Real.sqrt (Fintype.card X) := by
  have hnat : (survWinWalks cfg guess).card = ∑ s : S,
      if ¬ cfg.isSigVert m s then
        #{samples : Fin m → A |
          cfg.survives m (guess s) samples ∧ cfg.runPrefix (guess s) samples m = s}
      else 0 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => cfg.runPrefix p.1 p.2 m)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsig : cfg.isSigVert m s
    · simp only [hsig, not_true_eq_false, ↓reduceIte, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro p hp hrun
      exact (Finset.mem_filter.mp hp).2.2.1 (hrun.symm ▸ hsig)
    · simp only [hsig, not_false_eq_true, ↓reduceIte]
      symm
      rw [← Finset.card_image_of_injective _ (Prod.mk_right_injective (guess s))]
      congr 1
      ext ⟨x, samples⟩
      simp only [survWinWalks, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Prod.mk.injEq, exists_eq_right_right]
      grind
  have hdiv_eq : walkProb (survWinWalks cfg guess) =
      ∑ s : S, if ¬ cfg.isSigVert m s then cfg.walkMass m s (guess s) else 0 := by
    rw [walkProb, hnat, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hsig : cfg.isSigVert m s
    · simp [hsig]
    · simp only [hsig, not_false_eq_true, ↓reduceIte]
      exact (cfg.walkMass_eq_card_survives m s (guess s)).symm
  rw [hdiv_eq]
  refine sum_nonSigVert_layer_le cfg (fun s => cfg.walkMass m s (guess s)) (by positivity)
    (fun s _ hvp0 => by rw [cfg.walkMass_eq_vProb_mul_post m s (guess s), hvp0, zero_mul]) ?_
  intro s hsig hvp_pos
  rw [cfg.walkMass_eq_vProb_mul_post m s (guess s)]
  refine mul_le_mul_of_nonneg_left ?_ hvp_pos.le
  have hsq : cfg.post m s (guess s) ^ 2 ≤ (2 : ℝ) ^ cfg.ℓ₀ / Fintype.card X :=
    (Finset.single_le_sum (fun x _ => sq_nonneg _) (Finset.mem_univ (guess s))).trans
      (cfg.post_l2_le_of_not_isSigVert hsig)
  rw [← show Real.sqrt ((2 : ℝ) ^ cfg.ℓ₀ / Fintype.card X) =
      (2 : ℝ) ^ (cfg.ℓ₀ / 2) / Real.sqrt (Fintype.card X) by real_log]
  exact Real.le_sqrt_of_sq_le hsq

private theorem succProb_le_master [Nonempty A] [Nonempty X] [DecidableEq X]
    (guess : S → X) {k' ℓ' : ℝ}
    (hExt : IsL2Extractor cfg.matrix k' ℓ' cfg.r') (hℓ1_def : 2 * cfg.ℓ₁ + 3 ≤ 2 * ℓ')
    (hℓ₀ : 0 ≤ cfg.ℓ₀) (hℓ01 : 2 ≤ cfg.ℓ₁ - cfg.ℓ₀) (hδ : cfg.δ ≤ 1 / 2)
    {k : ℕ} (hk1 : 1 ≤ k) :
    let R := ((1 + (2 : ℝ) ^ (-cfg.r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - cfg.δ) ^ (k - 1)
    learningSuccProb cfg.prog guess cfg.matrix ≤
      (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * cfg.ℓ₀) +
      (m : ℝ) * (2 : ℝ) ^ (-(cfg.ℓ₁ - cfg.ℓ₀)) +
      (m : ℝ) * (2 : ℝ) ^ (-k') +
      (2 : ℝ) ^ (cfg.ℓ₀ / 2) / Real.sqrt (Fintype.card X) := by
  classical
  intro R
  have hwin : learningSuccProb cfg.prog guess cfg.matrix = walkProb (winWalks cfg guess) := by
    have hset : Finset.univ.filter (fun p : X × (Fin m → A) =>
        guess (cfg.prog.finalState fun i => (p.2 i, cfg.matrix (p.2 i) p.1)) = p.1) =
        winWalks cfg guess := by
      ext p
      simp only [winWalks, Finset.mem_filter, Finset.mem_univ, true_and, runPrefix_self]
    unfold learningSuccProb walkProb
    rw [hset, Fintype.card_prod, Nat.cast_mul]
  rw [hwin]
  have h1 := walkProb_mono (winWalks_subset_union cfg guess hℓ₀)
  have h2 := walkProb_union_le (sigVertWalks cfg ∪ sigValWalks cfg ∪ badEdgeWalks cfg)
    (survWinWalks cfg guess)
  have h3 := walkProb_union_le (sigVertWalks cfg ∪ sigValWalks cfg) (badEdgeWalks cfg)
  have h4 := walkProb_union_le (sigVertWalks cfg) (sigValWalks cfg)
  have hp1 := prob_sigVertWalks_le cfg hExt hℓ1_def hδ hk1
  linarith [prob_sigValWalks_le cfg, prob_badEdgeWalks_le cfg hExt hℓ01 (by linarith),
    prob_survWinWalks_le cfg guess]

end WalkPartition

/-! ### Three-parameter `L₂`-extractor lower bound ([GargRazTal2018, Theorem 1]) -/

private theorem learningSuccProb_le_one {m : ℕ} {S A X : Type*}
    [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X) (M : A → X → Bool) :
    learningSuccProb P guess M ≤ 1 := by
  have hden : (0 : ℝ) < Fintype.card (X × (Fin m → A)) := by positivity
  unfold learningSuccProb
  rw [div_le_one hden]
  exact_mod_cast Finset.card_le_univ _

private theorem inv_one_sub_pow_le_exp {δ c : ℝ} (hδ0 : 0 ≤ δ) (hc : 1 ≤ c)
    (hδ1 : c * δ ≤ c - 1) (n : ℕ) :
    ((1 - δ) ^ n)⁻¹ ≤ Real.exp (c * n * δ) := by
  have h1 : 0 < 1 - δ := by nlinarith
  have hle : (1 - δ)⁻¹ ≤ 1 + c * δ := (inv_le_iff_one_le_mul₀ h1).mpr (by nlinarith)
  have hstep : (1 - δ)⁻¹ ≤ Real.exp (c * δ) :=
    hle.trans (by linarith [Real.add_one_le_exp (c * δ)])
  calc ((1 - δ) ^ n)⁻¹ = ((1 - δ)⁻¹) ^ n := (inv_pow _ _).symm
    _ ≤ (Real.exp (c * δ)) ^ n := pow_le_pow_left₀ (inv_nonneg.mpr h1.le) hstep n
    _ = Real.exp (c * n * δ) := by
        rw [← Real.exp_natCast_mul]
        ring_nf

private theorem momentRatio_l2_pow_le_two_pow_two_mul {m k : ℕ} {k' r' r δ : ℝ}
    (hk3 : 3 ≤ k) (hr2 : 2 ≤ r) (hr_r' : 2 * r ≤ r') (hk_gap : (k : ℝ) - k' ≤ -(2 * r))
    (hδ0 : 0 ≤ δ) (hδ_bound : δ ≤ 2 * (2 : ℝ) ^ (-(2 * r))) (hm : (m : ℝ) ≤ (2 : ℝ) ^ r) :
    (((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)) ^ m ≤
      (2 : ℝ) ^ (2 * (k : ℝ)) := by
  set ε : ℝ := (2 : ℝ) ^ (-(2 * r))
  set R := ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - δ) ^ (k - 1)
  have hε0 : 0 ≤ ε := by positivity
  have h2r_le : (2 : ℝ) ^ (-(2 * r)) ≤ 1 / 16 := by real_log
  have hδ4 : δ ≤ 1 / 4 := by linarith
  have hR0 : 0 ≤ R := div_nonneg (by positivity) (pow_nonneg (by linarith) _)
  have hnum : (1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k') ≤
      Real.exp ((4 / 3 : ℝ) * (k : ℝ) * ε) := by
    have hpow_le : (1 + (2 : ℝ) ^ (-r')) ^ k ≤ (1 + ε) ^ k :=
      pow_le_pow_left₀ (by positivity)
        (add_le_add le_rfl (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))) k
    have htail : (2 : ℝ) ^ ((k : ℝ) - k') ≤ ε :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_gap
    have hcomb : (1 + ε) ^ k + ε ≤ (1 + ε) ^ (k + 1) := by
      rw [pow_succ]
      nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ 1 + ε) (n := k)]
    have hexp1 : (1 + ε) ^ (k + 1) ≤ Real.exp (((k + 1 : ℕ) : ℝ) * ε) :=
      (pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ε]) _).trans_eq
        (Real.exp_natCast_mul _ _).symm
    refine (add_le_add hpow_le htail).trans (hcomb.trans (hexp1.trans (Real.exp_le_exp.mpr ?_)))
    cast_nlinarith
  have hinv : ((1 - δ) ^ (k - 1))⁻¹ ≤ Real.exp ((8 / 3 : ℝ) * (k : ℝ) * ε) :=
    (inv_one_sub_pow_le_exp hδ0 (by norm_num : (1 : ℝ) ≤ 4 / 3) (by linarith) (k - 1)).trans
      (Real.exp_le_exp.mpr (by cast_nlinarith [Nat.sub_le k 1]))
  have hR_exp : R ≤ Real.exp (4 * (k : ℝ) * ε) :=
    ((div_eq_mul_inv _ _).trans_le (mul_le_mul hnum hinv
      (inv_nonneg.mpr (pow_nonneg (by linarith) _)) (by positivity))).trans_eq
      ((Real.exp_add _ _).symm.trans (congrArg Real.exp (by ring)))
  have hRm_exp : R ^ m ≤ Real.exp ((m : ℝ) * (4 * (k : ℝ) * ε)) :=
    (pow_le_pow_left₀ hR0 hR_exp m).trans_eq (Real.exp_natCast_mul _ _).symm
  have hexp_le : (m : ℝ) * (4 * (k : ℝ) * ε) ≤ (k : ℝ) := by
    have h4r : 4 * (2 : ℝ) ^ r * (2 : ℝ) ^ (-(2 * r)) ≤ 1 := by real_log
    have hmul := mul_le_mul_of_nonneg_right hm (show 0 ≤ 4 * (k : ℝ) * ε by positivity)
    nlinarith [mul_le_mul_of_nonneg_right h4r (Nat.cast_nonneg k)]
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact hRm_exp.trans (Real.exp_le_exp.mpr (by nlinarith [Real.log_two_gt_d9]))

private theorem sigVertTerm_l2_le {m k : ℕ} {S : Type*} [Fintype S] {k' ℓ' c γ r R : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hcγ : c < γ ^ 2)
    (hk' : 4 / (γ ^ 2 - c) ≤ k') (hℓ' : 4 / (γ ^ 2 - c) ≤ ℓ')
    (hr_k' : 2 * r ≤ (1 - γ) * k') (hγℓ : 2 < γ * ℓ')
    (hk_gt : γ * k' - 1 < (k : ℝ)) (hm : (m : ℝ) ≤ (2 : ℝ) ^ r)
    (hS : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (c * k' * ℓ'))
    (hR0 : 0 ≤ R) (hRm : R ^ m ≤ (2 : ℝ) ^ (2 * (k : ℝ))) :
    (m : ℝ) * Fintype.card S * (m + 1 : ℝ) * R ^ m * (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) ≤
      (2 : ℝ) ^ (-r) := by
  rcases m with _ | m'
  · simp only [Nat.cast_zero, zero_mul]
    positivity
  have hgap_pos : 0 < γ ^ 2 - c := by linarith
  have hk'_pos : 0 < k' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hk'
  have hℓ'_pos : 0 < ℓ' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hℓ'
  have hm_sq : ((m' + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) + 1 : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * r) :=
    (show ((m' + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) + 1 : ℝ) ≤ 2 * ((m' + 1 : ℕ) : ℝ) ^ 2 by
      cast_nlinarith).trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2)
        zero_le_two).trans_eq (by real_log))
  have hprod_le :
      ((m' + 1 : ℕ) : ℝ) * Fintype.card S * ((m' + 1 : ℕ) + 1 : ℝ) * R ^ (m' + 1) *
        (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) ≤
      (2 : ℝ) ^ (2 * r + 1 + c * k' * ℓ' + 2 * (k : ℝ) - (k : ℝ) * (γ * ℓ')) := by
    calc _ = (((m' + 1 : ℕ) : ℝ) * ((m' + 1 : ℕ) + 1 : ℝ)) * (Fintype.card S : ℝ) *
              R ^ (m' + 1) * (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) := by ring
      _ ≤ (2 * (2 : ℝ) ^ (2 * r)) * (2 : ℝ) ^ (c * k' * ℓ') * (2 : ℝ) ^ (2 * (k : ℝ)) *
            (2 : ℝ) ^ (-(k : ℝ) * (γ * ℓ')) := by
          have hRm0 : 0 ≤ R ^ (m' + 1) := pow_nonneg hR0 _
          gcongr
      _ = _ := by real_log
  have hexp_le : 2 * r + 1 + c * k' * ℓ' + 2 * (k : ℝ) - (k : ℝ) * (γ * ℓ') ≤ -r := by
    have hk_prod := mul_le_mul_of_nonneg_right hk_gt.le (show 0 ≤ γ * ℓ' - 2 by linarith)
    have hgap_k' := (div_le_iff₀ hgap_pos).mp hk'
    have hgap_ℓ' := (div_le_iff₀ hgap_pos).mp hℓ'
    nlinarith [mul_nonneg hk'_pos.le hℓ'_pos.le]
  exact hprod_le.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le)

/-- **Three-parameter `L₂`-extractor memory-sample lower bound** ([GargRazTal2018, Theorem 1]):
for any `(k', ℓ')`-`L₂`-extractor `M : A → X → Bool` with error `2 ^ (-r')`
(`IsL2Extractor M k' ℓ' r'`), any `0 < γ` and `c < γ ^ 2` (covering the full
`1 / 100 < c < 2 / 3`, `3 * c / 2 < γ ^ 2 < 1` range of [GargRazTal2018, Theorem 1] and extending
up to `c < 1` via the `L_∞` incoming-layer bound), any `k', ℓ' ≥ 4 / (γ ^ 2 - c)`, and any
exponent `r : ℝ` satisfying `2 * r ≤ r'`, `2 * r ≤ (1 - γ) * k'`, and `2 * r + 2 ≤ (1 - γ) * ℓ'`,
every `ReadOnceProgram m S (A × Bool)` with final-state decoder `guess : S → X`, sample length
`m ≤ 2 ^ r`, and width `Fintype.card S ≤ 2 ^ (c * k' * ℓ')` achieves success probability at most
`4 * 2 ^ (-r)`.

In particular, setting `r := min (r' / 2) (min ((1 - γ) * k' / 2) ((1 - γ) * ℓ' / 2 - 1))`
recovers memory `Ω(k' * ℓ')` or `2 ^ Ω(r)` samples even when `k' ≫ ℓ'` or `k' ≫ r'`.
The size bound `2 ^ (2 * ℓ') < |X|` (stronger than `ℓ' ≤ log₂ |X|`) is inferred automatically
via `IsL2Extractor.two_pow_two_mul_lt_card`, and `γ < 1` follows from `2 * r ≤ (1 - γ) * k'`
whenever the bound is non-trivial (`2 < r`).

Model scope: learners are fixed-length `ReadOnceProgram`s that read all `m` samples, with no
early-halting leaves. A length-`≤ m`, width-`d` branching program in the sense of
[GargRazTal2018, Definition 2.3] embeds after carrying its early leaves forward to layer `m`, which
can raise the width to at most `(m + 1) * d`, that is, by at most `log₂ (m + 1)` bits of memory. -/
public theorem learningSuccProb_le_of_isL2Extractor {m : ℕ} {S A X : Type*}
    [Fintype S] [Fintype A] [Fintype X] [Nonempty A] [Nonempty X] [DecidableEq X]
    {M : A → X → Bool} {k' ℓ' r' c γ r : ℝ}
    (hExt : IsL2Extractor M k' ℓ' r')
    (hγ0 : 0 < γ) (hcγ : c < γ ^ 2)
    (hk' : 4 / (γ ^ 2 - c) ≤ k') (hℓ' : 4 / (γ ^ 2 - c) ≤ ℓ')
    (hr_r' : 2 * r ≤ r') (hr_k' : 2 * r ≤ (1 - γ) * k') (hr_ℓ' : 2 * r + 2 ≤ (1 - γ) * ℓ')
    (P : ReadOnceProgram m S (A × Bool)) (guess : S → X)
    (hm : (m : ℝ) ≤ (2 : ℝ) ^ r)
    (hS : (Fintype.card S : ℝ) ≤ (2 : ℝ) ^ (c * k' * ℓ')) :
    learningSuccProb P guess M ≤ 4 * (2 : ℝ) ^ (-r) := by
  by_cases hr2 : r ≤ 2
  · exact (learningSuccProb_le_one P guess M).trans (by real_log)
  have hr_gt2 : 2 < r := not_le.mp hr2
  have hgap_pos : 0 < γ ^ 2 - c := by linarith
  have hk'_pos : 0 < k' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hk'
  have hℓ'_pos : 0 < ℓ' := lt_of_lt_of_le (div_pos (by norm_num) hgap_pos) hℓ'
  have hγ1 : γ < 1 := by nlinarith
  have hc0 : 0 ≤ c := by
    by_contra hcneg
    have : Nonempty S := ⟨P.start⟩
    have hneg : c * k' * ℓ' < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (not_le.mp hcneg) hk'_pos) hℓ'_pos
    cast_linarith [Fintype.card_pos (α := S), show (2 : ℝ) ^ (c * k' * ℓ') < 1 by real_log]
  have hγk' : 4 < γ * k' := by nlinarith [(div_le_iff₀ hgap_pos).mp hk']
  have hγℓ' : 4 < γ * ℓ' := by nlinarith [(div_le_iff₀ hgap_pos).mp hℓ']
  set k : ℕ := Nat.floor (γ * k')
  have hk_le : (k : ℝ) ≤ γ * k' := Nat.floor_le (by linarith)
  have hk_gt : γ * k' - 1 < (k : ℝ) := Nat.sub_one_lt_floor (γ * k')
  have hk4 : 4 ≤ k := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hγk'.le)
  let cfg : WalkConfig m S A X := ⟨P, M, γ * ℓ', γ * ℓ' + 2 * r, r'⟩
  have hδ_le : cfg.δ ≤ 2 * (2 : ℝ) ^ (-(2 * r)) := by
    dsimp only [cfg, WalkConfig.δ]
    have h1 : (2 : ℝ) ^ (-(γ * ℓ' + 2 * r - γ * ℓ')) = (2 : ℝ) ^ (-(2 * r)) := by ring_nf
    linarith [Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith : -r' ≤ -(2 * r))]
  have hδ : cfg.δ ≤ 1 / 2 := by linarith [show (2 : ℝ) ^ (-(2 * r)) ≤ 1 / 16 by real_log]
  have hmaster := succProb_le_master cfg guess hExt
    (show 2 * (γ * ℓ' + 2 * r) + 3 ≤ 2 * ℓ' by linarith)
    (show 0 ≤ γ * ℓ' by linarith) (show 2 ≤ γ * ℓ' + 2 * r - γ * ℓ' by linarith) hδ
    (by omega : 1 ≤ k)
  set R := ((1 + (2 : ℝ) ^ (-r')) ^ k + (2 : ℝ) ^ ((k : ℝ) - k')) / (1 - cfg.δ) ^ (k - 1)
  have hRm : R ^ m ≤ (2 : ℝ) ^ (2 * (k : ℝ)) :=
    momentRatio_l2_pow_le_two_pow_two_mul (by omega) hr_gt2.le hr_r' (by nlinarith)
      cfg.δ_nonneg hδ_le hm
  have hT1 := sigVertTerm_l2_le hγ0 hγ1 hcγ hk' hℓ' hr_k' (by linarith) hk_gt hm hS
    (div_nonneg (by positivity) (pow_nonneg (by linarith) _)) hRm
  have hT2 : (m : ℝ) * (2 : ℝ) ^ (-(γ * ℓ' + 2 * r - γ * ℓ')) ≤ (2 : ℝ) ^ (-r) := by
    rw [show -(γ * ℓ' + 2 * r - γ * ℓ') = -(2 * r) by ring]
    exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans_eq (by real_log)
  have hT3 : (m : ℝ) * (2 : ℝ) ^ (-k') ≤ (2 : ℝ) ^ (-r) :=
    (mul_le_mul hm (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith : -k' ≤ -(2 * r)))
      (by positivity) (by positivity)).trans_eq (by real_log)
  have hT4 : (2 : ℝ) ^ (γ * ℓ' / 2) / Real.sqrt (Fintype.card X) ≤ (2 : ℝ) ^ (-r) := by
    have hsqrt : (2 : ℝ) ^ ℓ' ≤ Real.sqrt (Fintype.card X) :=
      Real.le_sqrt_of_sq_le ((by real_log : ((2 : ℝ) ^ ℓ') ^ 2 = (2 : ℝ) ^ (2 * ℓ')).le.trans
        (hExt.two_pow_two_mul_lt_card hk'_pos (by linarith)).le)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt).trans
      (by real_log [hr_ℓ', hℓ'_pos, hγ0])
  dsimp only [cfg] at hmaster
  linarith

end Cslib.BranchingPrograms.Learning
