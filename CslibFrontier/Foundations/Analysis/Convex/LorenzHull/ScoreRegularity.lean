/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Convex.LorenzHull.Basic

/-!
# Potential-Descent Score-Regularity Core

General quadratic potential-descent grid-score regularity building block motivated by Steinberger
and Zhang ([SteinbergerZhang2026], Section 8, Lemma 6, pp. 6–7): starting from the constant zero
score on `{0, 1/m, …, 1}`, iterating saturated `±1/m` updates along violating tests or score
thresholds terminates in strictly fewer than `m ^ 2` steps and yields a pushforward Lorenz hull
dominating every test's acceptance pair (and their convex hull) within `errBox (4 / m)`.

## Main definitions

* `Cslib.Analysis.Convex.LorenzHull.condLik`: conditional likelihood `Q / (P + Q)`.
* `Cslib.Analysis.Convex.LorenzHull.ScoreUpdateStep`, `applyScoreStep`, `evalScoreTrace`,
  `gridScore`, `ScoreTraceUses`: integer-grid score update traces on `Fin (m + 1)`.

## Main results

* `Cslib.Analysis.Convex.LorenzHull.exists_regular_grid_score_hull`: quadratic potential-descent
  score regularity and `errBox (4 / m)` pushforward hull domination (Section 8, Lemma 6, pp. 6–7).

## References

* [J. Steinberger and Z. Zhang, *Products of Distinguisher Hulls*][SteinbergerZhang2026],
  arXiv:2611.26169v2 [cs.CC], 22 November 2026, Section 8, Lemma 6, pp. 6–7.
-/

public section

open scoped BigOperators Pointwise
open Cslib.Probability

namespace Cslib.Analysis.Convex.LorenzHull

private noncomputable abbrev halfMix {α : Type*} [Fintype α] (P Q : FinDist ℝ α) : FinDist ℝ α :=
  P.mix Q (1 / 2) (by norm_num) (by norm_num)

/-- Conditional likelihood `ρ(x) = Q(x) / (P(x) + Q(x))` on the support of `P + Q`, and `0`
elsewhere ([SteinbergerZhang2026], Section 8, p. 6). -/
@[expose] noncomputable def condLik {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) : ℝ :=
  if P.pmf x + Q.pmf x = 0 then 0 else Q.pmf x / (P.pmf x + Q.pmf x)

private theorem condLik_mem_Icc {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) :
    0 ≤ condLik P Q x ∧ condLik P Q x ≤ 1 := by
  unfold condLik
  split_ifs with h0
  · exact ⟨le_rfl, zero_le_one⟩
  · have hpos : 0 < P.pmf x + Q.pmf x :=
      lt_of_le_of_ne (add_nonneg (P.nonneg x) (Q.nonneg x)) (Ne.symm h0)
    exact ⟨div_nonneg (Q.nonneg x) hpos.le, (div_le_one hpos).mpr (by linarith [P.nonneg x])⟩

private theorem two_mul_mix_mul_condLik {α : Type*} [Fintype α] (P Q : FinDist ℝ α) (x : α) :
    2 * (halfMix P Q).pmf x * condLik P Q x = Q.pmf x := by
  simp only [halfMix, FinDist.mix_pmf, condLik]
  split_ifs with h0
  · have hQ : Q.pmf x = 0 := by linarith [P.nonneg x, Q.nonneg x]
    rw [hQ, mul_zero]
  · have h2 : 2 * ((1 / 2 : ℝ) * P.pmf x + (1 - 1 / 2) * Q.pmf x) = P.pmf x + Q.pmf x := by ring
    rw [h2, mul_div_cancel₀ _ h0]

private theorem expect_snd_eq_two_mul_mix {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (g : α → ℝ) :
    Q.expect g = 2 * (halfMix P Q).expect (fun x => condLik P Q x * g x) := by
  simp only [FinDist.expect, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← mul_assoc, ← mul_assoc, two_mul_mix_mul_condLik]

private theorem expect_fst_eq_two_mul_mix {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (g : α → ℝ) :
    P.expect g = 2 * (halfMix P Q).expect (fun x => (1 - condLik P Q x) * g x) := by
  have hsub : (halfMix P Q).expect (fun x => (1 - condLik P Q x) * g x) =
      (halfMix P Q).expect g - (halfMix P Q).expect (fun x => condLik P Q x * g x) := by
    rw [← (halfMix P Q).expect_sub]
    exact (halfMix P Q).expect_congr fun x => by ring
  have hmix : (halfMix P Q).expect g = (1 / 2) * P.expect g + (1 - 1 / 2) * Q.expect g :=
    FinDist.expect_mix P Q (1 / 2) (by norm_num) (by norm_num) g
  have hQ := expect_snd_eq_two_mul_mix P Q g
  linarith

/-- One score-update step in the grid-score potential-descent construction
([SteinbergerZhang2026], Section 8, Lemma 6, pp. 6–7). -/
inductive ScoreUpdateStep (α : Type*) (m : ℕ) where
  /-- Signed step along a base Boolean test `f`. -/
  | base (f : α → Bool) (inc : Bool)
  /-- Signed step along a score threshold (`ge = true` tests `thr ≤ k`, `false` tests `k < thr`). -/
  | threshold (thr : Fin (m + 1)) (ge : Bool) (inc : Bool)

/-- Indicator Boolean test induced by one `ScoreUpdateStep` on the current integer score `k`. -/
@[expose] def ScoreUpdateStep.test {α : Type*} {m : ℕ} (k : α → Fin (m + 1)) :
    ScoreUpdateStep α m → α → Bool
  | .base f _ => f
  | .threshold thr ge _ =>
      fun x => if ge then decide (thr.val ≤ (k x).val) else decide ((k x).val < thr.val)

/-- Sign flag (`true` for `+1/m`, `false` for `-1/m`) of a `ScoreUpdateStep`. -/
@[expose] def ScoreUpdateStep.inc {α : Type*} {m : ℕ} : ScoreUpdateStep α m → Bool
  | .base _ inc => inc
  | .threshold _ _ inc => inc

/-- Apply one saturated integer score update step on `Fin (m + 1)`. -/
@[expose] def applyScoreStep {α : Type*} (m : ℕ) (k : α → Fin (m + 1))
    (step : ScoreUpdateStep α m) (x : α) : Fin (m + 1) :=
  if step.test k x then
    if step.inc then
      ⟨min m ((k x).val + 1), Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    else
      ⟨(k x).val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) (k x).isLt⟩
  else k x

/-- Evaluate a list of score update steps starting from the constant `0` score. -/
@[expose] def evalScoreTrace {α : Type*} (m : ℕ) (steps : List (ScoreUpdateStep α m)) :
    α → Fin (m + 1) :=
  steps.foldl (applyScoreStep m) (fun _ => ⟨0, Nat.zero_lt_succ m⟩)

/-- Real grid score `(k x : ℝ) / m ∈ {0, 1/m, …, 1}` induced by `k : α → Fin (m + 1)`. -/
@[expose] noncomputable def gridScore {α : Type*} (m : ℕ) (k : α → Fin (m + 1)) (x : α) : ℝ :=
  ((k x).val : ℝ) / (m : ℝ)

/-- Predicate asserting every `.base f _` step in a trace belongs to `ℱ`. -/
@[expose] def ScoreTraceUses {α : Type*} {m : ℕ} (ℱ : Finset (α → Bool))
    (steps : List (ScoreUpdateStep α m)) : Prop :=
  ∀ step ∈ steps, match step with
    | .base f _ => f ∈ ℱ
    | .threshold _ _ _ => True

private noncomputable def scorePotential {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (p : α → ℝ) : ℝ :=
  (halfMix P Q).expect fun x => (condLik P Q x - p x) ^ 2

private def IsRegularGridScore {α : Type*} [Fintype α] (P Q : FinDist ℝ α)
    (ℱ : Finset (α → Bool)) {m : ℕ} (k : α → Fin (m + 1)) : Prop :=
  ∀ step : ScoreUpdateStep α m, ScoreTraceUses ℱ [step] →
    |(halfMix P Q).expect (fun x =>
      (condLik P Q x - gridScore m k x) * (if step.test k x then 1 else 0))| ≤ 1 / (m : ℝ)

private theorem gridScore_applyScoreStep {α : Type*} {m : ℕ} (hm : 1 ≤ m)
    (k : α → Fin (m + 1)) (step : ScoreUpdateStep α m) (x : α) :
    gridScore m (applyScoreStep m k step) x =
      max 0 (min 1 (gridScore m k x +
        (if step.inc then (1 : ℝ) else -1) * (1 / (m : ℝ)) *
          (if step.test k x then (1 : ℝ) else 0))) := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hbd : ∀ n : ℕ, n ≤ m → max 0 (min 1 ((n : ℝ) / m)) = (n : ℝ) / m := fun n hn => by
    rw [min_eq_right ((div_le_one hmpos).mpr (by exact_mod_cast hn)),
      max_eq_right (div_nonneg (Nat.cast_nonneg _) hmpos.le)]
  dsimp only [gridScore, applyScoreStep]
  cases step.test k x <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, mul_one]
  · exact (hbd _ (Nat.le_of_lt_succ (k x).isLt)).symm
  · cases step.inc <;> simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    · rcases Nat.eq_zero_or_pos (k x).val with h0 | h0
      · simp [h0]
      · rw [← hbd _ (by omega), Nat.cast_sub h0, Nat.cast_one, sub_div, neg_one_mul,
          ← sub_eq_add_neg]
    · rcases lt_or_eq_of_le (Nat.le_of_lt_succ (k x).isLt) with hlt | htop
      · rw [Nat.min_eq_right hlt, ← hbd _ hlt, Nat.cast_succ, add_div]
      · simp [htop, div_self hmpos.ne']

private theorem sq_sub_clip_le {r y : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (r - max 0 (min 1 y)) ^ 2 ≤ (r - y) ^ 2 := by
  rcases le_total y 0 with hy0 | hy0
  · rw [min_eq_right (hy0.trans zero_le_one), max_eq_left hy0]; nlinarith
  · rcases le_total 1 y with hy1 | hy1
    · rw [min_eq_left hy1, max_eq_right zero_le_one]; nlinarith
    · rw [min_eq_right hy1, max_eq_right hy0]

private theorem scorePotential_applyScoreStep_lt {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) {m : ℕ} (hm : 1 ≤ m) (k : α → Fin (m + 1))
    (step : ScoreUpdateStep α m)
    (hviol : 1 / (m : ℝ) <
      (if step.inc then (1 : ℝ) else -1) *
        (halfMix P Q).expect fun x =>
          (condLik P Q x - gridScore m k x) * (if step.test k x then (1 : ℝ) else 0)) :
    scorePotential P Q (gridScore m (applyScoreStep m k step)) <
      scorePotential P Q (gridScore m k) - 1 / (m : ℝ) ^ 2 := by
  set σ : ℝ := if step.inc then (1 : ℝ) else -1
  set ε : ℝ := 1 / (m : ℝ)
  have hε0 : 0 < ε := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  let g : α → ℝ := fun x => if step.test k x then 1 else 0
  have hclip : scorePotential P Q (gridScore m (applyScoreStep m k step)) ≤
      (halfMix P Q).expect fun x => (condLik P Q x - (gridScore m k x + σ * ε * g x)) ^ 2 :=
    (halfMix P Q).expect_mono fun x => gridScore_applyScoreStep hm k step x ▸
      sq_sub_clip_le (condLik_mem_Icc P Q x).1 (condLik_mem_Icc P Q x).2
  have hσ2 : σ ^ 2 = 1 := by cases step.inc <;> simp [σ]
  have hexp :
      (halfMix P Q).expect (fun x => (condLik P Q x - (gridScore m k x + σ * ε * g x)) ^ 2) =
      scorePotential P Q (gridScore m k) -
      2 * ε * (σ * (halfMix P Q).expect (fun x => (condLik P Q x - gridScore m k x) * g x)) +
      ε ^ 2 * (halfMix P Q).expect (fun x => g x ^ 2) := by
    rw [(halfMix P Q).expect_congr fun x =>
        show (condLik P Q x - (gridScore m k x + σ * ε * g x)) ^ 2 =
          (condLik P Q x - gridScore m k x) ^ 2 -
          2 * ε * σ * ((condLik P Q x - gridScore m k x) * g x) + ε ^ 2 * g x ^ 2 by
          linear_combination ε ^ 2 * g x ^ 2 * hσ2,
      (halfMix P Q).expect_add, (halfMix P Q).expect_sub,
      (halfMix P Q).expect_const_mul, (halfMix P Q).expect_const_mul, scorePotential]
    ring
  have hg_le : (halfMix P Q).expect (fun x => g x ^ 2) ≤ 1 :=
    ((halfMix P Q).expect_mono fun x => by dsimp only [g]; cases step.test k x <;> norm_num).trans
      ((halfMix P Q).expect_const 1).le
  nlinarith [sq_nonneg ε, show ε ^ 2 = 1 / (m : ℝ) ^ 2 by simp [ε]]

private theorem exists_violating_scoreStep {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) (ℱ : Finset (α → Bool)) {m : ℕ} (k : α → Fin (m + 1))
    (hnot : ¬IsRegularGridScore P Q ℱ k) :
    ∃ step : ScoreUpdateStep α m, ScoreTraceUses ℱ [step] ∧
      1 / (m : ℝ) < (if step.inc then (1 : ℝ) else -1) *
        (halfMix P Q).expect fun x =>
          (condLik P Q x - gridScore m k x) * (if step.test k x then (1 : ℝ) else 0) := by
  obtain ⟨step, huses, hviol⟩ : ∃ step, ScoreTraceUses ℱ [step] ∧ 1 / (m : ℝ) <
      |(halfMix P Q).expect fun x =>
        (condLik P Q x - gridScore m k x) * (if step.test k x then 1 else 0)| := by
    simpa only [IsRegularGridScore, not_forall, exists_prop, not_le] using hnot
  let val := (halfMix P Q).expect fun x =>
    (condLik P Q x - gridScore m k x) * (if step.test k x then (1 : ℝ) else 0)
  let step' : ScoreUpdateStep α m := match step with
    | .base f _ => .base f (decide (0 ≤ val))
    | .threshold thr ge _ => .threshold thr ge (decide (0 ≤ val))
  refine ⟨step', fun s hs => (List.mem_singleton.mp hs).symm ▸ (by
      have := huses step (List.mem_singleton_self _); cases step <;> exact this), ?_⟩
  rw [show step'.inc = decide (0 ≤ val) by cases step <;> rfl,
    show step'.test k = step.test k by cases step <;> rfl]
  have habs : |val| = (if decide (0 ≤ val) then (1 : ℝ) else -1) * val := by
    by_cases h : 0 ≤ val
    · simp [h, abs_of_nonneg h]
    · simp [h, abs_of_neg (lt_of_not_ge h)]
  exact habs ▸ hviol

private theorem exists_regular_grid_score_trace {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) (ℱ : Finset (α → Bool)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ steps : List (ScoreUpdateStep α m),
      steps.length < m ^ 2 ∧ ScoreTraceUses ℱ steps ∧
      IsRegularGridScore P Q ℱ (evalScoreTrace m steps) := by
  classical
  have hm2 : 1 ≤ m ^ 2 := by nlinarith
  have hm2pos : (0 : ℝ) < (m : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (by omega))
  by_cases h0 : IsRegularGridScore P Q ℱ (evalScoreTrace m [])
  · exact ⟨[], hm2, (fun _ h => nomatch h), h0⟩
  suffices hloop : ∀ fuel (steps : List (ScoreUpdateStep α m)),
      steps.length + fuel = m ^ 2 → ScoreTraceUses ℱ steps →
      scorePotential P Q (gridScore m (evalScoreTrace m steps)) +
        (steps.length : ℝ) / (m : ℝ) ^ 2 < 1 →
      ∃ steps' : List (ScoreUpdateStep α m),
        steps'.length < m ^ 2 ∧ ScoreTraceUses ℱ steps' ∧
        IsRegularGridScore P Q ℱ (evalScoreTrace m steps') by
    obtain ⟨step₀, hs₀, hv₀⟩ := exists_violating_scoreStep P Q ℱ (evalScoreTrace m []) h0
    have hpot0 : scorePotential P Q (gridScore m (evalScoreTrace m [])) ≤ 1 :=
      ((halfMix P Q).expect_mono fun x => by
        have hr := condLik_mem_Icc P Q x
        simp only [gridScore, evalScoreTrace, List.foldl_nil, Nat.cast_zero, zero_div, sub_zero]
        nlinarith).trans ((halfMix P Q).expect_const 1).le
    have hdrop₀ := scorePotential_applyScoreStep_lt P Q hm (evalScoreTrace m []) step₀ hv₀
    refine hloop (m ^ 2 - 1) [step₀] (by simp; omega) hs₀ ?_
    rw [show evalScoreTrace m [step₀] = applyScoreStep m (evalScoreTrace m []) step₀ by
      simp [evalScoreTrace]]
    simp only [List.length_singleton, Nat.cast_one]
    linarith
  intro fuel
  induction fuel with
  | zero =>
    intro steps hlen _ hlt
    have hlenR : (steps.length : ℝ) / (m : ℝ) ^ 2 = 1 := by
      rw [show steps.length = m ^ 2 by omega, Nat.cast_pow, div_self hm2pos.ne']
    have hpot0 : 0 ≤ scorePotential P Q (gridScore m (evalScoreTrace m steps)) :=
      (halfMix P Q).expect_nonneg fun _ => sq_nonneg _
    linarith
  | succ fuel ih =>
    intro steps hlen huses hlt
    by_cases hok : IsRegularGridScore P Q ℱ (evalScoreTrace m steps)
    · exact ⟨steps, by omega, huses, hok⟩
    · obtain ⟨step, hstep_uses, hstep_viol⟩ :=
        exists_violating_scoreStep P Q ℱ (evalScoreTrace m steps) hok
      have heval1 : evalScoreTrace m (steps ++ [step]) =
          applyScoreStep m (evalScoreTrace m steps) step := by simp [evalScoreTrace]
      have hdrop := heval1 ▸ scorePotential_applyScoreStep_lt P Q hm _ step hstep_viol
      refine ih (steps ++ [step]) (by simp; omega)
        (fun s hs => (List.mem_append.mp hs).elim (huses s) (hstep_uses s)) ?_
      simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one, add_div]
      linarith

/-- Unified mixed-sign quadrant support bound for a regular grid score: `ge = true` handles the
direction `(-a, b)` via upper score thresholds `thr ≤ k`, and `ge = false` handles `(a, -b)` via
lower score thresholds `k < thr`. -/
private theorem regular_score_quadrant_dot_le {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) {m : ℕ} (hm : 1 ≤ m) (k : α → Fin (m + 1)) (f : α → Bool)
    {a b : ℝ} (hb : 0 ≤ b) (hab : a + b = 1) (ge : Bool)
    (hcorrF : |(halfMix P Q).expect (fun x =>
      (condLik P Q x - gridScore m k x) * (if f x then 1 else 0))| ≤ 1 / (m : ℝ))
    (hcorrT : ∀ thr : Fin (m + 1), |(halfMix P Q).expect (fun x =>
      (condLik P Q x - gridScore m k x) *
        (if (if ge then decide (thr.val ≤ (k x).val) else decide ((k x).val < thr.val)) then 1
          else 0))| ≤ 1 / (m : ℝ)) :
    let u : ℝ × ℝ := if ge then (-a, b) else (a, -b)
    dot2 u (P.probBool f, Q.probBool f) ≤
      (distLorenzPolygon (P.map k) (Q.map k)).supportFn u + 4 / (m : ℝ) := by
  intro u
  set p := gridScore m k
  set L := distLorenzPolygon (P.map k) (Q.map k)
  set σ : ℝ := if ge then 1 else -1
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let thr : Fin (m + 1) := ⟨⌈(m : ℝ) * a⌉₊, Nat.lt_succ_of_le (Nat.ceil_le.mpr (by nlinarith))⟩
  have hthr_iff : ∀ x, a ≤ p x ↔ thr.val ≤ (k x).val := fun x => by
    simp only [p, gridScore, thr, le_div_iff₀ hmpos, mul_comm a (m : ℝ)]
    exact ⟨fun h => Nat.ceil_le.mpr h, fun h => (Nat.le_ceil _).trans (by exact_mod_cast h)⟩
  have hdot_pair : ∀ h : α → ℝ,
      dot2 u (P.expect h, Q.expect h) =
        2 * (halfMix P Q).expect fun x => σ * (condLik P Q x - a) * h x := fun h => by
    simp only [dot2_def]
    rw [expect_fst_eq_two_mul_mix P Q, expect_snd_eq_two_mul_mix P Q]
    have hlin : (halfMix P Q).expect (fun x =>
        u.1 * ((1 - condLik P Q x) * h x) + u.2 * (condLik P Q x * h x)) =
        (halfMix P Q).expect (fun x => σ * (condLik P Q x - a) * h x) :=
      (halfMix P Q).expect_congr fun x => by
        cases ge <;> simp only [u, σ, Bool.false_eq_true, ↓reduceIte]
        · linear_combination -(condLik P Q x * h x) * hab
        · linear_combination (condLik P Q x * h x) * hab
    rw [(halfMix P Q).expect_add, (halfMix P Q).expect_const_mul,
      (halfMix P Q).expect_const_mul] at hlin
    linarith
  have hlhs : dot2 u (P.probBool f, Q.probBool f) =
      2 * (halfMix P Q).expect fun x => σ * (condLik P Q x - a) * (if f x then 1 else 0) := by
    rw [P.probBool_eq_expect_ite, Q.probBool_eq_expect_ite]; exact hdot_pair _
  let g : Fin (m + 1) → ℝ := fun j =>
    if (if ge then decide (thr.val ≤ j.val) else decide (j.val < thr.val)) then 1 else 0
  have hg_mem : (P.expect (fun x => g (k x)), Q.expect (fun x => g (k x))) ∈ L.hull := by
    rw [← P.expect_map k g, ← Q.expect_map k g]
    exact expect_pair_mem_distLorenzPolygon (P.map k) (Q.map k) fun j => by
      dsimp only [g]; split_ifs <;> norm_num
  have hg_dot : dot2 u (P.expect (fun x => g (k x)), Q.expect (fun x => g (k x))) =
      2 * (halfMix P Q).expect (fun x => max 0 (σ * (p x - a))) +
      2 * σ * (halfMix P Q).expect (fun x => (condLik P Q x - p x) * g (k x)) := by
    rw [hdot_pair (fun x => g (k x))]
    have hpt : ∀ x, σ * (condLik P Q x - a) * g (k x) =
        max 0 (σ * (p x - a)) + σ * ((condLik P Q x - p x) * g (k x)) := fun x => by
      cases ge <;> dsimp only [g, σ]
      · by_cases hx : (k x).val < thr.val
        · have hpa : p x < a := lt_of_not_ge fun h => (not_le_of_gt hx) ((hthr_iff x).mp h)
          simp only [Bool.false_eq_true, ↓reduceIte, hx, decide_true, mul_one,
            max_eq_right (by linarith : (0 : ℝ) ≤ -1 * (p x - a))]; ring
        · have hpa : a ≤ p x := (hthr_iff x).mpr (not_lt.mp hx)
          simp only [Bool.false_eq_true, ↓reduceIte, hx, decide_false, mul_zero, add_zero,
            max_eq_left (by linarith : (-1 : ℝ) * (p x - a) ≤ 0)]
      · by_cases hx : thr.val ≤ (k x).val
        · have hpa : a ≤ p x := (hthr_iff x).mpr hx
          simp only [↓reduceIte, hx, decide_true, one_mul, mul_one,
            max_eq_right (sub_nonneg.mpr hpa)]; ring
        · have hpa : p x < a := lt_of_not_ge fun h => hx ((hthr_iff x).mp h)
          simp only [↓reduceIte, hx, decide_false, Bool.false_eq_true, one_mul, mul_zero,
            add_zero, max_eq_left (sub_nonpos.mpr hpa.le)]
    rw [(halfMix P Q).expect_congr hpt, (halfMix P Q).expect_add, (halfMix P Q).expect_const_mul]
    ring
  have hup : (halfMix P Q).expect (fun x => σ * (condLik P Q x - a) * (if f x then 1 else 0)) ≤
      (halfMix P Q).expect (fun x => max 0 (σ * (p x - a))) + 1 / (m : ℝ) := by
    have hsplit : (halfMix P Q).expect (fun x => σ * (condLik P Q x - a) * (if f x then 1 else 0)) =
        (halfMix P Q).expect (fun x => σ * (p x - a) * (if f x then 1 else 0)) +
        σ * (halfMix P Q).expect (fun x => (condLik P Q x - p x) * (if f x then 1 else 0)) := by
      rw [← (halfMix P Q).expect_const_mul, ← (halfMix P Q).expect_add]
      exact (halfMix P Q).expect_congr fun x => by ring
    have hle_max : (halfMix P Q).expect (fun x => σ * (p x - a) * (if f x then 1 else 0)) ≤
        (halfMix P Q).expect (fun x => max 0 (σ * (p x - a))) :=
      (halfMix P Q).expect_mono fun x => by
        cases f x <;> simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one, le_max_left,
          le_max_right]
    have hcf := abs_le.mp hcorrF
    cases ge <;> simp only [σ, Bool.false_eq_true, ↓reduceIte] at hsplit hle_max ⊢ <;> linarith
  have hct := abs_le.mp (hcorrT thr)
  have hsup := L.dot2_le_supportFn hg_mem u
  have h4m : 4 / (m : ℝ) = 4 * (1 / (m : ℝ)) := by ring
  dsimp only [g] at hg_dot hsup
  cases ge <;> simp only [σ, Bool.false_eq_true, ↓reduceIte] at hlhs hg_dot hup hct hsup ⊢ <;>
    linarith

/-- Potential-descent score-regularity building block ([SteinbergerZhang2026], Section 8, Lemma 6,
pp. 6–7): given finite distributions `P, Q`, a finite test family `ℱ`, and `m ≥ 1`, there exists an
explicit score-update trace `steps` of length strictly less than `m ^ 2` (using only base tests
from `ℱ` and score thresholds) whose integer grid score `k : α → Fin (m + 1)` has residual
correlation at most `1 / m` against all `f ∈ ℱ` and all score thresholds under the equal-weight
mixture `P.mix Q (1 / 2) _ _`, and whose pushforward Lorenz hull `LH(k_* P, k_* Q)` dominates the
acceptance pairs (and convex hull) of `ℱ` within `errBox (4 / m)`. Including lower-threshold
(`ge = false`, `k < thr`) steps alongside upper-threshold steps permits arbitrary finite `ℱ`
without assuming complement closure. -/
theorem exists_regular_grid_score_hull {α : Type*} [Fintype α]
    (P Q : FinDist ℝ α) (ℱ : Finset (α → Bool)) {m : ℕ} (hm : 1 ≤ m) :
    ∃ steps : List (ScoreUpdateStep α m),
      steps.length < m ^ 2 ∧
      ScoreTraceUses ℱ steps ∧
      let k := evalScoreTrace m steps
      let p := gridScore m k
      let μ := P.mix Q (1 / 2) (by norm_num) (by norm_num)
      let L := distLorenzPolygon (P.map k) (Q.map k)
      (∀ f ∈ ℱ,
        |μ.expect (fun x => (condLik P Q x - p x) * (if f x then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
      (∀ thr : Fin (m + 1),
        |μ.expect (fun x =>
            (condLik P Q x - p x) * (if thr.val ≤ (k x).val then 1 else 0))| ≤ 1 / (m : ℝ)) ∧
      (∀ f ∈ ℱ, (P.probBool f, Q.probBool f) ∈ L.hull + errBox (4 / (m : ℝ))) ∧
      convexHull ℝ ((fun f => (P.probBool f, Q.probBool f)) '' (ℱ : Set (α → Bool))) ⊆
        L.hull + errBox (4 / (m : ℝ)) := by
  obtain ⟨steps, hlen, huses, hreg⟩ := exists_regular_grid_score_trace P Q ℱ hm
  set k := evalScoreTrace m steps
  set L := distLorenzPolygon (P.map k) (Q.map k)
  have hcorrF : ∀ f ∈ ℱ, |(halfMix P Q).expect
      (fun x => (condLik P Q x - gridScore m k x) * (if f x then 1 else 0))| ≤ 1 / (m : ℝ) :=
    fun f hf => hreg (.base f true) fun _ hs => (List.mem_singleton.mp hs).symm ▸ hf
  have hcorrT : ∀ (ge : Bool) (thr : Fin (m + 1)), |(halfMix P Q).expect (fun x =>
      (condLik P Q x - gridScore m k x) *
        (if (if ge then decide (thr.val ≤ (k x).val) else decide ((k x).val < thr.val)) then 1
          else 0))| ≤ 1 / (m : ℝ) := fun ge thr =>
    hreg (.threshold thr ge true) fun _ hs => (List.mem_singleton.mp hs).symm ▸ trivial
  have hmem_each : ∀ f ∈ ℱ, (P.probBool f, Q.probBool f) ∈ L.hull + errBox (4 / (m : ℝ)) :=
    fun f hf => L.mem_hull_add_errBox_of_unit_quadrants (by positivity) fun a b _ hb hab =>
      ⟨regular_score_quadrant_dot_le P Q hm k f hb hab true (hcorrF f hf) (hcorrT true),
       regular_score_quadrant_dot_le P Q hm k f hb hab false (hcorrF f hf) (hcorrT false)⟩
  refine ⟨steps, hlen, huses, hcorrF, fun thr => by
      simpa only [↓reduceIte, decide_eq_true_eq] using hcorrT true thr, hmem_each,
    convexHull_min (by rintro _ ⟨f, hf, rfl⟩; exact hmem_each f hf)
      (L.convex_hull.add (convex_errBox (4 / (m : ℝ))))⟩

private example :
    let coinP : FinDist ℝ Bool :=
      { pmf := fun b => if b then 1 / 4 else 3 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let coinQ : FinDist ℝ Bool :=
      { pmf := fun b => if b then 3 / 4 else 1 / 4
        nonneg := fun b => by cases b <;> norm_num
        sum_eq_one := by rw [Fintype.sum_bool]; norm_num }
    let ℱ : Finset (Bool → Bool) := {fun b => b, fun b => !b}
    ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∉ LorenzPolygon.one.hull + errBox (1 / 5) ∧
    ∃ steps : List (ScoreUpdateStep Bool 20),
      steps.length < 400 ∧ ScoreTraceUses ℱ steps ∧
      let k := evalScoreTrace 20 steps
      let L := distLorenzPolygon (coinP.map k) (coinQ.map k)
      ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∈ L.hull + errBox (1 / 5) ∧
      ((3 / 4 : ℝ), (1 / 4 : ℝ)) ∈ L.hull + errBox (1 / 5) ∧
      convexHull ℝ ((fun f => (coinP.probBool f, coinQ.probBool f)) '' (ℱ : Set (Bool → Bool))) ⊆
        L.hull + errBox (1 / 5) := by
  intro coinP coinQ ℱ
  have hnot_diag : ((1 / 4 : ℝ), (3 / 4 : ℝ)) ∉ LorenzPolygon.one.hull + errBox (1 / 5) := by
    rintro ⟨p, ⟨c, _, rfl⟩, e, he, hsum⟩
    have he1 := abs_le.mp he.1
    have he2 := abs_le.mp he.2
    change (∑ i : Fin 1, c i • ([(1, 1)] : List (ℝ × ℝ))[i]) + e = (1 / 4, 3 / 4) at hsum
    have hfst := congrArg Prod.fst hsum
    have hsnd := congrArg Prod.snd hsum
    simp only [Fin.sum_univ_one, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Fin.getElem_fin, Fin.val_zero, List.getElem_cons_zero, mul_one] at hfst hsnd
    linarith
  obtain ⟨steps, hlen, huses, _, _, hmem, hconv⟩ :=
    exists_regular_grid_score_hull coinP coinQ ℱ (by omega : 1 ≤ 20)
  rw [show (4 : ℝ) / ((20 : ℕ) : ℝ) = 1 / 5 by norm_num] at hmem hconv
  have h1 := hmem _ (Finset.mem_insert_self _ _)
  have h2 := hmem _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  rw [show coinP.probBool (fun b => b) = 1 / 4 by simp [FinDist.probBool, coinP],
    show coinQ.probBool (fun b => b) = 3 / 4 by simp [FinDist.probBool, coinQ]] at h1
  rw [show coinP.probBool (fun b => !b) = 3 / 4 by simp [FinDist.probBool, coinP],
    show coinQ.probBool (fun b => !b) = 1 / 4 by simp [FinDist.probBool, coinQ]] at h2
  exact ⟨hnot_diag, steps, by omega, huses, h1, h2, hconv⟩

end Cslib.Analysis.Convex.LorenzHull
