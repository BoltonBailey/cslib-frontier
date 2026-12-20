/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, next to `Mathlib/Analysis/ODE/Autonomous.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Autonomous
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Autonomous scalar ODEs: monotone solutions converge to an equilibrium or diverge

Let `f : ℝ → ℝ` be globally Lipschitz and let `x` be a global solution of `ẋ = f x`
(`IsIntegralCurve x (fun _ => f)`). By uniqueness a solution that meets an equilibrium is
constant (`IsIntegralCurve.eq_const_of_eq_zero`), so a solution never crosses an equilibrium and
`f ∘ x` never changes sign. Hence:

* `Cslib.ForMathlib.IsIntegralCurve.lt_apply_of_lt`,
  `Cslib.ForMathlib.IsIntegralCurve.apply_lt_of_lt`: a solution that starts strictly above (below)
  an equilibrium stays strictly above (below) it, for all `t : ℝ`;
* `Cslib.ForMathlib.IsIntegralCurve.strictMono_of_pos`,
  `Cslib.ForMathlib.IsIntegralCurve.strictAnti_of_neg`: a solution is strictly increasing if `f`
  is positive at one of its points, strictly decreasing if negative;
  `Cslib.ForMathlib.IsIntegralCurve.monotone_or_antitone`: every solution is monotone;
* `Cslib.ForMathlib.IsIntegralCurve.tendsto_of_pos_of_eq_zero`,
  `Cslib.ForMathlib.IsIntegralCurve.tendsto_of_neg_of_eq_zero`: if `f > 0` on `[x t₀, e)` and
  `f e = 0`, the solution increases to `e`; symmetrically from above;
* `Cslib.ForMathlib.IsIntegralCurve.tendsto_trichotomy`: every solution converges to an
  equilibrium or tends to `+∞` or `-∞`;
* `Cslib.ForMathlib.IsIntegralCurve.exists_tendsto_of_mem_Icc`: a solution that starts between two
  equilibria converges to an equilibrium between them.
-/

public section

open Set Filter Topology

namespace Cslib.ForMathlib.IsIntegralCurve

variable {f : ℝ → ℝ} {x : ℝ → ℝ} {K : NNReal}

/-- If `x` solves `ẋ = f x`, then `-x` solves `ẏ = -f (-y)`. -/
private theorem neg_comp (hx : IsIntegralCurve x (fun _ => f)) :
    IsIntegralCurve (fun t => -x t) (fun _ y => -f (-y)) := fun t => by
  change HasDerivAt (fun t => -x t) (-f (- -x t)) t
  rw [neg_neg]
  exact (hx t).neg

/-- The reflected field `y ↦ -f (-y)` has the Lipschitz constant of `f`. -/
private theorem lipschitzWith_neg (hf : LipschitzWith K f) :
    LipschitzWith K (fun y => -f (-y)) :=
  LipschitzWith.of_dist_le_mul fun a b => by
    simpa only [dist_neg_neg] using hf.dist_le_mul (-a) (-b)

/-- A solution of `ẋ = f x` that does not start at the equilibrium `e` never meets it. -/
private theorem apply_ne_of_ne (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f))
    {e : ℝ} (he : f e = 0) {t₀ : ℝ} (h : x t₀ ≠ e) (t : ℝ) : x t ≠ e := fun h' =>
  h ((hx.eq_const_of_eq_zero hf (t₀ := t) (by rw [h']; exact he) t₀).trans h')

/-- A solution that starts strictly above an equilibrium stays strictly above it, at every time
(forward and backward). -/
theorem lt_apply_of_lt (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f)) {e : ℝ}
    (he : f e = 0) {t₀ : ℝ} (h : e < x t₀) (t : ℝ) : e < x t := by
  by_contra hle
  replace hle := not_lt.1 hle
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := t) (b := t₀) hx.continuous.continuousOn
    (mem_uIcc.2 (Or.inl ⟨hle, h.le⟩))
  exact apply_ne_of_ne hf hx he h.ne' s hs

/-- A solution that starts strictly below an equilibrium stays strictly below it, at every time
(forward and backward). -/
theorem apply_lt_of_lt (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f)) {e : ℝ}
    (he : f e = 0) {t₀ : ℝ} (h : x t₀ < e) (t : ℝ) : x t < e := by
  have := lt_apply_of_lt (lipschitzWith_neg hf) (neg_comp hx) (e := -e) (by simp [he]) (t₀ := t₀)
    (neg_lt_neg h) t
  linarith

/-- If `f` is positive at one point of a solution, it is positive at every point of it. -/
private theorem pos_of_pos (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f)) {t₀ : ℝ}
    (h : 0 < f (x t₀)) (t : ℝ) : 0 < f (x t) := by
  by_contra hle
  replace hle := not_lt.1 hle
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := t) (b := t₀)
    (hf.continuous.comp hx.continuous).continuousOn
    (mem_uIcc.2 (Or.inl ⟨hle, h.le⟩))
  replace hs : f (x s) = 0 := hs
  have hconst := hx.eq_const_of_eq_zero hf hs t₀
  rw [hconst, hs] at h
  exact lt_irrefl 0 h

/-- A solution along which `f` is positive somewhere is strictly increasing. -/
theorem strictMono_of_pos (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f))
    {t₀ : ℝ} (h : 0 < f (x t₀)) : StrictMono x :=
  strictMono_of_hasDerivAt_pos hx (pos_of_pos hf hx h)

/-- A solution along which `f` is negative somewhere is strictly decreasing. -/
theorem strictAnti_of_neg (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f))
    {t₀ : ℝ} (h : f (x t₀) < 0) : StrictAnti x := by
  have hpos := pos_of_pos (lipschitzWith_neg hf) (neg_comp hx) (t₀ := t₀) (by simpa using h)
  exact strictAnti_of_hasDerivAt_neg hx fun t => by simpa using hpos t

/-- Every solution is monotone: nondecreasing or nonincreasing. -/
theorem monotone_or_antitone (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f)) :
    Monotone x ∨ Antitone x := by
  rcases lt_trichotomy (f (x 0)) 0 with h | h | h
  · exact Or.inr (strictAnti_of_neg hf hx h).antitone
  · exact Or.inl fun a b _ => by rw [hx.eq_const_of_eq_zero hf h a, hx.eq_const_of_eq_zero hf h b]
  · exact Or.inl (strictMono_of_pos hf hx h).monotone

/-- **Convergence from below.** If `f > 0` on `[x t₀, e)` and `e` is an equilibrium, the
solution increases to `e`. -/
theorem tendsto_of_pos_of_eq_zero (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f))
    {t₀ e : ℝ} (hlt : x t₀ < e) (hpos : ∀ y ∈ Ico (x t₀) e, 0 < f y) (he : f e = 0) :
    Tendsto x atTop (𝓝 e) := by
  have hmono := (strictMono_of_pos hf hx (hpos _ ⟨le_rfl, hlt⟩)).monotone
  have hbdd : ∀ t, x t < e := apply_lt_of_lt hf hx he hlt
  have hB : BddAbove (range x) := ⟨e, by rintro _ ⟨t, rfl⟩; exact (hbdd t).le⟩
  have hL := tendsto_atTop_ciSup hmono hB
  have hfL := hx.apply_eq_zero_of_tendsto hf.continuous hL
  have h1 : x t₀ ≤ ⨆ t, x t := le_ciSup hB t₀
  have h2 : (⨆ t, x t) ≤ e := ciSup_le fun t => (hbdd t).le
  rcases h2.lt_or_eq with h2 | h2
  · exact absurd hfL (hpos _ ⟨h1, h2⟩).ne'
  · rwa [h2] at hL

/-- **Convergence from above.** If `f < 0` on `(e, x t₀]` and `e` is an equilibrium, the
solution decreases to `e`. -/
theorem tendsto_of_neg_of_eq_zero (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f))
    {t₀ e : ℝ} (hlt : e < x t₀) (hneg : ∀ y ∈ Ioc e (x t₀), f y < 0) (he : f e = 0) :
    Tendsto x atTop (𝓝 e) := by
  have h := tendsto_of_pos_of_eq_zero (lipschitzWith_neg hf) (neg_comp hx) (t₀ := t₀) (e := -e)
    (neg_lt_neg hlt) (fun y hy => by
      have := hneg (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
      linarith) (by simp [he])
  simpa using h.neg

/-- **Trichotomy.** A global solution of `ẋ = f x`, with `f` Lipschitz, either converges to an
equilibrium of `f` or tends to `+∞` or to `-∞`. -/
theorem tendsto_trichotomy (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f)) :
    (∃ e, f e = 0 ∧ Tendsto x atTop (𝓝 e)) ∨ Tendsto x atTop atTop ∨
      Tendsto x atTop atBot := by
  have he : ∀ e, Tendsto x atTop (𝓝 e) → f e = 0 := fun _ =>
    hx.apply_eq_zero_of_tendsto hf.continuous
  rcases monotone_or_antitone hf hx with hm | ha
  · rcases tendsto_atTop_of_monotone hm with hl | ⟨e, hl⟩
    · exact Or.inr (Or.inl hl)
    · exact Or.inl ⟨e, he e hl, hl⟩
  · rcases tendsto_atTop_of_antitone ha with hl | ⟨e, hl⟩
    · exact Or.inr (Or.inr hl)
    · exact Or.inl ⟨e, he e hl, hl⟩

/-- A solution that starts between two equilibria `a ≤ x t₀ ≤ b` converges to an equilibrium in
`[a, b]`. -/
theorem exists_tendsto_of_mem_Icc (hf : LipschitzWith K f) (hx : IsIntegralCurve x (fun _ => f))
    {a b t₀ : ℝ} (ha : f a = 0) (hb : f b = 0) (hab : x t₀ ∈ Icc a b) :
    ∃ e ∈ Icc a b, f e = 0 ∧ Tendsto x atTop (𝓝 e) := by
  have hmem : ∀ t, x t ∈ Icc a b := fun t => by
    constructor
    · rcases hab.1.lt_or_eq with h | h
      · exact (lt_apply_of_lt hf hx ha h t).le
      · rw [hx.eq_const_of_eq_zero hf (t₀ := t₀) (by rw [← h]; exact ha) t, ← h]
    · rcases hab.2.lt_or_eq with h | h
      · exact (apply_lt_of_lt hf hx hb h t).le
      · rw [hx.eq_const_of_eq_zero hf (t₀ := t₀) (by rw [h]; exact hb) t, h]
  rcases tendsto_trichotomy hf hx with ⟨e, he, hl⟩ | hl | hl
  · exact ⟨e, ⟨ge_of_tendsto hl (Eventually.of_forall fun t => (hmem t).1),
      le_of_tendsto hl (Eventually.of_forall fun t => (hmem t).2)⟩, he, hl⟩
  · obtain ⟨t, ht⟩ := (hl.eventually_gt_atTop b).exists
    exact absurd (hmem t).2 (not_le.2 ht)
  · obtain ⟨t, ht⟩ := (hl.eventually_lt_atBot a).exists
    exact absurd (hmem t).1 (not_le.2 ht)

end Cslib.ForMathlib.IsIntegralCurve
