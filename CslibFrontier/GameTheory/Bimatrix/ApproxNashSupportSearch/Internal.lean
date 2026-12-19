/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Internal shared helpers for approximate bimatrix Nash support search

Private-import cross-submodule lemmas shared across `ZeroSumMixing`, `RationalSolver`,
`Tightness`, and `PolyTime`.
-/

public section

namespace Cslib.GameTheory.BimatrixGame.Internal

open Finset Matrix

/-- Scalar validity predicate for a Bosse–Byrka–Markakis mixing schedule `αFn` at target `ε`. -/
@[expose] def ValidSchedule (ε : ℝ) (αFn : ℝ → ℝ) : Prop :=
  ∀ {g₁ : ℝ}, ε < g₁ → g₁ ≤ 1 →
    αFn g₁ ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - αFn g₁) * g₁ ≤ ε ∧ 0 < 1 + αFn g₁ - g₁ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) ((1 - αFn g₁) * g₁),
        (t + αFn g₁ * (1 - g₁)) * (1 - t) ≤ ε * (1 + αFn g₁ - g₁)

/-- Rational bracket `(244 / 100, 200 / 81)` containing `√6`. -/
theorem sqrt6_bounds : (244 / 100 : ℝ) < Real.sqrt 6 ∧ Real.sqrt 6 < 200 / 81 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by norm_num), (Real.sqrt_lt' (by norm_num)).2 (by norm_num)⟩

/-- Rationalized inverses `1 / √6 = √6 / 6` and `1 / (3 * √6) = √6 / 18`. -/
theorem inv_sqrt6_eq :
    1 / Real.sqrt 6 = Real.sqrt 6 / 6 ∧ 1 / (3 * Real.sqrt 6) = Real.sqrt 6 / 18 := by
  have hs_sq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h1 : 1 / Real.sqrt 6 = Real.sqrt 6 / 6 := by
    field_simp [(Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 6)).ne']
    linarith only [hs_sq]
  exact ⟨h1, by
    rw [show 1 / (3 * Real.sqrt 6) = (1 / Real.sqrt 6) / 3 by ring, h1]
    ring⟩

/-- Cast a rational payoff in `[0, 1] ⊆ ℚ` into `[0, 1] ⊆ ℝ`. -/
theorem rat_mem_Icc_cast {q : ℚ} (hq : q ∈ Set.Icc (0 : ℚ) 1) : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Rat.cast_nonneg.2 hq.1, by exact_mod_cast hq.2⟩

/-- Row-payoff upper bound `≤ 1` and expected-payoff nonnegativity for `[0, 1]`-bounded games. -/
theorem mulVec_le_one_and_payoffs_nonneg {M N : Type*} [Fintype M] [Fintype N]
    {G : BimatrixGame M N} (hA : ∀ i j, G.A i j ∈ Set.Icc (0 : ℝ) 1)
    (hB : ∀ i j, G.B i j ∈ Set.Icc (0 : ℝ) 1)
    {x : M → ℝ} {y : N → ℝ} (hx : IsMixedStrategy x) (hy : IsMixedStrategy y) :
    (∀ i, (G.A *ᵥ y) i ≤ 1) ∧ 0 ≤ G.payoff₁ x y ∧ 0 ≤ G.payoff₂ x y := by
  refine ⟨fun i => ?_, G.payoff₁_eq_dotProduct x y ▸
      sum_nonneg fun i _ => mul_nonneg (hx.nonneg i)
        (sum_nonneg fun j _ => mul_nonneg (hA i j).1 (hy.nonneg j)),
    G.payoff₂_eq_dotProduct x y ▸
      sum_nonneg fun j _ => mul_nonneg (hy.nonneg j)
        (sum_nonneg fun i _ => mul_nonneg (hx.nonneg i) (hB i j).1)⟩
  rw [mulVec, dotProduct_comm]
  exact hy.dotProduct_le_of_forall_le fun j => (hA i j).2

/-- Monotonicity of the BBM regret quadratic `t ↦ (t + α (1 - g₁)) (1 - t)` below its vertex. -/
theorem quad_mix_mono {α g₁ t tmax : ℝ} (ht : t ≤ tmax) (hmid : 2 * tmax + α * (1 - g₁) ≤ 1) :
    (t + α * (1 - g₁)) * (1 - t) ≤ (tmax + α * (1 - g₁)) * (1 - tmax) := by
  have hdiff : (tmax + α * (1 - g₁)) * (1 - tmax) - (t + α * (1 - g₁)) * (1 - t) =
      (tmax - t) * (1 - α * (1 - g₁) - tmax - t) := by ring
  nlinarith

/-- Core scalar schedule check for the two-branch rational bound `73 / 200 = 0.365 < 3 / 8`. -/
theorem ratBound_schedule_bound :
    ValidSchedule (73 / 200 : ℝ) (fun g₁ => if g₁ ≤ 9 / 20 then 3 / 5 else 1) := by
  intro g₁ hg_lo hg_hi
  by_cases hle : g₁ ≤ 9 / 20
  · simp only [hle, ↓reduceIte]
    refine ⟨⟨by norm_num, by norm_num⟩, by linarith, by linarith, fun t ht => ?_⟩
    have hmono := quad_mix_mono (α := 3 / 5) (g₁ := g₁) ht.2 (by linarith)
    nlinarith only [hmono, hg_lo, hle]
  · push Not at hle
    simp only [not_le.2 hle, ↓reduceIte]
    refine ⟨⟨zero_le_one, le_rfl⟩, by norm_num, by linarith, fun t ht => ?_⟩
    rw [le_antisymm (by simpa using ht.2) ht.1]
    linarith only [hle]

/-- Congruence between the bounds-guarded `Fin m` argmax scan and a plain `ℕ → ℚ` argmax scan. -/
theorem find?_range_argmax_congr {m : ℕ} (f : Fin m → ℚ) (g : ℕ → ℚ)
    (hfg : ∀ i : Fin m, f i = g i.val) :
    ((List.range m).find? fun a => (List.range m).all fun b =>
      if ha : a < m then if hb : b < m then decide (f ⟨b, hb⟩ ≤ f ⟨a, ha⟩) else true
      else false) =
    (List.range m).find? fun a => (List.range m).all fun b => decide (g b ≤ g a) := by
  refine List.find?_congr rfl fun a ha => Bool.eq_iff_iff.2 ?_
  have ha' : a < m := List.mem_range.1 ha
  simp only [List.all_eq_true, List.mem_range]
  refine forall_congr' fun b => imp_congr_right fun hb => ?_
  simp only [ha', hb, ↓reduceDIte, hfg]

/-- Scanning `List.range m` for the first maximizer of `f : ℕ → ℚ` succeeds with a witness
`k < m` maximizing `f` over `{0, ..., m - 1}`. -/
theorem find?_argmax_nat_eq_some {m : ℕ} (hm : 0 < m) (f : ℕ → ℚ) :
    ∃ k < m, ((List.range m).find? fun k =>
      (List.range m).all fun k' => decide (f k' ≤ f k)) = some k ∧ ∀ j < m, f j ≤ f k := by
  let pred : ℕ → Bool := fun k => (List.range m).all fun k' => decide (f k' ≤ f k)
  obtain ⟨i₀, -, hi₀⟩ := univ.exists_max_image (fun i : Fin m => f i.val) ⟨⟨0, hm⟩, mem_univ _⟩
  obtain ⟨k, hfind⟩ := Option.isSome_iff_exists.1 (List.find?_isSome (p := pred).2 ⟨i₀.val,
    List.mem_range.2 i₀.isLt, by
      simp only [pred, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      exact fun k' hk' => hi₀ ⟨k', hk'⟩ (mem_univ _)⟩)
  have hk_pred : pred k = true := List.find?_some hfind
  exact ⟨k, List.mem_range.1 (List.mem_of_find?_eq_some hfind), hfind, fun j hj =>
    of_decide_eq_true ((List.all_eq_true.1 hk_pred) j (List.mem_range.2 hj))⟩

end Cslib.GameTheory.BimatrixGame.Internal
