/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

/-!
# Segment order and simplicity of polygonal routes

A scalar observation that strictly increases on each segment agrees with the strict
order of chain positions. Shared knots represent one position. Equal evaluations
therefore force equal chain positions.
-/

public section

namespace Cslib.Polygonal.Route

variable {α : Type*} [LinearOrder α] (f : ℂ → α) {p : Route}

private theorem observed_nodes_strictMono
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1)) :
    StrictMono (fun k => f (p.point k)) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  simpa only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    h i (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one

private theorem observe_bounds
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1))
    (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f (p.point i.castSucc) ≤ f (p.eval i t) ∧
      f (p.eval i t) ≤ f (p.point i.succ) := by
  have hm := (h i).monotoneOn
  simpa only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    And.intro (hm (Set.left_mem_Icc.mpr zero_le_one) ht ht.1)
      (hm ht (Set.right_mem_Icc.mpr zero_le_one) ht.2)

private theorem observe_lt_of_position_lt
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1))
    (i j : Fin p.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hp : p.position i s < p.position j t) : f (p.eval i s) < f (p.eval j t) := by
  have hij : i.val ≤ j.val := by
    by_contra hn
    dsimp only [position] at hp
    cast_linarith [Nat.lt_of_not_ge hn, hs.1, ht.2]
  rcases eq_or_lt_of_le hij with heq | hij
  · obtain rfl : i = j := Fin.ext heq
    exact h i hs ht (by dsimp only [position] at hp; linarith)
  · by_cases hgap : i.succ < j.castSucc
    · exact (observe_bounds f h i hs).2.trans_lt
        (((observed_nodes_strictMono f h) hgap).trans_le (observe_bounds f h j ht).1)
    · have hk : i.succ = j.castSucc := le_antisymm (show i.succ ≤ j.castSucc from hij)
        (le_of_not_gt hgap)
      by_cases hs1 : s < 1
      · exact (show f (p.eval i s) < f (p.point i.succ) by
          simpa only [eval, AffineMap.lineMap_apply_one] using
            h i hs (Set.right_mem_Icc.mpr zero_le_one) hs1).trans_le
          (hk.symm ▸ (observe_bounds f h j ht).1)
      · have hsEq : s = 1 := le_antisymm hs.2 (le_of_not_gt hs1)
        have hk' : (i : ℕ) + 1 = j := by simpa using congrArg Fin.val hk
        have ht0 : 0 < t := by
          dsimp only [position] at hp
          cast_linarith [hk', hsEq]
        simpa only [hsEq, eval, AffineMap.lineMap_apply_one, hk] using
          (show f (p.point j.castSucc) < f (p.eval j t) by
            simpa only [eval, AffineMap.lineMap_apply_zero] using
              h j (Set.left_mem_Icc.mpr zero_le_one) ht ht0)

/-- A scalar observation that strictly increases on each segment has exactly the
strict order of the chain positions, including adjacent knot descriptions. -/
theorem eval_lt_iff_position_lt_of_strictMonoOn (p : Route) (f : ℂ → α)
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1))
    (i j : Fin p.segments) (s t : ℝ) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    f (p.eval i s) < f (p.eval j t) ↔ p.position i s < p.position j t := by
  refine ⟨fun he => ?_, observe_lt_of_position_lt f h i j hs ht⟩
  rcases lt_trichotomy (p.position i s) (p.position j t) with hp | hp | hp
  · exact hp
  · exact (he.ne (congrArg f (p.eval_eq_of_position_eq i j hs ht hp))).elim
  · exact (lt_asymm he (observe_lt_of_position_lt f h j i ht hs hp)).elim

/-- A scalar observation strictly increasing on every segment certifies simplicity. -/
theorem isSimple_of_strictMonoOn_eval
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1)) :
    p.IsSimple := by
  have hn (i j : Fin p.segments) (s t : ℝ)
      (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : p.eval i s = p.eval j t) :
      ¬p.position i s < p.position j t :=
    fun hp => (observe_lt_of_position_lt f h i j hs ht hp).ne (congrArg f he)
  exact fun i j s t hs ht he => .inl
    (le_antisymm (le_of_not_gt (hn j i t s ht hs he.symm)) (le_of_not_gt (hn i j s t hs ht he)))

end Cslib.Polygonal.Route
