/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Dispatchability
public import CslibFrontier.Algorithms.TemporalNetworks.VeeWalk
public import Mathlib.Algebra.Order.Group.Abs

/-!
# Vee-paths in projections

The projections of a network with uncertain durations differ only in the durations. This file
compares their entries and their vee-paths.

## Main results

* `ExtendedSTNU.projection_nonneg_iff`, `ExtendedSTNU.projection_neg_iff`: the sign of an entry does
  not depend on the durations.
* `ExtendedSTNU.vee_projection`: how much longer a vee-path gets if one duration changes.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks.ExtendedSTNU

open ShortestPaths VeeWalk

variable {V K G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] [Fintype K]
  [DecidableEq V] {M : ExtendedSTNU V K G} {ω ω' : K → G} {d : V → V → WithTop G} {x y : V}
  {w : G} {k : K}

/-- When an entry of a projection is nonnegative. The durations do not matter. -/
theorem projection_nonneg_iff (hω : ∀ k, 0 < ω k) :
    0 ≤ M.projection ω x y ↔ 0 ≤ M.req x y ∧ ∀ k, M.act k = y → M.tgt k ≠ x ∧ 0 ≤ M.wait x k := by
  rw [show (0 : WithTop G) = ((0 : G) : WithTop G) from rfl, le_projection_iff]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  have h₁ : ¬ ((0 : G) : WithTop G) ≤ ((-ω k : G) : WithTop G) :=
    by exact_mod_cast not_le.mpr (neg_lt_zero.mpr (hω k))
  have h₂ : ((0 : G) : WithTop G) ≤ (ω k : WithTop G) := by exact_mod_cast (hω k).le
  simp only [h₂, h₁, le_sup_iff, or_false, implies_true, true_and]

/-- The sign of an entry does not depend on the durations. -/
theorem projection_neg_iff (hω : ∀ k, 0 < ω k) (hω' : ∀ k, 0 < ω' k) :
    M.projection ω x y < 0 ↔ M.projection ω' x y < 0 := by
  rw [← not_le, ← not_le, projection_nonneg_iff hω, projection_nonneg_iff hω']

/-- Vee-paths after one duration has changed. -/
theorem vee_projection (hω : ∀ k, 0 < ω k) (hω' : ∀ k, 0 < ω' k)
    (hk : ∀ l, l ≠ k → ω' l = ω l) (hd : IsDistanceMatrix d)
    (hC : ∀ i j, d i j ≤ M.projection ω' i j)
    (h : Vee (M.projection ω') x y w) :
    Vee (M.projection ω) x y (w + |ω' k - ω k|) ∧
      (y = M.act k → ω' k ≤ ω k → Vee (M.projection ω) x y w) := by
  have step (p : Prop) [Decidable p] {x z : V} {c δ : G} (hδ : 0 ≤ δ)
      (hc : M.projection ω' x z = c)
      (h₁ : ∀ l, M.act l = x → M.tgt l = z → ω' l ≤ c → ω l ≤ c + if p then δ else 0)
      (h₂ : ∀ l, M.act l = z → -ω' l ≤ c → -ω l ≤ c + if p then δ else 0) :
      ∃ c' : G, M.projection ω x z = c' ∧ (c < 0 ↔ c' < 0) ∧
        (c' ≤ c ∨ p ∧ c' ≤ c + δ) := by
    set b := c + if p then δ else 0
    have hcb : (c : WithTop G) ≤ b := by
      exact_mod_cast (show c ≤ c + if p then δ else 0 by split_ifs <;> grind)
    obtain ⟨c', g₁, g₂⟩ := WithTop.le_coe_iff.mp (projection_le_coe_iff.mpr (by
      rcases projection_le_coe_iff.mp hc.le with h | ⟨l, ⟨ha, ht, h⟩ | ⟨ha, ⟨ht, h⟩ | h⟩⟩
      · exact .inl (h.trans hcb)
      · exact .inr ⟨l, .inl ⟨ha, ht, h₁ l ha ht h⟩⟩
      · exact .inr ⟨l, .inr ⟨ha, .inl ⟨ht, h₂ l ha h⟩⟩⟩
      · obtain ⟨hw, h⟩ := sup_le_iff.mp h
        exact .inr ⟨l, .inr ⟨ha, .inr (sup_le (hw.trans hcb)
          (by exact_mod_cast h₂ l ha (by exact_mod_cast h)))⟩⟩))
    have hs : c < 0 ↔ c' < 0 := by
      have := projection_neg_iff (M := M) (x := x) (y := z) hω' hω
      rw [hc, g₁] at this
      exact_mod_cast this
    refine ⟨c', g₁, hs, ?_⟩
    by_cases hp : p
    · exact .inr ⟨hp, by simpa [b, hp] using g₂⟩
    · exact .inl (by simpa [b, hp] using g₂)
  have h₃ : max (ω' k - ω k) 0 + max (ω k - ω' k) 0 = |ω' k - ω k| := by
    rw [abs_eq_max_neg]
    grind
  have chg {f f' : K → G} {δ : G} (hδ : 0 ≤ δ) (hfk : f k ≤ f' k + δ)
      (hf : ∀ l, l ≠ k → f' l = f l) {z : V} {c : G} {l : K}
      (ha : M.act l = z) (h : f' l ≤ c) : f l ≤ c + if z = M.act k then δ else 0 := by
    rcases eq_or_ne l k with rfl | hl
    · simp [ha]
      grind
    · rw [← hf l hl]
      split_ifs <;> grind
  have htr := Vee.transfer (C' := M.projection ω) (t := M.act k) (le_max_right (ω' k - ω k) 0)
    (le_max_right (ω k - ω' k) 0) hd hC
    (fun x z c hc hc0 =>
      let ⟨c', g₁, hs, g₂⟩ := step (z = M.act k) (le_max_right (ω' k - ω k) 0) hc
        (fun l _ _ h => absurd (hω' l) (by grind))
        (fun l => chg (δ := max (ω' k - ω k) 0) (le_max_right _ _) (by grind)
          (fun l hl => congrArg Neg.neg (hk l hl)))
      ⟨c', g₁, hs.mp hc0, g₂⟩)
    (fun x z c hc hc0 =>
      let ⟨c', g₁, hs, g₂⟩ := step (z = M.act k) (le_max_right (ω k - ω' k) 0) hc
        (fun l ha _ => chg (δ := max (ω k - ω' k) 0) (le_max_right _ _) (by grind) hk ha)
        (fun l _ _ => (neg_nonpos.mpr (hω l).le).trans (by split_ifs <;> grind))
      ⟨c', g₁, by grind, g₂⟩) h
  exact ⟨htr.1.mono_right (by grind), fun hy h' => (htr.2 hy).mono_right (by grind)⟩

end Cslib.Algorithms.TemporalNetworks.ExtendedSTNU
