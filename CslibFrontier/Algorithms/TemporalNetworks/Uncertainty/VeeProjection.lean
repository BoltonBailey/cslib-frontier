/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Uncertainty.Dispatchability
public import CslibFrontier.Algorithms.TemporalNetworks.VeeWalk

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
  have h := hω k
  have h₁ : ¬ ((0 : G) : WithTop G) ≤ ((-ω k : G) : WithTop G) := by
    norm_cast; exact not_le.mpr (neg_lt_zero.mpr h)
  have h₂ : ((0 : G) : WithTop G) ≤ (ω k : WithTop G) := by exact_mod_cast h.le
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
  have key : ∀ {x z : V} {c b : G}, M.projection ω' x z = c → (∀ l, ω' l ≤ c → M.act l = x →
      M.tgt l = z → ω l ≤ b) → (∀ l, M.act l = z → -ω' l ≤ c → -ω l ≤ b) → c ≤ b →
      ∃ c' : G, M.projection ω x z = c' ∧ c' ≤ b := by
    intro x z c b hc h₁ h₂ hcb
    have hcb' : (c : WithTop G) ≤ b := by exact_mod_cast hcb
    refine WithTop.le_coe_iff.mp (projection_le_coe_iff.mpr ?_)
    rcases projection_le_coe_iff.mp hc.le with h | ⟨l, ⟨ha, ht, h⟩ | ⟨ha, ⟨ht, h⟩ | h⟩⟩
    · exact .inl (h.trans hcb')
    · exact .inr ⟨l, .inl ⟨ha, ht, h₁ l h ha ht⟩⟩
    · exact .inr ⟨l, .inr ⟨ha, .inl ⟨ht, h₂ l ha h⟩⟩⟩
    · obtain ⟨hw, h⟩ := sup_le_iff.mp h
      exact .inr ⟨l, .inr ⟨ha, .inr (sup_le (hw.trans hcb')
        (by exact_mod_cast h₂ l ha (by exact_mod_cast h)))⟩⟩
  have sgn : ∀ {x z : V} {c c' : G}, M.projection ω' x z = c → M.projection ω x z = c' →
      (c < 0 ↔ c' < 0) := fun {x z c c'} h h' => by
    have := projection_neg_iff (M := M) (x := x) (y := z) hω' hω
    rw [h, h'] at this
    exact_mod_cast this
  have h₁ : 0 ≤ max (ω' k - ω k) 0 := le_max_right _ _
  have h₂ : 0 ≤ max (ω k - ω' k) 0 := le_max_right _ _
  have h₃ : max (ω' k - ω k) 0 + max (ω k - ω' k) 0 = |ω' k - ω k| := by
    rcases le_total (ω k) (ω' k) with h | h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      grind
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      grind
  have up : ∀ l, -ω l ≤ -ω' l + max (ω' k - ω k) 0 := fun l => by
    rcases eq_or_ne l k with rfl | hl
    · grind
    · simp [hk l hl]
  have down : ∀ l, ω l ≤ ω' l + max (ω k - ω' k) 0 := fun l => by
    rcases eq_or_ne l k with rfl | hl
    · grind
    · simp [hk l hl]
  have := Vee.transfer (C' := M.projection ω) (t := M.act k) h₁ h₂ hd hC
    (fun x z c hc hc0 => ?_) (fun x z c hc hc0 => ?_) h
  · exact ⟨this.1.mono_right (by grind), fun hy h' => (this.2 hy).mono_right (by grind)⟩
  · have hpos : ∀ l, ω' l ≤ c → M.act l = x → M.tgt l = z → ω l ≤ c := fun l h _ _ =>
      absurd (hω' l) (by grind)
    by_cases hz : z = M.act k
    · obtain ⟨c', g₁, g₂⟩ := key (b := c + max (ω' k - ω k) 0) hc
        (fun l h h' h'' => (hpos l h h' h'').trans (by grind))
        (fun l _ h => (up l).trans (by grind)) (by grind)
      exact ⟨c', g₁, (sgn hc g₁).mp hc0, .inr ⟨hz, g₂⟩⟩
    · obtain ⟨c', g₁, g₂⟩ := key (b := c) hc hpos
        (fun l ha h => hk l (by rintro rfl; exact hz ha.symm) ▸ h) le_rfl
      exact ⟨c', g₁, (sgn hc g₁).mp hc0, .inl g₂⟩
  · have hneg : ∀ l, M.act l = x → -ω' l ≤ c → -ω l ≤ c := fun l _ _ => by
      have := hω l
      grind
    by_cases hz : z = M.act k
    · obtain ⟨c', g₁, g₂⟩ := key (b := c + max (ω k - ω' k) 0) hc
        (fun l h _ _ => (down l).trans (by grind))
        (fun l h h' => (hneg l h h').trans (by grind)) (by grind)
      exact ⟨c', g₁, by grind, .inr ⟨hz, g₂⟩⟩
    · obtain ⟨c', g₁, g₂⟩ := key (b := c) hc
        (fun l h ha _ => hk l (by rintro rfl; exact hz ha.symm) ▸ h) hneg le_rfl
      exact ⟨c', g₁, by grind, .inl g₂⟩

end Cslib.Algorithms.TemporalNetworks.ExtendedSTNU
