/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

/-!
# Circular order within one real turn

Increasing real representatives whose span is less than a full turn retain their strict
circular order as angles. This graph-free fact supports horizontal ports and moving fans
without requiring the same argument cut.
-/

public section

namespace Cslib.Polygonal

/-- Increasing real representatives with span less than a full turn give the literal
counterclockwise strict angle order, without a principal-argument cut restriction. -/
theorem sbtw_angle_of_lt_of_span_lt {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hspan : c - a < 2 * Real.pi) :
    sbtw (a : Real.Angle) (b : Real.Angle) (c : Real.Angle) := by
  have hp := Real.two_pi_pos
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hp⟩
  rw [sbtw_iff_not_btw]
  change ¬btw (c : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (b : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (a : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
  rw [QuotientAddGroup.btw_coe_iff]
  have hb : toIcoMod hp c b = b + 2 * Real.pi := by
    apply (toIcoMod_eq_iff hp).mpr
    refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
    simp only [neg_one_zsmul]
    ring
  have ha : toIocMod hp c a = a + 2 * Real.pi := by
    apply (toIocMod_eq_iff hp).mpr
    refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
    simp only [neg_one_zsmul]
    ring
  rw [hb, ha]
  linarith

/-- Cutting before two real representatives in one turn turns their circular order
into their strict linear order. Equal representatives give no strict betweenness. -/
theorem sbtw_angle_cut_iff_lt {cut a b : ℝ}
    (ha : a ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hb : b ∈ Set.Ioo cut (cut + 2 * Real.pi)) :
    sbtw (cut : Real.Angle) (a : Real.Angle) (b : Real.Angle) ↔ a < b := by
  refine ⟨fun h => ?_, fun hab => sbtw_angle_of_lt_of_span_lt ha.1 hab (by linarith [hb.2])⟩
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hba | rfl
  · exact h.not_sbtw (sbtw_angle_of_lt_of_span_lt hb.1 hba (by linarith [ha.2])).cyclic_left
  · exact sbtw_irrefl_right h

/-- Negating all three angles reverses their strict circular order. -/
theorem sbtw_angle_neg_reverse_iff (a b c : Real.Angle) :
    sbtw (-c) (-b) (-a) ↔ sbtw a b c := by
  suffices rev : ∀ a b c : Real.Angle, sbtw a b c → sbtw (-c) (-b) (-a) from
    ⟨fun h => by simpa only [neg_neg] using rev _ _ _ h, rev _ _ _⟩
  intro a b c h
  let B := toIcoMod Real.two_pi_pos a.toReal b.toReal
  let C := toIcoMod Real.two_pi_pos a.toReal c.toReal
  have hb := toIcoMod_mem_Ico Real.two_pi_pos a.toReal b.toReal
  have hc := toIcoMod_mem_Ico Real.two_pi_pos a.toReal c.toReal
  have hb' : (B : Real.Angle) = b := (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  have hc' : (C : Real.Angle) = c := (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  have hab : a.toReal < B := hb.1.lt_of_ne fun he =>
    sbtw_irrefl_left ((Real.Angle.coe_toReal a).symm.trans
      ((congrArg (fun t : ℝ => (t : Real.Angle)) he).trans hb') ▸ h)
  have hac : a.toReal < C := hc.1.lt_of_ne fun he =>
    sbtw_irrefl_left_right ((Real.Angle.coe_toReal a).symm.trans
      ((congrArg (fun t : ℝ => (t : Real.Angle)) he).trans hc') ▸ h)
  have hBC := (sbtw_angle_cut_iff_lt ⟨hab, hb.2⟩ ⟨hac, hc.2⟩).mp
    (by simpa only [Real.Angle.coe_toReal, hb', hc'] using h)
  simpa only [Real.Angle.coe_neg, Real.Angle.coe_toReal, hb', hc'] using
    sbtw_angle_of_lt_of_span_lt (neg_lt_neg hBC) (neg_lt_neg hab) (by linarith [hc.2])

/-- Three distinct real representatives in any one turn have exactly their cyclic
linear order as angles. In particular the cut may cross the principal argument branch. -/
theorem sbtw_angle_iff_cyclic_lt {cut a b c : ℝ}
    (ha : a ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hb : b ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hc : c ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    sbtw (a : Real.Angle) (b : Real.Angle) (c : Real.Angle) ↔
      (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  have forward {a b c : ℝ} (ha : a ∈ Set.Ioo cut (cut + 2 * Real.pi))
      (hb : b ∈ Set.Ioo cut (cut + 2 * Real.pi))
      (hc : c ∈ Set.Ioo cut (cut + 2 * Real.pi))
      (h : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :
      sbtw (a : Real.Angle) (b : Real.Angle) (c : Real.Angle) := by
    rcases h with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · exact sbtw_angle_of_lt_of_span_lt hab hbc (by linarith [ha.1, hc.2])
    · exact (sbtw_angle_of_lt_of_span_lt hbc hca (by linarith [hb.1, ha.2])).cyclic_right
    · exact (sbtw_angle_of_lt_of_span_lt hca hab (by linarith [hc.1, hb.2])).cyclic_left
  refine ⟨fun h => ?_, forward ha hb hc⟩
  by_contra hn
  have hrev : (c < b ∧ b < a) ∨ (b < a ∧ a < c) ∨ (a < c ∧ c < b) := by
    rcases lt_or_gt_of_ne hab with h | h <;>
      rcases lt_or_gt_of_ne hbc with k | k <;>
      rcases lt_or_gt_of_ne hac with l | l <;> tauto
  exact h.not_sbtw (forward hc hb ha hrev)

end Cslib.Polygonal
