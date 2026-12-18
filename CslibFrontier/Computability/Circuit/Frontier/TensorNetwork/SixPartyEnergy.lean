/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyLayout
public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
import CslibFrontier.Foundations.Geometry.CAT0.Geodesic
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The six-party supply energy inequality

For demand weights `1/3` on `AB` and `1` on `CD`, the exact rational supply
weights have mass `4/3` in each absorption group. The squared-distance comparison
has constant `31/16` on every complete CAT(0) placement and every library wire
spectral point. This supplies the metric premise of fixed motif conversion.

`six_party_energy` and `spectral_six_party_energy` use the weights `supplyMass`.
`exists_layout_retains_half` selects a layout with small `retainedEnergy` for a whole batch.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*][OpenAI2026EuclideanSpectrum],
  “Six-party energy saving,” Equation (motif-six) in the source.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Cslib.CAT0

/-- The rational supply masses, in the same edge order as the two actual layouts. -/
def supplyMass : Supply → ℚ
  | .ac | .bc => 8 / 31
  | .am | .bn => 4 / 31
  | .cm | .cn => 40 / 93
  | .dn | .dm => 16 / 31

/-- Each supply edge has positive mass. -/
theorem supplyMass_pos (e : Supply) : 0 < supplyMass e := by
  cases e <;> norm_num [supplyMass]

/-- Both absorption groups have the same total supply mass. -/
theorem supplyMass_group (first : Bool) :
    (∑ e : Supply, if firstGroup e = first then supplyMass e else 0) = 4 / 3 := by
  rw [sum_supply]
  cases first <;> norm_num [firstGroup, supplyMass]

/-- The CAT(0) Rayleigh comparison for the actual six-party supply graph. -/
theorem six_party_energy {X : Type*} [MetricSpace X] [CompleteCAT0Space X] (x : Party → X) :
    (1 / 3 : ℝ) * dist (x .a) (x .b) ^ 2 + dist (x .c) (x .d) ^ 2 ≤
      (31 / 16 : ℝ) * ∑ e : Supply,
        (supplyMass e : ℝ) * dist (x (supplySrc e)) (x (supplyTgt e)) ^ 2 := by
  let a := x Party.a
  let b := x Party.b
  let c := x Party.c
  let d := x Party.d
  let m := x Party.m
  let n := x Party.n
  let u := geod c m (1 / 3)
  let v := geod c n (1 / 3)
  let o := mid m n
  have ha := isPointAt_geod c m (t := 1 / 3) (by norm_num) (by norm_num) a
  have hb := isPointAt_geod c n (t := 1 / 3) (by norm_num) (by norm_num) b
  change dist a u ^ 2 ≤ (1 - 1 / 3) * dist a c ^ 2 + 1 / 3 * dist a m ^ 2 -
    (1 / 3) * (1 - 1 / 3) * dist c m ^ 2 at ha
  change dist b v ^ 2 ≤ (1 - 1 / 3) * dist b c ^ 2 + 1 / 3 * dist b n ^ 2 -
    (1 / 3) * (1 - 1 / 3) * dist c n ^ 2 at hb
  have hc := dist_mid_sq_le m n c
  have hd := dist_mid_sq_le m n d
  have hcd : dist c d ^ 2 ≤ 2 * dist c o ^ 2 + 2 * dist d o ^ 2 := by
    have ht := dist_triangle c o d
    rw [dist_comm o d] at ht
    have ht' := pow_le_pow_left₀ dist_nonneg ht 2
    nlinarith [sq_nonneg (dist c o - dist d o)]
  have huv := dist_geod_geod_le c m n (t := 1 / 3) (by norm_num) (by norm_num)
  have htri : dist a b ≤ dist a u + dist b v + dist m n / 3 := by
    have h₁ := dist_triangle a u b
    have h₂ := dist_triangle u v b
    rw [dist_comm v b] at h₂
    change dist u v ≤ 1 / 3 * dist m n at huv
    linarith
  have hab : (1 / 3 : ℝ) * dist a b ^ 2 ≤
      (25 / 27 : ℝ) * ((3 / 4 : ℝ) * (dist a u ^ 2 + dist b v ^ 2) + dist m n ^ 2) := by
    have hsq := pow_le_pow_left₀ dist_nonneg htri 2
    nlinarith [sq_nonneg (dist a u - dist b v),
      sq_nonneg (dist a u + dist b v - 8 * dist m n)]
  rw [sum_supply]
  simp only [supplyMass, supplySrc, supplyTgt]
  change (1 / 3 : ℝ) * dist a b ^ 2 + dist c d ^ 2 ≤ _
  norm_num at ha hb hc hd ⊢
  change _ ≤ (31 / 16 : ℝ) *
    (8 / 31 * dist a c ^ 2 + (4 / 31 * dist a m ^ 2 + (40 / 93 * dist c m ^ 2 +
      (16 / 31 * dist d n ^ 2 + (8 / 31 * dist b c ^ 2 + (4 / 31 * dist b n ^ 2 +
        (40 / 93 * dist c n ^ 2 + 16 / 31 * dist d m ^ 2)))))))
  nlinarith [sq_nonneg (dist a u), sq_nonneg (dist b v), sq_nonneg (dist m n)]

/-- The shared width energy left after absorbing the selected supply group. -/
noncomputable def retainedEnergy {J : Type*} [Fintype J] (first : Bool)
    (width : J → Supply → ℕ) : ℝ :=
  ∑ j, ∑ e : Supply,
    if firstGroup e = first then 0 else (width j e : ℝ) ^ 2 / (supplyMass e : ℝ)

/-- One layout chosen for all the motifs retains at most half their total supply energy. -/
theorem exists_layout_retains_half {J : Type*} [Fintype J] (width : J → Supply → ℕ) :
    ∃ first, 2 * retainedEnergy first width ≤
      ∑ j, ∑ e : Supply, (width j e : ℝ) ^ 2 / (supplyMass e : ℝ) := by
  have complement : retainedEnergy false width + retainedEnergy true width =
      ∑ j, ∑ e : Supply, (width j e : ℝ) ^ 2 / (supplyMass e : ℝ) := by
    rw [retainedEnergy, retainedEnergy, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases firstGroup e <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ite_true,
      ite_false, zero_add, add_zero]
  rcases le_total (retainedEnergy false width) (retainedEnergy true width) with h | h
  · exact ⟨false, by linarith⟩
  · exact ⟨true, by linarith⟩

/-- Every library spectral point provides the required wire-energy comparison over its field. -/
theorem spectral_six_party_energy {K : Type} [Field K]
    (F : Cslib.PartyTensor.SpectralPoint K Party) :
    (1 / 3 : ℝ) * F.wireExponent .a .b ^ 2 + F.wireExponent .c .d ^ 2 ≤
      (31 / 16 : ℝ) * ∑ e : Supply,
        (supplyMass e : ℝ) * F.wireExponent (supplySrc e) (supplyTgt e) ^ 2 := by
  obtain ⟨X, mX, cX, f, _, hf⟩ :=
    Cslib.Circuits.Arithmetic.Separation.Curvature.exists_completeCAT0Space_of_isPrice
      (Cslib.PartyTensor.isPrice_wireExponent F)
  let _ := mX
  let _ := cX
  simpa only [hf] using six_party_energy f

end Cslib.Circuits.Frontier.SixPartyLayout

end
