/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.ZeroConcentrated
public import CslibFrontier.Probability.PMF.Filter
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Hyperbolic
import CslibFrontier.Privacy.DifferentialPrivacy.PrivacyLoss
import CslibFrontier.Probability.PMF.DensityBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate zero-concentrated differential privacy

A randomized mechanism `M : D → PMF R` satisfies `δ`-*approximate `ρ`-zero-concentrated
differential privacy* (`ApproxZeroConcentratedDP`, [BunSteinke2016, Definition 1.12 and
Definition 8.1 at `ξ = 0`]) relative to an adjacency relation `Adj` when `0 ≤ ρ` and, for every
adjacent pair `(x, y)`, there exist distributions `p₀, q₀ : PMF R` with `(1 - δ) * p₀ ≤ M x` and
`(1 - δ) * q₀ ≤ M y` pointwise whose order-`α` Rényi divergences satisfy
`D_α(p₀ ‖ q₀) ≤ ρ * α` and `D_α(q₀ ‖ p₀) ≤ ρ * α` for every finite order `1 < α`.

As in `ZeroConcentrated`, this module uses the two-parameter `δ`-approximate `ρ`-zCDP (`ξ = 0`)
formulation highlighted in [BunSteinke2016, §1.2.6 and §8] rather than the three-parameter
`(ξ, ρ, δ)` variant (so Lemma 8.3 and the `ρ = 0` `(ξ, δ)`-DP half of Lemma 8.8 are not modelled).
The sub-probability dominance condition `(1 - δ) * p₀ ≤ M x` is equivalent for `δ < 1` to
conditioning an extended joint law `μ : PMF (R × Bool)` (representing the mechanism's internal
randomness) on an event `E` of probability at least `1 - δ`
(`ApproxZeroConcentratedDP.iff_exists_joint_filter`, `ApproxZeroConcentratedDP.of_joint_filter`),
and directly accepts deterministic output events via `PMF.filter`
(`ApproxZeroConcentratedDP.of_filter`). At `δ = 0` on a symmetric adjacency relation it coincides
with `ZeroConcentratedDP` (`ApproxZeroConcentratedDP.iff_zeroConcentratedDP_of_zero`), while
`1 ≤ δ` holds vacuously whenever `0 ≤ ρ` (`ApproxZeroConcentratedDP.of_one_le`).

Approximate zCDP is closed under post-processing (`ApproxZeroConcentratedDP.bind`,
`ApproxZeroConcentratedDP.map`) and adaptive sequential composition with multiplicative survival
failure `1 - (1 - δ₁) * (1 - δ₂)` (matching `δ₁ + δ₂ - δ₁ * δ₂` for `δ₁, δ₂ ≤ 1`) and
`1 - ∏ i < k, (1 - δ i)` (`ApproxZeroConcentratedDP.bind_pair`,
`ApproxZeroConcentratedDP.prod`, `ApproxZeroConcentratedDP.adaptiveComposition`,
[BunSteinke2016, Lemma 8.2 at `ξ = 0`]). It unifies approximate differential privacy with zCDP:
every `(ε, δ)`-DP mechanism on a symmetric adjacency relation satisfies `(ε² / 2, δ)`-approximate
zCDP (`DifferentiallyPrivate.approxZeroConcentratedDP`, [BunSteinke2016, Proposition 1.13 and
Corollary 8.7], proved via `Probability.PMF.exists_subprob_of_hockeyStick_le` and
`renyiDiv_le_of_le_mul`), and every `(ρ, δ)`-approximate zCDP mechanism converts back to
approximate DP via `zcdpDelta` (`ApproxZeroConcentratedDP.differentiallyPrivate_sharp`), the
third branch of [BunSteinke2016, Lemma 8.8]
(`ApproxZeroConcentratedDP.differentiallyPrivate_exp_sq_div`,
`exp (-(ε - ρ)² / (4 ρ)) / (1 + (ε - ρ) / (2 ρ))`), and the explicit `δ'` form
`ρ + 2 √(ρ log (1 / δ'))` (`ApproxZeroConcentratedDP.differentiallyPrivate`; the `√(π ρ)` and
Mills-ratio branches of Lemma 8.8 / Lemma B.2 are not formalized). Combining these gives
heterogeneous adaptive composition of `(ε i, δ i)`-DP mechanisms
(`DifferentiallyPrivate.approxZeroConcentratedDP_adaptiveComposition`,
`DifferentiallyPrivate.adaptiveComposition_approxZCDP_sharp`,
`DifferentiallyPrivate.adaptiveComposition_approxZCDP_exp_sq_div`,
`DifferentiallyPrivate.adaptiveComposition_approxZCDP`, [BunSteinke2016, §8.3, Corollary 8.9]).

## Main definitions

* `Cslib.Privacy.ApproxZeroConcentratedDP`: `δ`-approximate `ρ`-zero-concentrated differential
  privacy (`0 ≤ ρ`, `δ : ℝ≥0∞`) relative to `Adj` [BunSteinke2016, Definition 1.12 and
  Definition 8.1 at `ξ = 0`].

## Main results

* `Cslib.Privacy.ApproxZeroConcentratedDP.of_filter`,
  `Cslib.Privacy.ApproxZeroConcentratedDP.of_joint_filter`,
  `Cslib.Privacy.ApproxZeroConcentratedDP.iff_exists_joint_filter`: equivalence with conditioning
  on events of probability at least `1 - δ` on an extended probability space.
* `Cslib.Privacy.ApproxZeroConcentratedDP.iff_zeroConcentratedDP_of_zero`,
  `Cslib.Privacy.ZeroConcentratedDP.approxZeroConcentratedDP`: exact identification with
  `ZeroConcentratedDP` at `δ = 0` for symmetric adjacency.
* `Cslib.Privacy.ApproxZeroConcentratedDP.bind`,
  `Cslib.Privacy.ApproxZeroConcentratedDP.map`: post-processing [BunSteinke2016, Lemma 8.2].
* `Cslib.Privacy.ApproxZeroConcentratedDP.bind_pair`,
  `Cslib.Privacy.ApproxZeroConcentratedDP.prod`,
  `Cslib.Privacy.ApproxZeroConcentratedDP.adaptiveComposition`: adaptive sequential composition
  with multiplicative survival failure `1 - ∏ i < k, (1 - δ i)` [BunSteinke2016, Lemma 8.2].
* `Cslib.Privacy.DifferentiallyPrivate.approxZeroConcentratedDP`: `(ε, δ)`-DP implies
  `δ`-approximate `(ε² / 2)`-zCDP [BunSteinke2016, Proposition 1.13 and Corollary 8.7].
* `Cslib.Privacy.ApproxZeroConcentratedDP.differentiallyPrivate_sharp`,
  `Cslib.Privacy.ApproxZeroConcentratedDP.differentiallyPrivate_exp_sq_div`,
  `Cslib.Privacy.ApproxZeroConcentratedDP.differentiallyPrivate`: conversions from
  `(ρ, δ)`-approximate zCDP to approximate DP [BunSteinke2016, Lemma 8.8;
  CanonneKamathSteinke2020, Corollary 13].
* `Cslib.Privacy.DifferentiallyPrivate.approxZeroConcentratedDP_adaptiveComposition`,
  `Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition_approxZCDP_sharp`,
  `Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition_approxZCDP_exp_sq_div`,
  `Cslib.Privacy.DifferentiallyPrivate.adaptiveComposition_approxZCDP`: heterogeneous adaptive
  composition via approximate zCDP [BunSteinke2016, §8.3, Corollary 8.9].

## References

* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
-/

open scoped ENNReal
open Cslib.Probability.PMF (monad_bind_eq_bind monad_pure_eq_pure)

public section

namespace Cslib.Privacy

universe u v

/-- A mechanism `M : D → PMF R` satisfies `δ`-approximate `ρ`-zero-concentrated differential
privacy (`(ρ, δ)`-approx-zCDP) relative to `Adj` when `0 ≤ ρ` and, for every adjacent pair
`Adj x y`, there exist distributions `p₀, q₀ : PMF R` with `(1 - δ) * p₀ r ≤ M x r` and
`(1 - δ) * q₀ r ≤ M y r` for all `r`, satisfying `renyiDiv α p₀ q₀ ≤ ofReal (ρ * α)` and
`renyiDiv α q₀ p₀ ≤ ofReal (ρ * α)` for all `1 < α`
[BunSteinke2016, Definition 1.12 and Definition 8.1 at `ξ = 0`]. -/
structure ApproxZeroConcentratedDP {D : Type u} {R : Type v}
    (Adj : D → D → Prop) (M : D → PMF R) (ρ : ℝ) (δ : ℝ≥0∞) : Prop where
  /-- The privacy parameter `ρ` is nonnegative. -/
  nonneg : 0 ≤ ρ
  /-- Every adjacent pair decomposes with retained mass `1 - δ` into symmetrically `ρ`-zCDP
  component laws. -/
  exists_cond : ∀ ⦃x y⦄, Adj x y →
    ∃ p₀ q₀ : PMF R,
      (∀ r, (1 - δ) * p₀ r ≤ M x r) ∧
      (∀ r, (1 - δ) * q₀ r ≤ M y r) ∧
      ∀ ⦃α : ℝ⦄, 1 < α →
        Probability.PMF.renyiDiv α p₀ q₀ ≤ ENNReal.ofReal (ρ * α) ∧
        Probability.PMF.renyiDiv α q₀ p₀ ≤ ENNReal.ofReal (ρ * α)

private lemma one_sub_mul_one_sub_add_mul {P q : ℝ≥0∞} (hP : P ≤ 1) (hq : q ≤ 1) :
    (1 - P) + P * q = 1 - (1 - q) * P := by
  have hprod : (1 - q) * P ≤ 1 := (mul_le_mul' tsub_le_self hP).trans_eq (mul_one 1)
  refine ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top hprod) ?_
  calc (1 - P) + P * q + (1 - q) * P
      = (1 - P) + P * (q + (1 - q)) := by ring
    _ = (1 - P) + P := by rw [add_tsub_cancel_of_le hq, mul_one]
    _ = 1 := tsub_add_cancel_of_le hP

namespace ApproxZeroConcentratedDP

section Basic

variable {D : Type u} {R : Type v} {Adj : D → D → Prop} {M : D → PMF R}
  {ρ : ℝ} {δ : ℝ≥0∞}

/-- Approximate zCDP is monotone in both `ρ` and `δ`. -/
theorem mono {ρ' : ℝ} {δ' : ℝ≥0∞} (h : ApproxZeroConcentratedDP Adj M ρ δ)
    (hρ : ρ ≤ ρ') (hδ : δ ≤ δ') : ApproxZeroConcentratedDP Adj M ρ' δ' := by
  refine ⟨h.nonneg.trans hρ, fun x y hxy => ?_⟩
  obtain ⟨p₀, q₀, hp, hq, hdiv⟩ := h.exists_cond hxy
  have hsub : 1 - δ' ≤ 1 - δ := tsub_le_tsub_left hδ 1
  refine ⟨p₀, q₀, fun r => (mul_le_mul' hsub le_rfl).trans (hp r),
    fun r => (mul_le_mul' hsub le_rfl).trans (hq r), fun α hα => ?_⟩
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  have hle : ENNReal.ofReal (ρ * α) ≤ ENNReal.ofReal (ρ' * α) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ hα0)
  exact ⟨(hdiv hα).1.trans hle, (hdiv hα).2.trans hle⟩

/-- Approximate zCDP is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : ApproxZeroConcentratedDP Adj M ρ δ)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : ApproxZeroConcentratedDP Adj' M ρ δ :=
  ⟨h.nonneg, fun _ _ hxy => h.exists_cond (hAdj hxy)⟩

/-- Precomposing a mechanism with a map preserving adjacency preserves approximate zCDP. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : ApproxZeroConcentratedDP Adj M ρ δ)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    ApproxZeroConcentratedDP Adj' (M ∘ f) ρ δ :=
  ⟨h.nonneg, fun _ _ hxy => h.exists_cond (hf hxy)⟩

/-- A constant mechanism satisfies `(0, 0)`-approximate zCDP relative to any adjacency relation. -/
theorem const (p : PMF R) : ApproxZeroConcentratedDP Adj (fun _ => p) 0 0 :=
  ⟨le_rfl, fun _ _ _ => ⟨p, p, fun _ => by simp, fun _ => by simp, fun _ _ => by simp⟩⟩

/-- Any mechanism satisfies `(ρ, δ)`-approximate zCDP vacuously whenever `0 ≤ ρ` and `1 ≤ δ`. -/
theorem of_one_le (hρ : 0 ≤ ρ) (hδ : 1 ≤ δ) : ApproxZeroConcentratedDP Adj M ρ δ :=
  ⟨hρ, fun x _ _ => ⟨M x, M x, fun _ => by simp [tsub_eq_zero_of_le hδ],
    fun _ => by simp [tsub_eq_zero_of_le hδ], fun _ _ => by simp⟩⟩

/-- Approximate zCDP is symmetric in the adjacency relation. -/
theorem symm (h : ApproxZeroConcentratedDP Adj M ρ δ) :
    ApproxZeroConcentratedDP (flip Adj) M ρ δ := by
  refine ⟨h.nonneg, fun x y hxy => ?_⟩
  obtain ⟨p₀, q₀, hp, hq, hdiv⟩ := h.exists_cond hxy
  exact ⟨q₀, p₀, hq, hp, fun _ hα => (hdiv hα).symm⟩

/-- `0`-approximate `ρ`-zCDP implies exact `ρ`-zCDP. -/
theorem zeroConcentratedDP_of_zero (h : ApproxZeroConcentratedDP Adj M ρ 0) :
    ZeroConcentratedDP Adj M ρ := by
  refine ⟨h.nonneg, fun x y hxy α hα => ?_⟩
  obtain ⟨p₀, q₀, hp, hq, hdiv⟩ := h.exists_cond hxy
  have hp_eq : p₀ = M x := Probability.PMF.eq_of_le fun r => by simpa using hp r
  have hq_eq : q₀ = M y := Probability.PMF.eq_of_le fun r => by simpa using hq r
  simpa only [hp_eq, hq_eq] using (hdiv hα).1

/-- For a symmetric adjacency relation, exact `ρ`-zCDP implies `0`-approximate `ρ`-zCDP. -/
theorem _root_.Cslib.Privacy.ZeroConcentratedDP.approxZeroConcentratedDP
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) (h : ZeroConcentratedDP Adj M ρ) :
    ApproxZeroConcentratedDP Adj M ρ 0 :=
  ⟨h.nonneg, fun x y hxy => ⟨M x, M y, fun _ => by simp, fun _ => by simp,
    fun _ hα => ⟨h.bound hxy hα, h.bound (hAdj hxy) hα⟩⟩⟩

/-- For a symmetric adjacency relation, `0`-approximate `ρ`-zCDP is equivalent to exact
`ρ`-zCDP [BunSteinke2016, §8, p. 30]. -/
theorem iff_zeroConcentratedDP_of_zero (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) :
    ApproxZeroConcentratedDP Adj M ρ 0 ↔ ZeroConcentratedDP Adj M ρ :=
  ⟨zeroConcentratedDP_of_zero, fun h => h.approxZeroConcentratedDP hAdj⟩

end Basic

section EventConditioning

variable {D : Type u} {R : Type v} {Adj : D → D → Prop} {M : D → PMF R} {ρ : ℝ} {δ : ℝ≥0∞}

private lemma one_sub_mul_filter_le {α : Type*} (p : PMF α) (S : Set α)
    (hS : ∃ a ∈ S, a ∈ p.support) (hprob : 1 - δ ≤ p.toOuterMeasure S) (a : α) :
    (1 - δ) * p.filter S hS a ≤ p a := by
  have hne0 : p.toOuterMeasure S ≠ 0 := by
    obtain ⟨b, hbS, hb⟩ := hS
    rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
    exact ⟨b, hb, hbS⟩
  rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply]
  calc (1 - δ) * (S.indicator p a * (p.toOuterMeasure S)⁻¹)
      ≤ p.toOuterMeasure S * (S.indicator p a * (p.toOuterMeasure S)⁻¹) :=
        mul_le_mul' hprob le_rfl
    _ = S.indicator p a * (p.toOuterMeasure S * (p.toOuterMeasure S)⁻¹) := by ring
    _ = S.indicator p a := by
        rw [ENNReal.mul_inv_cancel hne0 (Probability.PMF.toOuterMeasure_ne_top p S), mul_one]
    _ ≤ p a := Set.indicator_le_self S p a

/-- Conditioning an extended joint distribution `μ, ν : PMF (R × Ω)` (representing the mechanism's
internal randomness) on events of probability at least `1 - δ` whose conditioned `Prod.fst` laws
satisfy symmetric `ρ`-zCDP implies `ApproxZeroConcentratedDP`. -/
theorem of_joint_filter {Ω : Type*} (hρ : 0 ≤ ρ)
    (h : ∀ ⦃x y⦄, Adj x y →
      ∃ (μ ν : PMF (R × Ω)) (E E' : Set (R × Ω))
        (hE : ∃ z ∈ E, z ∈ μ.support) (hE' : ∃ z ∈ E', z ∈ ν.support),
        μ.map Prod.fst = M x ∧ ν.map Prod.fst = M y ∧
        1 - δ ≤ μ.toOuterMeasure E ∧ 1 - δ ≤ ν.toOuterMeasure E' ∧
        ∀ ⦃α : ℝ⦄, 1 < α →
          Probability.PMF.renyiDiv α ((μ.filter E hE).map Prod.fst) ((ν.filter E' hE').map Prod.fst)
            ≤ ENNReal.ofReal (ρ * α) ∧
          Probability.PMF.renyiDiv α ((ν.filter E' hE').map Prod.fst) ((μ.filter E hE).map Prod.fst)
            ≤ ENNReal.ofReal (ρ * α)) :
    ApproxZeroConcentratedDP Adj M ρ δ := by
  refine ⟨hρ, fun x y hxy => ?_⟩
  obtain ⟨μ, ν, E, E', hE, hE', hμ, hν, hprobμ, hprobν, hdiv⟩ := h hxy
  exact ⟨(μ.filter E hE).map Prod.fst, (ν.filter E' hE').map Prod.fst,
    fun r => hμ ▸ Probability.PMF.mul_map_apply_le (one_sub_mul_filter_le μ E hE hprobμ)
      Prod.fst r,
    fun r => hν ▸ Probability.PMF.mul_map_apply_le (one_sub_mul_filter_le ν E' hE' hprobν)
      Prod.fst r,
    hdiv⟩

/-- Conditioning the output distributions `M x`, `M y` directly on deterministic events `E, E' ⊆ R`
of probability at least `1 - δ` whose conditioned laws satisfy symmetric `ρ`-zCDP implies
`ApproxZeroConcentratedDP`. -/
theorem of_filter (hρ : 0 ≤ ρ)
    (h : ∀ ⦃x y⦄, Adj x y →
      ∃ (E E' : Set R) (hE : ∃ r ∈ E, r ∈ (M x).support) (hE' : ∃ r ∈ E', r ∈ (M y).support),
        1 - δ ≤ (M x).toOuterMeasure E ∧ 1 - δ ≤ (M y).toOuterMeasure E' ∧
        ∀ ⦃α : ℝ⦄, 1 < α →
          Probability.PMF.renyiDiv α ((M x).filter E hE) ((M y).filter E' hE')
            ≤ ENNReal.ofReal (ρ * α) ∧
          Probability.PMF.renyiDiv α ((M y).filter E' hE') ((M x).filter E hE)
            ≤ ENNReal.ofReal (ρ * α)) :
    ApproxZeroConcentratedDP Adj M ρ δ := by
  refine ⟨hρ, fun x y hxy => ?_⟩
  obtain ⟨E, E', hE, hE', hprobx, hproby, hdiv⟩ := h hxy
  exact ⟨(M x).filter E hE, (M y).filter E' hE',
    one_sub_mul_filter_le (M x) E hE hprobx, one_sub_mul_filter_le (M y) E' hE' hproby, hdiv⟩

private noncomputable def splitJoint {p p₀ : PMF R} {δ : ℝ≥0∞}
    (hp : ∀ r, (1 - δ) * p₀ r ≤ p r) : PMF (R × Bool) :=
  ⟨fun z => if z.2 then (1 - δ) * p₀ z.1 else p z.1 - (1 - δ) * p₀ z.1, by
    refine CompleteLattice.summable.hasSum_iff.mpr ?_
    rw [tsum_prod']
    have hrow (r : R) :
        ∑' b : Bool, (if b then (1 - δ) * p₀ r else p r - (1 - δ) * p₀ r) = p r := by
      rw [tsum_fintype, Fintype.sum_bool]
      simpa using add_tsub_cancel_of_le (hp r)
    simpa only [hrow] using p.tsum_coe⟩

private lemma splitJoint_apply {p p₀ : PMF R} {δ : ℝ≥0∞} (hp : ∀ r, (1 - δ) * p₀ r ≤ p r)
    (z : R × Bool) :
    splitJoint hp z = if z.2 then (1 - δ) * p₀ z.1 else p z.1 - (1 - δ) * p₀ z.1 := rfl

private lemma splitJoint_props {p p₀ : PMF R} {δ : ℝ≥0∞} (hδ : δ < 1)
    (hp : ∀ r, (1 - δ) * p₀ r ≤ p r) :
    (splitJoint hp).map Prod.fst = p ∧
    (∃ z ∈ Prod.snd ⁻¹' {true}, z ∈ (splitJoint hp).support) ∧
    (splitJoint hp).toOuterMeasure (Prod.snd ⁻¹' {true}) = 1 - δ ∧
    ∀ hE : ∃ z ∈ Prod.snd ⁻¹' {true}, z ∈ (splitJoint hp).support,
      ((splitJoint hp).filter (Prod.snd ⁻¹' {true}) hE).map Prod.fst = p₀ := by
  classical
  have h1δ_pos : 0 < 1 - δ := tsub_pos_of_lt hδ
  have h1δ_top : (1 - δ : ℝ≥0∞) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hfst : (splitJoint hp).map Prod.fst = p := by
    ext r
    rw [PMF.map_apply, tsum_prod']
    rw [tsum_eq_single r fun a ha => by
      rw [tsum_fintype, Fintype.sum_bool]; simp [Ne.symm ha]]
    rw [tsum_fintype, Fintype.sum_bool]
    simpa [splitJoint_apply] using add_tsub_cancel_of_le (hp r)
  have hmass : (splitJoint hp).toOuterMeasure (Prod.snd ⁻¹' {true}) = 1 - δ := by
    rw [PMF.toOuterMeasure_apply, tsum_prod']
    have hrow (r : R) :
        ∑' b : Bool, (Prod.snd ⁻¹' {true}).indicator (splitJoint hp) (r, b) = (1 - δ) * p₀ r := by
      rw [tsum_fintype, Fintype.sum_bool]
      simp [splitJoint_apply]
    simp only [hrow, ENNReal.tsum_mul_left, p₀.tsum_coe, mul_one]
  obtain ⟨r₀, hr₀⟩ := p₀.support_nonempty
  have hsup : ∃ z ∈ Prod.snd ⁻¹' {true}, z ∈ (splitJoint hp).support :=
    ⟨(r₀, true), rfl, by
      rw [PMF.mem_support_iff, splitJoint_apply]
      exact mul_ne_zero h1δ_pos.ne' ((PMF.mem_support_iff p₀ r₀).mp hr₀)⟩
  refine ⟨hfst, hsup, hmass, fun hE => ?_⟩
  ext r
  rw [PMF.map_apply, tsum_prod']
  rw [tsum_eq_single r fun a ha => by
    rw [tsum_fintype, Fintype.sum_bool]; simp [Ne.symm ha]]
  rw [tsum_fintype, Fintype.sum_bool]
  simp only [↓reduceIte, PMF.filter_apply, ← PMF.toOuterMeasure_apply, hmass]
  simp only [Set.indicator_of_mem (show (r, true) ∈ Prod.snd ⁻¹' {true} from rfl),
    Set.indicator_of_notMem (show (r, false) ∉ Prod.snd ⁻¹' {true} from by simp),
    zero_mul, add_zero, splitJoint_apply, ↓reduceIte]
  rw [mul_right_comm, ENNReal.mul_inv_cancel h1δ_pos.ne' h1δ_top, one_mul]

/-- **Equivalence with randomized-event conditioning** [BunSteinke2016, Definition 8.1]:
for `0 ≤ ρ` and `δ < 1`, `ApproxZeroConcentratedDP Adj M ρ δ` holds if and only if every adjacent
pair admits joint laws `μ, ν : PMF (R × Bool)` with marginals `M x`, `M y` and an event
`Prod.snd ⁻¹' {true}` of mass at least `1 - δ` whose conditioned `Prod.fst` laws satisfy symmetric
`ρ`-zCDP. -/
theorem iff_exists_joint_filter (hρ : 0 ≤ ρ) (hδ : δ < 1) :
    ApproxZeroConcentratedDP Adj M ρ δ ↔
      ∀ ⦃x y⦄, Adj x y →
        ∃ (μ ν : PMF (R × Bool))
          (hμ : ∃ z ∈ Prod.snd ⁻¹' {true}, z ∈ μ.support)
          (hν : ∃ z ∈ Prod.snd ⁻¹' {true}, z ∈ ν.support),
          μ.map Prod.fst = M x ∧ ν.map Prod.fst = M y ∧
          1 - δ ≤ μ.toOuterMeasure (Prod.snd ⁻¹' {true}) ∧
          1 - δ ≤ ν.toOuterMeasure (Prod.snd ⁻¹' {true}) ∧
          ∀ ⦃α : ℝ⦄, 1 < α →
            Probability.PMF.renyiDiv α
              ((μ.filter (Prod.snd ⁻¹' {true}) hμ).map Prod.fst)
              ((ν.filter (Prod.snd ⁻¹' {true}) hν).map Prod.fst) ≤ ENNReal.ofReal (ρ * α) ∧
            Probability.PMF.renyiDiv α
              ((ν.filter (Prod.snd ⁻¹' {true}) hν).map Prod.fst)
              ((μ.filter (Prod.snd ⁻¹' {true}) hμ).map Prod.fst) ≤ ENNReal.ofReal (ρ * α) := by
  constructor
  · intro h x y hxy
    obtain ⟨p₀, q₀, hp, hq, hdiv⟩ := h.exists_cond hxy
    obtain ⟨hfstμ, hsupμ, hmassμ, hcondμ⟩ := splitJoint_props hδ hp
    obtain ⟨hfstν, hsupν, hmassν, hcondν⟩ := splitJoint_props hδ hq
    exact ⟨splitJoint hp, splitJoint hq, hsupμ, hsupν, hfstμ, hfstν, hmassμ.ge, hmassν.ge,
      fun α hα => by rw [hcondμ hsupμ, hcondν hsupν]; exact hdiv hα⟩
  · intro h
    refine of_joint_filter (Ω := Bool) hρ fun x y hxy => ?_
    obtain ⟨μ, ν, hμ, hν, hfstμ, hfstν, hmassμ, hmassν, hdiv⟩ := h hxy
    exact ⟨μ, ν, Prod.snd ⁻¹' {true}, Prod.snd ⁻¹' {true}, hμ, hν, hfstμ, hfstν, hmassμ, hmassν,
      hdiv⟩

end EventConditioning

section PostprocessingAndComposition

variable {D : Type u} {R R₁ R₂ R' : Type v} {Adj : D → D → Prop}

/-- **Post-processing** [BunSteinke2016, Lemma 8.2]: applying a Markov kernel `K` preserves
`(ρ, δ)`-approximate zCDP. -/
theorem bind {M : D → PMF R} {ρ : ℝ} {δ : ℝ≥0∞}
    (h : ApproxZeroConcentratedDP Adj M ρ δ) (K : R → PMF R') :
    ApproxZeroConcentratedDP Adj (fun x => (M x).bind K) ρ δ := by
  refine ⟨h.nonneg, fun x y hxy => ?_⟩
  obtain ⟨p₀, q₀, hp, hq, hdiv⟩ := h.exists_cond hxy
  have hbind (p p₀ : PMF R) (hp : ∀ r, (1 - δ) * p₀ r ≤ p r) (r' : R') :
      (1 - δ) * (p₀.bind K) r' ≤ (p.bind K) r' := by
    simpa only [mul_one] using Probability.PMF.mul_bind_apply_le_of_mul_le (d := 1) hp
      (fun _ _ => by simp) r'
  exact ⟨p₀.bind K, q₀.bind K, hbind (M x) p₀ hp, hbind (M y) q₀ hq, fun α hα =>
    ⟨(Probability.PMF.renyiDiv_bind_le hα p₀ q₀ K).trans (hdiv hα).1,
     (Probability.PMF.renyiDiv_bind_le hα q₀ p₀ K).trans (hdiv hα).2⟩⟩

/-- Deterministic post-processing preserves `(ρ, δ)`-approximate zCDP [BunSteinke2016,
Lemma 8.2]. -/
theorem map {M : D → PMF R} {ρ : ℝ} {δ : ℝ≥0∞}
    (h : ApproxZeroConcentratedDP Adj M ρ δ) (f : R → R') :
    ApproxZeroConcentratedDP Adj (fun x => (M x).map f) ρ δ := by
  simpa only [PMF.bind_pure_comp] using h.bind (PMF.pure ∘ f)

/-- Adaptive sequential composition when the second stage is private on outputs satisfying `P` and
the first stage produces only such outputs. -/
private theorem bind_pair_of_support {M₁ : D → PMF R₁} {M₂ : R₁ → D → PMF R₂}
    {ρ₁ ρ₂ : ℝ} {δ₁ δ₂ : ℝ≥0∞} (hρ₂ : 0 ≤ ρ₂)
    (h₁ : ApproxZeroConcentratedDP Adj M₁ ρ₁ δ₁) (P : R₁ → Prop)
    (hP : ∀ x r₁, r₁ ∈ (M₁ x).support → P r₁)
    (h₂ : ∀ r₁, P r₁ → ApproxZeroConcentratedDP Adj (M₂ r₁) ρ₂ δ₂) :
    ApproxZeroConcentratedDP Adj
      (fun x => do
        let r₁ ← M₁ x
        let r₂ ← M₂ r₁ x
        return (r₁, r₂)) (ρ₁ + ρ₂) (1 - (1 - δ₁) * (1 - δ₂)) := by
  rcases le_or_gt 1 (1 - (1 - δ₁) * (1 - δ₂)) with h1 | hlt
  · exact of_one_le (add_nonneg h₁.nonneg hρ₂) h1
  refine ⟨add_nonneg h₁.nonneg hρ₂, fun x y hxy => ?_⟩
  have h1δ₁_pos : 0 < 1 - δ₁ := by
    by_contra h0
    have heq : (1 - δ₁ : ℝ≥0∞) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp h0)
    simp [heq] at hlt
  obtain ⟨p₁, q₁, hp₁, hq₁, hdiv₁⟩ := h₁.exists_cond hxy
  have hP_p₁ : ∀ r₁ ∈ p₁.support, P r₁ := fun r₁ hr₁ =>
    hP x r₁ ((PMF.mem_support_iff (M₁ x) r₁).mpr
      (ne_zero_of_lt (lt_of_lt_of_le
        (ENNReal.mul_pos h1δ₁_pos.ne' ((PMF.mem_support_iff p₁ r₁).mp hr₁)) (hp₁ r₁))))
  have hP_q₁ : ∀ r₁ ∈ q₁.support, P r₁ := fun r₁ hr₁ =>
    hP y r₁ ((PMF.mem_support_iff (M₁ y) r₁).mpr
      (ne_zero_of_lt (lt_of_lt_of_le
        (ENNReal.mul_pos h1δ₁_pos.ne' ((PMF.mem_support_iff q₁ r₁).mp hr₁)) (hq₁ r₁))))
  have hex (r₁ : R₁) :
      ∃ K L : PMF R₂,
        (∀ r₂, (1 - δ₂) * K r₂ ≤ M₂ r₁ x r₂) ∧
        (∀ r₂, (1 - δ₂) * L r₂ ≤ M₂ r₁ y r₂) ∧
        (P r₁ → ∀ ⦃α : ℝ⦄, 1 < α →
          Probability.PMF.renyiDiv α K L ≤ ENNReal.ofReal (ρ₂ * α) ∧
          Probability.PMF.renyiDiv α L K ≤ ENNReal.ofReal (ρ₂ * α)) := by
    by_cases hPr : P r₁
    · obtain ⟨K, L, hK, hL, hKL⟩ := (h₂ r₁ hPr).exists_cond hxy
      exact ⟨K, L, hK, hL, fun _ => hKL⟩
    · exact ⟨M₂ r₁ x, M₂ r₁ y, fun r₂ => mul_le_of_le_one_left' tsub_le_self,
        fun r₂ => mul_le_of_le_one_left' tsub_le_self, fun h => (hPr h).elim⟩
  choose K L hK hL hKL using hex
  have hprod_le : (1 - δ₁) * (1 - δ₂) ≤ 1 :=
    (mul_le_mul' tsub_le_self tsub_le_self).trans_eq (mul_one 1)
  have hsub_cancel : 1 - (1 - (1 - δ₁) * (1 - δ₂)) = (1 - δ₁) * (1 - δ₂) :=
    ENNReal.sub_sub_cancel ENNReal.one_ne_top hprod_le
  refine ⟨p₁.bind fun r₁ => (K r₁).bind fun r₂ => PMF.pure (r₁, r₂),
    q₁.bind fun r₁ => (L r₁).bind fun r₂ => PMF.pure (r₁, r₂), ?_, ?_, ?_⟩
  · intro ⟨r₁, r₂⟩
    simp only [monad_bind_eq_bind, monad_pure_eq_pure, Probability.PMF.bind_pair_apply, hsub_cancel]
    calc (1 - δ₁) * (1 - δ₂) * (p₁ r₁ * K r₁ r₂)
        = ((1 - δ₁) * p₁ r₁) * ((1 - δ₂) * K r₁ r₂) := by ring
      _ ≤ M₁ x r₁ * M₂ r₁ x r₂ := mul_le_mul' (hp₁ r₁) (hK r₁ r₂)
  · intro ⟨r₁, r₂⟩
    simp only [monad_bind_eq_bind, monad_pure_eq_pure, Probability.PMF.bind_pair_apply, hsub_cancel]
    calc (1 - δ₁) * (1 - δ₂) * (q₁ r₁ * L r₁ r₂)
        = ((1 - δ₁) * q₁ r₁) * ((1 - δ₂) * L r₁ r₂) := by ring
      _ ≤ M₁ y r₁ * M₂ r₁ y r₂ := mul_le_mul' (hq₁ r₁) (hL r₁ r₂)
  · intro α hα
    have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
    rw [add_mul, ENNReal.ofReal_add (mul_nonneg h₁.nonneg hα0) (mul_nonneg hρ₂ hα0)]
    exact ⟨(Probability.PMF.renyiDiv_bind_pair_le hα p₁ q₁ fun r₁ hr₁ =>
        (hKL r₁ (hP_p₁ r₁ hr₁) hα).1).trans (add_le_add (hdiv₁ hα).1 le_rfl),
      (Probability.PMF.renyiDiv_bind_pair_le hα q₁ p₁ fun r₁ hr₁ =>
        (hKL r₁ (hP_q₁ r₁ hr₁) hα).2).trans (add_le_add (hdiv₁ hα).2 le_rfl)⟩

/-- **Adaptive sequential composition** [BunSteinke2016, Lemma 8.2]: running a
`(ρ₁, δ₁)`-approximate zCDP mechanism `M₁` followed by an adaptively chosen
`(ρ₂, δ₂)`-approximate zCDP mechanism `M₂ r₁` (`0 ≤ ρ₂`) and releasing both outputs is
`(ρ₁ + ρ₂, 1 - (1 - δ₁) * (1 - δ₂))`-approximate zCDP (note `1 - (1 - δ₁) * (1 - δ₂)` equals
`δ₁ + δ₂ - δ₁ * δ₂` when `δ₁, δ₂ ≤ 1`). -/
theorem bind_pair {M₁ : D → PMF R₁} {M₂ : R₁ → D → PMF R₂}
    {ρ₁ ρ₂ : ℝ} {δ₁ δ₂ : ℝ≥0∞} (hρ₂ : 0 ≤ ρ₂)
    (h₁ : ApproxZeroConcentratedDP Adj M₁ ρ₁ δ₁)
    (h₂ : ∀ r₁, ApproxZeroConcentratedDP Adj (M₂ r₁) ρ₂ δ₂) :
    ApproxZeroConcentratedDP Adj
      (fun x => do
        let r₁ ← M₁ x
        let r₂ ← M₂ r₁ x
        return (r₁, r₂)) (ρ₁ + ρ₂) (1 - (1 - δ₁) * (1 - δ₂)) :=
  bind_pair_of_support hρ₂ h₁ (fun _ => True) (fun _ _ _ => trivial) fun r₁ _ => h₂ r₁

/-- Non-adaptive composition [BunSteinke2016, Lemma 8.2]: releasing the outputs of two independent
`(ρ₁, δ₁)`- and `(ρ₂, δ₂)`-approximate zCDP mechanisms is
`(ρ₁ + ρ₂, 1 - (1 - δ₁) * (1 - δ₂))`-approximate zCDP. -/
theorem prod {M₁ : D → PMF R₁} {M₂ : D → PMF R₂}
    {ρ₁ ρ₂ : ℝ} {δ₁ δ₂ : ℝ≥0∞}
    (h₁ : ApproxZeroConcentratedDP Adj M₁ ρ₁ δ₁)
    (h₂ : ApproxZeroConcentratedDP Adj M₂ ρ₂ δ₂) :
    ApproxZeroConcentratedDP Adj
      (fun x => do
        let r₁ ← M₁ x
        let r₂ ← M₂ x
        return (r₁, r₂)) (ρ₁ + ρ₂) (1 - (1 - δ₁) * (1 - δ₂)) :=
  bind_pair (M₂ := fun _ => M₂) h₂.nonneg h₁ fun _ => h₂

/-- **`k`-fold adaptive sequential composition** [BunSteinke2016, Lemma 8.2]: if round `i < k` is
`(ρ i, δ i)`-approximate zCDP (`0 ≤ ρ i`) for every history of length `i`, then the `k`-round
transcript is `(∑ i < k, ρ i, 1 - ∏ i < k, (1 - δ i))`-approximate zCDP. -/
theorem adaptiveComposition {M : List R → D → PMF R} {ρ : ℕ → ℝ} {δ : ℕ → ℝ≥0∞}
    (k : ℕ) (hρ : ∀ i < k, 0 ≤ ρ i)
    (h : ∀ history : List R, history.length < k →
      ApproxZeroConcentratedDP Adj (M history) (ρ history.length) (δ history.length)) :
    ApproxZeroConcentratedDP Adj (Privacy.adaptiveComposition M k)
      (∑ i ∈ Finset.range k, ρ i) (1 - ∏ i ∈ Finset.range k, (1 - δ i)) := by
  induction k with
  | zero =>
    have h0 : Privacy.adaptiveComposition M 0 = fun _ => PMF.pure [] :=
      funext (Privacy.adaptiveComposition_zero M)
    rw [h0]
    simpa only [Finset.range_zero, Finset.sum_empty, Finset.prod_empty, tsub_self] using
      (const (Adj := Adj) (PMF.pure ([] : List R)))
  | succ k ih =>
    have hprod_le : ∏ i ∈ Finset.range k, (1 - δ i) ≤ 1 :=
      Finset.prod_le_one fun _ _ => tsub_le_self
    have hδ_eq : 1 - (1 - (1 - ∏ i ∈ Finset.range k, (1 - δ i))) * (1 - δ k) =
        1 - ∏ i ∈ Finset.range (k + 1), (1 - δ i) := by
      rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hprod_le, Finset.prod_range_succ]
    rw [Finset.sum_range_succ, ← hδ_eq]
    convert ((ih (fun i hi => hρ i (Nat.lt_succ_of_lt hi))
      fun history hlen => h history (Nat.lt_succ_of_lt hlen)).bind_pair_of_support (M₂ := M)
      (hρ k k.lt_succ_self) (fun history => history.length = k)
      (fun x _ => length_of_mem_support_adaptiveComposition M k x)
      (fun history hl => hl ▸ h history (hl.symm ▸ k.lt_succ_self))).map
      (fun p => p.2 :: p.1) using 2 with x
    exact Privacy.adaptiveComposition_succ_eq_map M k x

end PostprocessingAndComposition

section Conversions

variable {D : Type u} {R : Type v} {Adj : D → D → Prop} {M : D → PMF R} {ρ : ℝ} {δ : ℝ≥0∞}

/-- **Sharp conversion from approximate zCDP to approximate DP** [BunSteinke2016, Lemma 8.8;
CanonneKamathSteinke2020, Corollary 13, eq. (15)]: if `M` is `(ρ, δ)`-approximate zCDP, then for
every `ε : ℝ`, `M` is `(ε, δ + (1 - δ) * zcdpDelta ρ ε)`-differentially private. -/
theorem differentiallyPrivate_sharp (ε : ℝ) (h : ApproxZeroConcentratedDP Adj M ρ δ) :
    DifferentiallyPrivate Adj M ε (δ + (1 - δ) * zcdpDelta ρ ε) := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  obtain ⟨p₀, q₀, hp, hq, hdiv⟩ := h.exists_cond hxy
  refine (Probability.PMF.hockeyStick_le_of_one_sub_mul_le _ δ hp hq).trans ?_
  gcongr
  refine le_zcdpDelta_iff.mpr fun α hα => ?_
  have hα0 : 0 ≤ α := (zero_lt_one.trans hα).le
  simpa only [mul_comm ρ α] using Probability.PMF.hockeyStick_le_of_renyiDiv_le_sharp
    hα (mul_nonneg h.nonneg hα0) ε (hdiv hα).1

/-- **Conversion from approximate zCDP to approximate DP** [BunSteinke2016, Lemma 8.8, third
branch (of four)]: if `M` is `(ρ, δ)`-approximate zCDP with `0 < ρ ≤ ε`, then `M` is
`(ε, δ + (1 - δ) * exp (-(ε - ρ)² / (4 ρ)) / (1 + (ε - ρ) / (2 ρ)))`-differentially private. -/
theorem differentiallyPrivate_exp_sq_div {ε : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε)
    (h : ApproxZeroConcentratedDP Adj M ρ δ) :
    DifferentiallyPrivate Adj M ε
      (δ + (1 - δ) * ENNReal.ofReal
        (Real.exp (-((ε - ρ) ^ 2 / (4 * ρ))) / (1 + (ε - ρ) / (2 * ρ)))) :=
  (h.differentiallyPrivate_sharp ε).mono le_rfl (by gcongr; exact zcdpDelta_le_exp_sq_div hρ hρε)

/-- **Conversion from approximate zCDP to approximate DP in explicit `δ'` form** [BunSteinke2016,
Lemma 8.8 and Lemma 3.5]: if `M` is `(ρ, δ)`-approximate zCDP, then for every `0 < δ'`, `M` is
`(ρ + 2 * √(ρ * log (1 / δ')), δ + (1 - δ) * ofReal δ')`-differentially private. -/
theorem differentiallyPrivate {δ' : ℝ} (hδ' : 0 < δ')
    (h : ApproxZeroConcentratedDP Adj M ρ δ) :
    DifferentiallyPrivate Adj M (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ')))
      (δ + (1 - δ) * ENNReal.ofReal δ') :=
  (h.differentiallyPrivate_sharp _).mono le_rfl
    (add_le_add le_rfl (mul_le_mul_right (zcdpDelta_add_two_sqrt_le h.nonneg hδ') _))

end Conversions

end ApproxZeroConcentratedDP

section FromApproxDP

variable {D : Type u} {R : Type v} {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ} {δ : ℝ≥0∞}

private theorem approxZeroConcentratedDP_of_nonneg
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) (hε : 0 ≤ ε)
    (h : DifferentiallyPrivate Adj M ε δ) :
    ApproxZeroConcentratedDP Adj M (ε ^ 2 / 2) δ := by
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · exact ApproxZeroConcentratedDP.of_one_le (by positivity) hδ1
  refine ⟨by positivity, fun x y hxy => ?_⟩
  have hc : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) :=
    ENNReal.one_le_ofReal.mpr (Real.one_le_exp hε)
  obtain ⟨p, q, hpM, hqM, hpq, hqp, hsum, hmass⟩ :=
    Probability.PMF.exists_subprob_of_hockeyStick_le (M x) (M y) hc
      (DifferentiallyPrivate.iff_hockeyStick_le.mp h hxy)
      (DifferentiallyPrivate.iff_hockeyStick_le.mp h (hAdj hxy))
  set m : ℝ≥0∞ := ∑' r, p r
  have h1δ_le : 1 - δ ≤ m := tsub_le_iff_right.mpr hmass
  have hm0 : m ≠ 0 := (lt_of_lt_of_le (tsub_pos_of_lt hδ1) h1δ_le).ne'
  have hmtop : m ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum hpM).trans (M x).tsum_coe.le)
  let p₀ : PMF R := PMF.normalize p hm0 hmtop
  let q₀ : PMF R := PMF.normalize q (hsum ▸ hm0) (hsum ▸ hmtop)
  have hpm (r : R) : (1 - δ) * p₀ r ≤ M x r := by
    rw [PMF.normalize_apply, ← div_eq_mul_inv]
    calc (1 - δ) * (p r / m) ≤ m * (p r / m) := mul_le_mul' h1δ_le le_rfl
      _ = p r := ENNReal.mul_div_cancel hm0 hmtop
      _ ≤ M x r := hpM r
  have hqm (r : R) : (1 - δ) * q₀ r ≤ M y r := by
    rw [PMF.normalize_apply, ← hsum, ← div_eq_mul_inv]
    calc (1 - δ) * (q r / m) ≤ m * (q r / m) := mul_le_mul' h1δ_le le_rfl
      _ = q r := ENNReal.mul_div_cancel hm0 hmtop
      _ ≤ M y r := hqM r
  have hp₀q₀ (r : R) : p₀ r ≤ ENNReal.ofReal (Real.exp ε) * q₀ r := by
    rw [PMF.normalize_apply, PMF.normalize_apply, ← hsum, ← mul_assoc]
    exact mul_le_mul' (hpq r) le_rfl
  have hq₀p₀ (r : R) : q₀ r ≤ ENNReal.ofReal (Real.exp ε) * p₀ r := by
    rw [PMF.normalize_apply, PMF.normalize_apply, ← hsum, ← mul_assoc]
    exact mul_le_mul' (hqp r) le_rfl
  have hbound (α : ℝ) (hα : 1 < α) :
      ε * Real.tanh (ε / 2) + (α - 1) * ε ^ 2 / 2 ≤ ε ^ 2 / 2 * α := by
    have := mul_le_mul_of_nonneg_left (ForMathlib.Real.tanh_le_self (by linarith : 0 ≤ ε / 2)) hε
    linarith
  exact ⟨p₀, q₀, hpm, hqm, fun α hα =>
    ⟨(renyiDiv_le_of_le_mul hε hα hp₀q₀ hq₀p₀).trans (ENNReal.ofReal_le_ofReal (hbound α hα)),
     (renyiDiv_le_of_le_mul hε hα hq₀p₀ hp₀q₀).trans (ENNReal.ofReal_le_ofReal (hbound α hα))⟩⟩

/-- **Approximate-DP to approximate-zCDP conversion** [BunSteinke2016, Proposition 1.13 and
Corollary 8.7]: any `(ε, δ)`-differentially private mechanism for a symmetric adjacency relation
satisfies `δ`-approximate `(ε² / 2)`-zCDP. -/
theorem DifferentiallyPrivate.approxZeroConcentratedDP
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    (h : DifferentiallyPrivate Adj M ε δ) :
    ApproxZeroConcentratedDP Adj M (ε ^ 2 / 2) δ := by
  rcases le_or_gt 0 ε with hε | hε
  · exact approxZeroConcentratedDP_of_nonneg hAdj hε h
  · have h0 : DifferentiallyPrivate Adj M 0 δ := h.mono hε.le le_rfl
    have hz : ApproxZeroConcentratedDP Adj M 0 δ := by
      simpa using approxZeroConcentratedDP_of_nonneg hAdj le_rfl h0
    exact hz.mono (by positivity) le_rfl

/-- **Heterogeneous adaptive composition into approximate zCDP** [BunSteinke2016, §8.3]: if round
`i < k` is `(ε i, δ i)`-DP for a symmetric adjacency relation, then the `k`-round adaptive
transcript is `(∑ i < k, (ε i)² / 2, 1 - ∏ i < k, (1 - δ i))`-approximate zCDP. -/
theorem DifferentiallyPrivate.approxZeroConcentratedDP_adaptiveComposition
    {M : List R → D → PMF R} {ε : ℕ → ℝ} {δ : ℕ → ℝ≥0∞}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) (k : ℕ)
    (h : ∀ history : List R, history.length < k →
      DifferentiallyPrivate Adj (M history) (ε history.length) (δ history.length)) :
    ApproxZeroConcentratedDP Adj (Privacy.adaptiveComposition M k)
      (∑ i ∈ Finset.range k, (ε i) ^ 2 / 2) (1 - ∏ i ∈ Finset.range k, (1 - δ i)) :=
  ApproxZeroConcentratedDP.adaptiveComposition k (fun _ _ => by positivity) fun history hlen =>
    (h history hlen).approxZeroConcentratedDP hAdj

/-- **Sharp heterogeneous adaptive composition via approximate zCDP** [BunSteinke2016, §8.3,
Corollary 8.9; CanonneKamathSteinke2020, Corollary 13]: if round `i < k` is `(ε i, δ i)`-DP for a
symmetric adjacency relation, then for every `ε' : ℝ`, the `k`-round adaptive transcript is
`(ε', (1 - P) + P * zcdpDelta ρ ε')`-DP where `ρ = ∑ i < k, (ε i)² / 2` and
`P = ∏ i < k, (1 - δ i)`. -/
theorem DifferentiallyPrivate.adaptiveComposition_approxZCDP_sharp
    {M : List R → D → PMF R} {ε : ℕ → ℝ} {δ : ℕ → ℝ≥0∞}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) (k : ℕ)
    (h : ∀ history : List R, history.length < k →
      DifferentiallyPrivate Adj (M history) (ε history.length) (δ history.length))
    (ε' : ℝ) :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k) ε'
      ((1 - ∏ i ∈ Finset.range k, (1 - δ i)) +
        (∏ i ∈ Finset.range k, (1 - δ i)) *
          zcdpDelta (∑ i ∈ Finset.range k, (ε i) ^ 2 / 2) ε') := by
  have hprod_le : ∏ i ∈ Finset.range k, (1 - δ i) ≤ 1 :=
    Finset.prod_le_one fun _ _ => tsub_le_self
  simpa only [ENNReal.sub_sub_cancel ENNReal.one_ne_top hprod_le] using
    (DifferentiallyPrivate.approxZeroConcentratedDP_adaptiveComposition hAdj k
      h).differentiallyPrivate_sharp ε'

/-- **Heterogeneous adaptive composition via approximate zCDP** [BunSteinke2016, §8.3,
Corollary 8.9, third branch (of four)]: if round `i < k` is `(ε i, δ i)`-DP for a symmetric
adjacency relation, `ρ = ∑ i < k, (ε i)² / 2`, and `0 < ρ ≤ ε'`, then the `k`-round adaptive
transcript is `(ε', 1 - (1 - δ') * ∏ i < k, (1 - δ i))`-DP where
`δ' = exp (-(ε' - ρ)² / (4 ρ)) / (1 + (ε' - ρ) / (2 ρ))`. -/
theorem DifferentiallyPrivate.adaptiveComposition_approxZCDP_exp_sq_div
    {M : List R → D → PMF R} {ε : ℕ → ℝ} {δ : ℕ → ℝ≥0∞}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) (k : ℕ)
    (h : ∀ history : List R, history.length < k →
      DifferentiallyPrivate Adj (M history) (ε history.length) (δ history.length))
    {ε' : ℝ} (hρ : 0 < ∑ i ∈ Finset.range k, (ε i) ^ 2 / 2)
    (hρε' : ∑ i ∈ Finset.range k, (ε i) ^ 2 / 2 ≤ ε') :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k) ε'
      (1 - (1 - ENNReal.ofReal
          (Real.exp (-((ε' - ∑ i ∈ Finset.range k, (ε i) ^ 2 / 2) ^ 2 /
            (4 * ∑ i ∈ Finset.range k, (ε i) ^ 2 / 2))) /
          (1 + (ε' - ∑ i ∈ Finset.range k, (ε i) ^ 2 / 2) /
            (2 * ∑ i ∈ Finset.range k, (ε i) ^ 2 / 2)))) *
        ∏ i ∈ Finset.range k, (1 - δ i)) := by
  set ρ := ∑ i ∈ Finset.range k, (ε i) ^ 2 / 2
  have hprod_le : ∏ i ∈ Finset.range k, (1 - δ i) ≤ 1 :=
    Finset.prod_le_one fun _ _ => tsub_le_self
  have hq1 : ENNReal.ofReal (Real.exp (-((ε' - ρ) ^ 2 / (4 * ρ))) /
      (1 + (ε' - ρ) / (2 * ρ))) ≤ 1 := by
    refine ENNReal.ofReal_le_one.mpr ?_
    have hden : 1 ≤ 1 + (ε' - ρ) / (2 * ρ) := by
      linarith [div_nonneg (sub_nonneg.mpr hρε') (by positivity : (0 : ℝ) ≤ 2 * ρ)]
    have hnum : Real.exp (-((ε' - ρ) ^ 2 / (4 * ρ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    exact (div_le_self (Real.exp_pos _).le hden).trans hnum
  have hdp := (DifferentiallyPrivate.approxZeroConcentratedDP_adaptiveComposition hAdj k
    h).differentiallyPrivate_exp_sq_div hρ hρε'
  rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hprod_le,
    one_sub_mul_one_sub_add_mul hprod_le hq1] at hdp

/-- **Heterogeneous adaptive composition in explicit `δ'` form** [BunSteinke2016, §8.3,
Corollary 8.9 and Lemma 3.5]: if round `i < k` is `(ε i, δ i)`-DP for a symmetric adjacency
relation, then for every `0 < δ'`, the `k`-round adaptive transcript is
`(ρ + 2 * √(ρ * log (1 / δ')), 1 - (1 - ofReal δ') * ∏ i < k, (1 - δ i))`-DP where
`ρ = ∑ i < k, (ε i)² / 2`. -/
theorem DifferentiallyPrivate.adaptiveComposition_approxZCDP
    {M : List R → D → PMF R} {ε : ℕ → ℝ} {δ : ℕ → ℝ≥0∞}
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x) (k : ℕ)
    (h : ∀ history : List R, history.length < k →
      DifferentiallyPrivate Adj (M history) (ε history.length) (δ history.length))
    {δ' : ℝ} (hδ' : 0 < δ') :
    DifferentiallyPrivate Adj (Privacy.adaptiveComposition M k)
      ((∑ i ∈ Finset.range k, (ε i) ^ 2 / 2) +
        2 * Real.sqrt ((∑ i ∈ Finset.range k, (ε i) ^ 2 / 2) * Real.log (1 / δ')))
      (1 - (1 - ENNReal.ofReal δ') * ∏ i ∈ Finset.range k, (1 - δ i)) := by
  rcases le_total δ' 1 with hδ'1 | h1δ'
  · have hprod_le : ∏ i ∈ Finset.range k, (1 - δ i) ≤ 1 :=
      Finset.prod_le_one fun _ _ => tsub_le_self
    have hdp := (DifferentiallyPrivate.approxZeroConcentratedDP_adaptiveComposition hAdj k
      h).differentiallyPrivate hδ'
    rwa [ENNReal.sub_sub_cancel ENNReal.one_ne_top hprod_le,
      one_sub_mul_one_sub_add_mul hprod_le (ENNReal.ofReal_le_one.mpr hδ'1)] at hdp
  · rw [tsub_eq_zero_of_le (ENNReal.one_le_ofReal.mpr h1δ'), zero_mul, tsub_zero]
    exact DifferentiallyPrivate.iff_hockeyStick_le.mpr fun _ _ _ =>
      Probability.PMF.hockeyStick_le_one _ _ _

end FromApproxDP

end Cslib.Privacy
