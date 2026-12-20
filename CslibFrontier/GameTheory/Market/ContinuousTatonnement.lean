/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Market.EllipsoidWGS
public import CslibFrontier.GameTheory.Market.GaleNikaidoDebreu
public import CslibFrontier.GameTheory.Market.GrossSubstitutes
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
import CslibFrontier.Foundations.Analysis.ODE.Lyapunov
import CslibFrontier.GameTheory.Market.Existence
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continuous-time linear-speed Walrasian tâtonnement and global stability under gross substitutes

Building on `CslibFrontier.GameTheory.Market.EllipsoidWGS` (`IsContinuousTatonnementOn` and
`tatonnementLyapunov`), `CslibFrontier.GameTheory.Market.GrossSubstitutes`
(`IsWeakGrossSubstitutes.expenditure_pos_of_not_isWalrasianEquilibrium`), and
`CslibFrontier.Foundations.Analysis.ODE.Lyapunov`, this module formalizes **intermediate
linear-speed Lean variants** of continuous-time Walrasian tâtonnement `dp_g/dt = α_g Z_g(p(t))`
for #8637 (restricted to constant positive linear speeds `α g > 0` rather than general
sign-preserving adjustment rules `k(Z(p))`, and pending primary-source verification and
`CslibFrontierResults/` registration for [ArrowBlockHurwicz1959] and [ArrowHurwicz1960a]):

1. **Core ODE properties:**
   * `posOrthant`, `isOpen_posOrthant`: the strictly positive price orthant.
   * `IsContinuousTatonnementOn.isIntegralCurveOn`: equivalence with `IsIntegralCurveOn`.
   * `isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn`,
     `eq_const_of_isContinuousTatonnementOn_isWalrasianEquilibrium`: rest points coincide with
     positive Walrasian equilibria under Walras's law, and locally Lipschitz trajectories meeting
     an equilibrium stay constant thereafter.
   * `tatonnementLyapunov_zero_const_on_Icc`, `tatonnementLyapunov_zero_eq_const`,
     `sum_sq_eq_of_isContinuousTatonnementOn`: Walras's law conservation of the weighted Euclidean
     norm squared `∑ g, (p t g)^2 / α g` (and `∑ g, (p t g)^2` at unit speed).
   * `IsContinuousTatonnementOn.smul_comp_div`: radial time-scaling invariance from degree-`0`
     homogeneity (`q(t) = c • p (t / c)`).
   * `locallyLipschitzOn_posOrthant_of_contDiffOn`, `exists_local_isContinuousTatonnementOn`,
     `eqOn_Ici_of_isContinuousTatonnementOn`: `C¹` local Lipschitz criterion, Picard–Lindelöf
     local existence, and forward uniqueness.
2. **Intermediate linear-speed global stability under gross substitutes** (for #8637; linear
   adjustment speeds `α g * Z p g`; historical background [ArrowBlockHurwicz1959],
   [ArrowHurwicz1960a], [CodenottiVaradarajan2007], Sections 6.1.2 & 6.3.1, pending
   primary-source verification and `register_result`):
   * `hasDerivAt_sum_sq_sub_of_isContinuousTatonnementOn`: exact Euclidean Lyapunov identity
     `d/dt ∑ g, (p t g - pHat g)^2 = -2 * expenditure pHat (Z (p t))`.
   * `forall_mul_le_of_isIntegralCurveOn_isWeakGrossSubstitutes`: intrinsic positive lower barrier
     along WGS trajectories (`m₀ * pHat g ≤ γ t g`).
   * `existsUnique_isContinuousTatonnementOn_of_isWeakGrossSubstitutes`,
     `exists_tendsto_equilibrium_of_isWeakGrossSubstitutes`: global forward existence, uniqueness,
     and convergence under WGS for linear speeds `α g * Z p g`.
   * `existsUnique_tatonnement_of_isGrossSubstitutes`,
     `exists_tendsto_smul_of_isGrossSubstitutes`: global existence, uniqueness, and ray convergence
     under strict GS for linear speeds `α g * Z p g`.
   * `CobbDouglasExchangeMarket.locallyLipschitzOn_excessDemandFn`, `cobbDouglas_eq_price_pos`,
     `CobbDouglasExchangeMarket.exists_isWalrasianEquilibrium`,
     `CobbDouglasExchangeMarket.existsUnique_tatonnement_and_tendsto`: end-to-end instantiation on
     positive Cobb–Douglas exchange economies.

## Main definitions

* `Cslib.GameTheory.Market.posOrthant`: the strictly positive price orthant `{p | ∀ g, 0 < p g}`.

## Main results

* `Cslib.GameTheory.Market.isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.tatonnementLyapunov_zero_const_on_Icc`,
  `Cslib.GameTheory.Market.tatonnementLyapunov_zero_eq_const`,
  `Cslib.GameTheory.Market.sum_sq_eq_of_isContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.IsContinuousTatonnementOn.smul_comp_div`: rest-point characterization,
  Walras's law norm conservation, and radial homogeneity invariance.
* `Cslib.GameTheory.Market.locallyLipschitzOn_posOrthant_of_contDiffOn`,
  `Cslib.GameTheory.Market.exists_local_isContinuousTatonnementOn`,
  `Cslib.GameTheory.Market.eqOn_Ici_of_isContinuousTatonnementOn`: `C¹` local Lipschitz criterion,
  local Picard–Lindelöf existence, and uniqueness.
* `Cslib.GameTheory.Market.tatonnementLyapunov_coercive`,
  `Cslib.GameTheory.Market.forall_mul_le_of_isIntegralCurveOn_isWeakGrossSubstitutes`,
  `Cslib.GameTheory.Market.existsUnique_isContinuousTatonnementOn_of_isWeakGrossSubstitutes`,
  `Cslib.GameTheory.Market.exists_tendsto_equilibrium_of_isWeakGrossSubstitutes`,
  `Cslib.GameTheory.Market.existsUnique_tatonnement_of_isGrossSubstitutes`,
  `Cslib.GameTheory.Market.exists_tendsto_smul_of_isGrossSubstitutes`,
  `Cslib.GameTheory.Market.CobbDouglasExchangeMarket.existsUnique_tatonnement_and_tendsto`:
  intermediate linear-speed WGS/GS global existence, uniqueness, and convergence plus Cobb–Douglas
  client.

## References

* [ArrowBlockHurwicz1959] (primary PDF unverified; cited via [CodenottiVaradarajan2007];
  registration tracked in #8637)
* [ArrowHurwicz1960a] (primary PDF unverified; cited via [CodenottiVaradarajan2007];
  registration tracked in #8637)
* [CodenottiVaradarajan2007], Sections 6.1.2 and 6.3.1, pp. 137–138, 143–144
-/

public section

namespace Cslib.GameTheory.Market

open Finset Filter Metric Set Topology
open Cslib.ForMathlib (exists_hasDerivAt_Ici_of_isCompact_invariant
  exists_tendsto_of_lyapunov_family)
open scoped BigOperators NNReal

section OrthantAndEquivalences

variable {G : Type*}

/-- The strictly positive price orthant `{p : G → ℝ | ∀ g, 0 < p g}`. -/
@[expose] def posOrthant (G : Type*) : Set (G → ℝ) :=
  {p | ∀ g, 0 < p g}

theorem isOpen_posOrthant [Finite G] : IsOpen (posOrthant G) := by
  have h : posOrthant G = ⋂ g : G, (fun p : G → ℝ => p g) ⁻¹' Ioi 0 := by
    ext p
    simp [posOrthant]
  rw [h]
  exact isOpen_iInter_of_finite fun g => isOpen_Ioi.preimage (continuous_apply g)

theorem IsContinuousTatonnementOn.isIntegralCurveOn [Fintype G] {Z : (G → ℝ) → G → ℝ}
    {Gfn : G → ℝ → ℝ} {s : Set ℝ} {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z Gfn s p) :
    IsIntegralCurveOn p (fun _ q g => Gfn g (Z q g)) s := fun t ht =>
  (hasDerivAt_pi.2 (hode t ht)).hasDerivWithinAt

/-- Under Walras's law and positive adjustment speeds `α > 0`, a strictly positive price vector
`p₀` is a Walrasian equilibrium if and only if the constant curve `fun _ => p₀` solves
continuous tâtonnement on `univ`. -/
theorem isWalrasianEquilibrium_iff_const_isContinuousTatonnementOn [Fintype G]
    {Z : (G → ℝ) → G → ℝ} {α : G → ℝ} (hW : SatisfiesWalrasLaw Z) (hα : ∀ g, 0 < α g)
    {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    IsWalrasianEquilibrium Z p₀ ↔
      IsContinuousTatonnementOn Z (fun g z => α g * z) univ (fun _ => p₀) := by
  have hp₀' : ∀ g, 0 < p₀ g := hp₀
  rw [hW.isWalrasianEquilibrium_iff_eq_zero, and_iff_right hp₀']
  constructor
  · intro hz t _ g
    rw [hz, Pi.zero_apply]
    dsimp only
    rw [mul_zero]
    exact hasDerivAt_const (x := t) (c := p₀ g)
  · intro hode
    funext g
    have h0 := (hode 0 (mem_univ 0) g).unique (hasDerivAt_const (x := (0 : ℝ)) (c := p₀ g))
    exact (mul_eq_zero.1 h0).resolve_left (hα g).ne'

end OrthantAndEquivalences

/-- Continuity of `tatonnementLyapunov α pHat` on price vectors `G → ℝ`. -/
theorem continuous_tatonnementLyapunov {G : Type*} [Fintype G] (α pHat : G → ℝ) :
    Continuous (tatonnementLyapunov α pHat) := by
  have heq : tatonnementLyapunov α pHat =
      fun q => (1 / 2 : ℝ) * ∑ g : G, (q g - pHat g) ^ 2 / α g :=
    funext fun q => tatonnementLyapunov_eq α pHat q
  rw [heq]
  exact continuous_const.mul (continuous_finsetSum Finset.univ fun g _ =>
    (((continuous_apply g : Continuous fun q : G → ℝ => q g).sub
      continuous_const).pow 2).div_const (α g))

section ConservationAndInvariance

variable {G : Type*} [Fintype G]

/-- Under Walras's law, `∑ g, γ t g ^ 2 / α g` is constant along any positive integral curve of
continuous tâtonnement on `[a, b]`. -/
theorem tatonnementLyapunov_zero_const_on_Icc {Z : (G → ℝ) → G → ℝ} {α : G → ℝ}
    {γ : ℝ → G → ℝ} {a b C₀ : ℝ} (hW : SatisfiesWalrasLaw Z) (hα : ∀ g, 0 < α g)
    (hγd : IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc a b))
    (hγU : ∀ t ∈ Icc a b, γ t ∈ posOrthant G) (ha : ∑ g : G, γ a g ^ 2 / α g = C₀) :
    ∀ t ∈ Icc a b, ∑ g : G, γ t g ^ 2 / α g = C₀ := by
  have hd : ∀ t ∈ Ico a b, HasDerivWithinAt (fun τ => tatonnementLyapunov α 0 (γ τ)) 0 (Ici t) t :=
    fun t ht => by
      have hd_pi := hasDerivWithinAt_pi.1 ((hγd t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ht))
      have hterm : ∀ g : G, HasDerivWithinAt (fun τ => (γ τ g - 0) ^ 2 / α g)
          (2 * (γ t g * Z (γ t) g)) (Ici t) t := fun g => by
        have hsq := ((hd_pi g).sub_const 0).pow 2
        convert hsq.div_const (α g) using 1
        simp only [sub_zero, Nat.reduceSub, pow_one]
        push_cast
        field_simp [(hα g).ne']
      have hsum : HasDerivWithinAt (fun τ => (1 / 2 : ℝ) * ∑ g : G, (γ τ g - 0) ^ 2 / α g)
          ((1 / 2 : ℝ) * ∑ g : G, 2 * (γ t g * Z (γ t) g)) (Ici t) t :=
        (HasDerivWithinAt.fun_sum (u := Finset.univ) fun g _ => hterm g).const_mul (1 / 2 : ℝ)
      have h0 : (1 / 2 : ℝ) * ∑ g : G, 2 * (γ t g * Z (γ t) g) = 0 := by
        have hwt := hW (hγU t (Ico_subset_Icc_self ht))
        rw [expenditure_eq_sum] at hwt
        calc (1 / 2 : ℝ) * ∑ g : G, 2 * (γ t g * Z (γ t) g)
            = ∑ g : G, γ t g * Z (γ t) g := by
                rw [mul_sum]
                exact sum_congr rfl fun g _ => by ring
          _ = 0 := hwt
      have hfun : (fun τ => tatonnementLyapunov α 0 (γ τ)) =
          fun τ => (1 / 2 : ℝ) * ∑ g : G, (γ τ g - 0) ^ 2 / α g :=
        funext fun τ => by simp only [tatonnementLyapunov_eq, Pi.zero_apply]
      rw [hfun]
      exact hsum.congr_deriv h0
  have hcont : ContinuousOn (fun τ => tatonnementLyapunov α 0 (γ τ)) (Icc a b) :=
    (continuous_tatonnementLyapunov α 0).comp_continuousOn hγd.continuousOn
  intro t ht
  have hconst := constant_of_has_deriv_right_zero hcont hd t ht
  simp only [tatonnementLyapunov_eq, Pi.zero_apply, sub_zero] at hconst
  linarith

/-- **Walras's law conservation** for continuous tâtonnement on `Ici 0`:
`∑ g, (p t g)^2 / α g = ∑ g, (p 0 g)^2 / α g` for all `t ≥ 0`. -/
theorem tatonnementLyapunov_zero_eq_const {Z : (G → ℝ) → G → ℝ} {α : G → ℝ} {p : ℝ → G → ℝ}
    (hW : SatisfiesWalrasLaw Z) (hα : ∀ g, 0 < α g)
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant G) {t : ℝ} (ht : 0 ≤ t) :
    ∑ g : G, p t g ^ 2 / α g = ∑ g : G, p 0 g ^ 2 / α g :=
  tatonnementLyapunov_zero_const_on_Icc hW hα (hode.isIntegralCurveOn.mono Icc_subset_Ici_self)
    (fun s hs => hp s hs.1) rfl t ⟨ht, le_rfl⟩

/-- At unit adjustment speed, Walras's law conserves the Euclidean norm squared
`∑ g, (p t g)^2 = ∑ g, (p 0 g)^2` along every positive trajectory. -/
theorem sum_sq_eq_of_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ} {p : ℝ → G → ℝ}
    (hW : SatisfiesWalrasLaw Z) (hode : IsContinuousTatonnementOn Z (fun _ z => z) (Ici 0) p)
    (hp : ∀ t ≥ 0, p t ∈ posOrthant G) {t : ℝ} (ht : 0 ≤ t) :
    ∑ g : G, p t g ^ 2 = ∑ g : G, p 0 g ^ 2 := by
  have h := tatonnementLyapunov_zero_eq_const hW (fun _ => one_pos)
    (fun s hs g => by simpa only [one_mul] using hode s hs g) hp ht
  simpa only [div_one] using h

omit [Fintype G] in
/-- **Radial scaling invariance** from degree-`0` homogeneity: if `p` solves continuous
tâtonnement on `s` in `posOrthant G`, then for any `c > 0`, `t ↦ c • p (t / c)` solves
continuous tâtonnement on `{t | t / c ∈ s}`. -/
theorem IsContinuousTatonnementOn.smul_comp_div {Z : (G → ℝ) → G → ℝ} {Gfn : G → ℝ → ℝ}
    {s : Set ℝ} {p : ℝ → G → ℝ} (hH : IsHomogeneousDegZero Z)
    (hode : IsContinuousTatonnementOn Z Gfn s p)
    (hp : ∀ t ∈ s, p t ∈ posOrthant G) {c : ℝ} (hc : 0 < c) :
    IsContinuousTatonnementOn Z Gfn {t | t / c ∈ s}
      (fun t => c • p (t / c)) := by
  intro t ht g
  have hdiv : HasDerivAt (fun τ : ℝ => τ / c) (1 / c) t := by
    simpa only [one_div] using (hasDerivAt_id' t).div_const c
  have hcomp : HasDerivAt (fun τ => p (τ / c) g) ((1 / c) * Gfn g (Z (p (t / c)) g)) t := by
    simpa only [Function.comp_def, smul_eq_mul] using (hode (t / c) ht g).scomp t hdiv
  have hmul := hcomp.const_mul c
  have hH_eq : Z (c • p (t / c)) g = Z (p (t / c)) g := by
    rw [hH hc (hp (t / c) ht)]
  have hderiv_eq : c * ((1 / c) * Gfn g (Z (p (t / c)) g)) = Gfn g (Z (c • p (t / c)) g) := by
    rw [hH_eq]
    field_simp [hc.ne']
  simpa only [Pi.smul_apply, smul_eq_mul, hderiv_eq] using hmul

end ConservationAndInvariance

section LocalExistenceAndUniqueness

variable {G : Type*} [Fintype G]

/-- Every function `f : (G → ℝ) → G → ℝ` whose coordinates are `C¹` (`ContDiffOn ℝ 1`) on
`posOrthant G` is locally Lipschitz on `posOrthant G`. -/
theorem locallyLipschitzOn_posOrthant_of_contDiffOn {f : (G → ℝ) → G → ℝ}
    (hf : ∀ g : G, ContDiffOn ℝ 1 (fun p => f p g) (posOrthant G)) :
    LocallyLipschitzOn (posOrthant G) f := by
  have hconv : Convex ℝ (posOrthant G) := by
    rw [show posOrthant G = Set.pi univ fun _ => Ioi (0 : ℝ) from by ext; simp [posOrthant]]
    exact convex_pi fun _ _ => convex_Ioi 0
  exact ContDiffOn.locallyLipschitzOn hconv (contDiffOn_pi.2 hf)

private lemma locallyLipschitzOn_smul_speed {Z : (G → ℝ) → G → ℝ} (α : G → ℝ)
    (hLip : LocallyLipschitzOn (posOrthant G) Z) :
    LocallyLipschitzOn (posOrthant G) (fun p g => α g * Z p g) := by
  intro p₀ hp₀
  obtain ⟨K, s, hs, hlip⟩ := hLip hp₀
  set M : ℝ≥0 := Finset.univ.sup fun g : G => ‖α g‖₊
  refine ⟨M * K, s, hs, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  refine (dist_pi_le_iff (by positivity)).2 fun g => ?_
  have hMg : ‖α g‖ ≤ (M : ℝ) := by
    simpa only [← coe_nnNorm, NNReal.coe_le_coe] using
      Finset.le_sup (f := fun k : G => ‖α k‖₊) (mem_univ g)
  have hdist : dist (Z x g) (Z y g) ≤ (K : ℝ) * dist x y :=
    (dist_le_pi_dist (Z x) (Z y) g).trans (hlip.dist_le_mul x hx y hy)
  calc dist (α g * Z x g) (α g * Z y g)
      = ‖α g‖ * dist (Z x g) (Z y g) := by
          rw [Real.dist_eq, ← mul_sub, abs_mul, Real.norm_eq_abs, Real.dist_eq]
    _ ≤ (M : ℝ) * ((K : ℝ) * dist x y) :=
          mul_le_mul hMg hdist dist_nonneg (by positivity)
    _ = ((M * K : ℝ≥0) : ℝ) * dist x y := by
          push_cast
          ring

/-- **Local Picard–Lindelöf existence** for continuous tâtonnement starting at any
`p₀ ∈ posOrthant G`. -/
theorem exists_local_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (α : G → ℝ)
    {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    ∃ ε > (0 : ℝ), ∃ p : ℝ → G → ℝ, p 0 = p₀ ∧
      IsContinuousTatonnementOn Z (fun g z => α g * z) (Ioo (-ε) ε) p ∧
      ∀ t ∈ Ioo (-ε) ε, p t ∈ posOrthant G := by
  obtain ⟨r, hr, ε, hε, _, _, hsubU, _, _, hpl⟩ :=
    Cslib.ForMathlib.exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn isOpen_posOrthant
      (locallyLipschitzOn_smul_speed α hLip) hp₀ 0
  obtain ⟨p, hp0, hpd, hpball⟩ := hpl p₀ (mem_closedBall_self (half_pos hr).le)
  refine ⟨ε, hε, p, hp0, fun t ht => ?_, fun t ht => ?_⟩
  · have hmem : t ∈ Icc (0 - ε) (0 + ε) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hnhd : Icc (0 - ε) (0 + ε) ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    exact hasDerivAt_pi.1 ((hpd t hmem).hasDerivAt hnhd)
  · exact hsubU (hpball t ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- **Forward uniqueness** of continuous tâtonnement trajectories inside `posOrthant G`. -/
theorem eqOn_Ici_of_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) {α : G → ℝ} {p q : ℝ → G → ℝ}
    (hp_ode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp_pos : ∀ t ≥ 0, p t ∈ posOrthant G)
    (hq_ode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) q)
    (h0 : p 0 = q 0) : EqOn p q (Ici 0) :=
  Cslib.ForMathlib.IsIntegralCurveOn.eqOn_Ici_of_locallyLipschitzOn isOpen_posOrthant
    (locallyLipschitzOn_smul_speed α hLip) hp_ode.isIntegralCurveOn hp_pos
    hq_ode.isIntegralCurveOn h0

/-- Any forward continuous tâtonnement trajectory visiting an equilibrium at `t₀ ≥ 0` stays
constant for all `t ≥ t₀`. -/
theorem eq_const_of_isContinuousTatonnementOn_isWalrasianEquilibrium {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hW : SatisfiesWalrasLaw Z) {α : G → ℝ}
    {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    (heq : IsWalrasianEquilibrium Z (p t₀)) : ∀ t ≥ t₀, p t = p t₀ := by
  have hconst : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici t₀) (fun _ => p t₀) :=
    fun t _ g => by
      have hz : Z (p t₀) = 0 := hW.eq_zero_of_isWalrasianEquilibrium heq
      rw [hz, Pi.zero_apply]
      dsimp only
      rw [mul_zero]
      exact hasDerivAt_const (x := t) (c := p t₀ g)
  have hsub : Ici t₀ ⊆ Ici 0 := Ici_subset_Ici.2 ht₀
  exact fun t ht => (Cslib.ForMathlib.IsIntegralCurveOn.eqOn_Ici_of_locallyLipschitzOn
    isOpen_posOrthant (locallyLipschitzOn_smul_speed α hLip) hconst.isIntegralCurveOn
    (fun _ _ => heq.1) (hode.isIntegralCurveOn.mono hsub) rfl ht).symm

end LocalExistenceAndUniqueness

section GrossSubstitutesStability

variable {G : Type*} [Fintype G]

/-- **Arrow–Block–Hurwicz Euclidean Lyapunov derivative** at unit adjustment speed:
`d/dt ∑ g, (p t g - pHat g)^2 = -2 * expenditure pHat (Z (p t))`. -/
theorem hasDerivAt_sum_sq_sub_of_isContinuousTatonnementOn {Z : (G → ℝ) → G → ℝ}
    {pHat : G → ℝ} {s : Set ℝ} {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun _ z => z) s p)
    (hW : SatisfiesWalrasLaw Z) {t : ℝ} (ht : t ∈ s) (hp : p t ∈ posOrthant G) :
    HasDerivAt (fun τ => ∑ g : G, (p τ g - pHat g) ^ 2)
      (-2 * expenditure pHat (Z (p t))) t := by
  have h1 := (hasDerivAt_tatonnementLyapunov (pHat := pHat)
    (fun τ hτ g => by simpa only [one_mul] using hode τ hτ g)
    (fun _ => one_pos) hW ht hp).const_mul 2
  have heq : (fun τ => 2 * tatonnementLyapunov (fun _ => 1) pHat (p τ)) =
      fun τ => ∑ g : G, (p τ g - pHat g) ^ 2 := by
    ext τ
    simp only [tatonnementLyapunov_eq, div_one]
    ring
  rw [heq] at h1
  exact h1.congr_deriv (by ring)

private lemma tatonnementLyapunov_strictAnti_on_Icc_of_isIntegralCurveOn
    {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ} {γ : ℝ → G → ℝ}
    (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) (heq : IsWalrasianEquilibrium Z pHat)
    (hα : ∀ g, 0 < α g) {ε : ℝ} (hε : 0 < ε)
    (hγd : IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc 0 ε))
    (hγU : ∀ s ∈ Icc 0 ε, γ s ∈ posOrthant G)
    (hnot : ∀ s ∈ Ioo 0 ε, ¬ IsWalrasianEquilibrium Z (γ s)) :
    tatonnementLyapunov α pHat (γ ε) < tatonnementLyapunov α pHat (γ 0) := by
  have hode_Ioo : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ioo 0 ε) γ :=
    fun s hs => hasDerivAt_pi.1 ((hγd s (Ioo_subset_Icc_self hs)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2))
  have hcont : ContinuousOn (fun τ => tatonnementLyapunov α pHat (γ τ)) (Icc 0 ε) :=
    (continuous_tatonnementLyapunov α pHat).comp_continuousOn hγd.continuousOn
  have hanti : StrictAntiOn (fun τ => tatonnementLyapunov α pHat (γ τ)) (Icc 0 ε) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 ε) hcont fun s hs => ?_
    rw [interior_Icc] at hs
    rw [(hasDerivAt_tatonnementLyapunov hode_Ioo hα hW hs (hγU s (Ioo_subset_Icc_self hs))).deriv]
    linarith [hWGS.expenditure_pos_of_not_isWalrasianEquilibrium hH hW heq
      (hγU s (Ioo_subset_Icc_self hs)) (hnot s hs)]
  exact hanti ⟨le_rfl, hε.le⟩ ⟨hε.le, le_rfl⟩ hε

/-- Sublevel coercivity of `tatonnementLyapunov α e`: small Lyapunov potential implies small
Euclidean distance to `e`. -/
theorem tatonnementLyapunov_coercive {α e : G → ℝ} (hα : ∀ g, 0 < α g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η > (0 : ℝ), ∀ q : G → ℝ, tatonnementLyapunov α e q < η → dist q e < ε := by
  rcases isEmpty_or_nonempty G with _ | _
  · refine ⟨1, one_pos, fun q _ => ?_⟩
    have hqe : q = e := funext isEmptyElim
    rw [hqe, dist_self]
    exact hε
  · set α_max : ℝ := Finset.univ.sup' Finset.univ_nonempty α
    have hα_max : 0 < α_max :=
      lt_of_lt_of_le (hα (Classical.arbitrary G)) (Finset.le_sup' α (mem_univ _))
    refine ⟨ε ^ 2 / (2 * α_max), by positivity, fun q hq => ?_⟩
    rw [dist_pi_lt_iff hε]
    intro g
    rw [Real.dist_eq]
    have hterm : (q g - e g) ^ 2 / α g ≤ 2 * tatonnementLyapunov α e q := by
      rw [tatonnementLyapunov_eq]
      have hsum := single_le_sum (f := fun k => (q k - e k) ^ 2 / α k)
        (fun k _ => div_nonneg (sq_nonneg _) (hα k).le) (mem_univ g)
      linarith
    have hαg_le : α g ≤ α_max := Finset.le_sup' α (mem_univ g)
    have hsq_lt : (q g - e g) ^ 2 < ε ^ 2 := by
      have hdiv : (q g - e g) ^ 2 / α g < ε ^ 2 / α_max := by
        calc (q g - e g) ^ 2 / α g ≤ 2 * tatonnementLyapunov α e q := hterm
          _ < 2 * (ε ^ 2 / (2 * α_max)) := by linarith
          _ = ε ^ 2 / α_max := by ring
      calc (q g - e g) ^ 2 = α g * ((q g - e g) ^ 2 / α g) :=
            (mul_div_cancel₀ _ (hα g).ne').symm
        _ < α g * (ε ^ 2 / α_max) := mul_lt_mul_of_pos_left hdiv (hα g)
        _ ≤ α_max * (ε ^ 2 / α_max) := mul_le_mul_of_nonneg_right hαg_le (by positivity)
        _ = ε ^ 2 := mul_div_cancel₀ _ hα_max.ne'
    exact abs_lt.2 (abs_lt_of_sq_lt_sq' hsq_lt hε.le)

private lemma tatonnementLyapunov_strictDec_local {Z : (G → ℝ) → G → ℝ} {α pHat : G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hWGS : IsWeakGrossSubstitutes Z)
    (heq : IsWalrasianEquilibrium Z pHat) (hα : ∀ g, 0 < α g)
    {y : G → ℝ} (hyU : y ∈ posOrthant G) (hvy : (fun g => α g * Z y g) ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ γ : ℝ → G → ℝ, γ 0 = y →
      IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc 0 ε) →
      (∀ s ∈ Icc 0 ε, γ s ∈ posOrthant G) →
      tatonnementLyapunov α pHat (γ ε) < tatonnementLyapunov α pHat y := by
  have hyZ : Z y ≠ 0 := fun hz => hvy (funext fun g => by rw [hz, Pi.zero_apply, mul_zero])
  have hcont_at : ContinuousAt Z y :=
    (hLip.continuousOn y hyU).continuousAt (isOpen_posOrthant.mem_nhds hyU)
  obtain ⟨r₀, hr₀, hball_ne⟩ := Metric.mem_nhds_iff.1 (hcont_at.preimage_mem_nhds
    (isOpen_ne.mem_nhds hyZ))
  obtain ⟨r₁, hr₁, _, _, _, L_v, _, _, hnorm, _⟩ :=
    Cslib.ForMathlib.exists_isIntegralCurveOn_Icc_of_locallyLipschitzOn isOpen_posOrthant
      (locallyLipschitzOn_smul_speed α hLip) hyU 0
  set r : ℝ := min (r₀ / 2) r₁
  have hr : 0 < r := lt_min (half_pos hr₀) hr₁
  refine ⟨(r / 2) / ((L_v : ℝ) + 1), div_pos (half_pos hr) (by positivity),
    fun ε hε γ hγ0 hγd hγU => ?_⟩
  have hLε : (L_v : ℝ) * (ε - 0) < r - 0 := by
    have h1 : (L_v : ℝ) * (ε - 0) ≤ ((L_v : ℝ) / ((L_v : ℝ) + 1)) * (r / 2) :=
      calc (L_v : ℝ) * (ε - 0)
          ≤ (L_v : ℝ) * ((r / 2) / ((L_v : ℝ) + 1)) := by
              rw [sub_zero]
              exact mul_le_mul_of_nonneg_left hε.2 L_v.coe_nonneg
        _ = ((L_v : ℝ) / ((L_v : ℝ) + 1)) * (r / 2) := by ring
    have h2 : ((L_v : ℝ) / ((L_v : ℝ) + 1)) * (r / 2) < 1 * (r / 2) :=
      mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).2 (by linarith)) (half_pos hr)
    linarith
  have hγball := Cslib.ForMathlib.IsIntegralCurveOn.mem_ball_of_norm_le hγd
    (by simpa only [hγ0] using mem_closedBall_self le_rfl)
    (fun q hq => hnorm q (closedBall_subset_closedBall (min_le_right _ _) hq)) hLε
  have hnot : ∀ s ∈ Ioo 0 ε, ¬ IsWalrasianEquilibrium Z (γ s) := fun s hs heqs =>
    hball_ne (lt_trans ((Metric.mem_ball.1 (hγball s (Ioo_subset_Icc_self hs))).trans_le
      (min_le_left _ _)) (half_lt_self hr₀))
      (hW.eq_zero_of_isWalrasianEquilibrium heqs)
  simpa only [hγ0] using tatonnementLyapunov_strictAnti_on_Icc_of_isIntegralCurveOn
    hH hW hWGS heq hα hε.1 hγd hγU hnot

private lemma eventually_gt_of_hasDerivWithinAt_Ici_pos {f : ℝ → ℝ} {s d : ℝ}
    (hf : HasDerivWithinAt f d (Ici s) s) (hd : 0 < d) :
    ∀ᶠ u in 𝓝[>] s, f s < f u := by
  have hslope := hasDerivWithinAt_iff_tendsto_slope.1 hf
  have hdiff : Ici s \ {s} = Ioi s := by
    ext u
    exact ⟨fun h => lt_of_le_of_ne h.1 (Ne.symm h.2), fun h => ⟨h.le, h.ne'⟩⟩
  rw [hdiff] at hslope
  refine ((hslope.eventually (Ioi_mem_nhds hd)).and self_mem_nhdsWithin).mono
    fun u ⟨hsl, hu⟩ => ?_
  have hus : 0 < u - s := sub_pos.2 hu
  have hsq : slope f s u = (u - s)⁻¹ * (f u - f s) := by rw [slope_def_module, smul_eq_mul]
  rw [hsq, mul_pos_iff_of_pos_left (inv_pos.2 hus)] at hsl
  linarith

private lemma wgs_min_ratio_excessDemand_nonneg {Z : (G → ℝ) → G → ℝ}
    (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) {pHat q : G → ℝ}
    (heq : IsWalrasianEquilibrium Z pHat) (hq : q ∈ posOrthant G) {j : G}
    (hmin : ∀ i, q j / pHat j ≤ q i / pHat i) : 0 ≤ Z q j := by
  set c : ℝ := q j / pHat j
  have hc : 0 < c := div_pos (hq j) (heq.1 j)
  have hle : ∀ i, (c • pHat) i ≤ q i := fun i => by
    simpa only [Pi.smul_apply, smul_eq_mul] using (le_div_iff₀ (heq.1 i)).1 (hmin i)
  have heq_j : q j = (c • pHat) j := by
    simp only [c, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ (heq.1 j).ne']
  have h0 : Z (c • pHat) j = 0 := by
    rw [hH hc heq.1, hW.eq_zero_of_isWalrasianEquilibrium heq, Pi.zero_apply]
  exact h0 ▸ hWGS (fun i => mul_pos hc (heq.1 i)) hle j heq_j

/-- **Intrinsic WGS lower barrier on `[a, b]`**: along any positive integral curve of continuous
tâtonnement on `[a, b]` in a degree-`0` homogeneous, Walras's-law, WGS system with equilibrium
`pHat`, if `m₀ * pHat ≤ γ a` then `m₀ * pHat ≤ γ t` for all `t ∈ [a, b]`. -/
theorem forall_mul_le_of_isIntegralCurveOn_isWeakGrossSubstitutes {Z : (G → ℝ) → G → ℝ}
    {α pHat : G → ℝ} {γ : ℝ → G → ℝ} {a b m₀ : ℝ}
    (hH : IsHomogeneousDegZero Z) (hW : SatisfiesWalrasLaw Z)
    (hWGS : IsWeakGrossSubstitutes Z) (heq : IsWalrasianEquilibrium Z pHat)
    (hα : ∀ g, 0 < α g)
    (hγd : IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc a b))
    (hγU : ∀ t ∈ Icc a b, γ t ∈ posOrthant G) (ha : ∀ g, m₀ * pHat g ≤ γ a g) :
    ∀ t ∈ Icc a b, ∀ g, m₀ * pHat g ≤ γ t g := by
  intro t ht g
  rcases eq_or_lt_of_le ht.1 with rfl | hat
  · exact ha g
  suffices hdiv : m₀ ≤ γ t g / pHat g from (le_div_iff₀ (heq.1 g)).1 hdiv
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε : ℝ := δ / (t - a)
  have hε : 0 < ε := div_pos hδ (sub_pos.2 hat)
  let f : G → ℝ → ℝ := fun k τ => γ τ k / pHat k + ε * (τ - a)
  have hf_cont : ∀ k, ContinuousOn (f k) (Icc a t) := fun k =>
    ((((continuous_apply k).comp_continuousOn hγd.continuousOn).mono
      (fun _ (h : _ ∈ Icc a t) => ⟨h.1, h.2.trans ht.2⟩)).div_const (pHat k)).add
      (continuousOn_const.mul (continuousOn_id.sub continuousOn_const))
  have hsub : Icc a t ⊆ {τ | ∀ k : G, m₀ ≤ f k τ} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset ?_ (fun k => ?_)
      fun s hs hpre => ?_
    · have heq_set : {τ | ∀ k : G, m₀ ≤ f k τ} ∩ Icc a t =
          Icc a t ∩ ⋂ k : G, (Icc a t ∩ (f k) ⁻¹' Ici m₀) := by
        ext τ
        simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter, Set.mem_preimage, Set.mem_Ici]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, fun k => ⟨h2, h1 k⟩⟩,
          fun ⟨h2, h1⟩ => ⟨fun k => (h1 k).2, h2⟩⟩
      rw [heq_set]
      exact isClosed_Icc.inter (isClosed_iInter fun k =>
        (hf_cont k).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
    · change m₀ ≤ γ a k / pHat k + ε * (a - a)
      rw [sub_self, mul_zero, add_zero]
      exact (le_div_iff₀ (heq.1 k)).2 (ha k)
    · have hs_self : ∀ k : G, m₀ ≤ f k s := hpre ⟨hs.1, le_rfl⟩
      have hIoc_nhd : Ioc s t ∈ 𝓝[>] s := Ioc_mem_nhdsGT hs.2
      refine Filter.eventually_all.2 fun k => ?_
      rcases lt_or_eq_of_le (hs_self k) with hlt | hmin_k
      · have hnhd : Icc a t ∈ 𝓝[>] s :=
          mem_of_superset hIoc_nhd fun u hu => ⟨hs.1.trans hu.1.le, hu.2⟩
        exact (((hf_cont k s ⟨hs.1, hs.2.le⟩).mono_of_mem_nhdsWithin hnhd).tendsto.eventually
          (Ioi_mem_nhds hlt)).mono fun _ h => h.le
      · have hmin_ratio : ∀ i, γ s k / pHat k ≤ γ s i / pHat i := fun i => by
          have hsi : m₀ ≤ γ s i / pHat i + ε * (s - a) := hs_self i
          have hsk : m₀ = γ s k / pHat k + ε * (s - a) := hmin_k
          linarith
        have hZ := wgs_min_ratio_excessDemand_nonneg hH hW hWGS heq
          (hγU s ⟨hs.1, hs.2.le.trans ht.2⟩) hmin_ratio
        have hds : HasDerivWithinAt (f k) (α k * Z (γ s) k / pHat k + ε) (Ici s) s := by
          have hd_γ := ((hasDerivWithinAt_pi.1
            (hγd s ⟨hs.1, hs.2.le.trans ht.2⟩)) k).mono_of_mem_nhdsWithin
            (Icc_mem_nhdsGE_of_mem ⟨hs.1, hs.2.trans_le ht.2⟩)
          have hd_lin : HasDerivWithinAt (fun τ => ε * (τ - a)) ε (Ici s) s := by
            simpa only [mul_one] using
              (((hasDerivAt_id' s).sub_const a).const_mul ε).hasDerivWithinAt
          exact (hd_γ.div_const (pHat k)).add hd_lin
        have hpos : 0 < α k * Z (γ s) k / pHat k + ε :=
          add_pos_of_nonneg_of_pos (div_nonneg (mul_nonneg (hα k).le hZ) (heq.1 k).le) hε
        exact (eventually_gt_of_hasDerivWithinAt_Ici_pos hds hpos).mono fun _ h =>
          (hs_self k).trans h.le
  have hft : m₀ ≤ f g t := hsub ⟨hat.le, le_rfl⟩ g
  have hεt : ε * (t - a) = δ := div_mul_cancel₀ δ (sub_pos.2 hat).ne'
  dsimp only [f] at hft
  linarith

/-- **Intermediate linear-speed global existence, uniqueness, and convergence under WGS** (for
#8637, linear adjustment speeds `α g * Z p g`, pending primary-source verification and
`register_result` for [ArrowBlockHurwicz1959] / [ArrowHurwicz1960a]): for any locally Lipschitz,
degree-`0` homogeneous, Walras's-law, WGS excess-demand system with a positive equilibrium `pHat`,
positive linear adjustment speeds `α > 0`, and initial price `p₀ ∈ posOrthant G`, there exists a
unique forward solution `p` on `[0, ∞)` staying in `posOrthant G`, and `p` converges to a
Walrasian equilibrium `pStar`. -/
theorem existsUnique_isContinuousTatonnementOn_of_isWeakGrossSubstitutes
    {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hWGS : IsWeakGrossSubstitutes Z)
    {pHat : G → ℝ} (heq : IsWalrasianEquilibrium Z pHat)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    ∃ p : ℝ → G → ℝ, p 0 = p₀ ∧
      IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p ∧
      (∀ t ≥ 0, p t ∈ posOrthant G) ∧
      (∀ q : ℝ → G → ℝ, q 0 = p₀ →
        IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) q → EqOn q p (Ici 0)) ∧
      ∃ pStar : G → ℝ, IsWalrasianEquilibrium Z pStar ∧ Tendsto p atTop (𝓝 pStar) := by
  rcases isEmpty_or_nonempty G with _ | _
  · refine ⟨fun _ => p₀, rfl, fun _ _ g => isEmptyElim g, fun _ _ g => isEmptyElim g,
      fun q _ _ _ _ => funext isEmptyElim, pHat, heq, ?_⟩
    rw [show p₀ = pHat from funext isEmptyElim]
    exact tendsto_const_nhds
  · set m₀ : ℝ := univ.inf' univ_nonempty fun k => p₀ k / pHat k
    have hm₀ : 0 < m₀ := (Finset.lt_inf'_iff _).2 fun k _ => div_pos (hp₀ k) (heq.1 k)
    set C₀ : ℝ := ∑ g : G, p₀ g ^ 2 / α g
    let K : Set (G → ℝ) := Icc (fun g => m₀ * pHat g) (fun g => Real.sqrt (α g * C₀)) ∩
      (fun q => ∑ g : G, q g ^ 2 / α g) ⁻¹' {C₀}
    have hK_comp : IsCompact K := isCompact_Icc.of_isClosed_subset (isClosed_Icc.inter
      (isClosed_singleton.preimage <| continuous_finsetSum Finset.univ fun g _ =>
        ((continuous_apply g : Continuous fun q : G → ℝ => q g).pow 2).div_const (α g)))
      inter_subset_left
    have hKU : K ⊆ posOrthant G := fun q hq g =>
      lt_of_lt_of_le (mul_pos hm₀ (heq.1 g)) (hq.1.1 g)
    have hsqrt_le : ∀ {q : G → ℝ}, (∑ g : G, q g ^ 2 / α g = C₀) →
        ∀ g, q g ≤ Real.sqrt (α g * C₀) := fun {q} hq g =>
      Real.le_sqrt_of_sq_le <| ((div_le_iff₀ (hα g)).1 <| hq ▸
        single_le_sum (fun k _ => div_nonneg (sq_nonneg _) (hα k).le) (mem_univ g)).trans_eq
        (mul_comm _ _)
    have hp₀K : p₀ ∈ K := ⟨⟨fun g => (mul_le_mul_of_nonneg_right
      (inf'_le (fun k => p₀ k / pHat k) (mem_univ g)) (heq.1 g).le).trans_eq
      (div_mul_cancel₀ (p₀ g) (heq.1 g).ne'), hsqrt_le rfl⟩, rfl⟩
    have hinv : ∀ ⦃a b : ℝ⦄ ⦃γ : ℝ → G → ℝ⦄, a ≤ b → γ a ∈ K →
        IsIntegralCurveOn γ (fun _ q g => α g * Z q g) (Icc a b) →
        (∀ t ∈ Icc a b, γ t ∈ posOrthant G) → ∀ t ∈ Icc a b, γ t ∈ K :=
      fun _ _ _ _ hγa hγd hγU t ht => by
        have hsum_const := tatonnementLyapunov_zero_const_on_Icc hW hα hγd hγU hγa.2
        exact ⟨⟨forall_mul_le_of_isIntegralCurveOn_isWeakGrossSubstitutes hH hW hWGS heq hα
          hγd hγU (fun g => hγa.1.1 g) t ht, hsqrt_le (hsum_const t ht)⟩, hsum_const t ht⟩
    obtain ⟨p, hp0, hpd, hpK⟩ := exists_hasDerivAt_Ici_of_isCompact_invariant isOpen_posOrthant
      (locallyLipschitzOn_smul_speed α hLip) hK_comp hKU hinv hp₀K
    have hp_ode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p :=
      fun t ht => hasDerivAt_pi.1 (hpd t ht)
    have hp_pos : ∀ t ≥ 0, p t ∈ posOrthant G := fun t ht => hKU (hpK t ht)
    have hanti : ∀ e, IsWalrasianEquilibrium Z e →
        AntitoneOn (fun t => tatonnementLyapunov α e (p t)) (Ici 0) :=
      fun e he t₁ ht₁ _ _ h12 => tatonnementLyapunov_antitoneOn hH hW hWGS he
        (fun t ht => hp_ode t (ht₁.trans ht.1)) hα
        (fun t ht => hp_pos t (ht₁.trans ht.1)) ⟨le_rfl, h12⟩ ⟨h12, le_rfl⟩ h12
    have heq_of_vel : ∀ {q : G → ℝ}, q ∈ K → (fun g => α g * Z q g) = 0 →
        IsWalrasianEquilibrium Z q := fun {q} hqK hq0 =>
      (hW.isWalrasianEquilibrium_iff_eq_zero).2
        ⟨hKU hqK, funext fun g => (mul_eq_zero.1 (congrFun hq0 g)).resolve_left (hα g).ne'⟩
    obtain ⟨e, heK, hve, hlim⟩ := exists_tendsto_of_lyapunov_family isOpen_posOrthant
      (locallyLipschitzOn_smul_speed α hLip) hK_comp hKU hp_ode.isIntegralCurveOn hpK
      (continuous_tatonnementLyapunov α pHat).continuousOn (hanti pHat heq)
      (fun y hyK hvy => tatonnementLyapunov_strictDec_local hLip hH hW hWGS heq hα (hKU hyK) hvy)
      (fun e heK hve => hanti e (heq_of_vel heK hve))
      (fun e _ _ => (by simp [tatonnementLyapunov_eq] : tatonnementLyapunov α e e = 0) ▸
        (continuous_tatonnementLyapunov α e).continuousWithinAt.tendsto)
      (fun e _ _ _ hε => Exists.elim (tatonnementLyapunov_coercive hα hε)
        fun η ⟨hη, hc⟩ => ⟨η, hη, fun q _ => hc q⟩)
    exact ⟨p, hp0, hp_ode, hp_pos,
      fun q hq0 hq_ode => (eqOn_Ici_of_isContinuousTatonnementOn hLip hp_ode hp_pos hq_ode
        (hp0.trans hq0.symm)).symm, e, heq_of_vel heK hve, hlim⟩

/-- **Intermediate linear-speed global convergence under weak gross substitutes** (for #8637,
linear adjustment speeds `α g * Z p g`, pending primary-source verification and `register_result`
for [ArrowBlockHurwicz1959] / [ArrowHurwicz1960a]; cf. [CodenottiVaradarajan2007], Section 6.3.1,
pp. 143–144): any forward linear-speed continuous tâtonnement trajectory starting in `posOrthant G`
in a locally Lipschitz, degree-`0` homogeneous, Walras's-law, WGS excess-demand system with a
positive equilibrium converges to a Walrasian equilibrium `pStar`. -/
theorem exists_tendsto_equilibrium_of_isWeakGrossSubstitutes {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hWGS : IsWeakGrossSubstitutes Z)
    {pHat : G → ℝ} (heq : IsWalrasianEquilibrium Z pHat)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp₀ : p 0 ∈ posOrthant G) :
    ∃ pStar : G → ℝ, IsWalrasianEquilibrium Z pStar ∧ Tendsto p atTop (𝓝 pStar) := by
  obtain ⟨q, _, _, _, huniq, pStar, heqStar, hlim⟩ :=
    existsUnique_isContinuousTatonnementOn_of_isWeakGrossSubstitutes hLip hH hW hWGS heq hα hp₀
  have heq_pq : EqOn p q (Ici 0) := huniq p rfl hode
  exact ⟨pStar, heqStar, hlim.congr'
    ((eventually_ge_atTop (0 : ℝ)).mono fun t ht => (heq_pq ht).symm)⟩

/-- **Intermediate linear-speed global convergence to the unique equilibrium ray under strict GS**
(for #8637, linear adjustment speeds `α g * Z p g`, pending primary-source verification and
`register_result` for [ArrowBlockHurwicz1959] / [ArrowHurwicz1960a]): under strict gross
substitutability, every forward linear-speed continuous tâtonnement trajectory starting in
`posOrthant G` converges to `c • pHat` for some `c > 0`. -/
theorem exists_tendsto_smul_of_isGrossSubstitutes [Nonempty G] {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hGS : IsGrossSubstitutes Z)
    {pHat : G → ℝ} (heq : IsWalrasianEquilibrium Z pHat)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) {p : ℝ → G → ℝ}
    (hode : IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p)
    (hp₀ : p 0 ∈ posOrthant G) :
    ∃ c : ℝ, 0 < c ∧ Tendsto p atTop (𝓝 (c • pHat)) := by
  obtain ⟨pStar, heqStar, hlim⟩ := exists_tendsto_equilibrium_of_isWeakGrossSubstitutes
    hLip hH hW hGS.isWeakGrossSubstitutes heq hα hode hp₀
  obtain ⟨c, hc, rfl⟩ := hGS.eq_smul_of_isWalrasianEquilibrium hH hW heq heqStar
  exact ⟨c, hc, hlim⟩

/-- **Intermediate linear-speed global existence, uniqueness, and ray convergence under strict GS**
(for #8637, linear adjustment speeds `α g * Z p g`): under strict gross substitutability, every
positive initial price `p₀` generates a unique forward solution on `[0, ∞)` converging to
`c • pHat` for some `c > 0`. -/
theorem existsUnique_tatonnement_of_isGrossSubstitutes [Nonempty G] {Z : (G → ℝ) → G → ℝ}
    (hLip : LocallyLipschitzOn (posOrthant G) Z) (hH : IsHomogeneousDegZero Z)
    (hW : SatisfiesWalrasLaw Z) (hGS : IsGrossSubstitutes Z)
    {pHat : G → ℝ} (heq : IsWalrasianEquilibrium Z pHat)
    {α : G → ℝ} (hα : ∀ g, 0 < α g) {p₀ : G → ℝ} (hp₀ : p₀ ∈ posOrthant G) :
    ∃ p : ℝ → G → ℝ, p 0 = p₀ ∧
      IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) p ∧
      (∀ t ≥ 0, p t ∈ posOrthant G) ∧
      (∀ q : ℝ → G → ℝ, q 0 = p₀ →
        IsContinuousTatonnementOn Z (fun g z => α g * z) (Ici 0) q → EqOn q p (Ici 0)) ∧
      ∃ c : ℝ, 0 < c ∧ Tendsto p atTop (𝓝 (c • pHat)) := by
  obtain ⟨p, hp0, hode, hp_pos, huniq, pStar, heqStar, hlim⟩ :=
    existsUnique_isContinuousTatonnementOn_of_isWeakGrossSubstitutes
      hLip hH hW hGS.isWeakGrossSubstitutes heq hα hp₀
  obtain ⟨c, hc, rfl⟩ := hGS.eq_smul_of_isWalrasianEquilibrium hH hW heq heqStar
  exact ⟨p, hp0, hode, hp_pos, huniq, c, hc, hlim⟩

end GrossSubstitutesStability

section CobbDouglasClient

variable {I G : Type*} [Fintype I] [Fintype G]

/-- The aggregate excess-demand function `E.excessDemandFn` of a Cobb–Douglas exchange economy
is locally Lipschitz on `posOrthant G`. -/
theorem CobbDouglasExchangeMarket.locallyLipschitzOn_excessDemandFn
    (E : CobbDouglasExchangeMarket I G) :
    LocallyLipschitzOn (posOrthant G) E.excessDemandFn := by
  refine locallyLipschitzOn_posOrthant_of_contDiffOn fun g => ?_
  have hcoord : ∀ k : G, ContDiffOn ℝ 1 (fun p : G → ℝ => p k) (posOrthant G) := fun k =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : G => ℝ) k).contDiff.contDiffOn
  have hexp : ∀ i : I,
      ContDiffOn ℝ 1 (fun p : G → ℝ => expenditure p (E.endowment i)) (posOrthant G) :=
    fun i => by
      simp_rw [expenditure_eq_sum]
      exact ContDiffOn.sum fun k _ => (hcoord k).mul contDiffOn_const
  have hfun : (fun p => E.excessDemandFn p g) =
      fun p => (∑ i : I, E.weight i g * expenditure p (E.endowment i) / p g) -
        E.toExchangeMarket.totalSupply g :=
    funext fun p => E.excessDemandFn_eq p g
  rw [hfun]
  exact (ContDiffOn.sum fun i _ =>
    (contDiffOn_const.mul (hexp i)).div (hcoord g) fun p hp => (hp g).ne').sub contDiffOn_const

/-- In any Cobb–Douglas exchange economy with strictly positive endowments and expenditure weights,
every competitive equilibrium price vector is strictly positive. -/
theorem cobbDouglas_eq_price_pos [Nonempty I]
    (E : CobbDouglasExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) (hw : ∀ i g, 0 < E.weight i g)
    {x : I → G → ℝ} {p : G → ℝ}
    (heq : E.toExchangeMarket.IsCompetitiveEquilibrium x p) : ∀ g : G, 0 < p g := by
  classical
  intro g
  refine lt_of_le_of_ne (heq.1 g) fun hg0 => ?_
  obtain ⟨i₀⟩ := ‹Nonempty I›
  have hdem0 := (E.toExchangeMarket.mem_demandSet).1 (heq.2.1 i₀)
  have hlns : IsLocallyNonsatiated (E.toExchangeMarket.utility i₀) := by
    rw [E.toExchangeMarket_utility]
    exact isLocallyNonsatiated_cobbDouglasUtility (E.weight_nonneg i₀) ⟨g, hw i₀ g⟩
  obtain ⟨g₁, hpg₁⟩ := hlns.exists_price_pos_of_mem_demandSet heq.1 hdem0
  have hsum_nn : 0 ≤ ∑ k : G, p k := sum_nonneg fun k _ => heq.1 k
  have hinc_pos : 0 < E.toExchangeMarket.income p i₀ := by
    rw [E.toExchangeMarket.income_eq, expenditure_eq_sum, E.toExchangeMarket_endowment]
    exact sum_pos' (fun k _ => mul_nonneg (heq.1 k) (E.endowment_nonneg i₀ k))
      ⟨g₁, mem_univ g₁, mul_pos hpg₁ (hend i₀ g₁)⟩
  let M : ℝ := E.toExchangeMarket.income p i₀
  let b₀ : G → ℝ := fun _ => M / (∑ k : G, p k + 1)
  have hb₀_pos : ∀ k, 0 < b₀ k := fun k => div_pos hinc_pos (by linarith)
  have hb₀_feas : E.toExchangeMarket.IsBudgetFeasible p i₀ b₀ := by
    refine ⟨fun k => (hb₀_pos k).le, ?_⟩
    rw [expenditure_eq_sum, ← sum_mul, mul_div_left_comm]
    exact mul_le_of_le_one_right hinc_pos.le ((div_le_one (by linarith)).2 (by linarith))
  rw [mem_demandSet, E.toExchangeMarket_utility] at hdem0
  have hb₀_u : 0 < cobbDouglasUtility (E.weight i₀) b₀ := by
    rw [cobbDouglasUtility_eq_prod]
    exact prod_pos fun k _ => Real.rpow_pos_of_pos (hb₀_pos k) _
  have hu_pos : 0 < cobbDouglasUtility (E.weight i₀) (x i₀) :=
    hb₀_u.trans_le (hdem0.2 b₀ hb₀_feas)
  have hx_pos : ∀ k, 0 < x i₀ k := fun k => by
    refine lt_of_le_of_ne (hdem0.1.1 k) fun hxk0 => ?_
    have hu0 : cobbDouglasUtility (E.weight i₀) (x i₀) = 0 := by
      rw [cobbDouglasUtility_eq_prod]
      exact prod_eq_zero (mem_univ k) (by rw [← hxk0, Real.zero_rpow (hw i₀ k).ne'])
    linarith
  let b' : G → ℝ := Function.update (x i₀) g (x i₀ g + 1)
  have hb'_nn : ∀ k, 0 ≤ b' k := fun k => by
    by_cases hk : k = g
    · rw [hk]
      simpa only [b', Function.update_self] using (by linarith [hx_pos g] : 0 ≤ x i₀ g + 1)
    · simpa only [b', Function.update_of_ne hk] using (hx_pos k).le
  have hb'_exp : expenditure p b' = expenditure p (x i₀) := by
    simp only [b', expenditure_eq_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : k = g
    · rw [hk, ← hg0, zero_mul, zero_mul]
    · simp [hk]
  have hb'_lt :
      cobbDouglasUtility (E.weight i₀) (x i₀) < cobbDouglasUtility (E.weight i₀) b' := by
    simp only [cobbDouglasUtility_eq_prod]
    rw [← mul_prod_erase univ (fun k => (x i₀ k) ^ E.weight i₀ k) (mem_univ g),
      ← mul_prod_erase univ (fun k => (b' k) ^ E.weight i₀ k) (mem_univ g)]
    have hrest : ∏ k ∈ univ.erase g, (b' k) ^ E.weight i₀ k =
        ∏ k ∈ univ.erase g, (x i₀ k) ^ E.weight i₀ k :=
      prod_congr rfl fun k hk => by simp [b', (mem_erase.1 hk).1]
    rw [hrest]
    refine mul_lt_mul_of_pos_right ?_ (prod_pos fun k _ => Real.rpow_pos_of_pos (hx_pos k) _)
    simpa [b'] using Real.rpow_lt_rpow (hx_pos g).le (by linarith) (hw i₀ g)
  linarith [hdem0.2 b' ⟨hb'_nn, hb'_exp.symm ▸ hdem0.1.2⟩]

/-- Existence of a positive Walrasian equilibrium for any Cobb–Douglas exchange economy with
strictly positive endowments and expenditure weights. -/
theorem CobbDouglasExchangeMarket.exists_isWalrasianEquilibrium [Nonempty I] [Nonempty G]
    (E : CobbDouglasExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) (hw : ∀ i g, 0 < E.weight i g) :
    ∃ p ∈ priceSimplex G, IsWalrasianEquilibrium E.excessDemandFn p := by
  classical
  have hcont : ∀ i, ContinuousOn (E.toExchangeMarket.utility i) {b | ∀ g, 0 ≤ b g} := fun i => by
    rw [E.toExchangeMarket_utility]
    exact (continuous_cobbDouglasUtility (E.weight_nonneg i)).continuousOn
  obtain ⟨x, p, hp, heq⟩ := E.toExchangeMarket.exists_isCompetitiveEquilibrium
    (fun i g => by rw [E.toExchangeMarket_endowment]; exact hend i g) hcont
    (fun i => by
      rw [E.toExchangeMarket_utility]
      exact HasConvexPreferences.of_concaveOn
        (concaveOn_cobbDouglasUtility (E.weight_nonneg i) (E.sum_weight i)))
    (fun i => by
      rw [E.toExchangeMarket_utility]
      exact isLocallyNonsatiated_cobbDouglasUtility (E.weight_nonneg i)
        ⟨Classical.arbitrary G, hw i _⟩)
  have hp_pos : ∀ g : G, 0 < p g := cobbDouglas_eq_price_pos E hend hw heq
  have hx_eq : ∀ i, x i = cobbDouglasDemand (E.weight i) p (E.toExchangeMarket.income p i) := by
    intro i
    have hmem := (E.toExchangeMarket.mem_demandSet).1 (heq.2.1 i)
    rw [E.toExchangeMarket_utility, demandSet_cobbDouglasUtility_eq (hw i) (E.sum_weight i)
      hp_pos (E.toExchangeMarket.income_nonneg hp.1 i)] at hmem
    exact Set.mem_singleton_iff.1 hmem
  refine ⟨p, hp, hp_pos, fun g => ?_⟩
  have hex : E.excessDemandFn p g = E.toExchangeMarket.excessDemand x g := by
    rw [E.excessDemandFn_eq, ExchangeMarket.excessDemand_eq]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [hx_eq i, cobbDouglasDemand_apply, E.toExchangeMarket.income_eq,
      E.toExchangeMarket_endowment]
  rw [hex]
  exact heq.2.2.1 g

/-- **Intermediate linear-speed continuous tâtonnement stability for positive Cobb–Douglas
exchange economies** (for #8637; linear adjustment speeds `α g * Z p g`): any Cobb–Douglas
exchange market with strictly positive endowments and expenditure shares admits a positive
equilibrium `pHat` (unique up to positive scaling) such that, for every positive linear adjustment
speed `α > 0` and strictly positive initial price `p₀ ∈ posOrthant G`, there exists a unique
forward continuous tâtonnement trajectory `p` on `[0, ∞)` in `posOrthant G`, and it converges to a
positive multiple of `pHat`. -/
theorem CobbDouglasExchangeMarket.existsUnique_tatonnement_and_tendsto [Nonempty I] [Nonempty G]
    (E : CobbDouglasExchangeMarket I G)
    (hend : ∀ i g, 0 < E.endowment i g) (hw : ∀ i g, 0 < E.weight i g) :
    ∃ pHat : G → ℝ, IsWalrasianEquilibrium E.excessDemandFn pHat ∧
      (∀ q : G → ℝ,
        IsWalrasianEquilibrium E.excessDemandFn q → ∃ c : ℝ, 0 < c ∧ q = c • pHat) ∧
      ∀ {α : G → ℝ}, (∀ g, 0 < α g) → ∀ {p₀ : G → ℝ}, p₀ ∈ posOrthant G →
        ∃ p : ℝ → G → ℝ, p 0 = p₀ ∧
          IsContinuousTatonnementOn E.excessDemandFn (fun g z => α g * z) (Ici 0) p ∧
          (∀ t ≥ 0, p t ∈ posOrthant G) ∧
          (∀ q : ℝ → G → ℝ, q 0 = p₀ →
            IsContinuousTatonnementOn E.excessDemandFn (fun g z => α g * z) (Ici 0) q →
            EqOn q p (Ici 0)) ∧
          ∃ c : ℝ, 0 < c ∧ Tendsto p atTop (𝓝 (c • pHat)) := by
  obtain ⟨pHat, _, heq⟩ := E.exists_isWalrasianEquilibrium hend hw
  have hGS : IsGrossSubstitutes E.excessDemandFn :=
    E.isGrossSubstitutes_excessDemandFn fun g j _ =>
      ⟨Classical.arbitrary I, hw _ g, hend _ j⟩
  refine ⟨pHat, heq, fun q hq => hGS.eq_smul_of_isWalrasianEquilibrium
    E.isHomogeneousDegZero_excessDemandFn E.satisfiesWalrasLaw_excessDemandFn heq hq,
    fun {α} hα {p₀} hp₀ => existsUnique_tatonnement_of_isGrossSubstitutes
      E.locallyLipschitzOn_excessDemandFn E.isHomogeneousDegZero_excessDemandFn
      E.satisfiesWalrasLaw_excessDemandFn hGS heq (α := α) hα (p₀ := p₀) hp₀⟩

end CobbDouglasClient

end Cslib.GameTheory.Market
