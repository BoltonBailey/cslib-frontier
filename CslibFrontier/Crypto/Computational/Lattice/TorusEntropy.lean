/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Probability.Gaussian.Quotient
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Gaussian.Basic

import CslibFrontier.Crypto.Computational.Lattice.DualAttack
import CslibFrontier.Foundations.Analysis.Lattice.QuotientMeasure
import CslibFrontier.Foundations.Probability.Gaussian.Measure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Entropy regularization on the lattice torus

This module formalizes Section 13.3 (and the Section 5.2 convolution corollary) of
[AnthropicLattices2026P03] (*A converse of the dual attack, and a quantum equivalence of SIVP and
LWE at small noise rates*): entropy-regularized maximization of an acceptance function `a : E ⧸ L →
[0, 1]` over the convex, Prokhorov-compact set `smoothedTorus L τ` of probability distributions on
the lattice torus `E ⧸ L` obtained by convolving the wrapped Gaussian `torusGaussian L τ` with an
arbitrary probability measure `P` on `E ⧸ L`.

For any `θ > 0` and any acceptance function `a` with advantage at least `δ` at width `τ`:

* `torusGain L a θ μ = ∫ z, a z ∂μ + θ * torusEnt L μ` attains its maximum on `smoothedTorus L τ`
  (`entropy_regularization_max`, Proposition 13.3(a)).
* Every maximizer `μ` preserves advantage at least `δ - θ * log ρ_{1/τ}(L*)`, satisfies the
  KL-divergence stability bound `θ * torusKL L μ' μ ≤ ∫ a ∂μ - ∫ a ∂μ'` whenever
  `torusEnt L μ ≤ torusEnt L μ'`, and every translate `μ.map (· + y)` and convolution `μ ∗ P`
  remains in `smoothedTorus L τ` with nondecreasing differential entropy
  (`entropy_regularization_max`, Proposition 13.3(b)).
* Choosing `θ = δ / (2 * log ρ_{1/τ}(L*))` yields advantage at least `δ / 2` and strict decrease of
  `∫ a ∂(μ.map (· + y))` whenever `y` does not stabilize `μ` (`entropy_regularization_strict`),
  yielding the two-sided Section 5.2 corollary `exists_smoothed_half_advantage`. More generally,
  for any `θ > 0` maximizer `μ`, the translated acceptance mean induces a strict unique maximum at
  `0` on the quotient `(E ⧸ L) ⧸ H` by the stabilizer `H`
  (`entropy_regularization_unique_max_quotient`).
* Finally, `exists_entropy_max_not_gaussian` shows that for every full-rank lattice `L` in a
  nontrivial space and every `θ > 0`, an entropy-regularized maximizer need not be the projection of
  any ambient Gaussian measure on `E`: for `a = dualTestMod L (d + d)`, any maximizer is fixed by a
  half-period translation at which the `d`-character equals `-1`, forcing its `d`-th Fourier
  coefficient to vanish whereas every ambient Gaussian has nowhere-vanishing characteristic
  function.

## Main definitions

* `Cslib.Crypto.TorusEntropy.torusHaar`, `torusGaussian`, `smoothedTorus`: normalized Haar
  probability measure, wrapped continuous Gaussian of width `τ`, and the convex family of
  Gaussian-smoothed probability measures on `E ⧸ L`.
* `Cslib.Crypto.TorusEntropy.torusDens`, `torusEnt`, `torusKL`, `torusGain`: Radon–Nikodym
  density, differential entropy, KL divergence, and entropy-regularized objective on `E ⧸ L`.

## Main results

* `Cslib.Crypto.TorusEntropy.torusHaar_eq`: independence of `torusHaar` from the fundamental domain.
* `Cslib.Crypto.TorusEntropy.torusEnt_eq_neg_klDiv`, `torusEnt_nonpos`, `torusKL_eq_klDiv`:
  identification of `torusEnt` and `torusKL` with Mathlib's `InformationTheory.klDiv`.
* `Cslib.Crypto.TorusEntropy.entropy_regularization_max`: Proposition 13.3(a)–(b).
* `Cslib.Crypto.TorusEntropy.entropy_regularization_strict`,
  `entropy_regularization_unique_max_quotient`, `exists_smoothed_half_advantage`: strict translate
  separation, unique maximum on the stabilizer quotient, and Section 5.2 half-advantage corollary.
* `Cslib.Crypto.TorusEntropy.exists_entropy_max_not_gaussian`: Section 13.3 non-Gaussian maximizer.

## References

* [Anthropic, *A converse of the dual attack, and a quantum equivalence of SIVP and LWE at small
  noise rates*][AnthropicLattices2026P03], Section 5.2 and Section 13.3 (Proposition 13.3), and its
  Lean formalization
  [P03/Limits/Entropy.lean](https://github.com/anthropics/formal-math/blob/6bb031d7ecd6f25331359cd20e5d4333f389da9b/lattices/proof/QL/P03/Limits/Entropy.lean)
  (Apache-2.0); adapted here directly onto `CslibFrontier`'s lattice-quotient Gaussian and dual-test
  modules and Mathlib's `InformationTheory.klDiv` and Prokhorov compactness.
-/

public section

noncomputable section

namespace Cslib.Crypto.TorusEntropy

open MeasureTheory ProbabilityTheory InformationTheory Real Module
open scoped ENNReal RealInnerProductSpace

/-! ### Section 1: Continuous Positive Densities on a Compact Abelian Group -/

section CompactGroup

/-- Measure with real-valued density `u` with respect to `m`. -/
private def ofDens {G : Type*} [MeasurableSpace G] (m : Measure G) (u : G → ℝ) : Measure G :=
  m.withDensity fun z => ENNReal.ofReal (u z)

variable {G : Type*} [TopologicalSpace G] {u v : C(G, ℝ)} {t : ℝ}

private theorem mix_pos (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : G) : 0 < (1 - t) * u z + t * v z :=
  convex_Ioi (𝕜 := ℝ) (0 : ℝ) (hu z) (hv z) (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)

variable [MeasurableSpace G] [BorelSpace G] {m : Measure G}

private theorem integral_ofDens (hu : ∀ z, 0 < u z) (f : G → ℝ) :
    ∫ z, f z ∂ofDens m u = ∫ z, u z * f z ∂m := by
  rw [ofDens, integral_withDensity_eq_integral_toReal_smul u.continuous.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hu _).le, smul_eq_mul]

private theorem integral_eq_one (hu : ∀ z, 0 < u z) [IsProbabilityMeasure (ofDens m u)] :
    ∫ z, u z ∂m = 1 := by
  simpa using (integral_ofDens (m := m) hu fun _ => 1).symm

private theorem ofDens_mix (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ofDens m (fun z => (1 - t) * u z + t * v z) =
      ENNReal.ofReal (1 - t) • ofDens m u + ENNReal.ofReal t • ofDens m v := by
  have hrest : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  rw [ofDens, ofDens, ofDens, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top, ← withDensity_add_left (by fun_prop)]
  congr with z
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hrest,
    ← ENNReal.ofReal_mul ht.1]
  exact ENNReal.ofReal_add (mul_nonneg hrest (hu z).le) (mul_nonneg ht.1 (hv z).le)

variable [IsProbabilityMeasure m]

private theorem rnDeriv_ofDens (hu : ∀ z, 0 < u z) :
    ∀ᵐ z ∂m, ((ofDens m u).rnDeriv m z).toReal = u z := by
  filter_upwards [Measure.rnDeriv_withDensity m (f := fun z => ENNReal.ofReal (u z))
    (by fun_prop)] with z hz
  rw [ofDens, hz, ENNReal.toReal_ofReal (hu z).le]

variable [CompactSpace G]

private theorem integrable_cont {f : G → ℝ} (hf : Continuous f) : Integrable f m :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace f)

private theorem integrable_mul_bdd {b : G → ℝ} (hb : Measurable b) (h1 : ∀ z, |b z| ≤ 1)
    (u : C(G, ℝ)) : Integrable (fun z => u z * b z) m :=
  (integrable_cont u.continuous).mul_bdd hb.aestronglyMeasurable (.of_forall h1)

private theorem lipschitz_integral_mul {b : G → ℝ} (hb : Measurable b) (h1 : ∀ z, |b z| ≤ 1) :
    LipschitzWith 1 fun u : C(G, ℝ) => ∫ z, u z * b z ∂m := by
  refine .mk_one fun u v => ?_
  rw [dist_eq_norm, ← integral_sub (integrable_mul_bdd hb h1 u) (integrable_mul_bdd hb h1 v)]
  refine (norm_integral_le_of_norm_le_const (C := dist u v) (.of_forall fun z => ?_)).trans
    (by simp)
  rw [← sub_mul, norm_mul, ← dist_eq_norm]
  exact (mul_le_of_le_one_right dist_nonneg (h1 z)).trans (ContinuousMap.dist_apply_le_dist z)

private theorem lipschitz_integral : LipschitzWith 1 fun u : C(G, ℝ) => ∫ z, u z ∂m := by
  simpa using lipschitz_integral_mul (m := m) (b := fun _ => 1) measurable_const (by simp)

private theorem sub_lt_mul_log {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y) :
    x - y < x * log (x / y) := by
  have hlt := self_sub_one_lt_mul_log (div_pos hx hy).le fun h => hne (eq_of_div_eq_one h)
  rwa [div_sub_one hy.ne', div_mul_eq_mul_div, div_lt_div_iff_of_pos_right hy] at hlt

private theorem gibbs_ofDens (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z)
    (hmass : ∫ z, u z ∂m = ∫ z, v z ∂m) :
    0 ≤ ∫ z, u z * log (u z / v z) ∂m ∧
      (∫ z, u z * log (u z / v z) ∂m = 0 → ofDens m u = ofDens m v) := by
  have hcont : Continuous fun z => u z * log (u z / v z) := u.continuous.mul
    (.log (u.continuous.div v.continuous fun z => (hv z).ne')
      fun z => (div_pos (hu z) (hv z)).ne')
  have hnn (z) : 0 ≤ u z * log (u z / v z) - (u z - v z) := by
    rcases eq_or_ne (u z) (v z) with h | h
    · simp [h, (hv z).ne']
    · exact sub_nonneg.2 (sub_lt_mul_log (hu z) (hv z) h).le
  have hshift : ∫ z, u z * log (u z / v z) - (u z - v z) ∂m = ∫ z, u z * log (u z / v z) ∂m := by
    rw [integral_sub (integrable_cont hcont) (integrable_cont (by fun_prop)),
      integral_sub (integrable_cont u.continuous) (integrable_cont v.continuous),
      hmass, sub_self, sub_zero]
  refine ⟨hshift ▸ integral_nonneg hnn, fun hzero => withDensity_congr_ae ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg hnn
    (integrable_cont (by fun_prop))).1 (hshift.trans hzero)] with z hz
  rw [not_not.1 fun hne => (sub_pos.2 (sub_lt_mul_log (hu z) (hv z) hne)).ne' hz]

private theorem ent_add_kl_ofDens (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    -∫ z, u z * log (u z) ∂m + ∫ z, u z * log (u z / v z) ∂m = -∫ z, u z * log (v z) ∂m := by
  have hcont : Continuous fun z => u z * log (v z) :=
    u.continuous.mul (v.continuous.log fun z => (hv z).ne')
  simp only [log_div (hu _).ne' (hv _).ne', mul_sub]
  rw [integral_sub (integrable_cont (by fun_prop)) (integrable_cont hcont)]
  ring

private theorem ent_mix (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z)
    (hmass : ∫ z, u z ∂m = ∫ z, v z ∂m)
    (hle : -∫ z, u z * log (u z) ∂m ≤ -∫ z, v z * log (v z) ∂m)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) {c : C(G, ℝ)} (hc : ∀ z, c z = (1 - t) * u z + t * v z) :
    -∫ z, u z * log (u z) ∂m + t * ∫ z, v z * log (v z / c z) ∂m ≤ -∫ z, c z * log (c z) ∂m := by
  have hpos (z) : 0 < c z := hc z ▸ mix_pos hu hv ht z
  have hlin {b : G → ℝ} (hb : Continuous b) :
      ∫ z, c z * b z ∂m = (1 - t) * ∫ z, u z * b z ∂m + t * ∫ z, v z * b z ∂m := by
    simp only [hc, add_mul, mul_assoc]
    rw [integral_add (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)),
      integral_const_mul, integral_const_mul]
  have hid : -∫ z, c z * log (c z) ∂m =
      (1 - t) * (-∫ z, u z * log (u z) ∂m + ∫ z, u z * log (u z / c z) ∂m) +
        t * (-∫ z, v z * log (v z) ∂m + ∫ z, v z * log (v z / c z) ∂m) := by
    rw [ent_add_kl_ofDens hu hpos, ent_add_kl_ofDens hv hpos,
      hlin (c.continuous.log fun z => (hpos z).ne')]
    ring
  have hmass' : ∫ z, u z ∂m = ∫ z, c z ∂m := by
    simpa [← hmass, ← add_mul] using (hlin (b := fun _ => 1) continuous_const).symm
  linarith [hid, mul_le_mul_of_nonneg_left (gibbs_ofDens hu hpos hmass').1 (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left hle ht.1]

private theorem continuousOn_kl_mix (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    ContinuousOn (fun t : ℝ => ∫ z, v z * log (v z / ((1 - t) * u z + t * v z)) ∂m)
      (Set.Icc 0 1) := by
  have hpos (p : Set.Icc (0 : ℝ) 1 × G) : 0 < (1 - p.1) * u p.2 + p.1 * v p.2 :=
    mix_pos hu hv p.1.property _
  have hquot : Continuous fun p : Set.Icc (0 : ℝ) 1 × G =>
      v p.2 / ((1 - p.1) * u p.2 + p.1 * v p.2) :=
    .div (by fun_prop) (by fun_prop) fun p => (hpos p).ne'
  let T : C(Set.Icc (0 : ℝ) 1 × G, ℝ) :=
    ⟨fun p => v p.2 * log (v p.2 / ((1 - p.1) * u p.2 + p.1 * v p.2)),
      .mul (by fun_prop) (hquot.log fun p => (div_pos (hv _) (hpos p)).ne')⟩
  exact continuousOn_iff_continuous_domRestrict.2
    (lipschitz_integral.continuous.comp T.curry.continuous)

variable [AddCommGroup G] [IsTopologicalAddGroup G]

private theorem continuous_integral_sub (u : C(G, ℝ)) :
    Continuous fun p : ProbabilityMeasure G × G => ∫ y, u (p.2 - y) ∂(p.1 : Measure G) := by
  have hpair : Continuous fun p : ProbabilityMeasure G × C(G, ℝ) =>
      ∫ y, p.2 y ∂(p.1 : Measure G) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun P => lipschitz_integral (m := (P : Measure G)))
      ProbabilityMeasure.continuous_integral_of_compactSpace
  let T : C(G × G, ℝ) := ⟨fun p => u (p.1 - p.2), by fun_prop⟩
  exact hpair.comp (continuous_id.prodMap T.curry.continuous)

private def convDens (u : C(G, ℝ)) (P : ProbabilityMeasure G) : C(G, ℝ) :=
  ⟨fun z => ∫ y, u (z - y) ∂(P : Measure G), (continuous_integral_sub u).comp (.prodMk_right P)⟩

private theorem continuous_convDens (u : C(G, ℝ)) : Continuous (convDens u) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (continuous_integral_sub u)

private theorem convDens_pos (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) (z : G) :
    0 < convDens u P z := by
  obtain ⟨x, -, hmin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty u.continuous.continuousOn
  have hle : ∫ _, u x ∂(P : Measure G) ≤ ∫ y, u (z - y) ∂(P : Measure G) :=
    integral_mono (integrable_const _) (integrable_cont (by fun_prop)) fun y => hmin trivial
  exact (hu x).trans_le (by simpa [convDens] using hle)

variable [SecondCountableTopology G] [m.IsAddLeftInvariant]

private theorem ofDens_conv (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) :
    ofDens m u ∗ (P : Measure G) = ofDens m (convDens u P) := by
  rw [ofDens, Measure.conv_comm,
    MeasureTheory.conv_withDensity_eq_withDensity_lintegral (by fun_prop), ofDens]
  refine congrArg _ (funext fun z => ?_)
  have hsub : (fun y : G => ENNReal.ofReal (u (-y + z))) = fun y => ENNReal.ofReal (u (z - y)) :=
    funext fun y => by rw [sub_eq_neg_add]
  rw [hsub]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_cont (by fun_prop))
    (.of_forall fun _ => (hu _).le)).symm

omit [IsProbabilityMeasure m] [CompactSpace G] [SecondCountableTopology G] in
private theorem ent_sub (y : G) :
    ∫ z, u (z - y) * log (u (z - y)) ∂m = ∫ z, u z * log (u z) ∂m :=
  integral_sub_right_eq_self (fun z => u z * log (u z)) y

omit [m.IsAddLeftInvariant] in
private theorem ent_concave (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) :
    ∫ z, convDens u P z * log (convDens u P z) ∂m ≤
      ∫ y, ∫ z, u (z - y) * log (u (z - y)) ∂m ∂(P : Measure G) := by
  let φ : C(G, ℝ) := ⟨fun z => u z * log (u z), continuous_mul_log.comp u.continuous⟩
  have hjensen (z) : convDens u P z * log (convDens u P z) ≤ convDens φ P z :=
    convexOn_mul_log.map_integral_le continuous_mul_log.continuousOn isClosed_Ici
      (.of_forall fun _ => (hu _).le) (integrable_cont (by fun_prop))
      (integrable_cont (f := fun y => φ (z - y)) (by fun_prop))
  calc _ ≤ ∫ z, ∫ y, φ (z - y) ∂(P : Measure G) ∂m :=
        integral_mono (integrable_cont (by fun_prop)) (integrable_cont (convDens φ P).continuous)
          hjensen
    _ = _ := integral_integral_swap (integrable_cont (by fun_prop))

private theorem ent_convDens (hu : ∀ z, 0 < u z) (P : ProbabilityMeasure G) :
    ∫ z, convDens u P z * log (convDens u P z) ∂m ≤ ∫ z, u z * log (u z) ∂m :=
  (ent_concave hu P).trans_eq (by simp [ent_sub])

end CompactGroup

/-! ### Section 2: Lattice Torus Measures, Entropy, KL Divergence, and Smoothed Family -/

section TorusDefs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable (L : Submodule ℤ E)

/-- Wrapped continuous Gaussian of width `τ` reduced modulo `L`. -/
@[expose] def torusGaussian (τ : ℝ) : Measure (E ⧸ L.toAddSubgroup) :=
  Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
    (volume.withDensity fun x : E => ENNReal.ofReal (gaussianWeight τ x / τ ^ finrank ℝ E))

/-- Paper 3 Section 13.3: convex family `𝒦` of probability distributions on `E ⧸ L` obtained by
convolving `torusGaussian L τ` with a probability measure `P` on `E ⧸ L`. -/
@[expose] def smoothedTorus (τ : ℝ) : Set (Measure (E ⧸ L.toAddSubgroup)) :=
  {μ | ∃ P : Measure (E ⧸ L.toAddSubgroup), IsProbabilityMeasure P ∧ μ = torusGaussian L τ ∗ P}

theorem isProbabilityMeasure_torusGaussian {τ : ℝ} (hτ : 0 < τ) :
    IsProbabilityMeasure (torusGaussian L τ) := by
  have _ : IsProbabilityMeasure
      (volume.withDensity fun x : E => ENNReal.ofReal (gaussianWeight τ x / τ ^ finrank ℝ E)) :=
    isProbabilityMeasure_gaussianWeight τ hτ
  exact ⟨by rw [torusGaussian, Measure.map_apply QuotientAddGroup.measurable_coe MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

variable [DiscreteTopology L] [IsZLattice ℝ L]

private theorem isAddFundamentalDomain_chooseBasis :
    IsAddFundamentalDomain L.toAddSubgroup.op
      (ZSpan.fundamentalDomain (Basis.ofZLatticeBasis ℝ L (Free.chooseBasis ℤ L))) volume :=
  Cslib.ForMathlib.MeasureTheory.isAddFundamentalDomain_op_iff.mpr
    (ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) volume)

/-- Canonical normalized Haar probability measure on the lattice torus `E ⧸ L`. -/
@[expose] def torusHaar : Measure (E ⧸ L.toAddSubgroup) :=
  (ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
    Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup)
      (volume.restrict
        (ZSpan.fundamentalDomain (Basis.ofZLatticeBasis ℝ L (Free.chooseBasis ℤ L))))

/-- `torusHaar L` agrees with the covolume-normalized pushforward from any fundamental domain. -/
theorem torusHaar_eq {F : Set E} (hF : IsAddFundamentalDomain L.toAddSubgroup.op F volume) :
    torusHaar L = (ENNReal.ofReal (ZLattice.covolume L volume))⁻¹ •
      Measure.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) (volume.restrict F) :=
  ZLattice.normalized_quotient_eq L volume (isAddFundamentalDomain_chooseBasis L) hF

instance isProbabilityMeasure_torusHaar : IsProbabilityMeasure (torusHaar L) :=
  ZLattice.isProbabilityMeasure_normalized_quotient L volume (isAddFundamentalDomain_chooseBasis L)

instance isAddLeftInvariant_torusHaar : (torusHaar L).IsAddLeftInvariant :=
  ZLattice.isAddLeftInvariant_normalized_quotient L volume (isAddFundamentalDomain_chooseBasis L)

/-- Radon–Nikodym density of `μ` on `E ⧸ L` with respect to `torusHaar L`. -/
@[expose] def torusDens (μ : Measure (E ⧸ L.toAddSubgroup)) (z : E ⧸ L.toAddSubgroup) : ℝ :=
  (μ.rnDeriv (torusHaar L) z).toReal

/-- Differential entropy `-∫ ϖ log ϖ d(torusHaar L)` of a measure `μ` on `E ⧸ L`. -/
@[expose] def torusEnt (μ : Measure (E ⧸ L.toAddSubgroup)) : ℝ :=
  -∫ z, torusDens L μ z * log (torusDens L μ z) ∂torusHaar L

/-- Kullback–Leibler divergence `∫ ϖ log (ϖ / ϖ') d(torusHaar L)` on `E ⧸ L`. -/
@[expose] def torusKL (μ μ' : Measure (E ⧸ L.toAddSubgroup)) : ℝ :=
  ∫ z, torusDens L μ z * log (torusDens L μ z / torusDens L μ' z) ∂torusHaar L

/-- Entropy-regularized objective `∫ a dμ + θ * Ent(μ)` maximized in Proposition 13.3. -/
@[expose] def torusGain (a : E ⧸ L.toAddSubgroup → ℝ) (θ : ℝ)
    (μ : Measure (E ⧸ L.toAddSubgroup)) : ℝ :=
  ∫ z, a z ∂μ + θ * torusEnt L μ

/-- Paper 3 Section 13.3: for every probability measure `μ ≪ torusHaar L`, differential entropy
equals `-(klDiv μ (torusHaar L)).toReal`, and `klDiv μ (torusHaar L) ≠ ⊤` iff `ϖ log ϖ` is
integrable. -/
theorem torusEnt_eq_neg_klDiv {μ : Measure (E ⧸ L.toAddSubgroup)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ torusHaar L) :
    (klDiv μ (torusHaar L) ≠ ⊤ ↔
        Integrable (fun z => torusDens L μ z * log (torusDens L μ z)) (torusHaar L)) ∧
      torusEnt L μ = -(klDiv μ (torusHaar L)).toReal :=
  ⟨klDiv_ne_top_iff.trans ((and_iff_right hμ).trans (integrable_rnDeriv_mul_log_iff hμ).symm),
    congrArg _ ((integral_rnDeriv_mul_log hμ).trans
      (toReal_klDiv_of_measure_eq hμ (by simp)).symm)⟩

/-- Differential entropy on the lattice torus is nonpositive for every absolutely continuous
probability measure. -/
theorem torusEnt_nonpos {μ : Measure (E ⧸ L.toAddSubgroup)} [IsProbabilityMeasure μ]
    (hμ : μ ≪ torusHaar L) : torusEnt L μ ≤ 0 :=
  (torusEnt_eq_neg_klDiv L hμ).2.trans_le (neg_nonpos.2 ENNReal.toReal_nonneg)

end TorusDefs

/-! ### Section 3: Proposition 13.3, Section 5.2, and Non-Gaussian Maximizer -/

section EntropyMax

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable [MeasurableSpace E] [BorelSpace E]
variable {L : Submodule ℤ E} [DiscreteTopology L] [IsZLattice ℝ L]

omit [MeasurableSpace E] [BorelSpace E] in
private theorem compactSpace_torus (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    CompactSpace (E ⧸ L.toAddSubgroup) := ⟨by
  rw [← QuotientAddGroup.mk_surjective.range_eq]
  exact IsZLattice.isCompact_range_of_periodic L QuotientAddGroup.mk QuotientAddGroup.continuous_mk
    fun z w hw => QuotientAddGroup.mk_add_of_mem z hw⟩

local instance instCompactSpaceTorus : CompactSpace (E ⧸ L.toAddSubgroup) :=
  compactSpace_torus L

omit [IsZLattice ℝ L] in
private theorem map_add_map_add (μ : Measure (E ⧸ L.toAddSubgroup))
    (y y' : E ⧸ L.toAddSubgroup) :
    (μ.map (· + y)).map (· + y') = μ.map (· + (y + y')) := by
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [Function.comp_def, add_assoc]

private def stabilizer (μ : Measure (E ⧸ L.toAddSubgroup)) : AddSubgroup (E ⧸ L.toAddSubgroup) where
  carrier := {y | μ.map (· + y) = μ}
  zero_mem' := by simp
  add_mem' {y y'} h h' := by rw [Set.mem_ofPred, ← map_add_map_add, h, h']
  neg_mem' {y} h := by
    have hback : (μ.map (· + y)).map (· + -y) = μ := by simp [map_add_map_add]
    rwa [h] at hback

variable {τ δ θ : ℝ} {a : E ⧸ L.toAddSubgroup → ℝ}
variable {u v w : C(E ⧸ L.toAddSubgroup, ℝ)} {μ μ' : Measure (E ⧸ L.toAddSubgroup)}

omit [IsZLattice ℝ L] in
private theorem torusGaussian_mem_smoothedTorus (hτ : 0 < τ) :
    torusGaussian L τ ∈ smoothedTorus L τ := by
  have _ : IsProbabilityMeasure (torusGaussian L τ) := isProbabilityMeasure_torusGaussian L hτ
  exact ⟨.dirac 0, inferInstance, (Measure.conv_dirac_zero _).symm⟩

omit [IsZLattice ℝ L] in
private theorem mix_mem_smoothedTorus (hτ : 0 < τ) (hμ : μ ∈ smoothedTorus L τ)
    (hμ' : μ' ∈ smoothedTorus L τ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal (1 - t) • μ + ENNReal.ofReal t • μ' ∈ smoothedTorus L τ := by
  have _ : IsProbabilityMeasure (torusGaussian L τ) := isProbabilityMeasure_torusGaussian L hτ
  obtain ⟨P, _, rfl⟩ := hμ
  obtain ⟨Q, _, rfl⟩ := hμ'
  refine ⟨ENNReal.ofReal (1 - t) • P + ENNReal.ofReal t • Q, ⟨?_⟩, ?_⟩
  · simp [← ENNReal.ofReal_add (sub_nonneg.2 ht.2) ht.1]
  · rw [Measure.conv_add, Measure.conv_smul_right, Measure.conv_smul_right]

private theorem torusEnt_ofDens (hu : ∀ z, 0 < u z) :
    torusEnt L (ofDens (torusHaar L) u) = -∫ z, u z * log (u z) ∂torusHaar L :=
  congrArg _ (integral_congr_ae ((rnDeriv_ofDens hu).mono fun _ hz => by simp only [torusDens, hz]))

private theorem torusKL_ofDens (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    torusKL L (ofDens (torusHaar L) u) (ofDens (torusHaar L) v) =
      ∫ z, u z * log (u z / v z) ∂torusHaar L :=
  integral_congr_ae (((rnDeriv_ofDens hu).and (rnDeriv_ofDens hv)).mono fun _ hz => by
    simp only [torusDens, hz])

private theorem torusGain_ofDens (hu : ∀ z, 0 < u z) :
    torusGain L a θ (ofDens (torusHaar L) u) =
      ∫ z, u z * a z ∂torusHaar L - θ * ∫ z, u z * log (u z) ∂torusHaar L := by
  rw [torusGain, integral_ofDens hu, torusEnt_ofDens hu, mul_neg, sub_eq_add_neg]

private theorem mem_smoothedTorus_iff (hw : ∀ z, 0 < w z)
    (he : torusGaussian L τ = ofDens (torusHaar L) w) :
    μ ∈ smoothedTorus L τ ↔ ∃ P : ProbabilityMeasure (E ⧸ L.toAddSubgroup),
      μ = ofDens (torusHaar L) (convDens w P) := by
  simp only [smoothedTorus, he, ← ofDens_conv hw]
  exact ⟨fun ⟨P, hP, h⟩ => ⟨⟨P, hP⟩, h⟩, fun ⟨P, h⟩ => ⟨P, P.property, h⟩⟩

private theorem exists_torusGaussian_dens (hτ : 0 < τ) :
    ∃ w : C(E ⧸ L.toAddSubgroup, ℝ), (∀ z, 0 < w z) ∧
      (∀ z, w z ≤ ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
        (1 / τ) 0) ∧
      torusGaussian L τ = ofDens (torusHaar L) w := by
  let f : E ⧸ L.toAddSubgroup → ℝ := fun y =>
    ZLattice.covolume L volume / τ ^ finrank ℝ E *
      QuotientAddGroup.automorphize (gaussianWeight τ) y
  have hf_cont : Continuous f :=
    (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2 <| by
      simpa only [Function.comp_def, f, ZLattice.automorphize_gaussianWeight_coe] using
        ((ZLattice.continuous_gaussianMass L τ hτ).comp continuous_neg).const_mul _
  refine ⟨⟨f, hf_cont⟩, fun y => ?_, fun y => ?_, ?_⟩
  · induction y using QuotientAddGroup.induction_on with | H x
    have hcov := ZLattice.covolume_pos L volume
    have hmass := ZLattice.gaussianMass_pos L τ hτ (-x)
    simpa only [ContinuousMap.coe_mk, f, ZLattice.automorphize_gaussianWeight_coe] using
      mul_pos (div_pos hcov (pow_pos hτ _)) hmass
  · induction y using QuotientAddGroup.induction_on with | H x
    have habs := ZLattice.abs_gaussianMass_normalized_sub_one_le L τ hτ (-x)
    simpa only [ContinuousMap.coe_mk, f, ZLattice.automorphize_gaussianWeight_coe] using
      by linarith [(abs_sub_le_iff.1 habs).1]
  · exact ZLattice.map_gaussianWeight_eq_withDensity L τ hτ (isAddFundamentalDomain_chooseBasis L)

private theorem exists_smoothed_ofDens (hτ : 0 < τ) (hμ : μ ∈ smoothedTorus L τ) :
    ∃ u : C(E ⧸ L.toAddSubgroup, ℝ), (∀ z, 0 < u z) ∧
      ∫ z, u z ∂torusHaar L = 1 ∧ μ = ofDens (torusHaar L) u := by
  obtain ⟨w, hw, -, he⟩ := exists_torusGaussian_dens (L := L) hτ
  obtain ⟨P, rfl⟩ := (mem_smoothedTorus_iff hw he).1 hμ
  have _ : IsProbabilityMeasure (torusGaussian L τ) := isProbabilityMeasure_torusGaussian L hτ
  have _ : IsProbabilityMeasure (ofDens (torusHaar L) (convDens w P)) := by
    rw [← ofDens_conv hw, ← he]
    infer_instance
  exact ⟨_, convDens_pos hw P, integral_eq_one (convDens_pos hw P), rfl⟩

/-- For any two measures in `smoothedTorus L τ`, `torusKL L μ μ'` is finite and agrees with
Mathlib's `InformationTheory.klDiv μ μ'`. -/
theorem torusKL_eq_klDiv (hτ : 0 < τ) (hμ : μ ∈ smoothedTorus L τ) (hμ' : μ' ∈ smoothedTorus L τ) :
    μ ≪ μ' ∧ klDiv μ μ' ≠ ⊤ ∧ torusKL L μ μ' = (klDiv μ μ').toReal := by
  obtain ⟨u, hu, -, rfl⟩ := exists_smoothed_ofDens hτ hμ
  obtain ⟨v, hv, -, rfl⟩ := exists_smoothed_ofDens hτ hμ'
  have _ : IsProbabilityMeasure (torusGaussian L τ) := isProbabilityMeasure_torusGaussian L hτ
  obtain ⟨P, _, hP⟩ := hμ
  obtain ⟨Q, _, hQ⟩ := hμ'
  have _ : IsProbabilityMeasure (ofDens (torusHaar L) u) := hP ▸ inferInstance
  have _ : IsProbabilityMeasure (ofDens (torusHaar L) v) := hQ ▸ inferInstance
  have hfac : ofDens (torusHaar L) u =
      (ofDens (torusHaar L) v).withDensity fun z => ENNReal.ofReal (u z / v z) := by
    rw [ofDens, ofDens, ← withDensity_mul _ (by fun_prop) (by fun_prop)]
    refine congrArg _ (funext fun z => ?_)
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (hv z).le, mul_div_cancel₀ _ (hv z).ne']
  have hac : ofDens (torusHaar L) u ≪ ofDens (torusHaar L) v :=
    hfac ▸ withDensity_absolutelyContinuous ..
  have hrn : ∀ᵐ z ∂ofDens (torusHaar L) v,
      ((ofDens (torusHaar L) u).rnDeriv (ofDens (torusHaar L) v) z).toReal = u z / v z := by
    filter_upwards [hfac ▸ Measure.rnDeriv_withDensity (ofDens (torusHaar L) v)
      (f := fun z => ENNReal.ofReal (u z / v z)) (by fun_prop)] with z hz
    rw [hz, ENNReal.toReal_ofReal (div_pos (hu z) (hv z)).le]
  have hrn' : ∀ᵐ z ∂ofDens (torusHaar L) u,
      ((ofDens (torusHaar L) u).rnDeriv (ofDens (torusHaar L) v) z).toReal = u z / v z :=
    hac hrn
  have hllr : llr (ofDens (torusHaar L) u) (ofDens (torusHaar L) v) =ᵐ[ofDens (torusHaar L) u]
      fun z => log (u z / v z) :=
    hrn'.mono fun z hz => by simp only [llr, hz]
  have hcont : Continuous fun z => log (u z / v z) :=
    (u.continuous.div v.continuous fun z => (hv z).ne').log fun z => (div_pos (hu z) (hv z)).ne'
  refine ⟨hac, klDiv_ne_top_iff.2 ⟨hac, (integrable_cont hcont).congr hllr.symm⟩, ?_⟩
  rw [toReal_klDiv_of_measure_eq hac (by simp), integral_congr_ae hllr, integral_ofDens hu,
    torusKL_ofDens hu hv]

private theorem exists_isMaxOn_torusGain (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ μ ∈ smoothedTorus L τ, IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ := by
  obtain ⟨w, hw, -, he⟩ := exists_torusGaussian_dens (L := L) hτ
  have habs (z) : |a z| ≤ 1 := abs_le.2 ⟨by linarith [(ha01 z).1], (ha01 z).2⟩
  let φ : C(ℝ, ℝ) := ⟨_, continuous_mul_log⟩
  have hacc : Continuous fun P : ProbabilityMeasure (E ⧸ L.toAddSubgroup) =>
      ∫ z, convDens w P z * a z ∂torusHaar L :=
    (lipschitz_integral_mul ha habs).continuous.comp (continuous_convDens w)
  have hent : Continuous fun P : ProbabilityMeasure (E ⧸ L.toAddSubgroup) =>
      ∫ z, convDens w P z * log (convDens w P z) ∂torusHaar L :=
    lipschitz_integral.continuous.comp (φ.continuous_postcomp.comp (continuous_convDens w))
  have hcont : Continuous fun P : ProbabilityMeasure (E ⧸ L.toAddSubgroup) =>
      torusGain L a θ (ofDens (torusHaar L) (convDens w P)) := by
    simp only [torusGain_ofDens (convDens_pos hw _)]
    exact hacc.sub (hent.const_mul θ)
  obtain ⟨P, -, hP⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont.continuousOn
  refine ⟨_, (mem_smoothedTorus_iff hw he).2 ⟨P, rfl⟩, fun μ hμ => ?_⟩
  obtain ⟨Q, rfl⟩ := (mem_smoothedTorus_iff hw he).1 hμ
  exact hP trivial

private theorem ent_le_conv_smoothed (hτ : 0 < τ) (hμ : μ ∈ smoothedTorus L τ)
    (P : Measure (E ⧸ L.toAddSubgroup)) (hP : IsProbabilityMeasure P) :
    μ ∗ P ∈ smoothedTorus L τ ∧ torusEnt L μ ≤ torusEnt L (μ ∗ P) := by
  constructor
  · obtain ⟨Q, _, rfl⟩ := hμ
    exact ⟨Q ∗ P, inferInstance, Measure.conv_assoc ..⟩
  · obtain ⟨u, hu, -, rfl⟩ := exists_smoothed_ofDens hτ hμ
    have hconv : ofDens (torusHaar L) u ∗ P = ofDens (torusHaar L) (convDens u ⟨P, hP⟩) :=
      ofDens_conv hu ⟨P, hP⟩
    rw [hconv, torusEnt_ofDens hu]
    exact (neg_le_neg (ent_convDens hu _)).trans_eq (torusEnt_ofDens (convDens_pos hu _)).symm

private theorem ent_map_add_smoothed (hτ : 0 < τ) (hμ : μ ∈ smoothedTorus L τ)
    (y : E ⧸ L.toAddSubgroup) : torusEnt L (μ.map (· + y)) = torusEnt L μ := by
  obtain ⟨u, hu, -, rfl⟩ := exists_smoothed_ofDens hτ hμ
  let P : ProbabilityMeasure (E ⧸ L.toAddSubgroup) := ⟨.dirac y, inferInstance⟩
  have _ : SFinite (ofDens (torusHaar L) u) :=
    inferInstanceAs (SFinite ((torusHaar L).withDensity _))
  have htr : (ofDens (torusHaar L) u).map (· + y) = ofDens (torusHaar L) (convDens u P) :=
    (Measure.conv_dirac ..).symm.trans (ofDens_conv hu P)
  have hval (z) : convDens u P z = u (z - y) := integral_dirac ..
  rw [htr, torusEnt_ofDens (convDens_pos hu P), torusEnt_ofDens hu]
  simp only [hval, ent_sub]

private theorem le_ent_torusGaussian (hτ : 0 < τ) :
    -log (ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0) ≤
      torusEnt L (torusGaussian L τ) := by
  obtain ⟨w, hw, hρ, he⟩ := exists_torusGaussian_dens (L := L) hτ
  have _ : IsProbabilityMeasure (torusGaussian L τ) := isProbabilityMeasure_torusGaussian L hτ
  have _ : IsProbabilityMeasure (ofDens (torusHaar L) w) := he ▸ inferInstance
  rw [he, torusEnt_ofDens hw, neg_le_neg_iff]
  calc ∫ z, w z * log (w z) ∂torusHaar L
      ≤ ∫ z, w z * log (ZLattice.gaussianMass
          (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0) ∂torusHaar L :=
        integral_mono (integrable_cont (by fun_prop)) (integrable_cont (by fun_prop)) fun z =>
          mul_le_mul_of_nonneg_left (log_le_log (hw z) (hρ z)) (hw z).le
    _ = _ := by rw [integral_mul_const, integral_eq_one hw, one_mul]

private theorem mul_kl_le_of_isMaxOn (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 < θ) (hμ : μ ∈ smoothedTorus L τ)
    (hmax : IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ) (hμ' : μ' ∈ smoothedTorus L τ)
    (hle : torusEnt L μ ≤ torusEnt L μ') :
    θ * torusKL L μ' μ ≤ ∫ z, a z ∂μ - ∫ z, a z ∂μ' := by
  have habs (z) : |a z| ≤ 1 := abs_le.2 ⟨by linarith [(ha01 z).1], (ha01 z).2⟩
  obtain ⟨u, hu, hmass, rfl⟩ := exists_smoothed_ofDens hτ hμ
  obtain ⟨v, hv, hmass', rfl⟩ := exists_smoothed_ofDens hτ hμ'
  rw [torusEnt_ofDens hu, torusEnt_ofDens hv] at hle
  rw [torusKL_ofDens hv hu, integral_ofDens hu, integral_ofDens hv]
  have hstep (t) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
      θ * ∫ z, v z * log (v z / ((1 - t) * u z + t * v z)) ∂torusHaar L ≤
        ∫ z, u z * a z ∂torusHaar L - ∫ z, v z * a z ∂torusHaar L := by
    let c : C(E ⧸ L.toAddSubgroup, ℝ) := ⟨fun z => (1 - t) * u z + t * v z, by fun_prop⟩
    have ht' := Set.Ioc_subset_Icc_self ht
    have hgain : torusGain L a θ (ofDens (torusHaar L) c) ≤ _ :=
      hmax ((ofDens_mix hu hv ht').symm ▸ mix_mem_smoothedTorus hτ hμ hμ' ht' :)
    have hacc : ∫ z, c z * a z ∂torusHaar L =
        (1 - t) * ∫ z, u z * a z ∂torusHaar L + t * ∫ z, v z * a z ∂torusHaar L := by
      simp only [c, ContinuousMap.coe_mk, add_mul, mul_assoc]
      rw [integral_add ((integrable_mul_bdd ha habs u).const_mul _)
        ((integrable_mul_bdd ha habs v).const_mul _), integral_const_mul, integral_const_mul]
    rw [torusGain_ofDens hu, torusGain_ofDens (u := c) (mix_pos hu hv ht'), hacc] at hgain
    refine le_of_mul_le_mul_left ?_ ht.1
    change t * (θ * ∫ z, v z * log (v z / c z) ∂torusHaar L) ≤ _
    linarith [mul_le_mul_of_nonneg_left
      (ent_mix hu hv (hmass.trans hmass'.symm) hle ht' (c := c) fun _ => rfl) hθ.le]
  simpa using ((continuousOn_const.mul (continuousOn_kl_mix hu hv) 0 (by simp)).mono
    Set.Ioc_subset_Icc_self).closure_le (by simp) continuousWithinAt_const hstep

/-- Paper 3 Proposition 13.3(a)–(b): entropy-regularized maximization of an acceptance function `a`
over the convex compact family `smoothedTorus L τ`. -/
theorem entropy_regularization_max (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1)
    (hadv : δ ≤ ∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂torusHaar L) (hθ : 0 < θ) :
    (∃ μ ∈ smoothedTorus L τ, IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ) ∧
      ∀ μ ∈ smoothedTorus L τ, IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ →
        δ - θ * log (ZLattice.gaussianMass
            (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0) ≤
            ∫ z, a z ∂μ - ∫ z, a z ∂torusHaar L ∧
          (∀ μ' ∈ smoothedTorus L τ, torusEnt L μ ≤ torusEnt L μ' →
            θ * torusKL L μ' μ ≤ ∫ z, a z ∂μ - ∫ z, a z ∂μ') ∧
          (∀ y, μ.map (· + y) ∈ smoothedTorus L τ ∧ torusEnt L μ ≤ torusEnt L (μ.map (· + y))) ∧
          ∀ P : Measure (E ⧸ L.toAddSubgroup), IsProbabilityMeasure P →
            μ ∗ P ∈ smoothedTorus L τ ∧ torusEnt L μ ≤ torusEnt L (μ ∗ P) := by
  have _ : IsProbabilityMeasure (torusGaussian L τ) := isProbabilityMeasure_torusGaussian L hτ
  refine ⟨exists_isMaxOn_torusGain hτ ha ha01,
    fun μ hμ hmax => ⟨?_, fun μ' => mul_kl_le_of_isMaxOn hτ ha ha01 hθ hμ hmax, ?_,
      ent_le_conv_smoothed hτ hμ⟩⟩
  · have hstart : _ ≤ _ := hmax (torusGaussian_mem_smoothedTorus hτ)
    obtain ⟨u, -, -, he⟩ := exists_smoothed_ofDens hτ hμ
    obtain ⟨P, _, hP⟩ := hμ
    have _ : IsProbabilityMeasure μ := hP ▸ inferInstance
    have hac : μ ≪ torusHaar L :=
      he.symm ▸ (withDensity_absolutelyContinuous _ _ : ofDens (torusHaar L) u ≪ torusHaar L)
    unfold torusGain at hstart
    linarith [mul_nonpos_of_nonneg_of_nonpos hθ.le (torusEnt_nonpos L hac),
      mul_le_mul_of_nonneg_left (le_ent_torusGaussian (L := L) hτ) hθ.le]
  · refine fun y => ⟨?_, (ent_map_add_smoothed hτ hμ y).ge⟩
    have ⟨Q, _, hQ⟩ := hμ
    simpa [hQ, Measure.conv_dirac] using (ent_le_conv_smoothed hτ hμ (.dirac y) inferInstance).1

private theorem one_lt_gaussianMass_of_adv (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hadv : δ ≤ ∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂torusHaar L) :
    1 < ZLattice.gaussianMass (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0 := by
  by_contra! hle
  obtain ⟨w, hw, hρ, he⟩ := exists_torusGaussian_dens (L := L) hτ
  have habs (z) : |a z| ≤ 1 := abs_le.2 ⟨by linarith [(ha01 z).1], (ha01 z).2⟩
  have hno : ∫ z, w z * a z ∂torusHaar L ≤ ∫ z, a z ∂torusHaar L :=
    integral_mono (integrable_mul_bdd ha habs w)
      (Integrable.of_bound ha.aestronglyMeasurable 1 (.of_forall habs)) fun z =>
        mul_le_of_le_one_left (ha01 z).1 ((hρ z).trans hle)
  rw [he, integral_ofDens hw] at hadv
  linarith

private theorem integral_map_add_lt_of_isMaxOn (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 < θ) (hμ : μ ∈ smoothedTorus L τ)
    (hmax : IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ)
    {y : E ⧸ L.toAddSubgroup} (hne : μ.map (· + y) ≠ μ) :
    ∫ z, a z ∂μ.map (· + y) < ∫ z, a z ∂μ := by
  have hmem : μ.map (· + y) ∈ smoothedTorus L τ := by
    have _ := isProbabilityMeasure_torusGaussian L hτ
    have ⟨Q, _, hQ⟩ := hμ
    simpa [hQ, Measure.conv_dirac] using (ent_le_conv_smoothed hτ hμ (.dirac y) inferInstance).1
  have hle : torusEnt L μ ≤ torusEnt L (μ.map (· + y)) := (ent_map_add_smoothed hτ hμ y).ge
  have hkl : 0 < torusKL L (μ.map (· + y)) μ := by
    obtain ⟨u, hu, hmass, eu⟩ := exists_smoothed_ofDens hτ hμ
    obtain ⟨v, hv, hmass', ev⟩ := exists_smoothed_ofDens hτ hmem
    obtain ⟨hnn, hstrict⟩ := gibbs_ofDens hv hu (hmass'.trans hmass.symm)
    rw [← torusKL_ofDens hv hu, ← eu, ← ev] at hnn hstrict
    exact hnn.lt_of_ne' fun hzero => hne (hstrict hzero)
  linarith [mul_kl_le_of_isMaxOn hτ ha ha01 hθ hμ hmax hmem hle, mul_pos hθ hkl]

/-- Paper 3 Section 13.3: at `θ = δ / (2 * log ρ_{1/τ}(L*))`, every maximizer preserves advantage at
least `δ / 2` and strictly beats every non-stabilizing translate. -/
theorem entropy_regularization_strict (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1)
    (hadv : δ ≤ ∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂torusHaar L) (hδ : 0 < δ)
    (hθ : θ = δ / (2 * log (ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0)))
    (hμ : μ ∈ smoothedTorus L τ) (hmax : IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ) :
    δ / 2 ≤ ∫ z, a z ∂μ - ∫ z, a z ∂torusHaar L ∧
      ∀ y, μ.map (· + y) ≠ μ → ∫ z, a z ∂μ.map (· + y) < ∫ z, a z ∂μ := by
  have hρ : 0 < log (ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0) :=
    log_pos (one_lt_gaussianMass_of_adv hτ ha ha01 hδ hadv)
  have hpos : 0 < θ := hθ ▸ by positivity
  have hhalf : δ / 2 = δ - θ * log (ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0) := by
    rw [hθ]
    field_simp
    ring
  obtain ⟨hkeep, -, -, -⟩ := (entropy_regularization_max hτ ha ha01 hadv hpos).2 μ hμ hmax
  exact ⟨hhalf ▸ hkeep, fun _ => integral_map_add_lt_of_isMaxOn hτ ha ha01 hpos hμ hmax⟩

/-- Paper 3 Section 13.3: for any `θ > 0`, modulo the stabilizer subgroup `H` of a maximizer `μ`,
the translated acceptance mean `m(y + H) = ∫ a ∂(μ.map (· + y))` has a strict unique maximum at
`0`. -/
theorem entropy_regularization_unique_max_quotient (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) (hθ : 0 < θ) (hμ : μ ∈ smoothedTorus L τ)
    (hmax : IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ) :
    ∃ H : AddSubgroup (E ⧸ L.toAddSubgroup), (∀ y, y ∈ H ↔ μ.map (· + y) = μ) ∧
      ∃ m : (E ⧸ L.toAddSubgroup) ⧸ H → ℝ,
        (∀ y : E ⧸ L.toAddSubgroup, m y = ∫ z, a z ∂μ.map (· + y)) ∧ ∀ c ≠ 0, m c < m 0 := by
  have hsame (y y' : E ⧸ L.toAddSubgroup) (h : -y + y' ∈ stabilizer μ) :
      μ.map (· + y) = μ.map (· + y') := by
    rw [← add_neg_cancel_left y y', add_comm y, ← map_add_map_add, h]
  refine ⟨stabilizer μ, fun _ => Iff.rfl,
    Quotient.lift (fun y => ∫ z, a z ∂μ.map (· + y))
      fun y y' h => by rw [hsame y y' (QuotientAddGroup.leftRel_apply.1 h)],
    fun _ => rfl, fun c hne => ?_⟩
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective c
  have hlt := integral_map_add_lt_of_isMaxOn hτ ha ha01 hθ hμ hmax fun hfix =>
    hne ((QuotientAddGroup.eq_zero_iff y).2 hfix)
  exact hlt.trans_eq (congrArg (∫ z, a z ∂·) (stabilizer μ).zero_mem.symm)

/-- Paper 3 Section 5.2: if the two-sided advantage at width `τ` is at least `δ > 0`, there exists a
Gaussian-smoothed measure `μ ∈ smoothedTorus L τ` with two-sided advantage at least `δ / 2` whose
non-stabilizing translates all yield strictly distinct acceptance means. -/
theorem exists_smoothed_half_advantage (hτ : 0 < τ) (ha : Measurable a)
    (ha01 : ∀ z, a z ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 < δ)
    (hadv : δ ≤ |∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂torusHaar L|) :
    ∃ μ ∈ smoothedTorus L τ, δ / 2 ≤ |∫ z, a z ∂μ - ∫ z, a z ∂torusHaar L| ∧
      ∀ y, μ.map (· + y) ≠ μ → ∫ z, a z ∂μ.map (· + y) ≠ ∫ z, a z ∂μ := by
  have _ : IsProbabilityMeasure (torusGaussian L τ) := isProbabilityMeasure_torusGaussian L hτ
  have hsub (ν : Measure (E ⧸ L.toAddSubgroup)) [IsProbabilityMeasure ν] :
      ∫ z, (1 - a z) ∂ν = 1 - ∫ z, a z ∂ν := by
    have habs (z) : |a z| ≤ 1 := abs_le.2 ⟨by linarith [(ha01 z).1], (ha01 z).2⟩
    rw [integral_sub (integrable_const _)
      (Integrable.of_bound ha.aestronglyMeasurable 1 (.of_forall habs)),
      integral_const, probReal_univ, one_smul]
  rcases le_abs'.1 hadv with hbelow | habove
  · have ha' : Measurable fun z => 1 - a z := measurable_const.sub ha
    have ha01' (z) : 1 - a z ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by linarith [(ha01 z).2], by linarith [(ha01 z).1]⟩
    have hadv' : δ ≤ ∫ z, (1 - a z) ∂torusGaussian L τ - ∫ z, (1 - a z) ∂torusHaar L := by
      rw [hsub, hsub]
      linarith
    obtain ⟨μ, hμ, hmax⟩ := exists_isMaxOn_torusGain
      (θ := δ / (2 * log (ZLattice.gaussianMass
        (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0))) hτ ha' ha01'
    obtain ⟨hkeep, hstrict⟩ := entropy_regularization_strict hτ ha' ha01' hadv' hδ rfl hμ hmax
    have ⟨P, _, hP⟩ := hμ
    have _ : IsProbabilityMeasure μ := hP ▸ inferInstance
    refine ⟨μ, hμ, ?_, fun y hne => ?_⟩
    · rw [hsub, hsub] at hkeep
      exact le_abs'.2 (.inl (by linarith))
    · have _ : IsProbabilityMeasure (μ.map (· + y)) :=
        ⟨by rw [Measure.map_apply (measurable_add_const y) MeasurableSet.univ,
          Set.preimage_univ, measure_univ]⟩
      have hlt := hstrict y hne
      rw [hsub, hsub] at hlt
      exact (by linarith : ∫ z, a z ∂μ < ∫ z, a z ∂μ.map (· + y)).ne'
  · obtain ⟨μ, hμ, hmax⟩ := exists_isMaxOn_torusGain
      (θ := δ / (2 * log (ZLattice.gaussianMass
        (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) (1 / τ) 0))) hτ ha ha01
    obtain ⟨hkeep, hstrict⟩ := entropy_regularization_strict hτ ha ha01 habove hδ rfl hμ hmax
    exact ⟨μ, hμ, hkeep.trans (le_abs_self _), fun y hne => (hstrict y hne).ne⟩

private def torusChar (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) :
    E ⧸ L.toAddSubgroup → ℂ :=
  Quotient.lift (fun x : E => Complex.exp (2 * Real.pi * Complex.I * ⟪(d : E), x⟫))
    fun x y h => by
      obtain ⟨m, hm⟩ :=
        Submodule.mem_one.mp (d.property (-x + y) (QuotientAddGroup.leftRel_apply.1 h))
      have hm' : ⟪(d : E), -x + y⟫ = (m : ℝ) := hm.symm
      rw [show y = x + (-x + y) by abel, inner_add_right, hm', Complex.ofReal_add, mul_add,
        Complex.exp_add, Complex.ofReal_intCast, mul_comm _ (m : ℂ),
        Complex.exp_int_mul_two_pi_mul_I, mul_one]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
private theorem torusChar_add (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
    (s t : E ⧸ L.toAddSubgroup) : torusChar d (s + t) = torusChar d s * torusChar d t := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective s
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  change Complex.exp (2 * Real.pi * Complex.I * ⟪(d : E), x + y⟫) = _
  rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [DiscreteTopology L]
  [IsZLattice ℝ L] in
private theorem continuous_torusChar (d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L) :
    Continuous (torusChar d) :=
  (QuotientAddGroup.isQuotientMap_mk L.toAddSubgroup).continuous_iff.2 (by
    change Continuous fun x : E => Complex.exp (2 * Real.pi * Complex.I * ⟪(d : E), x⟫)
    fun_prop)

/-- Paper 3 Section 13.3: for any `θ > 0`, an entropy-regularized maximizer on `E ⧸ L` need not be
the projection of any ambient Gaussian measure on `E`. Taking `a = dualTestMod L (d + d)` for a
nonzero `d ∈ L*`, every maximizer is invariant under a half-period shift where `torusChar d y = -1`,
so its `d`-th Fourier coefficient vanishes, whereas every ambient Gaussian has nonzero
characteristic function. -/
theorem exists_entropy_max_not_gaussian [Nontrivial E] (hτ : 0 < τ) :
    ∃ (a : E ⧸ L.toAddSubgroup → ℝ) (δ : ℝ), Measurable a ∧ (∀ z, a z ∈ Set.Icc (0 : ℝ) 1) ∧
      0 < δ ∧ δ ≤ ∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂torusHaar L ∧
      ∀ θ > 0, (∃ μ ∈ smoothedTorus L τ, IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ) ∧
        ∀ μ ∈ smoothedTorus L τ, IsMaxOn (torusGain L a θ) (smoothedTorus L τ) μ →
          ∀ γ : Measure E, IsGaussian γ →
            μ ≠ γ.map (QuotientAddGroup.mk : E → E ⧸ L.toAddSubgroup) := by
  have _ := ZLattice.discreteTopology_dualSubmodule L
  have _ := ZLattice.isZLattice_dualSubmodule L
  obtain ⟨d₀, hd₀_mem, hd₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (ZLattice.ne_bot (LinearMap.BilinForm.dualSubmodule (innerₗ E) L))
  let d : LinearMap.BilinForm.dualSubmodule (innerₗ E) L := ⟨d₀, hd₀_mem⟩
  let a := Cslib.Crypto.dualTestMod L (d + d)
  let δ := exp (-Real.pi * τ ^ 2 * ‖((d + d : _) : E)‖ ^ 2) / 2
  have h2d_ne : ((d + d : _) : E) ≠ 0 :=
    show d₀ + d₀ ≠ 0 from (two_smul ℝ d₀).symm ▸ smul_ne_zero two_ne_zero hd₀_ne
  have ha : Measurable a := Cslib.Crypto.measurable_dualTestMod L (d + d)
  have ha01 (z) : a z ∈ Set.Icc (0 : ℝ) 1 := by
    induction z using QuotientAddGroup.induction_on with | H x
    exact ⟨Cslib.Crypto.dualTest_nonneg _ x, Cslib.Crypto.dualTest_le_one _ x⟩
  have hadv : δ ≤ ∫ z, a z ∂torusGaussian L τ - ∫ z, a z ∂torusHaar L :=
    (Cslib.Crypto.dualTestMod_advantage L (d + d) h2d_ne
      (isAddFundamentalDomain_chooseBasis L) τ hτ).ge
  refine ⟨a, δ, ha, ha01, by positivity, hadv, fun θ hθ =>
    ⟨exists_isMaxOn_torusGain hτ ha ha01, fun μ hμ hmax γ _ hEq => ?_⟩⟩
  let y₀ : E := (2 * ‖d₀‖ ^ 2)⁻¹ • d₀
  let y : E ⧸ L.toAddSubgroup := QuotientAddGroup.mk y₀
  have hdy : ⟪d₀, y₀⟫ = 1 / 2 := by
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
    have hnorm : ‖d₀‖ ≠ 0 := norm_ne_zero_iff.2 hd₀_ne
    field_simp
  have hshift (z : E ⧸ L.toAddSubgroup) : a (z + y) = a z := by
    induction z using QuotientAddGroup.induction_on with | H x
    dsimp only [a, y]
    rw [← QuotientAddGroup.mk_add, Cslib.Crypto.dualTestMod_mk, Cslib.Crypto.dualTestMod_mk,
      Cslib.Crypto.dualTest, Cslib.Crypto.dualTest]
    change (1 + cos (2 * Real.pi * ⟪d₀ + d₀, x + y₀⟫)) / 2 =
      (1 + cos (2 * Real.pi * ⟪d₀ + d₀, x⟫)) / 2
    rw [inner_add_right, inner_add_left, inner_add_left, hdy,
      show 2 * Real.pi * (⟪d₀, x⟫ + ⟪d₀, x⟫ + (1 / 2 + 1 / 2)) =
        2 * Real.pi * (⟪d₀, x⟫ + ⟪d₀, x⟫) + 2 * Real.pi by ring, cos_add_two_pi]
  have hfix : μ.map (· + y) = μ := by_contra fun hmoved =>
    (integral_map_add_lt_of_isMaxOn hτ ha ha01 hθ hμ hmax hmoved).ne
      ((integral_map (by fun_prop) ha.aestronglyMeasurable).trans (by simp only [hshift]))
  have hhalf : torusChar d y = -1 := by
    change Complex.exp (2 * Real.pi * Complex.I * ⟪d₀, y₀⟫) = -1
    rw [hdy, show (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = Real.pi * Complex.I by
      push_cast
      ring, Complex.exp_pi_mul_I]
  have hzero : ∫ z, torusChar d z ∂μ = 0 := by
    have hneg : ∫ z, torusChar d z ∂μ.map (· + y) = -∫ z, torusChar d z ∂μ := by
      rw [integral_map (by fun_prop) (continuous_torusChar d).aestronglyMeasurable]
      simp only [torusChar_add, hhalf, mul_neg, mul_one, integral_neg]
    rwa [hfix, eq_neg_iff_add_eq_zero, add_self_eq_zero] at hneg
  rw [hEq, integral_map QuotientAddGroup.measurable_coe.aemeasurable
    (continuous_torusChar d).aestronglyMeasurable] at hzero
  have hchar : ∫ x, torusChar d (QuotientAddGroup.mk x) ∂γ = charFun γ ((2 * Real.pi) • d₀) := by
    rw [charFun_apply]
    refine integral_congr_ae (.of_forall fun x => congrArg Complex.exp ?_)
    rw [inner_smul_right, real_inner_comm x d₀]
    push_cast
    ring
  rw [hchar, IsGaussian.charFun_eq] at hzero
  exact Complex.exp_ne_zero _ hzero

end EntropyMax

/-! ### Section 4: Concrete Non-Vacuity Witness (`L = ℤ ⊂ ℝ`, `τ = 1`) -/

private abbrev lineLattice : Submodule ℤ ℝ :=
  Submodule.span ℤ (Set.range (Basis.singleton Unit ℝ))

private theorem one_mem_dual_lineLattice :
    (1 : ℝ) ∈ LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) lineLattice := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨_, rfl⟩ := hy
    exact Submodule.mem_one.mpr ⟨1, by simp⟩
  | zero => simp
  | add _ _ _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | smul n _ _ hx => simpa only [LinearMap.map_smul_of_tower] using Submodule.smul_mem _ n hx

private example :
    let a := Cslib.Crypto.dualTestMod lineLattice ⟨1, one_mem_dual_lineLattice⟩
    let δ := exp (-Real.pi) / 2
    let θ := δ / (2 * log (ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) lineLattice) (1 / 1) 0))
    (∃ μ ∈ smoothedTorus lineLattice 1,
      IsMaxOn (torusGain lineLattice a θ) (smoothedTorus lineLattice 1) μ ∧
      δ / 2 ≤ ∫ z, a z ∂μ - ∫ z, a z ∂torusHaar lineLattice ∧
      (∀ y, μ.map (· + y) ≠ μ → ∫ z, a z ∂μ.map (· + y) < ∫ z, a z ∂μ) ∧
      ∃ H : AddSubgroup (ℝ ⧸ lineLattice.toAddSubgroup),
        (∀ y, y ∈ H ↔ μ.map (· + y) = μ) ∧
        ∃ m : (ℝ ⧸ lineLattice.toAddSubgroup) ⧸ H → ℝ,
          (∀ y : ℝ ⧸ lineLattice.toAddSubgroup, m y = ∫ z, a z ∂μ.map (· + y)) ∧
          ∀ c ≠ 0, m c < m 0) ∧
    ∃ (a' : ℝ ⧸ lineLattice.toAddSubgroup → ℝ) (δ' : ℝ),
      Measurable a' ∧ (∀ z, a' z ∈ Set.Icc (0 : ℝ) 1) ∧ 0 < δ' ∧
      ∀ θ' > 0, ∀ μ ∈ smoothedTorus lineLattice 1,
        IsMaxOn (torusGain lineLattice a' θ') (smoothedTorus lineLattice 1) μ →
        ∀ γ : Measure ℝ, IsGaussian γ →
          μ ≠ γ.map (QuotientAddGroup.mk : ℝ → ℝ ⧸ lineLattice.toAddSubgroup) := by
  intro a δ θ
  have ha : Measurable a := Cslib.Crypto.measurable_dualTestMod lineLattice _
  have ha01 (z) : a z ∈ Set.Icc (0 : ℝ) 1 := by
    induction z using QuotientAddGroup.induction_on with | H x
    exact ⟨Cslib.Crypto.dualTest_nonneg _ x, Cslib.Crypto.dualTest_le_one _ x⟩
  have hadv : δ ≤ ∫ z, a z ∂torusGaussian lineLattice 1 - ∫ z, a z ∂torusHaar lineLattice := by
    have h := Cslib.Crypto.dualTestMod_advantage lineLattice ⟨1, one_mem_dual_lineLattice⟩
      one_ne_zero (isAddFundamentalDomain_chooseBasis lineLattice) 1 one_pos
    simpa [a, δ, torusGaussian, torusHaar] using h.ge
  have hρ : 0 < log (ZLattice.gaussianMass
      (LinearMap.BilinForm.dualSubmodule (innerₗ ℝ) lineLattice) (1 / 1) 0) :=
    log_pos (one_lt_gaussianMass_of_adv one_pos ha ha01 (by positivity) hadv)
  have hθ : 0 < θ := by positivity
  obtain ⟨⟨μ, hμ, hmax⟩, -⟩ := entropy_regularization_max one_pos ha ha01 hadv hθ
  obtain ⟨hkeep, hstrict⟩ :=
    entropy_regularization_strict one_pos ha ha01 hadv (by positivity) rfl hμ hmax
  have hquot := entropy_regularization_unique_max_quotient one_pos ha ha01 hθ hμ hmax
  obtain ⟨a', δ', ha', ha01', hδ', -, hng⟩ :=
    exists_entropy_max_not_gaussian (L := lineLattice) one_pos
  exact ⟨⟨μ, hμ, hmax, hkeep, hstrict, hquot⟩, a', δ', ha', ha01', hδ',
    fun θ' hθ' => (hng θ' hθ').2⟩

end Cslib.Crypto.TorusEntropy
