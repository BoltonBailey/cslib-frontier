/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.LWE.AdaptiveHybrids.Rerand
public import CslibFrontier.Probability.PMF.Coin
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Nat.Log
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.MeasureTheory.Measure.ProdMap
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Integral
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Map
import CslibFrontier.Foundations.MeasureTheory.Measure.TotalVariation.Prod
import CslibFrontier.Foundations.Probability.Gaussian.DistanceAndSubspace
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.Product.Reindex
import Mathlib.Probability.ProductMeasure

/-!
# Unknown-noise-rate distinguisher for hybrid LWE distributions

This module formalizes the distributional distinguisher of Definition 3.5, the first inequality
of equation (3.2), and Lemma 3.6 of Anthropic,
"Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to decision LWE
in dimension kn with exponential modulus" (2026; hereafter "Paper 4").

Given a stateless oracle `O` that distinguishes `m`-sample rounded-Gaussian LWE of noise rate `α`
from uniform with advantage at least `1 / p`, the distinguisher of Definition 3.5 takes
`m_* = (c_* + 1) r_* m` samples from an input distribution `R` on `HybridSample k n q`, adds a
grid of continuous Gaussian noises `α q √(c / c_*)` (`c = 0, …, c_*`), re-randomizes each group of
`m` samples by an independent uniform matrix in `BlockUnitri k n q`, rounds to `ℤ_q`, and accepts
whenever some noise level's empirical oracle acceptance rate differs from the uniform baseline by
at least `1 / (2 p)`.

Total variation uses Mathlib's full-L1 convention `MeasureTheory.tvDist` (range `[0, 2]`), so the
half-L1 statistical distance of the paper is `tvDist R R' / 2`.

## Main definitions

* `Cslib.Crypto.LWE.AdaptiveHybrids.addGaussianNoise`: addition of independent continuous Gaussian
  noise `widthGaussian w` to the last coordinate of a hybrid sample.
* `Cslib.Crypto.LWE.AdaptiveHybrids.StatelessOracle`, `StatelessOracle.advantage`: stateless
  randomized distinguisher and its advantage on `roundedLWE`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams`: the Section 3.2 parameters
  `(k, m, p, n, q, α)` and derived counts `cs = 4 m p`, `rs = 32 p² ⌈log₂(16 (c_* + 2))⌉`,
  `ms = (c_* + 1) r_* m`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.queryLaw`, `distinguishProb`, `acceptProb`:
  the query distribution, per-sample-tuple acceptance probability, and expected acceptance
  probability `acc(R)` of Definition 3.5.

## Main results

* `Cslib.Crypto.LWE.AdaptiveHybrids.tvDist_roundedLWE_le`: `m`-sample LWE total variation bound
  `tvDist / 2 ≤ m * (1 - w' / w)` for `0 ≤ w' ≤ w` (`0 < w`), derived from
  `ProbabilityTheory.tvDist_gaussianReal_le_of_le` and
  `Cslib.ForMathlib.MeasureTheory.tvDist_pi_le`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.widthGaussian_conv`: convolution of independent Gaussians
  `widthGaussian w₁` and `widthGaussian w₂` has width `√(w₁² + w₂²)`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.addGaussianNoise_map_actSample`,
  `addGaussianNoise_uniformSample`, `addGaussianNoise_topHybrid`: noise addition commutes with
  `actSample · E`, preserves `uniformSample`, and shifts `topHybrid k n q Ω` to `Ω + w²`.
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.abs_acceptProb_sub_le`: total variation
  Lipschitz bound `|acc(R) - acc(R')| ≤ m_* · (tvDist R R' / 2)`
  (first inequality of equation (3.2)).
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.acceptProb_map_actSample`: invariance of
  `acc(R)` under `actSample · E` for any element `E ∈ BlockUnitri k n q` (Section 3.2).
* `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.acceptProb_uniformSample_le` and
  `Cslib.Crypto.LWE.AdaptiveHybrids.DistinguisherParams.le_acceptProb_topHybrid`: soundness
  `acc(ℛ_{k+1}) ≤ 1/8` and completeness `acc(ℛ_k(Ω)) ≥ 7/8` for all `0 ≤ Ω ≤ (α q)²` (Lemma 3.6).

## References

* Anthropic, *Public-key encryption from GapSVP within Õ(n), classically: an adaptive reduction to
  decision LWE in dimension kn with exponential modulus* (2026,
  `anthropics/formal-math@6bb031d7ecd6f25331359cd20e5d4333f389da9b`), Section 3.2 (Definition 3.5,
  equation (3.2), Lemma 3.6).
-/

public section

namespace Cslib.Crypto.LWE.AdaptiveHybrids

open MeasureTheory ProbabilityTheory Matrix Real Cslib.Probability
open Cslib.ForMathlib.MeasureTheory
  (tvDist_map_le tvDist_prod_le tvDist_pi_le abs_integral_sub_le_tvDist_div_two integral_mem_Icc)
open scoped ENNReal NNReal unitInterval BigOperators

/-! ### Gaussian total variation, convolution, and noise addition -/

section GaussianNoise

variable {k n q m : ℕ}

/-- Total variation between `m` rounded-Gaussian LWE samples of widths `0 ≤ w' ≤ w` (`0 < w`). -/
theorem tvDist_roundedLWE_le {ι : Type*} [Fintype ι] [NeZero q] {w w' : ℝ}
    (hw : 0 < w) (h0 : 0 ≤ w') (h : w' ≤ w) :
    tvDist (roundedLWE ι m q w') (roundedLWE ι m q w) / 2 ≤ m * (1 - w' / w) := by
  have h1 : tvDist (widthGaussian w') (widthGaussian w) ≤ 2 * (1 - w' / w) := by
    have hratio : √(((w' ^ 2 / (2 * π)).toNNReal : ℝ) / ((w ^ 2 / (2 * π)).toNNReal : ℝ)) =
        w' / w := by
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
        div_div_div_cancel_right₀ (by positivity : (2 * π : ℝ) ≠ 0), ← div_pow,
        sqrt_sq (div_nonneg h0 hw.le)]
    rw [widthGaussian, widthGaussian]
    exact (tvDist_gaussianReal_le_of_le 0
      (v₁ := (w' ^ 2 / (2 * π)).toNNReal) (v₂ := (w ^ 2 / (2 * π)).toNNReal)
      (by rw [ne_eq, Real.toNNReal_eq_zero, not_le]; positivity)
      (Real.toNNReal_le_toNNReal
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 h 2) (by positivity)))).trans_eq
      (by rw [hratio])
  have hpair : tvDist ((uniformOn (Set.univ : Set (ι → ZMod q))).prod (widthGaussian w'))
      ((uniformOn (Set.univ : Set (ι → ZMod q))).prod (widthGaussian w)) ≤ 2 * (1 - w' / w) := by
    simpa only [tvDist_self, zero_add] using
      (tvDist_prod_le (uniformOn (Set.univ : Set (ι → ZMod q)))
        (uniformOn (Set.univ : Set (ι → ZMod q))) (widthGaussian w') (widthGaussian w)).trans
        (add_le_add le_rfl h1)
  have htot : tvDist (roundedLWE ι m q w') (roundedLWE ι m q w) ≤ ∑ _ : Fin m, (2 * (1 - w' / w)) :=
    (tvDist_map_le _ _ measurable_roundedLWE_map).trans <| (tvDist_prod_le _ _ _ _).trans <| by
      rw [tvDist_self, zero_add]
      exact (tvDist_pi_le _ _).trans (Finset.sum_le_sum fun _ _ => hpair)
  calc tvDist (roundedLWE ι m q w') (roundedLWE ι m q w) / 2
      ≤ (∑ _ : Fin m, (2 * (1 - w' / w))) / 2 := div_le_div_of_nonneg_right htot zero_le_two
    _ = m * (1 - w' / w) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Convolution of independent width-`w₁` and width-`w₂` Gaussians has width `√(w₁² + w₂²)`. -/
theorem widthGaussian_conv {w₁ w₂ : ℝ} :
    Measure.conv (widthGaussian w₁) (widthGaussian w₂) = widthGaussian √(w₁ ^ 2 + w₂ ^ 2) := by
  rw [widthGaussian, widthGaussian, widthGaussian, gaussianReal_conv_gaussianReal, add_zero]
  congr 1
  ext
  simp [sq_sqrt (by positivity : 0 ≤ w₁ ^ 2 + w₂ ^ 2), add_div,
    Real.coe_toNNReal _ (by positivity : 0 ≤ w₁ ^ 2 / (2 * π)),
    Real.coe_toNNReal _ (by positivity : 0 ≤ w₂ ^ 2 / (2 * π)),
    Real.coe_toNNReal _ (by positivity : 0 ≤ w₁ ^ 2 / (2 * π) + w₂ ^ 2 / (2 * π))]

variable [NeZero q]

/-- Adding continuous Gaussian noise of width `w` to the last entry of a hybrid sample
(Paper 4, Section 3.2). -/
@[expose] noncomputable def addGaussianNoise (w : ℝ) (R : Measure (HybridSample k n q)) :
    Measure (HybridSample k n q) :=
  (R.prod (widthGaussian w)).map fun ⟨⟨a, b⟩, e⟩ => (a, b + (e : AddCircle (q : ℝ)))

omit [NeZero q] in
private theorem measurable_addNoise :
    Measurable fun x : HybridSample k n q × ℝ =>
      let ⟨⟨a, b⟩, e⟩ := x
      (a, b + (e : AddCircle (q : ℝ))) :=
  (measurable_fst.comp measurable_fst).prodMk
    ((measurable_snd.comp measurable_fst).add (AddCircle.measurable_mk'.comp measurable_snd))

instance isProbabilityMeasure_addGaussianNoise (w : ℝ) (R : Measure (HybridSample k n q))
    [IsProbabilityMeasure R] : IsProbabilityMeasure (addGaussianNoise w R) := by
  unfold addGaussianNoise
  infer_instance

/-- Adding noise to the last entry commutes with `actSample · E` (which acts via `E.toBlocks₁₁`
and `E (.inl ·) (.inr ())`, independent of the last row of `E`; Paper 4, Section 3.2). -/
theorem addGaussianNoise_map_actSample (w : ℝ) (R : Measure (HybridSample k n q))
    (E : Matrix ((Fin k × Fin n) ⊕ Unit) ((Fin k × Fin n) ⊕ Unit) (ZMod q)) :
    addGaussianNoise w (R.map (actSample · E)) = (addGaussianNoise w R).map (actSample · E) := by
  have hact : Measurable (actSample · E) :=
    measurable_actSample.comp (measurable_id.prodMk measurable_const)
  rw [addGaussianNoise, addGaussianNoise, Measure.map_map_prod_left _ _ hact measurable_addNoise,
    Measure.map_map hact measurable_addNoise]
  congr 1 with ⟨⟨a, b⟩, e⟩ : 1
  simp [actSample, add_right_comm]

omit [NeZero q] in
private theorem measurable_addCircle_add :
    Measurable fun x : AddCircle (q : ℝ) × ℝ => x.1 + (x.2 : AddCircle (q : ℝ)) :=
  measurable_fst.add (AddCircle.measurable_mk'.comp measurable_snd)

private theorem addGaussianNoise_prod (w : ℝ) (ν : Measure (AddCircle (q : ℝ)))
    [IsProbabilityMeasure ν] :
    addGaussianNoise w (((uniformOn Set.univ).prod ν : Measure (HybridSample k n q))) =
      (uniformOn Set.univ).prod
        ((ν.prod (widthGaussian w)).map fun x => x.1 + (x.2 : AddCircle (q : ℝ))) :=
  (((MeasurePreserving.id _).prod (measurable_addCircle_add.measurePreserving _)).comp
    (measurePreserving_prodAssoc _ _ _)).map_eq

/-- Adding Gaussian noise preserves `uniformSample`. -/
theorem addGaussianNoise_uniformSample (w : ℝ) :
    addGaussianNoise w (uniformSample k n q) = uniformSample k n q := by
  rw [uniformSample, addGaussianNoise_prod]
  exact congrArg _ <| Measure.map_prod_eq_of_ae _ _ measurable_addCircle_add <|
    .of_forall fun e => map_add_right_eq_self AddCircle.haarAddCircle (e : AddCircle (q : ℝ))

/-- Adding width-`w` Gaussian noise shifts `topHybrid k n q Ω` to `topHybrid k n q (Ω + w²)`. -/
theorem addGaussianNoise_topHybrid {Ω : ℝ} (hΩ : 0 ≤ Ω) (w : ℝ) :
    addGaussianNoise w (topHybrid k n q Ω) = topHybrid k n q (Ω + w ^ 2) := by
  rw [topHybrid, topHybrid, addGaussianNoise_prod,
    Measure.map_map_prod_left _ _ AddCircle.measurable_mk' measurable_addCircle_add]
  congr 1
  conv_rhs => rw [← sq_sqrt hΩ, ← widthGaussian_conv, Measure.conv,
    Measure.map_map AddCircle.measurable_mk' measurable_add]
  rfl

end GaussianNoise

/-! ### Definition 3.5 distinguisher, equation (3.2), and Lemma 3.6 -/

/-- A stateless oracle returning an acceptance probability `pr x ∈ [0, 1]` on each query `x`
(Paper 4, Definition 1.1(d)). -/
structure StatelessOracle (Q : Type*) where
  /-- Acceptance probability returned on query `x`. -/
  pr : Q → ℝ
  /-- Acceptance probabilities are nonnegative. -/
  nonneg : ∀ x, 0 ≤ pr x
  /-- Acceptance probabilities are at most `1`. -/
  le_one : ∀ x, pr x ≤ 1

/-- Advantage of a stateless oracle on `m`-sample rounded-Gaussian LWE of error width `w`
(Paper 4, Definition 1.1(d)). -/
@[expose] noncomputable def StatelessOracle.advantage {ι : Type*} [Fintype ι] {m q : ℕ}
    (O : StatelessOracle (Fin m → RoundedPair ι q)) (w : ℝ) : ℝ :=
  |∫ x, O.pr x ∂roundedLWE ι m q w - ∫ x, O.pr x ∂uniformOn Set.univ|

/-- Parameters for the unknown-noise-rate distinguisher of Paper 4, Section 3.2. -/
structure DistinguisherParams where
  /-- Number of LWE blocks `k`. -/
  k : ℕ
  /-- Number of LWE samples per oracle query `m`. -/
  m : ℕ
  /-- Inverse advantage parameter `p` (oracle advantage at least `1 / p`). -/
  p : ℕ
  /-- Lattice dimension `n`. -/
  n : ℕ
  /-- LWE modulus `q`. -/
  q : ℕ
  /-- Target LWE noise rate `α`. -/
  α : ℝ
  /-- Lower bound `1 ≤ k`. -/
  one_le_k : 1 ≤ k
  /-- Lower bound `1 ≤ m`. -/
  one_le_m : 1 ≤ m
  /-- Lower bound `1 ≤ p`. -/
  one_le_p : 1 ≤ p
  /-- Lower bound `1 ≤ n`. -/
  one_le_n : 1 ≤ n
  /-- Lower bound `2 ≤ q`. -/
  two_le_q : 2 ≤ q
  /-- Positivity of the noise rate `0 < α`. -/
  α_pos : 0 < α

namespace DistinguisherParams

variable (P : DistinguisherParams)

instance instNeZeroQ : NeZero P.q := ⟨(Nat.lt_of_lt_of_le (by decide : 0 < 2) P.two_le_q).ne'⟩

/-- Number of noise-level grid steps `c_* = 4 m p` (Paper 4, Definition 3.5). -/
@[expose] def cs : ℕ := 4 * P.m * P.p

/-- Number of repetitions per noise level `r_* = 32 p² ⌈log₂(16 (c_* + 2))⌉`
(Paper 4, Definition 3.5). -/
@[expose] def rs : ℕ := 32 * P.p ^ 2 * Nat.clog 2 (16 * (P.cs + 2))

/-- Total sample complexity `m_* = (c_* + 1) r_* m` (Paper 4, Definition 3.5). -/
@[expose] def ms : ℕ := (P.cs + 1) * P.rs * P.m

/-- A query passed to the LWE oracle: `m` rounded samples in `ℤ_q^{kn} × ℤ_q`. -/
abbrev Query : Type := Fin P.m → RoundedPair (Fin P.k × Fin P.n) P.q

/-- Sample index slots for the `m_*` input samples. -/
abbrev Place : Type := Fin (P.cs + 1) × Fin P.rs × Fin P.m

/-- Oracle call index slots: `r_*` calls for each noise level `some c` and `r_*` uniform calls
(`none`). -/
abbrev Call : Type := Option (Fin (P.cs + 1)) × Fin P.rs

/-- Empirical acceptance fraction `μ̂_c` (or `μ̂_u` for `none`) over `r_*` oracle answers. -/
@[expose] noncomputable def frac (β : P.Call → Bool) (c : Option (Fin (P.cs + 1))) : ℝ :=
  ((Finset.univ.filter fun r : Fin P.rs => β (c, r) = true).card : ℝ) / P.rs

/-- Acceptance predicate of Step 4 of Definition 3.5: some noise level differs from the uniform
baseline by at least `1 / (2 p)`. -/
@[expose] def Accepts (β : P.Call → Bool) : Prop :=
  ∃ c : Fin (P.cs + 1), 1 / (2 * P.p : ℝ) ≤ |P.frac β (some c) - P.frac β none|

/-- Step 2 of Definition 3.5: query distribution formed from `m` input samples at grid level `c`. -/
@[expose] noncomputable def queryLaw (c : ℕ) (l : Fin P.m → HybridSample P.k P.n P.q) :
    Measure P.Query :=
  (rerand ((Measure.pi fun _ : Fin P.m => widthGaussian (P.α * P.q * √(c / P.cs))).map
    fun g j => ((l j).1, (l j).2 + (g j : AddCircle (P.q : ℝ))))).map
    fun ϱ j => roundSample (ϱ j)

/-- Step 3 of Definition 3.5: oracle acceptance probability for call `t` given sample tuple `ϱ`. -/
@[expose] noncomputable def callProb (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) : P.Call → ℝ
  | (some c, r) => ∫ x, O.pr x ∂P.queryLaw c.val fun j => ϱ (c, r, j)
  | (none, _) => ∫ x, O.pr x ∂uniformOn Set.univ

/-- Definition 3.5: probability that the distinguisher accepts a fixed tuple `ϱ` of `m_*` samples.
-/
@[expose] noncomputable def distinguishProb (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) : ℝ :=
  ((Cslib.Probability.PMF.pi fun t =>
    Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one (P.callProb O ϱ t)))
    |>.toOuterMeasure {β | P.Accepts β}).toReal

/-- Expected acceptance probability `acc(R)` of the distinguisher on `m_*` i.i.d. draws from `R`.
-/
@[expose] noncomputable def acceptProb (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) : ℝ :=
  ∫ ϱ, P.distinguishProb O ϱ ∂Measure.pi fun _ : P.Place => R

/-- Marginal query distribution for a call at noise level `some c` (or uniform for `none`) when
input samples are drawn i.i.d. from `R`. -/
@[expose] noncomputable def queries (R : Measure (HybridSample P.k P.n P.q)) :
    Option (Fin (P.cs + 1)) → Measure P.Query
  | some c =>
      (rerand (Measure.pi fun _ : Fin P.m =>
        addGaussianNoise (P.α * P.q * √(c.val / P.cs)) R)).map fun ϱ j => roundSample (ϱ j)
  | none => uniformOn Set.univ

private theorem one_le_cs : 1 ≤ P.cs :=
  Nat.mul_pos (Nat.mul_pos (by decide) P.one_le_m) P.one_le_p

private theorem rs_pos : 0 < P.rs := by
  have hlog : 0 < Nat.clog 2 (16 * (P.cs + 2)) := Nat.clog_pos (by decide) (by omega)
  have hp : 0 < P.p ^ 2 := pow_pos P.one_le_p 2
  unfold rs
  positivity

private theorem queryLaw_eq (c : ℕ) (l : Fin P.m → HybridSample P.k P.n P.q) :
    P.queryLaw c l =
      ((Measure.pi fun _ : Fin P.m => widthGaussian (P.α * P.q * √(c / P.cs))).prod
        (uniformOn (BlockUnitri P.k P.n P.q))).map
        fun x j =>
          roundSample (actSample ((l j).1, (l j).2 + (x.1 j : AddCircle (P.q : ℝ))) x.2) := by
  have hshift : Measurable fun g : Fin P.m → ℝ =>
      fun j : Fin P.m => ((l j).1, (l j).2 + (g j : AddCircle (P.q : ℝ))) :=
    Measurable.of_eval fun j => measurable_const.prodMk
      (measurable_const.add (AddCircle.measurable_mk'.comp (measurable_pi_apply j)))
  rw [queryLaw, rerand, Measure.map_map measurable_roundSample_pi measurable_actSample_pi,
    Measure.map_map_prod_left _ _ hshift
      (measurable_roundSample_pi.comp measurable_actSample_pi)]
  rfl

private instance instIsProbabilityMeasureQueryLaw (c : ℕ)
    (l : Fin P.m → HybridSample P.k P.n P.q) : IsProbabilityMeasure (P.queryLaw c l) := by
  unfold queryLaw
  infer_instance

private instance instIsProbabilityMeasureQueries (R : Measure (HybridSample P.k P.n P.q))
    [IsProbabilityMeasure R] : ∀ c, IsProbabilityMeasure (P.queries R c)
  | some _ => by unfold queries; infer_instance
  | none => by unfold queries; infer_instance

private theorem measurable_queryLaw (c : ℕ) : Measurable (P.queryLaw c) := by
  have huncurry : Measurable fun p : (Fin P.m → HybridSample P.k P.n P.q) ×
      ((Fin P.m → ℝ) × Matrix ((Fin P.k × Fin P.n) ⊕ Unit)
        ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q)) =>
      fun j : Fin P.m =>
        roundSample (actSample ((p.1 j).1, (p.1 j).2 + (p.2.1 j : AddCircle (P.q : ℝ))) p.2.2) :=
    Measurable.of_eval fun j => measurable_roundSample.comp <|
      (measurable_actSample (k := P.k) (n := P.n) (q := P.q)).comp <|
        ((measurable_fst.comp ((measurable_pi_apply j).comp measurable_fst)).prodMk
          ((measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)).add
            (AddCircle.measurable_mk'.comp
              ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))))).prodMk
          (measurable_snd.comp measurable_snd)
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  have hfun : (fun l => P.queryLaw c l A) = fun l =>
      ((Measure.pi fun _ : Fin P.m => widthGaussian (P.α * P.q * √(c / P.cs))).prod
        (uniformOn (BlockUnitri P.k P.n P.q)))
        (Prod.mk l ⁻¹' ((fun p => fun j =>
          roundSample (actSample ((p.1 j).1, (p.1 j).2 + (p.2.1 j : AddCircle (P.q : ℝ))) p.2.2))
          ⁻¹' A)) :=
    funext fun l => by
      rw [queryLaw_eq, Measure.map_apply
        (show Measurable fun x : (Fin P.m → ℝ) × _ => fun j : Fin P.m =>
            roundSample (actSample ((l j).1, (l j).2 + (x.1 j : AddCircle (P.q : ℝ))) x.2) from
          huncurry.comp measurable_prodMk_left) hA]
      rfl
  rw [hfun]
  exact measurable_measure_prodMk_left (huncurry hA)

private theorem integral_pr_mem (O : StatelessOracle P.Query) (μ : Measure P.Query)
    [IsProbabilityMeasure μ] : ∫ x, O.pr x ∂μ ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc μ fun x => ⟨O.nonneg x, O.le_one x⟩

private theorem integral_queryLaw_eq_sum (O : StatelessOracle P.Query) (μ : Measure P.Query)
    [IsProbabilityMeasure μ] : ∫ x, O.pr x ∂μ = ∑ x : P.Query, (μ {x}).toReal * O.pr x := by
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun _ _ => rfl

private theorem measurable_integral_queryLaw (O : StatelessOracle P.Query) (c : ℕ) :
    Measurable fun l => ∫ x, O.pr x ∂P.queryLaw c l := by
  simp_rw [P.integral_queryLaw_eq_sum O]
  exact Finset.measurable_sum _ fun x _ =>
    (((Measure.measurable_coe .of_discrete).comp (P.measurable_queryLaw c)).ennreal_toReal).mul
      measurable_const

private theorem measurable_callProb (O : StatelessOracle P.Query) :
    ∀ t, Measurable (P.callProb O · t)
  | (some c, r) => (P.measurable_integral_queryLaw O c.val).comp
      (Measurable.of_eval fun j => measurable_pi_apply (c, r, j))
  | (none, _) => measurable_const

private theorem coin_projIcc_toReal_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (b : Bool) :
    (Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one x) b).toReal =
      if b then x else 1 - x := by
  rw [Cslib.Probability.PMF.coin_apply_toReal, Set.projIcc_of_mem zero_le_one hx]

private theorem measurable_coin_projIcc_toReal (b : Bool) :
    Measurable fun x : ℝ =>
      (Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one x) b).toReal := by
  have hc : Measurable fun x : ℝ => (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) :=
    (continuous_subtypeVal.comp continuous_projIcc).measurable
  cases b <;> simpa [Cslib.Probability.PMF.coin_apply_toReal] using
    (by first | exact measurable_const.sub hc | exact hc)

open Classical in
private theorem distinguishProb_eq_sum (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) :
    P.distinguishProb O ϱ =
      ∑ β ∈ Finset.univ.filter (fun β : P.Call → Bool => P.Accepts β),
        ∏ t : P.Call,
          (Cslib.Probability.PMF.coin
            (Set.projIcc (0 : ℝ) 1 zero_le_one (P.callProb O ϱ t)) (β t)).toReal := by
  rw [distinguishProb, Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Set.mem_ofPred_eq]
  split_ifs <;> simp [Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]

theorem measurable_distinguishProb (O : StatelessOracle P.Query) :
    Measurable (P.distinguishProb O) := by
  classical
  rw [funext (P.distinguishProb_eq_sum O)]
  exact Finset.measurable_sum _ fun β _ => Finset.measurable_prod _ fun t _ =>
    (measurable_coin_projIcc_toReal (β t)).comp (P.measurable_callProb O t)

theorem distinguishProb_mem_Icc (O : StatelessOracle P.Query)
    (ϱ : P.Place → HybridSample P.k P.n P.q) :
    P.distinguishProb O ϱ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨ENNReal.toReal_nonneg, Cslib.Probability.PMF.toOuterMeasure_toReal_le_one _ _⟩

theorem acceptProb_mem_Icc (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R] :
    P.acceptProb O R ∈ Set.Icc (0 : ℝ) 1 :=
  integral_mem_Icc _ (P.distinguishProb_mem_Icc O)

private theorem bind_queryLaw (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R]
    (c : Fin (P.cs + 1)) :
    (Measure.pi fun _ : Fin P.m => R).bind (P.queryLaw c.val) = P.queries R (some c) := by
  let w := P.α * P.q * √(c.val / P.cs)
  have hsample : MeasurePreserving
      (fun x : HybridSample P.k P.n P.q × ℝ =>
        let ⟨⟨a, b⟩, e⟩ := x
        (a, b + (e : AddCircle (P.q : ℝ))))
      (R.prod (widthGaussian w)) (addGaussianNoise w R) := ⟨measurable_addNoise, rfl⟩
  have hlist := (measurePreserving_pi _ _ fun _ : Fin P.m => hsample).comp
    (measurePreserving_arrowProdEquivProdArrow (HybridSample P.k P.n P.q) ℝ (Fin P.m)
      (fun _ => R) (fun _ => widthGaussian w)).symm
  have hall := (hlist.prod (MeasurePreserving.id (uniformOn (BlockUnitri P.k P.n P.q)))).comp
    (measurePreserving_prodAssoc _ _ _).symm
  rw [queries, rerand, Measure.map_map measurable_roundSample_pi measurable_actSample_pi,
    ← hall.map_eq,
    Measure.map_map (measurable_roundSample_pi.comp measurable_actSample_pi) hall.measurable,
    Measure.map_prod_eq_bind _ _ ((measurable_roundSample_pi.comp measurable_actSample_pi).comp
      hall.measurable)]
  refine Measure.bind_congr_right (.of_forall fun l => ?_)
  rw [P.queryLaw_eq c.val l]
  rfl

private theorem integral_integral_queryLaw (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R] (c : Fin (P.cs + 1)) :
    ∫ l, (∫ x, O.pr x ∂P.queryLaw c.val l) ∂Measure.pi (fun _ : Fin P.m => R) =
      ∫ x, O.pr x ∂P.queries R (some c) := by
  have hmeas (x : P.Query) : Measurable fun l => P.queryLaw c.val l {x} :=
    (Measure.measurable_coe .of_discrete).comp (P.measurable_queryLaw c.val)
  simp_rw [P.integral_queryLaw_eq_sum O]
  rw [integral_finsetSum _ fun x _ => Integrable.of_mem_Icc 0 1
      (show Measurable fun l => (P.queryLaw c.val l {x}).toReal * O.pr x from
        (hmeas x).ennreal_toReal.mul measurable_const).aemeasurable (ae_of_all _ fun l =>
        ⟨mul_nonneg ENNReal.toReal_nonneg (O.nonneg x),
          (mul_le_of_le_one_left (O.nonneg x) measureReal_le_one).trans (O.le_one x)⟩)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [integral_mul_const, ← P.bind_queryLaw R c,
    Measure.bind_apply .of_discrete (P.measurable_queryLaw c.val).aemeasurable,
    integral_toReal (hmeas x).aemeasurable (ae_of_all _ fun l => measure_lt_top _ _)]

/-- Factorization of `acceptProb`: because the `m_*` input samples are partitioned across disjoint
oracle calls, the oracle answers are independent Bernoulli variables with expectations
`∫ O.pr ∂P.queries R t.1`. -/
theorem acceptProb_eq_pmf (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R] :
    P.acceptProb O R =
      ((Cslib.Probability.PMF.pi fun t : P.Call =>
        Cslib.Probability.PMF.coin
          (Set.projIcc (0 : ℝ) 1 zero_le_one (∫ x, O.pr x ∂P.queries R t.1)))
        |>.toOuterMeasure {β | P.Accepts β}).toReal := by
  classical
  let coin (x : ℝ) (b : Bool) : ℝ :=
    (Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one x) b).toReal
  let eCurry : (P.Place → HybridSample P.k P.n P.q) ≃ᵐ
      ((Fin (P.cs + 1) × Fin P.rs) → (Fin P.m → HybridSample P.k P.n P.q)) :=
    (MeasurableEquiv.piCongrLeft (fun _ => HybridSample P.k P.n P.q)
      (Equiv.prodAssoc (Fin (P.cs + 1)) (Fin P.rs) (Fin P.m))).symm.trans
      (MeasurableEquiv.curry (Fin (P.cs + 1) × Fin P.rs) (Fin P.m) (HybridSample P.k P.n P.q))
  have hcurry : MeasurePreserving eCurry (Measure.pi fun _ : P.Place => R)
      (Measure.pi fun _ : Fin (P.cs + 1) × Fin P.rs => Measure.pi fun _ : Fin P.m => R) :=
    (MeasurePreserving.mk
      (MeasurableEquiv.curry (Fin (P.cs + 1) × Fin P.rs) (Fin P.m)
        (HybridSample P.k P.n P.q)).measurable <| by
      simpa only [Measure.infinitePi_eq_pi] using
        Measure.infinitePi_map_curry (fun (_ : Fin (P.cs + 1) × Fin P.rs) (_ : Fin P.m) => R)).comp
      (measurePreserving_piCongrLeft (fun _ => R) _).symm
  have hcoin_int (c : Fin (P.cs + 1)) (b : Bool) :
      ∫ l, coin (∫ x, O.pr x ∂P.queryLaw c.val l) b ∂Measure.pi (fun _ : Fin P.m => R) =
        coin (∫ x, O.pr x ∂P.queries R (some c)) b := by
    simp_rw [coin, coin_projIcc_toReal_of_mem (P.integral_pr_mem O _) b]
    cases b
    · have hInt := Integrable.of_mem_Icc 0 1 (μ := Measure.pi fun _ : Fin P.m => R)
        (P.measurable_integral_queryLaw O c.val).aemeasurable
        (ae_of_all _ fun l => P.integral_pr_mem O _)
      simp [integral_sub (integrable_const 1) hInt, P.integral_integral_queryLaw O R c]
    · simp [P.integral_integral_queryLaw O R c]
  rw [acceptProb, funext (P.distinguishProb_eq_sum O)]
  dsimp only
  rw [integral_finsetSum _ fun β _ =>
      Integrable.of_mem_Icc 0 1 (Finset.measurable_prod _ fun t _ =>
        (measurable_coin_projIcc_toReal (β t)).comp (P.measurable_callProb O t)).aemeasurable
        (ae_of_all _ fun ϱ => ⟨Finset.prod_nonneg fun _ _ => ENNReal.toReal_nonneg, by
          rw [← ENNReal.toReal_prod]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by
            simpa only [ENNReal.ofReal_one] using
              Finset.prod_le_one fun _ _ => PMF.coe_le_one _ _)⟩),
    Cslib.Probability.PMF.toOuterMeasure_apply_toReal, Finset.sum_filter]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Set.mem_ofPred_eq, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
  split_ifs
  · simp_rw [Fintype.prod_prod_type, Fintype.prod_option]
    dsimp only [callProb]
    rw [integral_const_mul]
    congr 1
    rw [show (fun ϱ => ∏ c : Fin (P.cs + 1), ∏ r : Fin P.rs,
            coin (∫ x, O.pr x ∂P.queryLaw c.val fun j => ϱ (c, r, j)) (β (some c, r))) =
          fun ϱ => ∏ t : Fin (P.cs + 1) × Fin P.rs,
            coin (∫ x, O.pr x ∂P.queryLaw t.1.val (eCurry ϱ t)) (β (some t.1, t.2)) from
        funext fun ϱ => (Fintype.prod_prod_type fun t : Fin (P.cs + 1) × Fin P.rs =>
          coin (∫ x, O.pr x ∂P.queryLaw t.1.val (eCurry ϱ t)) (β (some t.1, t.2))).symm,
      hcurry.integral_comp' (g := fun L => ∏ t : Fin (P.cs + 1) × Fin P.rs,
        coin (∫ x, O.pr x ∂P.queryLaw t.1.val (L t)) (β (some t.1, t.2))),
      integral_fintype_prod_eq_prod
        (f := fun (t : Fin (P.cs + 1) × Fin P.rs) (l : Fin P.m → HybridSample P.k P.n P.q) =>
          coin (∫ x, O.pr x ∂P.queryLaw t.1.val l) (β (some t.1, t.2))),
      Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun r _ =>
      hcoin_int c (β (some c, r))
  · rfl

/-- Total variation Lipschitz bound for the distinguisher acceptance probability
(Paper 4, equation (3.2), first assertion). -/
theorem abs_acceptProb_sub_le (O : StatelessOracle P.Query)
    {R R' : Measure (HybridSample P.k P.n P.q)}
    [IsProbabilityMeasure R] [IsProbabilityMeasure R'] :
    |P.acceptProb O R - P.acceptProb O R'| ≤ P.ms * (tvDist R R' / 2) := by
  calc |P.acceptProb O R - P.acceptProb O R'|
      ≤ tvDist (Measure.pi fun _ : P.Place => R) (Measure.pi fun _ : P.Place => R') / 2 :=
        (abs_integral_sub_le_tvDist_div_two _ _ (P.measurable_distinguishProb O)
          (P.distinguishProb_mem_Icc O)).trans_eq (by ring)
    _ ≤ (∑ _ : P.Place, tvDist R R') / 2 :=
        div_le_div_of_nonneg_right (tvDist_pi_le _ _) zero_le_two
    _ = P.ms * (tvDist R R' / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul, ms, Nat.cast_mul, mul_div_assoc, mul_assoc]

/-- The distinguisher's acceptance probability is invariant under `actSample · E` for any element
`E ∈ BlockUnitri P.k P.n P.q` (Paper 4, Section 3.2). -/
theorem acceptProb_map_actSample (O : StatelessOracle P.Query)
    (R : Measure (HybridSample P.k P.n P.q)) [IsProbabilityMeasure R]
    {E : Matrix ((Fin P.k × Fin P.n) ⊕ Unit) ((Fin P.k × Fin P.n) ⊕ Unit) (ZMod P.q)}
    (hE : E ∈ BlockUnitri P.k P.n P.q) :
    P.acceptProb O (R.map (actSample · E)) = P.acceptProb O R := by
  have hact : Measurable (actSample · E) :=
    measurable_actSample.comp (measurable_id.prodMk measurable_const)
  have hsame : P.queries (R.map (actSample · E)) = P.queries R := funext fun
    | none => rfl
    | some c => by
        rw [queries, queries, addGaussianNoise_map_actSample,
          ← Measure.pi_map_pi fun _ => hact.aemeasurable, rerand_map_actSample _ hE]
  rw [P.acceptProb_eq_pmf O (R.map (actSample · E)), P.acceptProb_eq_pmf O R, hsame]

/-! ### Lemma 3.6 -/

private theorem pr_le_one_eighth_of_deviates {μ : Option (Fin (P.cs + 1)) → ℝ}
    (hμ : ∀ c, μ c ∈ Set.Icc (0 : ℝ) 1) {A : Set (P.Call → Bool)}
    (hA : ∀ β, (∀ c, |P.frac β c - μ c| < 1 / (8 * P.p : ℝ)) → β ∉ A) :
    ((Cslib.Probability.PMF.pi fun t : P.Call =>
      Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one (μ t.1))).toOuterMeasure
        A).toReal ≤ 1 / 8 := by
  let q (c : Option (Fin (P.cs + 1))) : PMF Bool :=
    Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one (μ c))
  let p : PMF (P.Call → Bool) := Cslib.Probability.PMF.pi fun t : P.Call => q t.1
  let B : Set (Option (Fin (P.cs + 1)) → Fin P.rs → Bool) :=
    {ω | ∃ c, 1 / (8 * P.p : ℝ) ≤
      |(∑ r : Fin P.rs, if ω c r = true then (1 : ℝ) else 0) / P.rs - (q c true).toReal|}
  have hsub : A ⊆ Function.curry ⁻¹' B := fun β hβ => by_contra fun hnot =>
    hA β (fun c => lt_of_not_ge fun h => hnot ⟨c, by
      have hf : (∑ r : Fin P.rs, if β (c, r) = true then (1 : ℝ) else 0) / (P.rs : ℝ) =
          P.frac β c := by simp [frac, Finset.sum_boole]
      have hq : (q c true).toReal = μ c := by
        simpa only [↓reduceIte] using coin_projIcc_toReal_of_mem (hμ c) true
      change 1 / (8 * P.p : ℝ) ≤
        |(∑ r : Fin P.rs, if β (c, r) = true then (1 : ℝ) else 0) / (P.rs : ℝ) - (q c true).toReal|
      rwa [hf, hq]⟩) hβ
  have hhoeff := Cslib.Probability.PMF.pi_iid_freq_hoeffding_union P.rs_pos q (fun _ => true)
    (show (0 : ℝ) ≤ 1 / (8 * P.p) by positivity)
  rw [← Cslib.Probability.PMF.pi_map_curry fun t : P.Call => q t.1,
    PMF.toOuterMeasure_map_apply] at hhoeff
  refine ((Cslib.Probability.PMF.toOuterMeasure_toReal_mono p hsub).trans hhoeff).trans ?_
  let N := Nat.clog 2 (16 * (P.cs + 2))
  have hp : (P.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.one_le_p; omega)
  have hval : -2 * (P.rs : ℝ) * (1 / (8 * P.p : ℝ)) ^ 2 = -(N : ℝ) := by
    simp only [rs, N, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    field_simp
    ring
  have hclog : (16 * (P.cs + 2) : ℝ) ≤ Real.exp (N : ℝ) :=
    (by exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) (16 * (P.cs + 2)) :
        _ ≤ (2 : ℝ) ^ N).trans (Real.two_pow_le_exp N)
  rw [hval, Real.exp_neg, Fintype.card_option, Fintype.card_fin, Nat.cast_add, Nat.cast_add,
    Nat.cast_one, show (P.cs : ℝ) + 1 + 1 = P.cs + 2 by ring, ← div_eq_mul_inv]
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hclog).trans_eq <| by
    have : (P.cs : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring

private theorem exists_noise_window {Ω w : ℝ} (hw : 0 < w) (h0 : 0 ≤ Ω) (h : Ω ≤ w ^ 2) :
    ∃ c : Fin (P.cs + 1),
      w ^ 2 * (1 - 1 / P.cs) < Ω + (w * √(c.val / P.cs)) ^ 2 ∧
      Ω + (w * √(c.val / P.cs)) ^ 2 ≤ w ^ 2 := by
  have hcs_pos : (0 : ℝ) < P.cs := Nat.cast_pos.2 P.one_le_cs
  have hstep : 0 < w ^ 2 / P.cs := div_pos (sq_pos_of_pos hw) hcs_pos
  let c : ℕ := ⌊(w ^ 2 - Ω) / (w ^ 2 / P.cs)⌋₊
  have hc_le : c ≤ P.cs := Nat.floor_le_of_le <|
    (div_le_iff₀ hstep).2 (by rw [mul_div_cancel₀ _ hcs_pos.ne']; linarith)
  refine ⟨⟨c, Nat.lt_succ_of_le hc_le⟩, ?_⟩
  have h1 := (le_div_iff₀ hstep).1 (Nat.floor_le (div_nonneg (sub_nonneg.2 h) hstep.le))
  have h2 := (div_lt_iff₀ hstep).1 (Nat.lt_floor_add_one ((w ^ 2 - Ω) / (w ^ 2 / P.cs)))
  rw [mul_pow, sq_sqrt (by positivity), mul_sub, mul_one_div, mul_div_left_comm]
  dsimp only [c]
  constructor <;> linarith

private theorem tvDist_lwe_window {Ω' w : ℝ} (hw : 0 < w)
    (hlo : w ^ 2 * (1 - 1 / P.cs) < Ω') (hhi : Ω' ≤ w ^ 2) :
    tvDist (roundedLWE (Fin P.k × Fin P.n) P.m P.q √Ω')
        (roundedLWE (Fin P.k × Fin P.n) P.m P.q w) / 2 ≤ 1 / (4 * P.p) := by
  have hbase : 0 ≤ 1 - 1 / (P.cs : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 P.one_le_cs) (by positivity))
  have hsqrt : 1 - 1 / (P.cs : ℝ) ≤ √Ω' / w :=
    (show 1 - 1 / (P.cs : ℝ) ≤ √(1 - 1 / (P.cs : ℝ)) from Real.le_sqrt_of_sq_le
      (by nlinarith [sub_le_self (1 : ℝ) (by positivity : 0 ≤ 1 / (P.cs : ℝ))])).trans <|
      (le_div_iff₀ hw).2 <| by
        rw [← sqrt_sq hw.le, ← sqrt_mul hbase, mul_comm]
        exact sqrt_le_sqrt hlo.le
  calc tvDist (roundedLWE (Fin P.k × Fin P.n) P.m P.q √Ω')
        (roundedLWE (Fin P.k × Fin P.n) P.m P.q w) / 2
      ≤ P.m * (1 - √Ω' / w) := tvDist_roundedLWE_le hw (sqrt_nonneg Ω') (sqrt_le_iff.2 ⟨hw.le, hhi⟩)
    _ ≤ P.m * (1 - (1 - 1 / (P.cs : ℝ))) := by gcongr
    _ = 1 / (4 * P.p) := by
        have hm : (P.m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.one_le_m; omega)
        have hp : (P.p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := P.one_le_p; omega)
        simp only [cs, Nat.cast_mul, Nat.cast_ofNat]
        field_simp
        ring

/-- Soundness of the unknown-noise-rate distinguisher on the uniform distribution `ℛ_{k+1}`:
it accepts with probability at most `1 / 8` (Paper 4, Lemma 3.6, first assertion). -/
theorem acceptProb_uniformSample_le (O : StatelessOracle P.Query) :
    P.acceptProb O (uniformSample P.k P.n P.q) ≤ 1 / 8 := by
  have hsame (c : Fin (P.cs + 1)) :
      P.queries (uniformSample P.k P.n P.q) (some c) =
        P.queries (uniformSample P.k P.n P.q) none := by
    rw [queries, addGaussianNoise_uniformSample, map_roundSample_rerand_uniformSample, queries]
  rw [P.acceptProb_eq_pmf O (uniformSample P.k P.n P.q)]
  refine P.pr_le_one_eighth_of_deviates (fun _ => P.integral_pr_mem O _) fun β hnear ⟨c, hfar⟩ => ?_
  have hp_pos : (0 : ℝ) < P.p := Nat.cast_pos.2 P.one_le_p
  have h1 := hsame c ▸ hnear (some c)
  have h2 := (abs_sub_comm _ _).trans_lt (hnear none)
  linarith [abs_sub_le (P.frac β (some c)) (∫ x, O.pr x ∂P.queries (uniformSample P.k P.n P.q) none)
      (P.frac β none),
    show 1 / (8 * P.p : ℝ) + 1 / (8 * P.p : ℝ) ≤ 1 / (2 * P.p : ℝ) by
      rw [show (1 : ℝ) / (8 * P.p) + 1 / (8 * P.p) = 1 / (4 * P.p) by ring]
      gcongr; norm_num]

/-- Completeness of the unknown-noise-rate distinguisher on `topHybrid k n q Ω` for any bounded
unknown squared width `0 ≤ Ω ≤ (α q)²`: whenever the oracle has advantage at least `1 / p`, the
distinguisher accepts with probability at least `7 / 8` (Paper 4, Lemma 3.6, second assertion). -/
theorem le_acceptProb_topHybrid {O : StatelessOracle P.Query}
    (hO : 1 / (P.p : ℝ) ≤ O.advantage (P.α * P.q))
    {Ω : ℝ} (h0 : 0 ≤ Ω) (hΩ : Ω ≤ (P.α * P.q) ^ 2) :
    7 / 8 ≤ P.acceptProb O (topHybrid P.k P.n P.q Ω) := by
  have hw : 0 < P.α * P.q := mul_pos P.α_pos (Nat.cast_pos.2 (NeZero.pos P.q))
  obtain ⟨c, hlo, hhi⟩ := P.exists_noise_window hw h0 hΩ
  let μ (i : Option (Fin (P.cs + 1))) : ℝ := ∫ x, O.pr x ∂P.queries (topHybrid P.k P.n P.q Ω) i
  have hq_some : P.queries (topHybrid P.k P.n P.q Ω) (some c) =
      roundedLWE (Fin P.k × Fin P.n) P.m P.q √(Ω + (P.α * P.q * √(c.val / P.cs)) ^ 2) := by
    rw [queries, addGaussianNoise_topHybrid h0, map_roundSample_rerand_topHybrid]
  have hnear_tv : |∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q (P.α * P.q) - μ (some c)| ≤
      1 / (4 * P.p : ℝ) := by
    rw [show μ (some c) = _ from congrArg (∫ x, O.pr x ∂·) hq_some, abs_sub_comm]
    exact ((abs_integral_sub_le_tvDist_div_two _ _ .of_discrete fun x =>
      ⟨O.nonneg x, O.le_one x⟩).trans_eq (by ring)).trans (P.tvDist_lwe_window hw hlo hhi)
  have hdiff : 3 / (4 * P.p : ℝ) ≤ |μ (some c) - μ none| := by
    have htri := abs_sub_le (∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q (P.α * P.q))
      (μ (some c)) (μ none)
    have hadv : 1 / (P.p : ℝ) ≤
        |∫ x, O.pr x ∂roundedLWE (Fin P.k × Fin P.n) P.m P.q (P.α * P.q) - μ none| := hO
    linarith [show (3 : ℝ) / (4 * P.p) = 1 / P.p - 1 / (4 * P.p) by ring]
  let p : PMF (P.Call → Bool) := Cslib.Probability.PMF.pi fun t : P.Call =>
    Cslib.Probability.PMF.coin (Set.projIcc (0 : ℝ) 1 zero_le_one (μ t.1))
  have hbad : (p.toOuterMeasure {β | P.Accepts β}ᶜ).toReal ≤ 1 / 8 :=
    P.pr_le_one_eighth_of_deviates (fun _ => P.integral_pr_mem O _) fun β hnear hrej =>
      hrej ⟨c, by
        linarith [abs_sub_le (μ (some c)) (P.frac β (some c)) (μ none),
          abs_sub_le (P.frac β (some c)) (P.frac β none) (μ none),
          abs_sub_comm (μ (some c)) (P.frac β (some c)) ▸ hnear (some c), hnear none,
          show (1 : ℝ) / (2 * P.p) = 3 / (4 * P.p) - 1 / (8 * P.p) - 1 / (8 * P.p) by ring]⟩
  rw [P.acceptProb_eq_pmf O (topHybrid P.k P.n P.q Ω)]
  linarith [Cslib.Probability.PMF.toOuterMeasure_toReal_add_compl p {β | P.Accepts β}]

end DistinguisherParams

/-! ### Concrete non-vacuity checks -/

section ConcreteExamples

private noncomputable def sampleParams : DistinguisherParams where
  k := 1
  m := 1
  p := 1
  n := 2
  q := 5
  α := 1 / 10
  one_le_k := le_rfl
  one_le_m := le_rfl
  one_le_p := le_rfl
  one_le_n := by decide
  two_le_q := by decide
  α_pos := by norm_num

private example : sampleParams.cs = 4 ∧ sampleParams.rs = 224 ∧ sampleParams.ms = 1120 := by
  decide

private example :
    addGaussianNoise (k := 1) (n := 2) (q := 5) 2 (topHybrid 1 2 5 1) = topHybrid 1 2 5 5 := by
  simpa only [show (1 : ℝ) + 2 ^ 2 = 5 by norm_num] using
    addGaussianNoise_topHybrid (k := 1) (n := 2) (q := 5) (Ω := 1) zero_le_one 2

private example :
    tvDist (roundedLWE (Fin 2) 2 5 (3 / 4)) (roundedLWE (Fin 2) 2 5 1) / 2 ≤ 1 / 2 := by
  simpa only [Nat.cast_ofNat, show (2 : ℝ) * (1 - 3 / 4 / 1) = 1 / 2 by norm_num] using
    tvDist_roundedLWE_le (ι := Fin 2) (m := 2) (q := 5) (w := 1) (w' := 3 / 4)
      zero_lt_one (by norm_num) (by norm_num)

end ConcreteExamples

end Cslib.Crypto.LWE.AdaptiveHybrids
