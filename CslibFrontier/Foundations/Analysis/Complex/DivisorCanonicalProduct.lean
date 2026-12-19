/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.CanonicalProduct
public import Mathlib.Analysis.Meromorphic.Divisor

import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn

/-!
# Divisor-indexed canonical products

This file constructs the Weierstrass canonical product attached to the nonzero divisor of a
function `f : ℂ → ℂ` on a domain `U : Set ℂ`, together with supporting finiteness and
countability properties of `MeromorphicOn.divisor`.

In [Hadamard1893] §1 eq. (1) (p. 171) and Part II §28 eq. (35) (pp. 202–204), given an entire
function `F` whose nonzero roots `x_p` (counted with multiplicity) satisfy `∑ |x_p|^{-(E+1)} < ∞`,
one forms the canonical product `Φ(x) = ∏ (1 - x / x_p) exp (Q_E(x / x_p))` of genus `E`. This
module and `CslibFrontier.Foundations.Analysis.Complex.DivisorQuotient` supply the
divisor-indexed canonical product, its convergence, holomorphy, logarithmic-derivative series,
fiber–complement splitting, removable-singularity quotient, and exact zero-multiplicity matching;
constructing the zero-free quotient `F / (z ^ ord₀ * Φ)` and assembling full finite-order Hadamard
factorization remain in separate downstream modules.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorSupport`,
`PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorHolomorphic`,
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorIndex`,
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence`, and the core divisor-order
lemma of `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber`).

## Main definitions

* `Cslib.ForMathlib.Complex.DivisorZeroIndex₀`: nonzero points `z ≠ 0` paired with multiplicity
  indices `0 ≤ idx < (MeromorphicOn.divisor f U z).toNat` (replacing the upstream nested sigma
  subtype `divisorZeroIndex₀` with a flat `structure`).
* `Cslib.ForMathlib.Complex.divisorCanonicalProduct`: the canonical product
  `∏' p : DivisorZeroIndex₀ f U, weierstrassFactor m (z / p.val)`.

## Main results

* `Cslib.ForMathlib.Complex.divisor_support_inter_compact_finite`: a compact subset of `U` meets
  `(MeromorphicOn.divisor f U).support` in finitely many points.
* `Cslib.ForMathlib.Complex.DivisorZeroIndex₀.finite_norm_le`: finitely many nonzero divisor
  indices lie in any closed ball contained in `U`.
* `Cslib.ForMathlib.Complex.hasProdLocallyUniformlyOn_divisorCanonicalProduct`: locally uniform
  convergence on `ℂ` under `Summable (fun p => ‖p.val‖⁻¹ ^ (m + 1))`.
* `Cslib.ForMathlib.Complex.differentiable_divisorCanonicalProduct`: `divisorCanonicalProduct` is
  entire under inverse-power summability.
* `Cslib.ForMathlib.Complex.divisorCanonicalProduct_eq_zero_iff`: `divisorCanonicalProduct`
  vanishes at `z` if and only if some nonzero divisor index lies over `z`.
* `Cslib.ForMathlib.Complex.logDeriv_divisorCanonicalProduct_eq_tsum`: logarithmic-derivative
  series for any genus `m : ℕ` away from the indexed zeros (with genus-one specialization
  `Cslib.ForMathlib.Complex.logDeriv_divisorCanonicalProduct_one_eq_tsum`).

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Filter Set Topology

namespace Cslib.ForMathlib.Complex

/-! ## Support and order helpers for meromorphic divisors -/

/-- A compact subset `K ⊆ U` meets the support of `MeromorphicOn.divisor f U` in finitely many
points. -/
theorem divisor_support_inter_compact_finite {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : 𝕜 → E) {U K : Set 𝕜} (hK : IsCompact K) (hKU : K ⊆ U) :
    (K ∩ (MeromorphicOn.divisor f U).support).Finite := by
  refine ((MeromorphicOn.divisor f U).restrict hKU).finiteSupport hK |>.subset fun x hx => ?_
  rw [Function.mem_support, Function.locallyFinsuppWithin.restrict_eqOn _ hKU hx.1]
  exact hx.2

/-- In a hereditarily Lindelöf space, the support of `MeromorphicOn.divisor f U` is countable. -/
theorem divisor_support_countable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [HereditarilyLindelofSpace 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (f : 𝕜 → E) (U : Set 𝕜) :
    (MeromorphicOn.divisor f U).support.Countable :=
  (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    (MeromorphicOn.divisor f U).discreteSupport

/-- On an analytic domain, `MeromorphicOn.divisor f U z` agrees with `(analyticOrderNatAt f z : ℤ)`
(note that both evaluate to `0` where `f` is locally identically zero). -/
theorem divisor_eq_analyticOrderNatAt {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : 𝕜 → E} {U : Set 𝕜} (hf : AnalyticOnNhd 𝕜 f U) {z : 𝕜} (hz : z ∈ U) :
    MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, analyticOrderNatAt]
  cases analyticOrderAt f z <;> simp

/-! ## Nonzero divisor-zero index -/

/-- A nonzero point of `ℂ` together with a multiplicity index strictly below
`(MeromorphicOn.divisor f U val).toNat`. Zeros at the origin are excluded because they are
factored out separately as `z ^ analyticOrderNatAt f 0`. -/
@[ext]
structure DivisorZeroIndex₀ (f : ℂ → ℂ) (U : Set ℂ) : Type where
  /-- The underlying nonzero point in `ℂ`. -/
  val : ℂ
  /-- Proof that the indexed point is nonzero. -/
  ne_zero : val ≠ 0
  /-- Multiplicity counter ranging over `0, …, (MeromorphicOn.divisor f U val).toNat - 1`. -/
  idx : ℕ
  /-- Upper bound matching the positive divisor multiplicity at `val`. -/
  idx_lt : idx < (MeromorphicOn.divisor f U val).toNat

namespace DivisorZeroIndex₀

variable {f : ℂ → ℂ} {U : Set ℂ}

/-- The underlying point of a `DivisorZeroIndex₀` has strictly positive divisor multiplicity. -/
theorem divisor_pos (p : DivisorZeroIndex₀ f U) : 0 < MeromorphicOn.divisor f U p.val := by
  have := p.idx_lt
  omega

/-- The underlying point of a `DivisorZeroIndex₀` has nonzero divisor value. -/
@[simp]
theorem divisor_ne_zero (p : DivisorZeroIndex₀ f U) : MeromorphicOn.divisor f U p.val ≠ 0 :=
  p.divisor_pos.ne'

/-- The underlying point of a `DivisorZeroIndex₀` lies in the divisor support. -/
theorem val_mem_support (p : DivisorZeroIndex₀ f U) :
    p.val ∈ (MeromorphicOn.divisor f U).support :=
  p.divisor_ne_zero

/-- Only finitely many indices in `DivisorZeroIndex₀ f U` have norm at most `B` whenever
`Metric.closedBall 0 B ⊆ U`. -/
theorem finite_norm_le (f : ℂ → ℂ) {U : Set ℂ} {B : ℝ} (hBU : Metric.closedBall (0 : ℂ) B ⊆ U) :
    ({p : DivisorZeroIndex₀ f U | ‖p.val‖ ≤ B}).Finite := by
  let pts : Set ℂ := Metric.closedBall (0 : ℂ) B ∩ (MeromorphicOn.divisor f U).support
  have hpts : pts.Finite := divisor_support_inter_compact_finite f (isCompact_closedBall 0 B) hBU
  have : Fintype pts := hpts.fintype
  let embed : {p : DivisorZeroIndex₀ f U // ‖p.val‖ ≤ B} →
      Σ z : pts, Fin (MeromorphicOn.divisor f U z.val).toNat := fun p =>
    ⟨⟨p.val.val, mem_closedBall_zero_iff.mpr p.property, p.val.val_mem_support⟩,
      ⟨p.val.idx, p.val.idx_lt⟩⟩
  have hfin : Finite {p : DivisorZeroIndex₀ f U // ‖p.val‖ ≤ B} := by
    refine Finite.of_injective embed fun p q hpq => ?_
    exact Subtype.ext (DivisorZeroIndex₀.ext
      (congrArg (fun x => x.fst.val) hpq) (congrArg (fun x => x.snd.val) hpq))
  exact Set.toFinite _

/-- The index type `DivisorZeroIndex₀ f U` is countable. -/
theorem countable (f : ℂ → ℂ) (U : Set ℂ) : Countable (DivisorZeroIndex₀ f U) := by
  have : Countable (MeromorphicOn.divisor f U).support := divisor_support_countable f U
  let embed : DivisorZeroIndex₀ f U → (MeromorphicOn.divisor f U).support × ℕ :=
    fun p => (⟨p.val, p.val_mem_support⟩, p.idx)
  refine Function.Injective.countable (f := embed) fun p q hpq => ?_
  exact DivisorZeroIndex₀.ext (congrArg (fun x => x.1.val) hpq) (congrArg Prod.snd hpq)

end DivisorZeroIndex₀

/-! ## Generic convergence and nonvanishing helpers along `cofinite` -/

/-- If `∑ ‖a i‖⁻¹ ^ (m + 1)` converges and `a i ≠ 0` everywhere, then `‖a i‖ → ∞` along
`Filter.cofinite`. -/
theorem tendsto_norm_cofinite_of_summable_inv_pow {ι : Type*} {m : ℕ} {a : ι → ℂ}
    (h_sum : Summable (fun i => ‖a i‖⁻¹ ^ (m + 1))) (ha : ∀ i, a i ≠ 0) :
    Filter.Tendsto (fun i => ‖a i‖) Filter.cofinite Filter.atTop := by
  rw [Filter.tendsto_atTop]
  intro C
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  filter_upwards [h_sum.tendsto_cofinite_zero.eventually
    (eventually_lt_nhds (pow_pos (inv_pos.mpr hM) (m + 1)))] with i hi
  have hinv : ‖a i‖⁻¹ < M⁻¹ := lt_of_pow_lt_pow_left₀ (m + 1) (inv_nonneg.mpr hM.le) hi
  exact (le_max_left C 1).trans ((inv_lt_inv₀ (norm_pos_iff.mpr (ha i)) hM).1 hinv).le

/-- Uniform convergence on a compact set `K` of a product `∏' i, g i z` whose factors are
continuous on `K` and eventually equal `weierstrassFactor m (z / a i)` along `cofinite`. -/
theorem hasProdUniformlyOn_weierstrassFactor_of_eventually_eq {ι : Type*} {m : ℕ} {a : ι → ℂ}
    {g : ι → ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (h_sum : Summable (fun i => ‖a i‖⁻¹ ^ (m + 1))) (ha : ∀ i, a i ≠ 0)
    (hcts : ∀ i, ContinuousOn (g i) K)
    (heq : ∀ᶠ i in Filter.cofinite, ∀ z ∈ K, g i z = weierstrassFactor m (z / a i)) :
    HasProdUniformlyOn g (fun z => ∏' i, g i z) K := by
  obtain ⟨R0, hR0⟩ := (hK.image continuous_norm).bddAbove
  let R : ℝ := max R0 0
  have hnormK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz => (hR0 ⟨z, hz, rfl⟩).trans (le_max_left _ _)
  let u : ι → ℝ := fun i => 2 * R ^ (m + 1) / ‖a i‖ ^ (m + 1)
  have hu : Summable u := by
    simpa [u, div_eq_mul_inv, inv_pow, mul_assoc] using h_sum.mul_left (2 * R ^ (m + 1))
  have hbig := (Filter.tendsto_atTop.1
    (tendsto_norm_cofinite_of_summable_inv_pow h_sum ha)) (2 * R)
  have hbound : ∀ᶠ i in Filter.cofinite, ∀ z ∈ K, ‖g i z - 1‖ ≤ u i := by
    filter_upwards [heq, hbig] with i hgi hi z hz
    rw [hgi z hz]
    refine (norm_weierstrassFactor_div_sub_one_le_pow_div m (by linarith [hnormK z hz])).trans ?_
    dsimp only [u]
    gcongr
    exact hnormK z hz
  have hcts' : ∀ i, ContinuousOn (fun z => g i z - 1) K :=
    fun i => (hcts i).sub continuousOn_const
  simpa using hu.hasProdUniformlyOn_one_add (f := fun i z => g i z - 1) hK hbound hcts'

/-- Pointwise nonvanishing of `∏' i, g i` when every factor is nonzero and `g i` eventually equals
`weierstrassFactor m (z / a i)` along `cofinite`. -/
theorem tprod_ne_zero_of_eventually_eq_weierstrassFactor {ι : Type*} {m : ℕ} {a g : ι → ℂ}
    (h_sum : Summable (fun i => ‖a i‖⁻¹ ^ (m + 1))) (ha : ∀ i, a i ≠ 0) (z : ℂ)
    (hg : ∀ i, g i ≠ 0)
    (heq : ∀ᶠ i in Filter.cofinite, g i = weierstrassFactor m (z / a i)) :
    (∏' i, g i) ≠ 0 := by
  let u : ι → ℝ := fun i => 2 * ‖z‖ ^ (m + 1) / ‖a i‖ ^ (m + 1)
  have hu : Summable u := by
    simpa [u, div_eq_mul_inv, inv_pow, mul_assoc] using h_sum.mul_left (2 * ‖z‖ ^ (m + 1))
  have hbig := (Filter.tendsto_atTop.1
    (tendsto_norm_cofinite_of_summable_inv_pow h_sum ha)) (2 * ‖z‖)
  have hsn : Summable (fun i => ‖g i - 1‖) := by
    refine hu.of_norm_bounded_eventually ?_
    filter_upwards [heq, hbig] with i hgi hi
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), hgi]
    exact norm_weierstrassFactor_div_sub_one_le_pow_div m (by linarith)
  simpa using tprod_one_add_ne_zero_of_summable (f := fun i => g i - 1) (by simpa using hg) hsn

/-! ## The divisor-indexed canonical product -/

/-- The canonical product `∏' p : DivisorZeroIndex₀ f U, E_m(z / p.val)` of genus `m` attached to
the nonzero divisor of `f` on `U` ([Hadamard1893] Part II §28 eq. (35), pp. 203–204). -/
def divisorCanonicalProduct (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) : ℂ :=
  ∏' p : DivisorZeroIndex₀ f U, weierstrassFactor m (z / p.val)

/-- Defining infinite-product formula for `divisorCanonicalProduct`. -/
theorem divisorCanonicalProduct_def (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) (z : ℂ) :
    divisorCanonicalProduct m f U z =
      ∏' p : DivisorZeroIndex₀ f U, weierstrassFactor m (z / p.val) := by
  unfold divisorCanonicalProduct
  rfl

/-- At `z = 0`, every divisor-indexed canonical product evaluates to `1`. -/
@[simp]
theorem divisorCanonicalProduct_zero (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ) :
    divisorCanonicalProduct m f U 0 = 1 := by
  simp [divisorCanonicalProduct]

/-- Reindex a divisor-indexed canonical product along an equivalence. -/
theorem divisorCanonicalProduct_eq_tprod_of_equiv {ι : Type*} (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ)
    (e : ι ≃ DivisorZeroIndex₀ f U) (z : ℂ) :
    divisorCanonicalProduct m f U z =
      ∏' i : ι, weierstrassFactor m (z / (e i).val) := by
  rw [divisorCanonicalProduct_def]
  exact (e.tprod_eq fun p => weierstrassFactor m (z / p.val)).symm

/-- Reindex a divisor-indexed canonical product as `canonicalProduct` along a `ℕ`-enumeration. -/
theorem divisorCanonicalProduct_eq_canonicalProduct_of_equiv (m : ℕ) (f : ℂ → ℂ) (U : Set ℂ)
    (e : ℕ ≃ DivisorZeroIndex₀ f U) (z : ℂ) :
    divisorCanonicalProduct m f U z = canonicalProduct m (fun n => (e n).val) z := by
  rw [canonicalProduct_def]
  exact divisorCanonicalProduct_eq_tprod_of_equiv m f U e z

/-- The divisor-indexed canonical product vanishes at each indexed point `p.val`. -/
theorem divisorCanonicalProduct_apply_eq_zero (m : ℕ) {f : ℂ → ℂ} {U : Set ℂ}
    (p : DivisorZeroIndex₀ f U) :
    divisorCanonicalProduct m f U p.val = 0 := by
  rw [divisorCanonicalProduct_def]
  exact tprod_of_exists_eq_zero ⟨p, by simp [p.ne_zero]⟩

/-- Uniform convergence on compact sets of `divisorCanonicalProduct` under inverse-power
summability of the nonzero divisor indices. -/
theorem hasProdUniformlyOn_divisorCanonicalProduct {m : ℕ} {f : ℂ → ℂ} {U K : Set ℂ}
    (hK : IsCompact K) (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) :
    HasProdUniformlyOn (fun (p : DivisorZeroIndex₀ f U) z => weierstrassFactor m (z / p.val))
      (divisorCanonicalProduct m f U) K := by
  rw [funext (divisorCanonicalProduct_def m f U)]
  exact hasProdUniformlyOn_weierstrassFactor_of_eventually_eq hK h_sum (fun p => p.ne_zero)
    (fun p => ((differentiable_weierstrassFactor m).comp
      (differentiable_id.div_const p.val)).continuous.continuousOn)
    (Eventually.of_forall fun _ _ _ => rfl)

/-- Locally uniform convergence on `ℂ` of `divisorCanonicalProduct` under inverse-power
summability of the nonzero divisor indices. -/
theorem hasProdLocallyUniformlyOn_divisorCanonicalProduct {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) :
    HasProdLocallyUniformlyOn (fun (p : DivisorZeroIndex₀ f U) z => weierstrassFactor m (z / p.val))
      (divisorCanonicalProduct m f U) Set.univ :=
  hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun _ _ hK =>
    hasProdUniformlyOn_divisorCanonicalProduct hK h_sum

/-- The divisor-indexed canonical product is entire under inverse-power summability. -/
@[fun_prop]
theorem differentiable_divisorCanonicalProduct {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) :
    Differentiable ℂ (divisorCanonicalProduct m f U) := by
  have hloc := hasProdLocallyUniformlyOn_divisorCanonicalProduct h_sum
  refine differentiableOn_univ.mp <| hloc.differentiableOn ?_ isOpen_univ
  exact Eventually.of_forall fun _ => by fun_prop

/-- Under inverse-power summability, `divisorCanonicalProduct m f U z = 0` if and only if `z` is
the underlying point of some `DivisorZeroIndex₀ f U`. -/
theorem divisorCanonicalProduct_eq_zero_iff {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1))) {z : ℂ} :
    divisorCanonicalProduct m f U z = 0 ↔ ∃ p : DivisorZeroIndex₀ f U, p.val = z := by
  refine ⟨fun hz0 => ?_, fun ⟨p, hp⟩ => hp ▸ divisorCanonicalProduct_apply_eq_zero m p⟩
  by_contra hne
  push Not at hne
  rw [divisorCanonicalProduct_def] at hz0
  refine tprod_ne_zero_of_eventually_eq_weierstrassFactor h_sum (fun p => p.ne_zero) z
    (fun p => (weierstrassFactor_div_eq_zero_iff m p.ne_zero).not.2 (hne p).symm)
    (Eventually.of_forall fun _ => rfl) hz0

/-! ## Logarithmic derivative of the divisor-indexed canonical product -/

/-- Away from the indexed zeros, the genus-`m` logarithmic-derivative summands are summable under
`Summable (fun p => ‖p.val‖⁻¹ ^ (m + 1))`. -/
theorem summable_logDerivTerms_divisorZeroIndex₀ {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    (hz : ∀ p : DivisorZeroIndex₀ f U, z ≠ p.val) :
    Summable (fun p : DivisorZeroIndex₀ f U =>
      1 / (z - p.val) + ∑ k ∈ Finset.range m, z ^ k / p.val ^ (k + 1)) := by
  refine (h_sum.mul_left (2 * ‖z‖ ^ m)).of_norm_bounded_eventually ?_
  filter_upwards [(Filter.tendsto_atTop.1
    (tendsto_norm_cofinite_of_summable_inv_pow h_sum (fun p => p.ne_zero))) (2 * ‖z‖)] with p hp
  rw [one_div_sub_add_sum_eq m p.ne_zero (hz p), norm_div, norm_pow, norm_mul, norm_pow]
  have hsub : ‖p.val‖ / 2 ≤ ‖z - p.val‖ := by
    have htri := norm_sub_norm_le p.val z
    rw [norm_sub_rev] at htri
    linarith
  have hap : 0 < ‖p.val‖ := norm_pos_iff.mpr p.ne_zero
  calc ‖z‖ ^ m / (‖p.val‖ ^ m * ‖z - p.val‖)
      ≤ ‖z‖ ^ m / (‖p.val‖ ^ m * (‖p.val‖ / 2)) :=
        div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg z) m) (by positivity) (by gcongr)
    _ = 2 * ‖z‖ ^ m * ‖p.val‖⁻¹ ^ (m + 1) := by
        rw [pow_succ, inv_pow]
        field_simp [hap.ne']

/-- Away from the indexed zeros, the logarithmic derivative of `divisorCanonicalProduct m f U`
equals the sum of the factor logarithmic derivatives. -/
theorem logDeriv_divisorCanonicalProduct_eq_tsum {m : ℕ} {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (m + 1)))
    (hz : ∀ p : DivisorZeroIndex₀ f U, z ≠ p.val) :
    logDeriv (divisorCanonicalProduct m f U) z =
      ∑' p : DivisorZeroIndex₀ f U,
        (1 / (z - p.val) + ∑ k ∈ Finset.range m, z ^ k / p.val ^ (k + 1)) := by
  let Φ : DivisorZeroIndex₀ f U → ℂ → ℂ := fun p w => weierstrassFactor m (w / p.val)
  have hterm : ∀ p, logDeriv (Φ p) z =
      1 / (z - p.val) + ∑ k ∈ Finset.range m, z ^ k / p.val ^ (k + 1) :=
    fun p => logDeriv_weierstrassFactor_div m p.ne_zero (hz p)
  have hf : ∀ p, Φ p z ≠ 0 :=
    fun p => (weierstrassFactor_div_eq_zero_iff m p.ne_zero).not.2 (hz p)
  have hd : ∀ p, DifferentiableOn ℂ (Φ p) Set.univ := fun p => by fun_prop
  have hm : Summable fun p => logDeriv (Φ p) z :=
    (summable_logDerivTerms_divisorZeroIndex₀ h_sum hz).congr fun p => (hterm p).symm
  have htend : MultipliableLocallyUniformlyOn Φ Set.univ :=
    (hasProdLocallyUniformlyOn_divisorCanonicalProduct h_sum).multipliableLocallyUniformlyOn
  have hnez : (∏' p, Φ p z) ≠ 0 := by
    rw [← divisorCanonicalProduct_def]
    exact (divisorCanonicalProduct_eq_zero_iff h_sum).not.2 fun ⟨p, hp⟩ => hz p hp.symm
  rw [funext (divisorCanonicalProduct_def m f U),
    logDeriv_tprod_eq_tsum isOpen_univ (mem_univ z) hf hd hm htend hnez]
  exact tsum_congr hterm

/-- Genus-one specialization of `logDeriv_divisorCanonicalProduct_eq_tsum`. -/
theorem logDeriv_divisorCanonicalProduct_one_eq_tsum {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}
    (h_sum : Summable (fun p : DivisorZeroIndex₀ f U => ‖p.val‖⁻¹ ^ (2 : ℕ)))
    (hz : ∀ p : DivisorZeroIndex₀ f U, z ≠ p.val) :
    logDeriv (divisorCanonicalProduct 1 f U) z =
      ∑' p : DivisorZeroIndex₀ f U, (1 / (z - p.val) + 1 / p.val) := by
  simpa using logDeriv_divisorCanonicalProduct_eq_tsum h_sum hz

private example : IsEmpty (DivisorZeroIndex₀ (fun z : ℂ => z) Set.univ) := by
  refine ⟨fun p => ?_⟩
  have hdiv : MeromorphicOn.divisor (fun z : ℂ => z) Set.univ p.val = 0 := by
    simpa using MeromorphicOn.divisor_sub_const_of_ne (U := Set.univ) p.ne_zero
  exact p.divisor_ne_zero hdiv

private example : divisorCanonicalProduct 0 (fun z : ℂ => (z - 1) ^ 2) Set.univ 1 = 0 := by
  have hm : MeromorphicOn (fun z : ℂ => z - 1) Set.univ :=
    ((differentiable_id.sub_const 1).differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  have hdiv : MeromorphicOn.divisor (fun z : ℂ => (z - 1) ^ 2) Set.univ 1 = 2 := by
    have h1 := congrArg (fun d => d (1 : ℂ)) (MeromorphicOn.divisor_pow hm 2)
    simpa [Pi.pow_def, MeromorphicOn.divisor_sub_const_self (mem_univ (1 : ℂ))] using h1
  let p : DivisorZeroIndex₀ (fun z : ℂ => (z - 1) ^ 2) Set.univ :=
    ⟨1, one_ne_zero, 0, by simp [hdiv]⟩
  exact divisorCanonicalProduct_apply_eq_zero 0 p

end Cslib.ForMathlib.Complex
