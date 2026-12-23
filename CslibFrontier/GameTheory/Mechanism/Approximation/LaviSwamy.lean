/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.PMF.Variance
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Compactness.Compact
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import CslibFrontier.Probability.PMF.Simplex
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Lavi–Swamy LP-Based Randomized Truthful-in-Expectation Mechanisms

This module formalizes the convex-decomposition and randomized VCG framework of Lavi and Swamy
([LaviSwamy2011]; [CarrVempala2002]; [NisanRoughgardenTardosVazirani2007], Chapter 12, §12.3,
locators not verified against primary PDF).

Consider `ι` agents whose linear valuations over a finite coordinate space `κ` are vectors
`vᵢ : κ → ℝ`, a fractional feasible polytope `P : Set (κ → ℝ)`, and a finite nonempty set of
integral outcomes indexed by `Ω` via `embed : Ω → κ → ℝ`. The core structural result is the
**Carr–Vempala / Lavi–Swamy Decomposition Lemma**: if an `α`-integrality-gap verifier (`0 < α`)
ensures that for every real weight vector `w : κ → ℝ` some integral outcome `ω : Ω` satisfies
`w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)` (equivalently `(w ⬝ᵥ x) / α ≤ w ⬝ᵥ embed ω`), then `(1 / α) • x`
lies in the convex hull of `{embed ω | ω : Ω}`,
and hence is realized in expectation by a distribution `μ : PMF Ω`
(`exists_convex_decomposition_of_integralityGap`, proved algebraically via Farkas' lemma
`Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff`). Under downward closure of `embed`,
verifying the gap on nonnegative weights suffices for all real weights
(`integralityGap_of_nonneg_approx`).

Combining convex decomposition with a fractional VCG mechanism on `P` yields the **Lavi–Swamy
randomized mechanism**: on reported valuations `b`, it computes a fractional welfare maximizer
`x*(b) ∈ P`, decomposes `(1 / α) • x*(b)` into `μ(b) : PMF Ω`, samples `ω ∼ μ(b)`, and charges
either deterministic scaled fractional VCG payments `(1 / α) * p_VCG(b)` (`laviSwamyDet`) or
outcome-dependent payments proportional to realized value (`laviSwamyExPost`). Both achieve exact
truthfulness in expectation and expected welfare `(1 / α) * OPT_frac(b) ≥ (1 / α) * OPT_int(b)`;
the outcome-dependent variant is moreover ex-post individually rational and satisfies ex-post no
positive transfers on nonnegative valuations.

Running time (Ellipsoid separation via the integrality-gap verifier) and the `≤ |κ| + 1`
Carathéodory support-size bound are not formalized here; this module captures the structural LP
duality / convex-decomposition, incentive, ex-post IR/NPT, and approximation steps of §12.3.

## Main definitions

* `Cslib.GameTheory.Mechanism.LaviSwamy.RandomizedLinearMechanism`: randomized outcome rule
  `outcomeDist : (ι → κ → ℝ) → PMF Ω` with outcome-dependent payments `payment b ω i`.
* `Cslib.GameTheory.Mechanism.LaviSwamy.VerifiesIntegralityGap`: `0 < α` and every real linear
  objective on `P` is at most `α` times some integral outcome in `range embed`.
* `Cslib.GameTheory.Mechanism.LaviSwamy.IsFracWelfareMax`, `fracVcgPayment`: fractional welfare
  maximization and Clarke-pivot VCG payments on `P`.
* `Cslib.GameTheory.Mechanism.LaviSwamy.laviSwamyDet`, `laviSwamyExPost`: the deterministic-payment
  and ex-post-IR Lavi–Swamy randomized mechanisms.

## Main results

* `Cslib.GameTheory.Mechanism.LaviSwamy.exists_convex_decomposition_of_integralityGap`:
  structural/existential convex-decomposition step after the Carr–Vempala / Lavi–Swamy
  Decomposition Lemma (omitting polynomial-time Ellipsoid computation and the `≤ |κ| + 1`
  Carathéodory support-size bound): for `0 < α`, `(1 / α) • x` is a convex combination of `embed`
  (realized by a `PMF Ω`) whenever every real weight vector satisfies `w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)`
  for some `ω`.
* `Cslib.GameTheory.Mechanism.LaviSwamy.integralityGap_of_nonneg_approx`: downward-closed integral
  sets upgrade a nonnegative-weight `α`-approximation to an `α`-integrality-gap verifier for all
  real weights.
* `Cslib.GameTheory.Mechanism.LaviSwamy.laviSwamyDet_isTruthfulInExpectation`,
  `laviSwamyDet_expectedWelfare_eq`, `laviSwamyDet_approx_integral`: exact truthfulness in
  expectation and `α`-approximation for `laviSwamyDet`.
* `Cslib.GameTheory.Mechanism.LaviSwamy.laviSwamyExPost_isTruthfulInExpectationOn`,
  `laviSwamyExPost_isExPostIROn`, `laviSwamyExPost_isExPostNPTOn`,
  `laviSwamyExPost_expectedWelfare_eq`, `laviSwamyExPost_approx_integral`: exact truthfulness in
  expectation, ex-post IR, ex-post NPT, and `α`-approximation for `laviSwamyExPost`.
* `Cslib.GameTheory.Mechanism.LaviSwamy.exists_laviSwamyExPost_of_isCompact`: structural/existential
  instantiation of `laviSwamyExPost` (with its exact scaled fractional marginal and
  fractional-welfare identity, omitting polynomial-time Ellipsoid computation and the `≤ |κ| + 1`
  support-size bound) on any compact nonempty packing polytope `P`.

## References

* [R. D. Carr and S. Vempala, *Randomized Metarounding*][CarrVempala2002]
* [R. Lavi and C. Swamy, *Truthful and Near-Optimal Mechanism Design via Linear
  Programming*][LaviSwamy2011]
* [N. Nisan, T. Roughgarden, É. Tardos, and V. V. Vazirani (eds.),
  *Algorithmic Game Theory*, Chapter 12, §12.3][NisanRoughgardenTardosVazirani2007]
-/

public section

namespace Cslib.GameTheory.Mechanism.LaviSwamy

open Finset Matrix Cslib.Probability

/-! ### Finite `PMF` Expectations -/

section ExpectedVal

variable {Ω κ : Type*} [Fintype Ω]

/-- Expectation of a linear functional `ω ↦ v ⬝ᵥ embed ω` equals `v` dotted with the expected
vector `∑ ω, (p ω).toReal • embed ω`. -/
theorem expect_dotProduct [Fintype κ] (p : PMF Ω) (embed : Ω → κ → ℝ) (v : κ → ℝ) :
    PMF.expect p (fun ω => v ⬝ᵥ embed ω) =
      v ⬝ᵥ (∑ ω : Ω, (p ω).toReal • embed ω) := by
  sum_ring [PMF.expect, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end ExpectedVal

/-! ### Carr–Vempala / Lavi–Swamy Convex Decomposition Lemma -/

section Decomposition

variable {Ω κ : Type*} [Fintype Ω] [Fintype κ]

/-- A finite integral outcome set `embed : Ω → κ → ℝ` satisfies an **`α`-integrality gap** on
`P : Set (κ → ℝ)` if `0 < α` and every real linear objective `w : κ → ℝ` on every `x ∈ P` is at
most `α` times the best integral outcome value: `w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)` (equivalently
`(w ⬝ᵥ x) / α ≤ w ⬝ᵥ embed ω`, [LaviSwamy2011]; [NisanRoughgardenTardosVazirani2007], Chapter 12,
Definition 12.13, locator not verified against primary PDF). -/
@[expose] def VerifiesIntegralityGap (P : Set (κ → ℝ)) (embed : Ω → κ → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∀ (w : κ → ℝ) (x : κ → ℝ), x ∈ P → ∃ ω : Ω, w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)

/-- Structural/existential convex-decomposition step after the **Carr–Vempala / Lavi–Swamy
Decomposition Lemma** ([CarrVempala2002]; [LaviSwamy2011]; [NisanRoughgardenTardosVazirani2007],
Chapter 12, §12.3, Lemma 12.14, p. 312), falling short of the full algorithmic lemma by omitting
polynomial-time Ellipsoid separation/LP computation and the `≤ |κ| + 1` Carathéodory support-size
bound (which remain open): for `0 < α`, if every real weight vector `w : κ → ℝ` admits an integral
outcome `ω : Ω` with `w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)`, then `(1 / α) • x` is a convex combination of
`{embed ω | ω : Ω}`, realized by a probability mass function `p : PMF Ω`. -/
theorem exists_convex_decomposition_of_integralityGap (embed : Ω → κ → ℝ) {x : κ → ℝ} {α : ℝ}
    (hα : 0 < α) (hgap : ∀ w : κ → ℝ, ∃ ω : Ω, w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)) :
    ∃ p : PMF Ω, ∑ ω : Ω, (p ω).toReal • embed ω = (1 / α) • x := by
  let A : Matrix (κ ⊕ Unit) Ω ℝ := Sum.elim (fun k ω => embed ω k) (fun _ _ => 1)
  let b : κ ⊕ Unit → ℝ := Sum.elim ((1 / α) • x) (fun _ => 1)
  obtain ⟨μ, hμ_nonneg, hAμ⟩ : ∃ μ : Ω → ℝ, 0 ≤ μ ∧ A *ᵥ μ = b := by
    rw [Cslib.ForMathlib.Matrix.exists_nonneg_mulVec_eq_iff]
    intro y hy
    obtain ⟨ω₀, hω₀⟩ := hgap (fun k => -y (.inl k))
    have hω₀_ge : 0 ≤ ∑ k, y (.inl k) * embed ω₀ k + y (.inr ()) := by
      simpa only [Pi.zero_apply, vecMul, dotProduct, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton, PUnit.default_eq_unit, A, Sum.elim_inl, Sum.elim_inr, mul_one]
        using hy ω₀
    simp only [dotProduct, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
      PUnit.default_eq_unit, b, Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul,
      mul_one, one_div_mul_eq_div, ← mul_div_assoc, ← Finset.sum_div]
    simp only [dotProduct, neg_mul, Finset.sum_neg_distrib] at hω₀
    have hdiv : (∑ k, y (.inl k) * embed ω₀ k) ≤ (∑ k, y (.inl k) * x k) / α := by
      rw [le_div_iff₀ hα]
      linarith
    linarith
  have hsum : ∑ ω : Ω, μ ω = 1 := by
    simpa only [mulVec, dotProduct, A, b, Sum.elim_inr, one_mul] using congr_fun hAμ (.inr ())
  refine ⟨Cslib.Probability.PMF.ofRealWeights (w := μ) ⟨hμ_nonneg, hsum⟩, funext fun k => ?_⟩
  simpa only [mulVec, dotProduct, A, b, Sum.elim_inl, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Cslib.Probability.PMF.ofRealWeights_toReal, mul_comm _ (μ _)] using
    congr_fun hAμ (.inl k)

omit [Fintype Ω] in
/-- The scaled fractional point `(1 / α) • x` lies in `convexHull ℝ (Set.range embed)` whenever
`0 < α` and `x` satisfies the real-weight `α`-integrality-gap condition. -/
theorem scaled_mem_convexHull_of_integralityGap [Finite Ω] (embed : Ω → κ → ℝ) {x : κ → ℝ} {α : ℝ}
    (hα : 0 < α) (hgap : ∀ w : κ → ℝ, ∃ ω : Ω, w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)) :
    (1 / α) • x ∈ convexHull ℝ (Set.range embed) := by
  have := Fintype.ofFinite Ω
  obtain ⟨p, hp⟩ := exists_convex_decomposition_of_integralityGap embed hα hgap
  simpa only [Finset.centerMass, Cslib.Probability.PMF.sum_toReal, inv_one, one_smul, hp] using
    Finset.centerMass_mem_convexHull (s := Set.range embed) (t := Finset.univ)
      (w := fun ω : Ω => (p ω).toReal)
      (fun _ _ => ENNReal.toReal_nonneg)
      ((Cslib.Probability.PMF.sum_toReal p).symm ▸ zero_lt_one)
      (fun ω _ => Set.mem_range_self ω)

omit [Fintype Ω] in
/-- **Clamping negative weights** ([LaviSwamy2011]; [NisanRoughgardenTardosVazirani2007],
Chapter 12, Claim 12.19, locator not verified against primary PDF): when `0 < α`, every `x ∈ P`
is nonnegative, and `embed` is closed under zeroing arbitrary subsets of coordinates, an
`α`-approximation for nonnegative weights upgrades to `VerifiesIntegralityGap P embed α`. -/
theorem integralityGap_of_nonneg_approx [DecidableEq κ] {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ}
    {α : ℝ} (hα : 0 < α) (hP_nonneg : ∀ x ∈ P, 0 ≤ x)
    (hdown : ∀ (ω : Ω) (S : Finset κ), ∃ ω' : Ω,
      ∀ k : κ, embed ω' k = if k ∈ S then embed ω k else 0)
    (hnonneg : ∀ w : κ → ℝ, 0 ≤ w → ∀ x ∈ P, ∃ ω : Ω, w ⬝ᵥ x ≤ α * (w ⬝ᵥ embed ω)) :
    VerifiesIntegralityGap P embed α := by
  refine ⟨hα, fun w x hx => ?_⟩
  let wPos : κ → ℝ := fun k => max 0 (w k)
  obtain ⟨ω, hω⟩ := hnonneg wPos (fun k => le_max_left 0 (w k)) x hx
  obtain ⟨ω', hω'⟩ := hdown ω (Finset.univ.filter fun k : κ => 0 ≤ w k)
  refine ⟨ω', ?_⟩
  calc w ⬝ᵥ x
    _ ≤ wPos ⬝ᵥ x :=
          Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (le_max_right 0 (w k)) (hP_nonneg x hx k)
    _ ≤ α * (wPos ⬝ᵥ embed ω) := hω
    _ = α * (w ⬝ᵥ embed ω') := congrArg (α * ·) (Finset.sum_congr rfl fun k _ => by
          rw [hω' k]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, wPos]
          split_ifs with hk
          · rw [max_eq_right hk]
          · rw [max_eq_left (le_of_not_ge hk), zero_mul, mul_zero])

end Decomposition

/-! ### Fractional VCG and the Lavi–Swamy Randomized Mechanisms -/

section Mechanism

variable {ι Ω κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Ω] [Fintype κ]

/-- A randomized direct-revelation mechanism for agents `ι` with linear valuations `vᵢ : κ → ℝ`
over an integral outcome space `Ω`. On reported valuation profiles `b`, it outputs a distribution
`outcomeDist b : PMF Ω` and charges agent `i` the payment `payment b ω i` when outcome `ω` is
realized. -/
structure RandomizedLinearMechanism (ι Ω κ : Type*) where
  /-- The distribution over integral outcomes. -/
  outcomeDist : (ι → κ → ℝ) → PMF Ω
  /-- The payment charged to agent `i` when outcome `ω` is realized. -/
  payment : (ι → κ → ℝ) → Ω → ι → ℝ

/-- Expected quasilinear utility `E_{ω ∼ outcomeDist b}[v ⬝ᵥ embed ω - payment b ω i]` of agent
`i` with true linear valuation `v` on reported profile `b`. -/
@[expose] noncomputable def RandomizedLinearMechanism.expectedUtility
    (M : RandomizedLinearMechanism ι Ω κ) (embed : Ω → κ → ℝ) (i : ι)
    (v : κ → ℝ) (b : ι → κ → ℝ) : ℝ :=
  PMF.expect (M.outcomeDist b) fun ω => v ⬝ᵥ embed ω - M.payment b ω i

/-- **Truthfulness in expectation** on a domain `D` of linear valuation profiles: truthful
reporting maximizes every agent's expected quasilinear utility. -/
@[expose] def RandomizedLinearMechanism.IsTruthfulInExpectationOn
    (M : RandomizedLinearMechanism ι Ω κ) (embed : Ω → κ → ℝ)
    (D : Set (ι → κ → ℝ)) : Prop :=
  ∀ b ∈ D, ∀ (i : ι) (v : κ → ℝ), Function.update b i v ∈ D →
    M.expectedUtility embed i v b ≤ M.expectedUtility embed i v (Function.update b i v)

/-- **Ex-post individual rationality** on a domain `D`: for every realized outcome `ω`, a truthful
agent's realized utility `bᵢ ⬝ᵥ embed ω - payment b ω i` is nonnegative. -/
@[expose] def RandomizedLinearMechanism.IsExPostIROn
    (M : RandomizedLinearMechanism ι Ω κ) (embed : Ω → κ → ℝ)
    (D : Set (ι → κ → ℝ)) : Prop :=
  ∀ b ∈ D, ∀ (i : ι), ∀ ω ∈ (M.outcomeDist b).support, 0 ≤ b i ⬝ᵥ embed ω - M.payment b ω i

/-- **Ex-post no positive transfers (NPT)** on a domain `D`: every realized payment is
nonnegative. -/
@[expose] def RandomizedLinearMechanism.IsExPostNPTOn
    (M : RandomizedLinearMechanism ι Ω κ) (D : Set (ι → κ → ℝ)) : Prop :=
  ∀ b ∈ D, ∀ (i : ι), ∀ ω ∈ (M.outcomeDist b).support, 0 ≤ M.payment b ω i

/-- Expected social welfare `E_{ω ∼ outcomeDist b}[∑ᵢ bᵢ ⬝ᵥ embed ω]` of the randomized
mechanism on reported profile `b`. -/
@[expose] noncomputable def RandomizedLinearMechanism.expectedWelfare
    (M : RandomizedLinearMechanism ι Ω κ) (embed : Ω → κ → ℝ) (b : ι → κ → ℝ) : ℝ :=
  PMF.expect (M.outcomeDist b) fun ω => ∑ i : ι, b i ⬝ᵥ embed ω

/-- The domain of nonnegative linear valuation profiles `b i k ≥ 0`. -/
@[expose] def nonnegValProfiles : Set (ι → κ → ℝ) :=
  {b | ∀ i, 0 ≤ b i}

/-- Fractional welfare maximization over a polytope `P`: `xStar b ∈ P` maximizes
`∑ᵢ bᵢ ⬝ᵥ x` over `P`. -/
@[expose] def IsFracWelfareMax (P : Set (κ → ℝ)) (xStar : (ι → κ → ℝ) → κ → ℝ) : Prop :=
  ∀ b, xStar b ∈ P ∧ ∀ x ∈ P, (∑ i : ι, b i ⬝ᵥ x) ≤ ∑ i : ι, b i ⬝ᵥ xStar b

/-- Others' fractional welfare maximization for Clarke pivots: `othersMax i b ∈ P` maximizes
`∑_{j ≠ i} bⱼ ⬝ᵥ x` over `P` and depends only on `b_{-i}`. -/
@[expose] def IsOthersFracWelfareMax (P : Set (κ → ℝ))
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ) : Prop :=
  (∀ i b, othersMax i b ∈ P ∧
    ∀ x ∈ P, (∑ j ∈ Finset.univ.erase i, b j ⬝ᵥ x) ≤
      ∑ j ∈ Finset.univ.erase i, b j ⬝ᵥ othersMax i b) ∧
  (∀ i b v, othersMax i (Function.update b i v) = othersMax i b)

/-- The fractional VCG (Clarke-pivot) payment of agent `i` on report profile `b`. -/
@[expose] def fracVcgPayment (xStar : (ι → κ → ℝ) → κ → ℝ)
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ) (b : ι → κ → ℝ) (i : ι) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, b j ⬝ᵥ othersMax i b) -
    ∑ j ∈ Finset.univ.erase i, b j ⬝ᵥ xStar b

theorem fracVcgPayment_nonneg {P : Set (κ → ℝ)} {xStar : (ι → κ → ℝ) → κ → ℝ}
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (ho : IsOthersFracWelfareMax P othersMax) (b : ι → κ → ℝ) (i : ι) :
    0 ≤ fracVcgPayment xStar othersMax b i :=
  sub_nonneg.mpr ((ho.1 i b).2 (xStar b) (hx b).1)

theorem fracVcgPayment_le_val {P : Set (κ → ℝ)} {xStar : (ι → κ → ℝ) → κ → ℝ}
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (ho : IsOthersFracWelfareMax P othersMax) {b : ι → κ → ℝ} (i : ι)
    (hnonneg : 0 ≤ b i ⬝ᵥ othersMax i b) :
    fracVcgPayment xStar othersMax b i ≤ b i ⬝ᵥ xStar b := by
  have hmax := (hx b).2 (othersMax i b) (ho.1 i b).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hmax
  simp only [fracVcgPayment]
  linarith

private theorem fracVcg_dsic_ineq {P : Set (κ → ℝ)} {xStar : (ι → κ → ℝ) → κ → ℝ}
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (ho : IsOthersFracWelfareMax P othersMax) (b : ι → κ → ℝ) (i : ι) (v : κ → ℝ) :
    v ⬝ᵥ xStar b - fracVcgPayment xStar othersMax b i ≤
      v ⬝ᵥ xStar (Function.update b i v) -
        fracVcgPayment xStar othersMax (Function.update b i v) i := by
  have hsum (x : κ → ℝ) := Finset.sum_apply_update_of_notMem (Finset.notMem_erase i Finset.univ)
    (fun _ (r : κ → ℝ) => r ⬝ᵥ x) b v
  have hmax := (hx (Function.update b i v)).2 (xStar b) (hx b).1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Function.update_self,
    hsum, hsum] at hmax
  simp only [fracVcgPayment, ho.2 i b v, hsum]
  linarith

/-- Choose a convex-decomposition distribution `μ(b) : PMF Ω` for `(1 / α) • xStar b`. -/
noncomputable def decompDist {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (hgap : VerifiesIntegralityGap P embed α) (b : ι → κ → ℝ) : PMF Ω :=
  (exists_convex_decomposition_of_integralityGap embed hgap.1
    (fun w => hgap.2 w (xStar b) (hx b).1)).choose

omit [DecidableEq ι] in
theorem decompDist_expectation {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (hgap : VerifiesIntegralityGap P embed α) (b : ι → κ → ℝ) :
    ∑ ω : Ω, (decompDist hx hgap b ω).toReal • embed ω = (1 / α) • xStar b :=
  (exists_convex_decomposition_of_integralityGap embed hgap.1
    (fun w => hgap.2 w (xStar b) (hx b).1)).choose_spec

omit [DecidableEq ι] in
theorem decompDist_expect_dotProduct {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (hgap : VerifiesIntegralityGap P embed α) (b : ι → κ → ℝ) (v : κ → ℝ) :
    PMF.expect (decompDist hx hgap b) (fun ω => v ⬝ᵥ embed ω) =
      (1 / α) * (v ⬝ᵥ xStar b) := by
  rw [expect_dotProduct, decompDist_expectation, dotProduct_smul, smul_eq_mul]

private theorem isTruthfulInExpectationOn_of_decompDist
    {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (ho : IsOthersFracWelfareMax P othersMax)
    (hgap : VerifiesIntegralityGap P embed α) {D : Set (ι → κ → ℝ)}
    {M : RandomizedLinearMechanism ι Ω κ} (hout : M.outcomeDist = decompDist hx hgap)
    (hpay : ∀ b ∈ D, ∀ i,
      PMF.expect (decompDist hx hgap b) (fun ω => M.payment b ω i) =
        (1 / α) * fracVcgPayment xStar othersMax b i) :
    M.IsTruthfulInExpectationOn embed D := by
  intro b hb i v hv
  simp only [RandomizedLinearMechanism.expectedUtility, PMF.expect_sub, hout,
    hpay b hb i, hpay _ hv i, decompDist_expect_dotProduct]
  linarith [mul_le_mul_of_nonneg_left (fracVcg_dsic_ineq hx ho b i v)
    (div_nonneg zero_le_one hgap.1.le)]

/-- The **Lavi–Swamy randomized mechanism with deterministic scaled VCG payments**
([LaviSwamy2011]; [NisanRoughgardenTardosVazirani2007], Chapter 12, Definition 12.15, locator not
verified against primary PDF): samples `ω ∼ decompDist hx hgap b` and charges deterministic payment
`(1 / α) * fracVcgPayment xStar othersMax b i`. -/
@[expose] noncomputable def laviSwamyDet {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ)
    (hgap : VerifiesIntegralityGap P embed α) : RandomizedLinearMechanism ι Ω κ where
  outcomeDist := decompDist hx hgap
  payment b _ i := (1 / α) * fracVcgPayment xStar othersMax b i

/-- **Truthfulness in expectation of `laviSwamyDet`** ([LaviSwamy2011];
[NisanRoughgardenTardosVazirani2007], Chapter 12, Lemma 12.16, locator not verified against
primary PDF): holds on all real linear valuation profiles. -/
theorem laviSwamyDet_isTruthfulInExpectation {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (ho : IsOthersFracWelfareMax P othersMax)
    (hgap : VerifiesIntegralityGap P embed α) :
    (laviSwamyDet hx othersMax hgap).IsTruthfulInExpectationOn embed Set.univ :=
  isTruthfulInExpectationOn_of_decompDist hx ho hgap rfl fun _ _ _ => by
    simp only [laviSwamyDet, PMF.expect_const]

/-- **Exact expected welfare identity for `laviSwamyDet`**: expected welfare equals
`(1 / α)` times the optimal fractional welfare. -/
theorem laviSwamyDet_expectedWelfare_eq {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ)
    (hgap : VerifiesIntegralityGap P embed α) (b : ι → κ → ℝ) :
    (laviSwamyDet hx othersMax hgap).expectedWelfare embed b =
      (1 / α) * (∑ i : ι, b i ⬝ᵥ xStar b) := by
  simp only [RandomizedLinearMechanism.expectedWelfare, laviSwamyDet, PMF.expect_sum,
    decompDist_expect_dotProduct, Finset.mul_sum]

/-- **`α`-approximation to every integral outcome for `laviSwamyDet`**: when every integral
outcome lies in `P`, expected welfare is at least `(1 / α)` times the welfare of every `ω : Ω`. -/
theorem laviSwamyDet_approx_integral {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ)
    (hgap : VerifiesIntegralityGap P embed α) (hembed : ∀ ω, embed ω ∈ P)
    (b : ι → κ → ℝ) (ω : Ω) :
    (1 / α) * (∑ i : ι, b i ⬝ᵥ embed ω) ≤
      (laviSwamyDet hx othersMax hgap).expectedWelfare embed b := by
  rw [laviSwamyDet_expectedWelfare_eq]
  exact mul_le_mul_of_nonneg_left ((hx b).2 (embed ω) (hembed ω))
    (div_nonneg zero_le_one hgap.1.le)

/-- The **Lavi–Swamy randomized mechanism with ex-post IR outcome-dependent payments**
([LaviSwamy2011]; [NisanRoughgardenTardosVazirani2007], Chapter 12, Lemma 12.16, locator not
verified against primary PDF): charges `(bᵢ ⬝ᵥ embed ω) * (p_VCG(b) / (bᵢ ⬝ᵥ x*(b)))` when
`bᵢ ⬝ᵥ x*(b) > 0`, and `0` otherwise. -/
@[expose] noncomputable def laviSwamyExPost {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ)
    (hgap : VerifiesIntegralityGap P embed α) : RandomizedLinearMechanism ι Ω κ where
  outcomeDist := decompDist hx hgap
  payment b ω i :=
    if 0 < b i ⬝ᵥ xStar b then
      (b i ⬝ᵥ embed ω) * (fracVcgPayment xStar othersMax b i / (b i ⬝ᵥ xStar b))
    else 0

private theorem laviSwamyExPost_expectedPayment_eq {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (ho : IsOthersFracWelfareMax P othersMax)
    (hgap : VerifiesIntegralityGap P embed α) (hP_nonneg : ∀ x ∈ P, 0 ≤ x)
    {b : ι → κ → ℝ} (hb : b ∈ nonnegValProfiles) (i : ι) :
    PMF.expect (decompDist hx hgap b)
        (fun ω => (laviSwamyExPost hx othersMax hgap).payment b ω i) =
      (1 / α) * fracVcgPayment xStar othersMax b i := by
  simp only [laviSwamyExPost]
  split_ifs with hpos
  · rw [PMF.expect_mul_const, decompDist_expect_dotProduct]
    field_simp [hpos.ne']
  · rw [PMF.expect_const, le_antisymm ((fracVcgPayment_le_val hx ho i
      (dotProduct_nonneg_of_nonneg (hb i) (hP_nonneg _ (ho.1 i b).1))).trans (not_lt.mp hpos))
      (fracVcgPayment_nonneg hx ho b i), mul_zero]

/-- **Truthfulness in expectation of `laviSwamyExPost`** on nonnegative linear valuation profiles
([LaviSwamy2011]; [NisanRoughgardenTardosVazirani2007], Chapter 12, Lemma 12.16, locator not
verified against primary PDF). -/
theorem laviSwamyExPost_isTruthfulInExpectationOn {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (ho : IsOthersFracWelfareMax P othersMax)
    (hgap : VerifiesIntegralityGap P embed α) (hP_nonneg : ∀ x ∈ P, 0 ≤ x) :
    (laviSwamyExPost hx othersMax hgap).IsTruthfulInExpectationOn embed nonnegValProfiles :=
  isTruthfulInExpectationOn_of_decompDist hx ho hgap rfl fun _ hb =>
    laviSwamyExPost_expectedPayment_eq hx ho hgap hP_nonneg hb

/-- **Ex-post individual rationality of `laviSwamyExPost`** on nonnegative valuation profiles
when integral outcomes are nonnegative (`0 ≤ embed ω`). -/
theorem laviSwamyExPost_isExPostIROn {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (ho : IsOthersFracWelfareMax P othersMax)
    (hgap : VerifiesIntegralityGap P embed α) (hP_nonneg : ∀ x ∈ P, 0 ≤ x)
    (hembed_nonneg : ∀ ω, 0 ≤ embed ω) :
    (laviSwamyExPost hx othersMax hgap).IsExPostIROn embed nonnegValProfiles := by
  intro b hb i ω _
  simp only [laviSwamyExPost, sub_nonneg]
  have hval := dotProduct_nonneg_of_nonneg (hb i) (hembed_nonneg ω)
  split_ifs with hpos
  · calc (b i ⬝ᵥ embed ω) * (fracVcgPayment xStar othersMax b i / (b i ⬝ᵥ xStar b))
      _ ≤ (b i ⬝ᵥ embed ω) * 1 := mul_le_mul_of_nonneg_left ((div_le_one hpos).mpr
            (fracVcgPayment_le_val hx ho i
              (dotProduct_nonneg_of_nonneg (hb i) (hP_nonneg _ (ho.1 i b).1)))) hval
      _ = b i ⬝ᵥ embed ω := mul_one _
  · exact hval

/-- **Ex-post no positive transfers (NPT) of `laviSwamyExPost`** on nonnegative valuation profiles
when integral outcomes are nonnegative. -/
theorem laviSwamyExPost_isExPostNPTOn {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    {othersMax : ι → (ι → κ → ℝ) → κ → ℝ} (ho : IsOthersFracWelfareMax P othersMax)
    (hgap : VerifiesIntegralityGap P embed α) (hembed_nonneg : ∀ ω, 0 ≤ embed ω) :
    (laviSwamyExPost hx othersMax hgap).IsExPostNPTOn nonnegValProfiles := by
  intro b hb i ω _
  simp only [laviSwamyExPost]
  split_ifs with hpos
  · exact mul_nonneg (dotProduct_nonneg_of_nonneg (hb i) (hembed_nonneg ω))
      (div_nonneg (fracVcgPayment_nonneg hx ho b i) hpos.le)
  · exact le_rfl

/-- **Exact expected welfare identity for `laviSwamyExPost`**. -/
theorem laviSwamyExPost_expectedWelfare_eq {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ)
    (hgap : VerifiesIntegralityGap P embed α) (b : ι → κ → ℝ) :
    (laviSwamyExPost hx othersMax hgap).expectedWelfare embed b =
      (1 / α) * (∑ i : ι, b i ⬝ᵥ xStar b) := by
  simp only [RandomizedLinearMechanism.expectedWelfare, laviSwamyExPost, PMF.expect_sum,
    decompDist_expect_dotProduct, Finset.mul_sum]

/-- **`α`-approximation to every integral outcome for `laviSwamyExPost`**. -/
theorem laviSwamyExPost_approx_integral {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    {xStar : (ι → κ → ℝ) → κ → ℝ} (hx : IsFracWelfareMax P xStar)
    (othersMax : ι → (ι → κ → ℝ) → κ → ℝ)
    (hgap : VerifiesIntegralityGap P embed α) (hembed : ∀ ω, embed ω ∈ P)
    (b : ι → κ → ℝ) (ω : Ω) :
    (1 / α) * (∑ i : ι, b i ⬝ᵥ embed ω) ≤
      (laviSwamyExPost hx othersMax hgap).expectedWelfare embed b := by
  rw [laviSwamyExPost_expectedWelfare_eq]
  exact mul_le_mul_of_nonneg_left ((hx b).2 (embed ω) (hembed ω))
    (div_nonneg zero_le_one hgap.1.le)

/-- Structural/existential mechanism-existence step after Lavi–Swamy ([LaviSwamy2011];
[NisanRoughgardenTardosVazirani2007], Chapter 12, §12.3), falling short of the full algorithmic
result by omitting polynomial-time Ellipsoid computation and the `≤ |κ| + 1` Carathéodory
support-size bound (which remain open): for any compact nonempty polytope `P ⊆ {x | 0 ≤ x}`
containing `range embed` and satisfying an `α`-integrality gap, there exist fractional welfare
maximizers `xStar` (`IsFracWelfareMax P xStar`) and `othersMax` (`IsOthersFracWelfareMax P
othersMax`) such that `M := laviSwamyExPost hx othersMax hgap` is truthful in expectation,
ex-post IR, and ex-post NPT on `nonnegValProfiles`, and realizes the exact scaled fractional
marginal `(1 / α) • xStar b`, exact expected fractional welfare `(1 / α) * ∑ i, b i ⬝ᵥ xStar b`,
and `(1 / α)`-approximation to all fractional and integral outcomes on every real valuation
profile `b : ι → κ → ℝ`. -/
theorem exists_laviSwamyExPost_of_isCompact {P : Set (κ → ℝ)} {embed : Ω → κ → ℝ} {α : ℝ}
    (hP_compact : IsCompact P) (hP_ne : P.Nonempty)
    (hP_nonneg : ∀ x ∈ P, 0 ≤ x) (hembed : ∀ ω, embed ω ∈ P)
    (hgap : VerifiesIntegralityGap P embed α) :
    ∃ (xStar : (ι → κ → ℝ) → κ → ℝ) (othersMax : ι → (ι → κ → ℝ) → κ → ℝ)
      (hx : IsFracWelfareMax P xStar),
      IsOthersFracWelfareMax P othersMax ∧
      let M := laviSwamyExPost hx othersMax hgap
      M.IsTruthfulInExpectationOn embed nonnegValProfiles ∧
      M.IsExPostIROn embed nonnegValProfiles ∧
      M.IsExPostNPTOn nonnegValProfiles ∧
      (∀ b : ι → κ → ℝ, ∑ ω : Ω, (M.outcomeDist b ω).toReal • embed ω = (1 / α) • xStar b) ∧
      (∀ b : ι → κ → ℝ, M.expectedWelfare embed b = (1 / α) * ∑ i : ι, b i ⬝ᵥ xStar b) ∧
      (∀ b : ι → κ → ℝ, ∀ x ∈ P, (1 / α) * (∑ i : ι, b i ⬝ᵥ x) ≤ M.expectedWelfare embed b) ∧
      (∀ b : ι → κ → ℝ, ∀ ω : Ω,
        (1 / α) * (∑ i : ι, b i ⬝ᵥ embed ω) ≤ M.expectedWelfare embed b) := by
  have hsum_dot (s : Finset ι) (f : ι → κ → ℝ) (y : κ → ℝ) :
      (∑ i ∈ s, f i) ⬝ᵥ y = ∑ i ∈ s, f i ⬝ᵥ y := by sum_ring [dotProduct, Finset.sum_apply]
  choose opt hoptP hoptMax using fun w : κ → ℝ =>
    hP_compact.exists_isMaxOn (f := fun x => w ⬝ᵥ x) hP_ne
      (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k)).continuousOn
  let xStar : (ι → κ → ℝ) → κ → ℝ := fun b => opt (∑ i : ι, b i)
  let othersMax : ι → (ι → κ → ℝ) → κ → ℝ := fun i b =>
    opt (∑ j ∈ Finset.univ.erase i, b j)
  have hx : IsFracWelfareMax P xStar := fun b =>
    ⟨hoptP _, fun y hy => by
      simpa only [hsum_dot] using isMaxOn_iff.mp (hoptMax (∑ i : ι, b i)) y hy⟩
  have ho : IsOthersFracWelfareMax P othersMax :=
    ⟨fun i b => ⟨hoptP _, fun y hy => by
      simpa only [hsum_dot] using isMaxOn_iff.mp (hoptMax (∑ j ∈ Finset.univ.erase i, b j)) y hy⟩,
     fun i b v => congrArg opt (Finset.sum_congr rfl fun j hj =>
       Function.update_of_ne (Finset.ne_of_mem_erase hj) v b)⟩
  exact ⟨xStar, othersMax, hx, ho,
    laviSwamyExPost_isTruthfulInExpectationOn hx ho hgap hP_nonneg,
    laviSwamyExPost_isExPostIROn hx ho hgap hP_nonneg fun ω => hP_nonneg _ (hembed ω),
    laviSwamyExPost_isExPostNPTOn hx ho hgap fun ω => hP_nonneg _ (hembed ω),
    decompDist_expectation hx hgap,
    laviSwamyExPost_expectedWelfare_eq hx othersMax hgap,
    fun b x hxP => (laviSwamyExPost_expectedWelfare_eq hx othersMax hgap b).symm ▸
      mul_le_mul_of_nonneg_left ((hx b).2 x hxP) (div_nonneg zero_le_one hgap.1.le),
    laviSwamyExPost_approx_integral hx othersMax hgap hembed⟩

end Mechanism

end Cslib.GameTheory.Mechanism.LaviSwamy
