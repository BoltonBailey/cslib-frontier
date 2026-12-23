/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.VirtualValue
public import Mathlib.MeasureTheory.Measure.Prod
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Budget deficits in efficient bilateral trade

In bilateral trade, a buyer with private valuation `v_b` and a seller with private cost `v_s`
independently draw their types from distributions `μ_b` on `[a_b, b_b]` and `μ_s` on `[a_s, b_s]`.
A direct-revelation bilateral trade mechanism (`BilateralTrade.Mechanism`) maps reported types
`(v_b, v_s)` to a trade probability `trade v_b v_s` and expected transfers `buyerPayment v_b v_s`
(paid by the buyer) and `sellerPayment v_b v_s` (received by the seller). The buyer's quasilinear
utility is `v_b · q − p_b` and the seller's net utility over retaining the item is `p_s − v_s · q`.

With independent valuation laws whose interval interiors overlap and whose densities are positive
there, every Bayesian incentive-compatible (`IsBIC`), interim individually rational
(`IsInterimIR`), ex-post efficient (`IsExPostEfficient`) mechanism with integrable payments runs a
strict expected deficit. Hence it fails ex-ante weak budget balance (`IsExAnteBudgetBalanced`,
i.e., `E[p_b − p_s] ≥ 0`).

The Myerson–Satterthwaite impossibility result is
[Corollary 1, §3, p. 273][MyersonSatterthwaite1983].
In that result the buyer and seller share a single transfer, so the expected surplus is zero.
This module uses the paper's broker model (§5, pp. 278–279), where the buyer payment is `x₂`, the
seller payment is `x₁`, and their expected difference is the broker's expected profit `U₀`.
Lean requires integrable per-type trade and payment slices in `IsBIC` and `IsInterimIR`, and
product-integrable buyer and seller payments in `IsExAnteBudgetBalanced` and the budget-surplus
identities. The paper works with per-type expected
payments and allocation probabilities in `[0, 1]`. Lean states efficiency on all unequal real
reports. Extending the paper's allocation outside the type intervals by the same efficiency rule
leaves interim utilities on those intervals unchanged. The Lean definition leaves allocation on
ties unrestricted, which does not affect interim utilities under atomless laws.

The proof uses Myerson's one-dimensional utility identity on arbitrary intervals `[a, b]`
(`SingleParameter.IsTruthfulOn.utility_sub_utility_eq_integral`) together with Fubini's
theorem on the upper/lower tails and the layer-cake identity for expected gains from trade:
for any atomless distributions supported on `[a_b, b_b]` and `[a_s, b_s]` with
`max a_b a_s ≤ min b_b b_s`, every BIC, ex-post efficient mechanism with integrable payments
satisfies the exact identity
```
  E[p_b − p_s] + U_b(a_b) + U_s(b_s)
    = − ∫ t in (max a_b a_s, min b_b b_s], μ_b([t, ∞)) · μ_s((−∞, t]) dt.
```
The display after Theorem 3 (p. 279) gives the identity for the paper's continuous positive
densities, with an oriented integral from `a₂` to `b₁` and no intersection hypothesis. In its
notation, `U₂(a₂) = U_b(a_b)` and `U₁(b₁) = U_s(b_s)`. For intersecting type intervals the tail
product equals `(1 - F₂) F₁` and vanishes outside their intersection within `[a₂, b₁]`. The Lean
set-integral identity requires the intervals to overlap or meet at an endpoint.

When the densities are positive on `(a_b, b_b)` and `(a_s, b_s)` and `max a_b a_s < min b_b b_s`,
the integral on the right is strictly positive, so interim individual rationality
(`U_b(a_b) ≥ 0`, `U_s(b_s) ≥ 0`) forces strictly negative expected budget surplus
`E[p_b − p_s] < 0`. For independent `Uniform[0, 1]` types, the deficit is at least `1/6`
(`E[p_b − p_s] ≤ −1/6`).

When a price separates the supports (`b_s ≤ c ≤ a_b`), `BilateralTrade.fixedPrice c` trades at
that price throughout the type intervals and is BIC, interim IR, ex-post efficient, and exactly
budget-balanced (`E[p_b − p_s] = 0`).

## Main definitions

* `BilateralTrade.HasValueDensityOn`: valuation distribution on `[a, b]` with interior-positive
  density `f`.
* `BilateralTrade.Mechanism`: bilateral trade allocation and transfer rules.
* `BilateralTrade.Mechanism.IsBIC`, `IsInterimIR`, `IsExPostEfficient`, `IsExAnteBudgetBalanced`.
* `BilateralTrade.fixedPrice`: efficient trade rule with a fixed transfer `c` on trade.

## Main results

* `BilateralTrade.Mechanism.IsBIC.budget_surplus_eq_of_isExPostEfficient`: exact budget surplus
  identity for atomless overlapping distributions.
* `BilateralTrade.Mechanism.budget_surplus_neg_of_hasValueDensityOn` and
  `BilateralTrade.Mechanism.not_isExAnteBudgetBalanced_of_hasValueDensityOn`: strict expected
  deficit and failure of ex-ante weak budget balance for overlapping positive-density laws.
* `BilateralTrade.Mechanism.budget_surplus_uniform_eq`,
  `BilateralTrade.Mechanism.budget_surplus_uniform_le_neg_one_sixth`,
  `BilateralTrade.Mechanism.not_isExAnteBudgetBalanced_uniform`: explicit `Uniform[0, 1]` deficit
  `−1/6`.
* `BilateralTrade.fixedPrice_isBIC_and_isInterimIR`,
  `BilateralTrade.fixedPrice_isExPostEfficient`, `BilateralTrade.fixedPrice_isExAnteBudgetBalanced`:
  feasibility on supports separated by the price `b_s ≤ c ≤ a_b`.

## References

* [R. B. Myerson, M. A. Satterthwaite, *Efficient mechanisms for bilateral
  trading*][MyersonSatterthwaite1983]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
* [N. Nisan, *Introduction to Mechanism Design (for Computer Scientists)*][Nisan2007]
-/

open MeasureTheory Set
open Cslib.ForMathlib.MeasureTheory (integrable_intervalIntegral
  integral_intervalIntegral_eq_integral_measureReal_Ici_mul
  integral_intervalIntegral_eq_integral_measureReal_Iic_mul)

public section

namespace Cslib.GameTheory.BilateralTrade

/-! ### Value distributions on `[a, b]` -/

/-- `μ` is a valuation distribution on `[a, b]` with measurable density `f`, positive on the
open interior `(a, b)`. Generalizes `SingleParameter.HasValueDensity` from `[0, h]` to `[a, b]`. -/
structure HasValueDensityOn (μ : Measure ℝ) (f : ℝ → NNReal) (a b : ℝ) : Prop where
  /-- The density is measurable. -/
  measurable : Measurable f
  /-- `μ` is Lebesgue measure on `[a, b]` weighted by `f`. -/
  eq_withDensity : μ = (volume.restrict (Icc a b)).withDensity fun v => (f v : ENNReal)
  /-- The density is positive on the open interior `(a, b)`. -/
  pos : ∀ v ∈ Ioo a b, 0 < f v

/-- Every `SingleParameter.HasValueDensity μ f h` is a `HasValueDensityOn μ f 0 h`. -/
theorem hasValueDensityOn_of_hasValueDensity {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}
    (hμ : SingleParameter.HasValueDensity μ f h) : HasValueDensityOn μ f 0 h where
  measurable := hμ.measurable
  eq_withDensity := hμ.eq_withDensity
  pos := hμ.pos

namespace HasValueDensityOn

variable {μ : Measure ℝ} {f : ℝ → NNReal} {a b : ℝ}

theorem absolutelyContinuous (hμ : HasValueDensityOn μ f a b) : μ ≪ volume :=
  hμ.eq_withDensity.symm ▸ (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)

/-- Almost every draw lies in `[a, b]`. -/
theorem ae_mem (hμ : HasValueDensityOn μ f a b) : ∀ᵐ v ∂μ, v ∈ Icc a b :=
  hμ.eq_withDensity.symm ▸
    (withDensity_absolutelyContinuous _ _) (ae_restrict_mem measurableSet_Icc)

/-- A distribution with a density has no atoms. -/
theorem nullSingletonClass (hμ : HasValueDensityOn μ f a b) : NullSingletonClass μ :=
  ⟨fun x => hμ.absolutelyContinuous (measure_singleton x)⟩

private theorem measure_Ioo_pos (hμ : HasValueDensityOn μ f a b) {c d : ℝ}
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) : 0 < μ (Ioo c d) := by
  rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,
    (inter_eq_left (s := Ioo c d) (t := Icc a b)).2 fun _ hx =>
      ⟨hac.trans hx.1.le, hx.2.le.trans hdb⟩,
    lintegral_pos_iff_support hμ.measurable.coe_nnreal_ennreal]
  refine (lt_of_lt_of_eq (ENNReal.ofReal_pos.2 (sub_pos.2 hcd)) ?_).trans_le
    (measure_mono (s := Ioo c d) fun v hv =>
      ENNReal.coe_ne_zero.2 (hμ.pos v ⟨hac.trans_lt hv.1, hv.2.trans_le hdb⟩).ne')
  rw [Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo]

/-- Every interior point `t ∈ (a, b)` has strictly positive upper tail `μ([t, ∞)) > 0`. -/
theorem measureReal_Ici_pos [IsFiniteMeasure μ] (hμ : HasValueDensityOn μ f a b)
    {t : ℝ} (ht : t ∈ Ioo a b) : 0 < μ.real (Ici t) :=
  ENNReal.toReal_pos (((hμ.measure_Ioo_pos ht.1.le ht.2 le_rfl).trans_le
    (measure_mono fun _ hx => hx.1.le)).ne') (measure_ne_top μ _)

/-- Every interior point `t ∈ (a, b)` has strictly positive lower tail `μ((−∞, t]) > 0`. -/
theorem measureReal_Iic_pos [IsFiniteMeasure μ] (hμ : HasValueDensityOn μ f a b)
    {t : ℝ} (ht : t ∈ Ioo a b) : 0 < μ.real (Iic t) :=
  ENNReal.toReal_pos (((hμ.measure_Ioo_pos le_rfl ht.1 ht.2.le).trans_le
    (measure_mono fun _ hx => hx.2.le)).ne') (measure_ne_top μ _)

end HasValueDensityOn

/-! ### Bilateral trade mechanisms -/

/-- A direct-revelation **bilateral trade mechanism**: given reported buyer valuation `v_b` and
seller cost `v_s`, it chooses a trade probability `trade v_b v_s`, charges the buyer
`buyerPayment v_b v_s`, and pays the seller `sellerPayment v_b v_s`. -/
structure Mechanism where
  /-- Probability (or quantity) of trade `q(v_b, v_s)`. -/
  trade : ℝ → ℝ → ℝ
  /-- Expected payment from the buyer `p_b(v_b, v_s)`. -/
  buyerPayment : ℝ → ℝ → ℝ
  /-- Expected payment to the seller `p_s(v_b, v_s)`. -/
  sellerPayment : ℝ → ℝ → ℝ

namespace Mechanism

/-- The buyer's interim trade probability `Q_b(v_b) = E_{v_s}[q(v_b, v_s)]`. -/
@[expose] noncomputable def interimBuyerTrade (M : Mechanism) (μ_s : Measure ℝ) (v_b : ℝ) : ℝ :=
  ∫ v_s, M.trade v_b v_s ∂μ_s

/-- The buyer's interim expected payment `P_b(v_b) = E_{v_s}[p_b(v_b, v_s)]`. -/
@[expose] noncomputable def interimBuyerPayment (M : Mechanism) (μ_s : Measure ℝ) (v_b : ℝ) : ℝ :=
  ∫ v_s, M.buyerPayment v_b v_s ∂μ_s

/-- The buyer's interim expected utility `U_b(v_b) = v_b Q_b(v_b) − P_b(v_b)`. -/
@[expose] noncomputable def interimBuyerUtility (M : Mechanism) (μ_s : Measure ℝ) (v_b : ℝ) : ℝ :=
  v_b * M.interimBuyerTrade μ_s v_b - M.interimBuyerPayment μ_s v_b

/-- The seller's interim trade probability `Q_s(v_s) = E_{v_b}[q(v_b, v_s)]`. -/
@[expose] noncomputable def interimSellerTrade (M : Mechanism) (μ_b : Measure ℝ) (v_s : ℝ) : ℝ :=
  ∫ v_b, M.trade v_b v_s ∂μ_b

/-- The seller's interim expected payment received `P_s(v_s) = E_{v_b}[p_s(v_b, v_s)]`. -/
@[expose] noncomputable def interimSellerPayment (M : Mechanism) (μ_b : Measure ℝ) (v_s : ℝ) : ℝ :=
  ∫ v_b, M.sellerPayment v_b v_s ∂μ_b

/-- The seller's interim expected net utility `U_s(v_s) = P_s(v_s) − v_s Q_s(v_s)`. -/
@[expose] noncomputable def interimSellerUtility (M : Mechanism) (μ_b : Measure ℝ) (v_s : ℝ) : ℝ :=
  M.interimSellerPayment μ_b v_s - v_s * M.interimSellerTrade μ_b v_s

/-- **Bayesian incentive compatibility (BIC)** on buyer types `[a_b, b_b]` and seller types
`[a_s, b_s]`: every type's interim trade and payment integrands are integrable against the
opponent's distribution, and truthful reporting maximizes both agents' interim expected
utilities. -/
structure IsBIC (M : Mechanism) (μ_b μ_s : Measure ℝ) (a_b b_b a_s b_s : ℝ) : Prop where
  /-- The buyer's trade integrand is integrable at every type in `[a_b, b_b]`. -/
  buyerTrade_integrable : ∀ v_b ∈ Icc a_b b_b, Integrable (fun v_s => M.trade v_b v_s) μ_s
  /-- The buyer's payment integrand is integrable at every type in `[a_b, b_b]`. -/
  buyerPayment_integrable :
    ∀ v_b ∈ Icc a_b b_b, Integrable (fun v_s => M.buyerPayment v_b v_s) μ_s
  /-- The seller's trade integrand is integrable at every type in `[a_s, b_s]`. -/
  sellerTrade_integrable : ∀ v_s ∈ Icc a_s b_s, Integrable (fun v_b => M.trade v_b v_s) μ_b
  /-- The seller's payment integrand is integrable at every type in `[a_s, b_s]`. -/
  sellerPayment_integrable :
    ∀ v_s ∈ Icc a_s b_s, Integrable (fun v_b => M.sellerPayment v_b v_s) μ_b
  /-- Truthful reporting maximizes the buyer's interim expected utility on `[a_b, b_b]`. -/
  buyer_truthful :
    SingleParameter.IsTruthfulOn (M.interimBuyerTrade μ_s) (M.interimBuyerPayment μ_s)
      (Icc a_b b_b)
  /-- Truthful reporting maximizes the seller's interim expected utility on `[a_s, b_s]`. -/
  seller_truthful :
    ∀ v ∈ Icc a_s b_s, ∀ w ∈ Icc a_s b_s,
      M.interimSellerPayment μ_b w - v * M.interimSellerTrade μ_b w ≤
        M.interimSellerPayment μ_b v - v * M.interimSellerTrade μ_b v

/-- **Interim individual rationality (IR)**: every type's interim trade and payment integrands are
integrable against the opponent's distribution, and every buyer type in `[a_b, b_b]` and seller
type in `[a_s, b_s]` obtains nonnegative interim expected utility from truthful participation. -/
structure IsInterimIR (M : Mechanism) (μ_b μ_s : Measure ℝ) (a_b b_b a_s b_s : ℝ) : Prop where
  /-- The buyer's trade integrand is integrable at every type in `[a_b, b_b]`. -/
  buyerTrade_integrable : ∀ v_b ∈ Icc a_b b_b, Integrable (fun v_s => M.trade v_b v_s) μ_s
  /-- The buyer's payment integrand is integrable at every type in `[a_b, b_b]`. -/
  buyerPayment_integrable :
    ∀ v_b ∈ Icc a_b b_b, Integrable (fun v_s => M.buyerPayment v_b v_s) μ_s
  /-- The seller's trade integrand is integrable at every type in `[a_s, b_s]`. -/
  sellerTrade_integrable : ∀ v_s ∈ Icc a_s b_s, Integrable (fun v_b => M.trade v_b v_s) μ_b
  /-- The seller's payment integrand is integrable at every type in `[a_s, b_s]`. -/
  sellerPayment_integrable :
    ∀ v_s ∈ Icc a_s b_s, Integrable (fun v_b => M.sellerPayment v_b v_s) μ_b
  /-- Every buyer type in `[a_b, b_b]` obtains nonnegative interim expected utility. -/
  buyer_nonneg : ∀ v_b ∈ Icc a_b b_b, 0 ≤ M.interimBuyerUtility μ_s v_b
  /-- Every seller type in `[a_s, b_s]` obtains nonnegative interim expected utility. -/
  seller_nonneg : ∀ v_s ∈ Icc a_s b_s, 0 ≤ M.interimSellerUtility μ_b v_s

/-- **Ex-post efficiency**: trade takes place with probability `1` whenever `v_s < v_b` and with
probability `0` whenever `v_b < v_s`. Tie-breaking on the diagonal `v_b = v_s` is unrestricted. -/
@[expose] def IsExPostEfficient (M : Mechanism) : Prop :=
  ∀ v_b v_s, (v_s < v_b → M.trade v_b v_s = 1) ∧ (v_b < v_s → M.trade v_b v_s = 0)

/-- **Ex-ante weak budget balance**: the buyer and seller payment rules are jointly integrable
under `μ_b × μ_s` (so expected buyer revenue and seller payout are well-defined finite
expectations) and the expected budget surplus `E[p_b − p_s]` is nonnegative (the mechanism does
not require an outside subsidy in expectation). -/
structure IsExAnteBudgetBalanced (M : Mechanism) (μ_b μ_s : Measure ℝ) : Prop where
  /-- The buyer's payment is jointly integrable under `μ_b × μ_s`. -/
  buyerPayment_integrable : Integrable (Function.uncurry M.buyerPayment) (μ_b.prod μ_s)
  /-- The seller's payment is jointly integrable under `μ_b × μ_s`. -/
  sellerPayment_integrable : Integrable (Function.uncurry M.sellerPayment) (μ_b.prod μ_s)
  /-- The expected budget surplus `E[p_b − p_s]` is nonnegative. -/
  surplus_nonneg :
    0 ≤ ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2) ∂(μ_b.prod μ_s)

/-! ### Shifted interval payment identities -/

/-- Seller interim utility identity on `[a_s, b_s]`:
`U_s(v) = U_s(b_s) + ∫ t in v..b_s, Q_s(t)`. -/
private theorem IsBIC.interimSellerUtility_eq {M : Mechanism} {μ_b μ_s : Measure ℝ}
    {a_b b_b a_s b_s v : ℝ} (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hv : v ∈ Icc a_s b_s) :
    M.interimSellerUtility μ_b v =
      M.interimSellerUtility μ_b b_s + ∫ t in v..b_s, M.interimSellerTrade μ_b t := by
  have hT : SingleParameter.IsTruthfulOn (fun t => -M.interimSellerTrade μ_b t)
      (fun t => -M.interimSellerPayment μ_b t) (Icc a_s b_s) := fun x hx y hy => by
    linarith [hBIC.seller_truthful x hx y hy]
  have hU := hT.utility_sub_utility_eq_integral hv.2 (Icc_subset_Icc_left hv.1)
  simp only [intervalIntegral.integral_neg, interimSellerUtility] at hU ⊢
  linarith

/-- Buyer interim utility identity on `[a_b, b_b]`:
`U_b(v) = U_b(a_b) + ∫ t in a_b..v, Q_b(t)`. -/
private theorem IsBIC.interimBuyerUtility_eq {M : Mechanism} {μ_b μ_s : Measure ℝ}
    {a_b b_b a_s b_s v : ℝ} (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hv : v ∈ Icc a_b b_b) :
    M.interimBuyerUtility μ_s v =
      M.interimBuyerUtility μ_s a_b + ∫ t in a_b..v, M.interimBuyerTrade μ_s t := by
  have hU := hBIC.buyer_truthful.utility_sub_utility_eq_integral hv.1 (Icc_subset_Icc_right hv.2)
  simp only [interimBuyerUtility]
  linarith

/-! ### Exact budget surplus identity and strict deficit -/

/-- Under atomless `μ_s` and ex-post efficiency, the buyer's interim trade probability is
`Q_b(v_b) = μ_s((−∞, v_b])`. -/
private theorem IsExPostEfficient.interimBuyerTrade_eq {M : Mechanism} {μ_s : Measure ℝ}
    [NullSingletonClass μ_s] (heff : M.IsExPostEfficient) (v_b : ℝ) :
    M.interimBuyerTrade μ_s v_b = μ_s.real (Iic v_b) := by
  rw [interimBuyerTrade, ← integral_indicator_one measurableSet_Iic]
  exact integral_congr_ae (Filter.Eventually.mono (compl_mem_ae_iff.2 (measure_singleton v_b))
    fun v_s hne => (lt_or_gt_of_ne hne).elim (fun h => by simp [(heff v_b v_s).1 h, h.le])
      (fun h => by simp [(heff v_b v_s).2 h, not_le.2 h]))

/-- Under atomless `μ_b` and ex-post efficiency, the seller's interim trade probability is
`Q_s(v_s) = μ_b([v_s, ∞))`. -/
private theorem IsExPostEfficient.interimSellerTrade_eq {M : Mechanism} {μ_b : Measure ℝ}
    [NullSingletonClass μ_b] (heff : M.IsExPostEfficient) (v_s : ℝ) :
    M.interimSellerTrade μ_b v_s = μ_b.real (Ici v_s) := by
  rw [interimSellerTrade, ← integral_indicator_one measurableSet_Ici]
  exact integral_congr_ae (Filter.Eventually.mono (compl_mem_ae_iff.2 (measure_singleton v_s))
    fun v_b hne => (lt_or_gt_of_ne hne).elim (fun h => by simp [(heff v_b v_s).2 h, not_le.2 h])
      (fun h => by simp [(heff v_b v_s).1 h, h.le]))

private theorem measurable_measureReal_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable fun t => μ.real (Iic t) :=
  Monotone.measurable fun _ _ h => measureReal_mono (Iic_subset_Iic.2 h)

private theorem measurable_measureReal_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Measurable fun t => μ.real (Ici t) :=
  Antitone.measurable fun _ _ h => measureReal_mono (Ici_subset_Ici.2 h)

private theorem integrableOn_Ioc_of_unit {f : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1) (a b : ℝ) : IntegrableOn f (Ioc a b) :=
  integrable_of_le_of_le hf.aestronglyMeasurable (.of_forall h0) (.of_forall h1)
    (integrable_const _) (integrable_const _)

private theorem integrableOn_Ici_mul_Iic (μ_b μ_s : Measure ℝ)
    [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s] (c d : ℝ) :
    IntegrableOn (fun t => μ_b.real (Ici t) * μ_s.real (Iic t)) (Ioc c d) :=
  integrableOn_Ioc_of_unit
    ((measurable_measureReal_Ici μ_b).mul (measurable_measureReal_Iic μ_s))
    (fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
    (fun _ => (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans
      measureReal_le_one) c d

/-- Layer-cake identity for expected gains from trade:
`E[v_b · 1_{v_s ≤ v_b}] − E[v_s · 1_{v_s ≤ v_b}]
  = ∫_{min a_b a_s}^{max b_b b_s} μ_b([t, ∞)) · μ_s((−∞, t]) dt`. -/
private theorem integral_gains_from_trade {μ_b μ_s : Measure ℝ}
    [IsFiniteMeasure μ_b] [IsFiniteMeasure μ_s] {a_b b_b a_s b_s : ℝ}
    (hb : ∀ᵐ v ∂μ_b, v ∈ Icc a_b b_b) (hs : ∀ᵐ v ∂μ_s, v ∈ Icc a_s b_s) :
    (∫ v_b, v_b * μ_s.real (Iic v_b) ∂μ_b) - (∫ v_s, v_s * μ_b.real (Ici v_s) ∂μ_s) =
      ∫ t in Ioc (min a_b a_s) (max b_b b_s), μ_b.real (Ici t) * μ_s.real (Iic t) := by
  set L := min a_b a_s
  set U := max b_b b_s
  set S : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  set T : Set ((ℝ × ℝ) × ℝ) := {q | q.1.2 ≤ q.2 ∧ q.2 ≤ q.1.1}
  have hbox : ∀ᵐ p ∂(μ_b.prod μ_s), p.1 ∈ Icc L U ∧ p.2 ∈ Icc L U :=
    ((Measure.quasiMeasurePreserving_fst (ν := μ_s)).ae
      (hb.mono fun _ h => ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩)).and
    ((Measure.quasiMeasurePreserving_snd (μ := μ_b)).ae
      (hs.mono fun _ h => ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩))
  have hint_S {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hfLU : ∀ᵐ p ∂(μ_b.prod μ_s), f p ∈ Icc L U) :
      Integrable (S.indicator f) (μ_b.prod μ_s) :=
    (Integrable.of_bound hf.aestronglyMeasurable (max |L| |U|)
      (hfLU.mono fun _ hp => abs_le_max_abs_abs hp.1 hp.2)).indicator
      (measurableSet_le measurable_snd measurable_fst)
  have h1int := hint_S measurable_fst (hbox.mono fun _ h => h.1)
  have h2int := hint_S measurable_snd (hbox.mono fun _ h => h.2)
  rw [← (integral_prod _ h1int).trans (integral_congr_ae (.of_forall fun _ =>
      (integral_indicator_const _ measurableSet_Iic).trans (mul_comm _ _))),
    ← (integral_prod_symm _ h2int).trans (integral_congr_ae (.of_forall fun _ =>
      (integral_indicator_const _ measurableSet_Ici).trans (mul_comm _ _))),
    ← integral_sub h1int h2int]
  calc ∫ p, (S.indicator Prod.fst p - S.indicator Prod.snd p) ∂(μ_b.prod μ_s)
    _ = ∫ p, (∫ t in Ioc L U, T.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, t)) ∂(μ_b.prod μ_s) := by
        refine integral_congr_ae (hbox.mono fun p ⟨hp1, hp2⟩ => ?_)
        dsimp only
        rw [show (fun t => T.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, t)) =
              (Icc p.2 p.1).indicator 1 from funext fun _ => rfl,
          integral_indicator_one measurableSet_Icc, Measure.restrict_congr_set Ioc_ae_eq_Icc,
          measureReal_def, Measure.restrict_apply measurableSet_Icc,
          (inter_eq_left (s := Icc p.2 p.1) (t := Icc L U)).2
            fun _ ht => ⟨hp2.1.trans ht.1, ht.2.trans hp1.2⟩,
          Real.volume_Icc, ENNReal.toReal_ofReal']
        by_cases hle : p.2 ≤ p.1
        · simp [S, hle]
        · simp [S, hle, max_eq_right (sub_nonpos.2 (le_of_not_ge hle))]
    _ = ∫ t in Ioc L U, ∫ p, T.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, t) ∂(μ_b.prod μ_s) :=
        integral_integral_swap (μ := μ_b.prod μ_s) (ν := volume.restrict (Ioc L U))
          ((integrable_const (1 : ℝ)).indicator
            ((measurableSet_le (measurable_snd.comp measurable_fst) measurable_snd).inter
              (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))))
    _ = ∫ t in Ioc L U, μ_b.real (Ici t) * μ_s.real (Iic t) :=
        setIntegral_congr_fun measurableSet_Ioc fun t _ => by
          rw [show (fun p : ℝ × ℝ => T.indicator (1 : (ℝ × ℝ) × ℝ → ℝ) (p, t)) =
              fun p => (Ici t).indicator (1 : ℝ → ℝ) p.1 * (Iic t).indicator (1 : ℝ → ℝ) p.2 from
              funext fun p => by
                by_cases h1 : t ≤ p.1 <;> by_cases h2 : p.2 ≤ t <;> simp [T, h1, h2],
            integral_prod_mul, integral_indicator_one measurableSet_Ici,
            integral_indicator_one measurableSet_Iic]

/-- Budget-surplus identity extending the display after Theorem 3 in
[§5, p. 279][MyersonSatterthwaite1983] to atomless laws. For independent
atomless laws supported on `[a_b, b_b]` and `[a_s, b_s]` with `max a_b a_s ≤ min b_b b_s`, every
BIC, ex-post efficient mechanism with integrable payments satisfies
`E[p_b − p_s] + U_b(a_b) + U_s(b_s) = − ∫_{max a_b a_s}^{min b_b b_s} μ_b([t, ∞)) μ_s((−∞, t])`. -/
theorem IsBIC.budget_surplus_eq_of_isExPostEfficient {M : Mechanism}
    {μ_b μ_s : Measure ℝ} [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    [NullSingletonClass μ_b] [NullSingletonClass μ_s] {a_b b_b a_s b_s : ℝ}
    (hb_supp : ∀ᵐ v ∂μ_b, v ∈ Icc a_b b_b) (hs_supp : ∀ᵐ v ∂μ_s, v ∈ Icc a_s b_s)
    (hover : max a_b a_s ≤ min b_b b_s)
    (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment) (μ_b.prod μ_s))
    (hps : Integrable (Function.uncurry M.sellerPayment) (μ_b.prod μ_s)) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2) ∂(μ_b.prod μ_s) +
      M.interimBuyerUtility μ_s a_b + M.interimSellerUtility μ_b b_s =
      - ∫ t in Ioc (max a_b a_s) (min b_b b_s), μ_b.real (Ici t) * μ_s.real (Iic t) := by
  have hint_pay {ν : Measure ℝ} [IsProbabilityMeasure ν] {a b u s I : ℝ} {P f c d : ℝ → ℝ}
      (hsupp : ∀ᵐ v ∂ν, v ∈ Icc a b) (hf : Measurable f) (h0 : ∀ t, 0 ≤ f t) (h1 : ∀ t, f t ≤ 1)
      (hc : AEMeasurable c ν) (hd : AEMeasurable d ν)
      (hcd : ∀ᵐ v ∂ν, c v ∈ Icc a b ∧ d v ∈ Icc a b)
      (hI : IntegrableOn f (Ioc a b) → ∫ v, (∫ t in c v..d v, f t) ∂ν = I)
      (hP : ∀ᵐ v ∂ν, P v = v * f v + s * u + s * ∫ t in c v..d v, f t) :
      ∫ v, P v ∂ν = (∫ v, v * f v ∂ν) + s * u + s * I := by
    have hi1 : Integrable (fun v => v * f v) ν :=
      Integrable.of_bound (by fun_prop) (max |a| |b|) (hsupp.mono fun v hv => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h0 v)]
        exact (mul_le_of_le_one_right (abs_nonneg _) (h1 v)).trans (abs_le_max_abs_abs hv.1 hv.2))
    have hfI := integrableOn_Ioc_of_unit hf h0 h1 a b
    rw [integral_congr_ae hP,
      integral_add (f := fun v => v * f v + s * u) (hi1.add (integrable_const _))
        ((integrable_intervalIntegral hc hd hcd hfI).const_mul s),
      integral_add hi1 (integrable_const _), integral_const, probReal_univ, one_smul,
      integral_const_mul, hI hfI]
  set g : ℝ → ℝ := fun t => μ_b.real (Ici t) * μ_s.real (Iic t)
  have hEb := hint_pay (P := M.interimBuyerPayment μ_s) (s := -1)
    (u := M.interimBuyerUtility μ_s a_b) (c := fun _ => a_b) (d := fun v => v) hb_supp
    (measurable_measureReal_Iic μ_s) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    aemeasurable_const aemeasurable_id (hb_supp.mono fun _ hv => ⟨⟨le_rfl, hv.1.trans hv.2⟩, hv⟩)
    (integral_intervalIntegral_eq_integral_measureReal_Ici_mul hb_supp)
    (hb_supp.mono fun v_b hv => by
      have hu := hBIC.interimBuyerUtility_eq hv
      rw [interimBuyerUtility, heff.interimBuyerTrade_eq v_b,
        intervalIntegral.integral_congr fun t _ => heff.interimBuyerTrade_eq t] at hu
      linarith)
  have hEs := hint_pay (P := M.interimSellerPayment μ_b) (s := 1)
    (u := M.interimSellerUtility μ_b b_s) (c := fun v => v) (d := fun _ => b_s) hs_supp
    (measurable_measureReal_Ici μ_b) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
    aemeasurable_id aemeasurable_const (hs_supp.mono fun _ hv => ⟨hv, ⟨hv.1.trans hv.2, le_rfl⟩⟩)
    (fun hfI => (integral_intervalIntegral_eq_integral_measureReal_Iic_mul hs_supp
      hfI).trans (setIntegral_congr_fun measurableSet_Ioc fun _ _ => mul_comm _ _))
    (hs_supp.mono fun v_s hv => by
      have hu := hBIC.interimSellerUtility_eq hv
      rw [interimSellerUtility, heff.interimSellerTrade_eq v_s,
        intervalIntegral.integral_congr fun t _ => heff.interimSellerTrade_eq t] at hu
      linarith)
  have hg0 : ∀ t ∉ Ioc a_s b_b, g t = 0 := fun t ht => by
    rcases not_and_or.1 ht with hta | htb
    · simp only [g, measureReal_def, (compl_mem_ae_iff (s := Iic t)).1 <|
        (hs_supp.and (compl_mem_ae_iff.2 (measure_singleton a_s))).mono fun _ ⟨hv, hne⟩ h =>
          hne (le_antisymm (h.trans (not_lt.1 hta)) hv.1), ENNReal.toReal_zero, mul_zero]
    · simp only [g, measureReal_def, (compl_mem_ae_iff (s := Ici t)).1 <|
        hb_supp.mono fun _ hv h => not_lt.2 hv.2 ((not_le.1 htb).trans_le h),
        ENNReal.toReal_zero, zero_mul]
  have htrim {c d : ℝ} : ∫ t in Ioc c d, g t = ∫ t in Ioc (max c a_s) (min d b_b), g t := by
    rw [← Ioc_inter_Ioc, ← integral_indicator measurableSet_Ioc,
      ← integral_indicator (measurableSet_Ioc.inter measurableSet_Ioc)]
    exact integral_congr_ae (.of_forall fun t => by
      by_cases ht : t ∈ Ioc a_s b_b <;> simp [indicator_apply, ht, hg0])
  have hsplit {x : ℝ} (hx : max a_b a_s ≤ x) : ∫ t in Ioc a_s x, g t =
      (∫ t in Ioc a_s (max a_b a_s), g t) + ∫ t in Ioc (max a_b a_s) x, g t := by
    rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (integrableOn_Ici_mul_Iic μ_b μ_s _ _) (integrableOn_Ici_mul_Iic μ_b μ_s _ _),
      Ioc_union_Ioc_eq_Ioc (le_max_right _ _) hx]
  have hgains := integral_gains_from_trade hb_supp hs_supp
  rw [htrim (c := min a_b a_s) (d := max b_b b_s), max_eq_right (min_le_right _ _),
    min_eq_right (le_max_left _ _)] at hgains
  rw [htrim (c := a_b) (d := b_b), min_self] at hEb
  rw [htrim (c := a_s) (d := b_s), max_self, min_comm] at hEs
  rw [integral_sub (f := fun p : ℝ × ℝ => M.buyerPayment p.1 p.2)
    (g := fun p : ℝ × ℝ => M.sellerPayment p.1 p.2) hpb hps,
    integral_prod (f := fun p : ℝ × ℝ => M.buyerPayment p.1 p.2) hpb,
    integral_prod_symm (f := fun p : ℝ × ℝ => M.sellerPayment p.1 p.2) hps]
  change (∫ v_b, M.interimBuyerPayment μ_s v_b ∂μ_b) -
    (∫ v_s, M.interimSellerPayment μ_b v_s ∂μ_s) + _ + _ = _
  linarith [hsplit (hover.trans (min_le_left _ _)), hsplit hover]

/-- The budget-surplus identity forces a strict expected deficit for every BIC, interim IR,
ex-post efficient bilateral trade mechanism with integrable payments when the independent buyer
and seller laws have positive densities on intervals with overlapping interiors. -/
theorem budget_surplus_neg_of_hasValueDensityOn {M : Mechanism}
    {μ_b μ_s : Measure ℝ} [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    {f_b f_s : ℝ → NNReal} {a_b b_b a_s b_s : ℝ}
    (hμ_b : HasValueDensityOn μ_b f_b a_b b_b) (hμ_s : HasValueDensityOn μ_s f_s a_s b_s)
    (hover : max a_b a_s < min b_b b_s)
    (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hIR : M.IsInterimIR μ_b μ_s a_b b_b a_s b_s)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment) (μ_b.prod μ_s))
    (hps : Integrable (Function.uncurry M.sellerPayment) (μ_b.prod μ_s)) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2) ∂(μ_b.prod μ_s) < 0 := by
  have := hμ_b.nullSingletonClass
  have := hμ_s.nullSingletonClass
  have heq := hBIC.budget_surplus_eq_of_isExPostEfficient hμ_b.ae_mem hμ_s.ae_mem hover.le
    heff hpb hps
  have hg_pos :
      0 < ∫ t in Ioc (max a_b a_s) (min b_b b_s), μ_b.real (Ici t) * μ_s.real (Iic t) := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (.of_forall fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
      (integrableOn_Ici_mul_Iic μ_b μ_s _ _)]
    refine (Real.volume_Ioo ▸ ENNReal.ofReal_pos.2 (sub_pos.2 hover)).trans_le
      (measure_mono fun t ht => ?_)
    have h1 := hμ_b.measureReal_Ici_pos
      ⟨(le_max_left a_b a_s).trans_lt ht.1, ht.2.trans_le (min_le_left b_b b_s)⟩
    have h2 := hμ_s.measureReal_Iic_pos
      ⟨(le_max_right a_b a_s).trans_lt ht.1, ht.2.trans_le (min_le_right b_b b_s)⟩
    exact ⟨(by positivity : 0 < μ_b.real (Ici t) * μ_s.real (Iic t)).ne', ht.1, ht.2.le⟩
  linarith [hIR.buyer_nonneg a_b
      ⟨le_rfl, (le_max_left _ _).trans (hover.le.trans (min_le_left _ _))⟩,
    hIR.seller_nonneg b_s
      ⟨(le_max_right _ _).trans (hover.le.trans (min_le_right _ _)), le_rfl⟩]

/-- As a consequence of the strict expected deficit, no BIC, interim IR, ex-post efficient
bilateral trade mechanism is ex-ante weakly budget-balanced when the independent buyer and seller
laws have positive densities on intervals with overlapping interiors. -/
theorem not_isExAnteBudgetBalanced_of_hasValueDensityOn {M : Mechanism}
    {μ_b μ_s : Measure ℝ} [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    {f_b f_s : ℝ → NNReal} {a_b b_b a_s b_s : ℝ}
    (hμ_b : HasValueDensityOn μ_b f_b a_b b_b) (hμ_s : HasValueDensityOn μ_s f_s a_s b_s)
    (hover : max a_b a_s < min b_b b_s)
    (hBIC : M.IsBIC μ_b μ_s a_b b_b a_s b_s) (hIR : M.IsInterimIR μ_b μ_s a_b b_b a_s b_s)
    (heff : M.IsExPostEfficient) :
    ¬ M.IsExAnteBudgetBalanced μ_b μ_s :=
  fun hBB => not_le.2 (budget_surplus_neg_of_hasValueDensityOn hμ_b hμ_s hover hBIC hIR heff
    hBB.buyerPayment_integrable hBB.sellerPayment_integrable) hBB.surplus_nonneg

/-! ### Explicit `Uniform[0, 1]` calculation (`−1/6` deficit) -/

/-- For independent `Uniform[0, 1]` buyer and seller valuations, every BIC, ex-post efficient
mechanism with integrable payments satisfies
`E[p_b − p_s] + U_b(0) + U_s(1) = −1/6`. -/
theorem budget_surplus_uniform_eq {M : Mechanism}
    (hBIC : M.IsBIC (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))))
    (hps : Integrable (Function.uncurry M.sellerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1)))) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2)
        ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))) +
      M.interimBuyerUtility (volume.restrict (Icc 0 1)) 0 +
      M.interimSellerUtility (volume.restrict (Icc 0 1)) 1 = -(1 / 6) := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hdens := hasValueDensityOn_of_hasValueDensity SingleParameter.hasValueDensity_uniform
  have := hdens.nullSingletonClass
  rw [hBIC.budget_surplus_eq_of_isExPostEfficient hdens.ae_mem hdens.ae_mem (by norm_num)
    heff hpb hps, max_self, min_self]
  congr 1
  rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t => t - t ^ 2) fun t ht => by
      rw [measureReal_def, measureReal_def, Measure.restrict_apply measurableSet_Ici,
        Measure.restrict_apply measurableSet_Iic,
        (Set.ext fun _ => by grind [ht.1] : Ici t ∩ Icc (0 : ℝ) 1 = Icc t 1),
        (Set.ext fun _ => by grind [ht.2] : Iic t ∩ Icc (0 : ℝ) 1 = Icc 0 t),
        Real.volume_Icc, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (sub_nonneg.2 ht.2),
        ENNReal.toReal_ofReal ht.1.le]
      ring,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1), integral_id, integral_pow]
  norm_num

/-- For independent `Uniform[0, 1]` types, the budget-surplus identity gives an expected deficit
of at least `1/6` for every BIC, interim IR, ex-post efficient bilateral trade mechanism with
integrable payments. -/
theorem budget_surplus_uniform_le_neg_one_sixth {M : Mechanism}
    (hBIC : M.IsBIC (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (hIR : M.IsInterimIR (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (heff : M.IsExPostEfficient)
    (hpb : Integrable (Function.uncurry M.buyerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))))
    (hps : Integrable (Function.uncurry M.sellerPayment)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1)))) :
    ∫ p, (M.buyerPayment p.1 p.2 - M.sellerPayment p.1 p.2)
        ∂((volume.restrict (Icc (0 : ℝ) 1)).prod (volume.restrict (Icc 0 1))) ≤ -(1 / 6) := by
  linarith [budget_surplus_uniform_eq hBIC heff hpb hps,
    hIR.buyer_nonneg 0 ⟨le_rfl, zero_le_one⟩, hIR.seller_nonneg 1 ⟨zero_le_one, le_rfl⟩]

/-- On `Uniform[0, 1] × Uniform[0, 1]`, no BIC, interim IR, ex-post efficient bilateral trade
mechanism is ex-ante weakly budget-balanced. -/
theorem not_isExAnteBudgetBalanced_uniform {M : Mechanism}
    (hBIC : M.IsBIC (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (hIR : M.IsInterimIR (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) 0 1 0 1)
    (heff : M.IsExPostEfficient) :
    ¬ M.IsExAnteBudgetBalanced (volume.restrict (Icc 0 1)) (volume.restrict (Icc 0 1)) :=
  fun hBB => absurd
    (hBB.surplus_nonneg.trans (budget_surplus_uniform_le_neg_one_sixth hBIC hIR heff
      hBB.buyerPayment_integrable hBB.sellerPayment_integrable))
    (by norm_num)

end Mechanism

/-! ### A fixed transfer on price-separated supports -/

/-- Trade occurs whenever the reported cost satisfies `v_s ≤ v_b`, with the buyer paying `c`
directly to the seller. On type intervals separated by `b_s ≤ c ≤ a_b`, this rule agrees with
trading whenever both agents accept price `c`. -/
@[expose] noncomputable def fixedPrice (c : ℝ) : Mechanism where
  trade v_b v_s := if v_s ≤ v_b then 1 else 0
  buyerPayment v_b v_s := if v_s ≤ v_b then c else 0
  sellerPayment v_b v_s := if v_s ≤ v_b then c else 0

theorem fixedPrice_isExPostEfficient (c : ℝ) : (fixedPrice c).IsExPostEfficient :=
  fun _ _ => ⟨fun h => ite_eq_left h.le, fun h => ite_eq_right (not_le.2 h)⟩

theorem fixedPrice_isExAnteBudgetBalanced (c : ℝ) (μ_b μ_s : Measure ℝ)
    [IsFiniteMeasure μ_b] [IsFiniteMeasure μ_s] :
    (fixedPrice c).IsExAnteBudgetBalanced μ_b μ_s := by
  have hint : Integrable (fun p : ℝ × ℝ => if p.2 ≤ p.1 then c else 0) (μ_b.prod μ_s) :=
    Integrable.of_bound
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst) measurable_const
        measurable_const).aestronglyMeasurable
      ‖c‖ (.of_forall fun p => by split_ifs <;> simp)
  exact ⟨hint, hint, by simp [fixedPrice]⟩

/-- When supports are separated by `c` (`b_s ≤ c ≤ a_b`), `fixedPrice c` always trades on the
support and is BIC and interim IR (as well as ex-post efficient and strictly budget-balanced). -/
theorem fixedPrice_isBIC_and_isInterimIR {μ_b μ_s : Measure ℝ}
    [IsProbabilityMeasure μ_b] [IsProbabilityMeasure μ_s]
    {a_b b_b a_s b_s c : ℝ} (hbc : b_s ≤ c) (hca : c ≤ a_b)
    (hb_supp : ∀ᵐ v ∂μ_b, v ∈ Icc a_b b_b) (hs_supp : ∀ᵐ v ∂μ_s, v ∈ Icc a_s b_s) :
    (fixedPrice c).IsBIC μ_b μ_s a_b b_b a_s b_s ∧
      (fixedPrice c).IsInterimIR μ_b μ_s a_b b_b a_s b_s := by
  have hI {ν : Measure ℝ} [IsProbabilityMeasure ν] {c₀ : ℝ} {p : ℝ → Prop} [DecidablePred p]
      (hp : ∀ᵐ x ∂ν, p x) :
      Integrable (fun x => if p x then c₀ else 0) ν ∧ ∫ x, (if p x then c₀ else 0) ∂ν = c₀ :=
    ⟨(integrable_const c₀).congr (hp.mono fun _ h => (ite_eq_left h).symm), by
      rw [integral_congr_ae (hp.mono fun _ h => ite_eq_left h), integral_const, probReal_univ,
        one_smul]⟩
  have hb {v : ℝ} (hv : v ∈ Icc a_b b_b) : ∀ᵐ s ∂μ_s, s ≤ v :=
    hs_supp.mono fun _ h => h.2.trans (hbc.trans (hca.trans hv.1))
  have hs {v : ℝ} (hv : v ∈ Icc a_s b_s) : ∀ᵐ b ∂μ_b, v ≤ b :=
    hb_supp.mono fun _ h => hv.2.trans (hbc.trans (hca.trans h.1))
  exact ⟨⟨fun _ hv => (hI (hb hv)).1, fun _ hv => (hI (hb hv)).1,
      fun _ hv => (hI (hs hv)).1, fun _ hv => (hI (hs hv)).1,
      fun v hv w hw => by
        simp only [Mechanism.interimBuyerTrade, Mechanism.interimBuyerPayment, fixedPrice,
          (hI (hb hv)).2, (hI (hb hw)).2, le_refl],
      fun v hv w hw => by
        simp only [Mechanism.interimSellerTrade, Mechanism.interimSellerPayment, fixedPrice,
          (hI (hs hv)).2, (hI (hs hw)).2, le_refl]⟩,
    ⟨fun _ hv => (hI (hb hv)).1, fun _ hv => (hI (hb hv)).1,
      fun _ hv => (hI (hs hv)).1, fun _ hv => (hI (hs hv)).1,
      fun v hv => by
        simp only [Mechanism.interimBuyerUtility, Mechanism.interimBuyerTrade,
          Mechanism.interimBuyerPayment, fixedPrice, (hI (hb hv)).2]
        linarith [hv.1],
      fun v hv => by
        simp only [Mechanism.interimSellerUtility, Mechanism.interimSellerTrade,
          Mechanism.interimSellerPayment, fixedPrice, (hI (hs hv)).2]
        linarith [hv.2]⟩⟩

/-! ### Regression witnesses for integrability guards -/

private theorem not_integrable_inv_Icc :
    ¬ Integrable (fun x : ℝ => if x = 0 then (0 : ℝ) else x⁻¹) (volume.restrict (Icc 0 1)) := by
  intro hint
  have hIoc : IntegrableOn (fun x : ℝ => x⁻¹) (Ioc (0 : ℝ) 1) volume :=
    (hint.mono_measure (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)).congr <|
      (ae_restrict_mem measurableSet_Ioc).mono fun x hx => by simp [ne_of_gt hx.1]
  have hnot : ¬ IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    simp [intervalIntegrable_inv_iff]
  exact hnot ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hIoc)

/-- Positive regression witness: on price-separated uniform supports, `fixedPrice (3 / 2)` satisfies
all four bilateral-trade predicates simultaneously. -/
private example :
    let μ_b : Measure ℝ := volume.restrict (Icc 2 3)
    let μ_s : Measure ℝ := volume.restrict (Icc 0 1)
    (fixedPrice (3 / 2)).IsBIC μ_b μ_s 2 3 0 1 ∧
      (fixedPrice (3 / 2)).IsInterimIR μ_b μ_s 2 3 0 1 ∧
      (fixedPrice (3 / 2)).IsExPostEfficient ∧
      (fixedPrice (3 / 2)).IsExAnteBudgetBalanced μ_b μ_s := by
  let μ_b : Measure ℝ := volume.restrict (Icc 2 3)
  let μ_s : Measure ℝ := volume.restrict (Icc 0 1)
  have : IsProbabilityMeasure μ_b := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    norm_num⟩
  have : IsProbabilityMeasure μ_s := ⟨by simp [μ_s]⟩
  have ⟨hBIC, hIR⟩ := fixedPrice_isBIC_and_isInterimIR (μ_b := μ_b) (μ_s := μ_s) (c := 3 / 2)
    (by norm_num) (by norm_num) (ae_restrict_mem measurableSet_Icc)
    (ae_restrict_mem measurableSet_Icc)
  exact ⟨hBIC, hIR, fixedPrice_isExPostEfficient _, fixedPrice_isExAnteBudgetBalanced _ _ _⟩

/-- Negative regression witness: an oscillatory non-integrable seller payment with integrable
per-type slices is rejected by `IsExAnteBudgetBalanced`. -/
private example :
    let μU : Measure ℝ := volume.restrict (Icc 0 1)
    let M₁ : Mechanism :=
      { trade := fun v_b v_s => if v_s ≤ v_b then 1 else 0
        buyerPayment := fun v_b _ => v_b ^ 2 / 2
        sellerPayment := fun v_b v_s =>
          (1 - v_s ^ 2) / 2 + if v_s = 0 then 0 else if v_b < 1 / 2 then v_s⁻¹ else -(v_s⁻¹) }
    ¬ M₁.IsExAnteBudgetBalanced μU μU := by
  intro μU M₁ hBB
  have : IsProbabilityMeasure μU := ⟨by simp [μU]⟩
  have hsmooth : Integrable (fun p : ℝ × ℝ => (1 - p.2 ^ 2) / 2) (μU.prod μU) :=
    Integrable.of_bound (by fun_prop) 1 <|
      ((Measure.quasiMeasurePreserving_snd (μ := μU) (ν := μU)).ae
        (ae_restrict_mem measurableSet_Icc)).mono fun p hp => by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> nlinarith [hp.1, hp.2]
  have hnorm : Integrable (fun p : ℝ × ℝ => if p.2 = 0 then (0 : ℝ) else p.2⁻¹) (μU.prod μU) := by
    refine (hBB.sellerPayment_integrable.sub hsmooth).norm.congr ?_
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := μU) (ν := μU)).ae
      (ae_restrict_mem measurableSet_Icc)] with p hp
    have hsub : M₁.sellerPayment p.1 p.2 - (1 - p.2 ^ 2) / 2 =
        if p.2 = 0 then 0 else if p.1 < 1 / 2 then p.2⁻¹ else -(p.2⁻¹) := by
      dsimp [M₁]
      ring
    rw [Pi.sub_apply, Function.uncurry_apply_pair, hsub, Real.norm_eq_abs]
    split_ifs with h0 _
    · simp
    · exact abs_of_pos (inv_pos.2 (lt_of_le_of_ne hp.1 (Ne.symm h0)))
    · rw [abs_neg]
      exact abs_of_pos (inv_pos.2 (lt_of_le_of_ne hp.1 (Ne.symm h0)))
  exact not_integrable_inv_Icc <| hnorm.integral_prod_right.congr
    (.of_forall fun _ => by simp [integral_const, probReal_univ])

/-- Negative regression witness: an always-negative-utility, strictly-dominated mechanism with
non-integrable payment slices is rejected by both `IsBIC` and `IsInterimIR`. -/
private example :
    let μU : Measure ℝ := volume.restrict (Icc 0 1)
    let M₂ : Mechanism :=
      { trade := fun _ _ => 0
        buyerPayment := fun v_b v_s =>
          (if v_b = 0 then 0 else 100) + if v_s ≤ 0 then 1 else 1 + v_s⁻¹
        sellerPayment := fun v_b _ => -(if v_b ≤ 0 then 1 else 1 + v_b⁻¹) }
    (∀ v_b v_s, 0 ≤ v_s → v_b * M₂.trade v_b v_s - M₂.buyerPayment v_b v_s ≤ -1) ∧
      ¬ M₂.IsBIC μU μU 0 1 0 1 ∧ ¬ M₂.IsInterimIR μU μU 0 1 0 1 := by
  intro μU M₂
  have : IsProbabilityMeasure μU := ⟨by simp [μU]⟩
  have hnot : ¬ Integrable (fun v_s => M₂.buyerPayment 0 v_s) μU := fun hint =>
    not_integrable_inv_Icc <| (hint.sub (integrable_const (1 : ℝ))).congr <|
      (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
        by_cases h0 : x = 0
        · simp [M₂, h0]
        · simp [M₂, h0, not_le.2 (lt_of_le_of_ne hx.1 (Ne.symm h0))]
  refine ⟨fun v_b v_s _ => ?_, fun h => hnot (h.buyerPayment_integrable 0 ⟨le_rfl, zero_le_one⟩),
    fun h => hnot (h.buyerPayment_integrable 0 ⟨le_rfl, zero_le_one⟩)⟩
  dsimp [M₂]
  have h1 : (0 : ℝ) ≤ if v_b = 0 then 0 else 100 := by split_ifs <;> norm_num
  have h2 : (1 : ℝ) ≤ if v_s ≤ 0 then 1 else 1 + v_s⁻¹ := by
    split_ifs with h
    · exact le_rfl
    · linarith [inv_pos.2 (lt_of_not_ge h)]
  linarith

/-- Negative regression witness: an always-deficit mechanism (`p_b − p_s ≤ −1` everywhere) with
non-integrable seller payment is rejected by `IsExAnteBudgetBalanced`. -/
private example :
    let μU : Measure ℝ := volume.restrict (Icc 0 1)
    let M₃ : Mechanism :=
      { trade := fun _ _ => 0
        buyerPayment := fun _ _ => 0
        sellerPayment := fun v_b _ => if v_b ≤ 0 then 1 else 1 + v_b⁻¹ }
    (∀ v_b v_s, M₃.buyerPayment v_b v_s - M₃.sellerPayment v_b v_s ≤ -1) ∧
      ¬ M₃.IsExAnteBudgetBalanced μU μU := by
  intro μU M₃
  have : IsProbabilityMeasure μU := ⟨by simp [μU]⟩
  refine ⟨fun v_b _ => ?_, fun hBB => ?_⟩
  · dsimp [M₃]
    split_ifs with h
    · norm_num
    · linarith [inv_pos.2 (lt_of_not_ge h)]
  · have h1 : Integrable (fun v_b : ℝ => if v_b ≤ 0 then (1 : ℝ) else 1 + v_b⁻¹) μU :=
      hBB.sellerPayment_integrable.integral_prod_left.congr
        (.of_forall fun _ => by simp [M₃, integral_const, probReal_univ])
    exact not_integrable_inv_Icc <| (h1.sub (integrable_const (1 : ℝ))).congr <|
      (ae_restrict_mem measurableSet_Icc).mono fun x hx => by
        by_cases h0 : x = 0
        · simp [h0]
        · simp [h0, not_le.2 (lt_of_le_of_ne hx.1 (Ne.symm h0))]

end Cslib.GameTheory.BilateralTrade
