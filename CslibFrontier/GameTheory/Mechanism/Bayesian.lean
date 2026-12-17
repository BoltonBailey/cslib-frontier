/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Revenue
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# Bayes–Nash equilibrium and revenue equivalence

A sealed-bid mechanism `M : SingleParameter.Mechanism ι` is played by bidders with independent
private valuations: bidder `i`'s valuation is drawn from `μ i`, a distribution on `[0, h i]`, and
bidder `i` bids `β i v` when its valuation is `v`. This is the *independent single-dimensional
game* of [Hartline2021], Chapter 2, §2.4, with linear utility `v · x − p` (Definition 2.4.1).

From bidder `i`'s interim point of view (its own valuation known, the others drawn from the
prior and bidding according to `β`), a bid `z` wins `i` the expected allocation
`x̃ᵢ(z) = E_{v₋ᵢ}[xᵢ(z, β₋ᵢ(v₋ᵢ))]` and costs the expected payment `p̃ᵢ(z)`
(`Mechanism.interimAllocation`, `Mechanism.interimPayment`); Hartline writes `xᵢ(vᵢ) = x̃ᵢ(βᵢ(vᵢ))`
and `pᵢ(vᵢ) = p̃ᵢ(βᵢ(vᵢ))` for the interim rules indexed by values (§2.4). Both expectations are
integrals over the product prior `Measure.pi μ` in which coordinate `i` is overwritten; when the
`μ j` are probability measures this is the expectation over `v₋ᵢ`.

## Conventions

* **Support.** Types range over `[0, h i]`, the support of `HasValueDensity (μ i) (f i) (h i)`.
  The equilibrium condition is required for *every* type in `[0, h i]`, not only almost every one.
* **Deviations.** As in `Mechanism.IsDSIC`, legal bids are the nonnegative reals: strategies must
  prescribe a nonnegative bid to every type in the support, and a type may deviate to any bid
  `z ≥ 0`, inside or outside the range of its strategy.
* **Integrability.** The interim rules are Bochner integrals, which are `0` when the integrand is
  not integrable. The characterization below is purely about the interim rules and needs no
  integrability; `IsBayesNash` certifies all deviations. Revenue formulas assume integrable
  payments and measurable, bounded
  allocations, as in `CslibFrontier.GameTheory.Mechanism.Revenue`.

## Main definitions

* `SingleParameter.Mechanism.interimAllocation`, `SingleParameter.Mechanism.interimPayment`: the
  interim rules `x̃ᵢ(z)`, `p̃ᵢ(z)` at bid `z`.
* `SingleParameter.Mechanism.InterimOptimal` compares the raw interim rules.
* `SingleParameter.Mechanism.IsBayesNash` requires probability priors on the stated supports
  and integrable allocations and payments at every legal deviation ([Hartline2021],
  Definition 2.3.2).

## Main results

* `SingleParameter.IsTruthfulOn.payment_eq`, `SingleParameter.isTruthfulOn_of_payment_eq`: on an
  interval `[0, h]`, the one-dimensional incentive constraints `SingleParameter.IsTruthfulOn` hold
  if and only if `X` is monotone and `P(v) = P(0) + v X(v) − ∫₀ᵛ X` (monotonicity is
  `SingleParameter.IsTruthfulOn.monotoneOn`). This specializes the general interval
  characterization in `CslibFrontier.GameTheory.Mechanism.Myerson` to `[0, h]`.
* `SingleParameter.Mechanism.InterimOptimal.monotoneOn`,
  `SingleParameter.Mechanism.InterimOptimal.interimPayment_eq`: **interim optimality**
  ([Hartline2021], Theorem 2.5.1, "only if"): each interim allocation rule
  `xᵢ` is monotone on `[0, hᵢ]` and `pᵢ(v) = pᵢ(0) + v xᵢ(v) − ∫₀ᵛ xᵢ`.
* `SingleParameter.Mechanism.interimOptimal_iff`: the converse (Theorem 2.5.1, "if"). Hartline
  assumes
  the strategies are onto the bid space; we assume instead that every legal bid is weakly
  dominated, for each type, by the bid of some type in the support. Onto strategies satisfy this
  with equality, and it also covers strategies that are not onto, such as the first-price
  equilibrium (compare [Hartline2021], Example 2.8.1 (v)(b)).
* `SingleParameter.Mechanism.IsDSIC.interimOptimal_id`: in every DSIC mechanism, under any product
  prior supported on `[0, ∞)` for which the interim allocation and payment integrands are
  integrable, truthful bidding satisfies the interim inequalities.
* `SingleParameter.Mechanism.IsDSIC.isBayesNash_id`: with probability priors supported on
  `[0, hᵢ]` and integrability for every legal deviation, truthfulness is a Bayes–Nash equilibrium.
* `SingleParameter.Mechanism.InterimOptimal.integral_payment_eq_integral_interimAllocation`,
  `SingleParameter.Mechanism.InterimOptimal.integral_sum_payment_eq`: under interim optimality
  bidder `i`'s expected payment is `pᵢ(0) + E[φᵢ(vᵢ) xᵢ(vᵢ)]` for its interim allocation rule `xᵢ`,
  and the expected revenue is `∑ᵢ pᵢ(0) + E[∑ᵢ φᵢ(vᵢ) xᵢ(β(v))]`, where `φᵢ` is the virtual
  valuation ([Myerson1981]; the Bayes–Nash form of [Roughgarden2013CS364A], Lecture 5, eq. (6)).
* `SingleParameter.Mechanism.InterimOptimal.integral_sum_payment_eq_of_interimAllocation_ae_eq`:
  **revenue equivalence** ([Hartline2021], Corollary 2.7.1): two Bayes–Nash equilibria, of possibly
  different mechanisms, with almost everywhere equal interim allocation rules and equal payments
  of the zero types have the same expected revenue.
  `SingleParameter.Mechanism.InterimOptimal.integral_sum_payment_eq_of_allocation_ae_eq` is the ex
  post form, assuming almost surely equal ex post allocations.
* `SingleParameter.Mechanism.InterimOptimal.interimPayment_eq_of_interimAllocation_eq`: the interim
  form, bidder by bidder (§2.7: "each agent has the same expected payment").

The first-price auction, whose uniform equilibrium is a client of this API, is in
`CslibFrontier.GameTheory.Mechanism.FirstPrice`.

## References

* [J. D. Hartline, *Mechanism Design and Approximation*][Hartline2021]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SingleParameter

/-- The value of `Set.projIcc 0 h hh z` at a point `z ∈ [0, h]` is `z`. -/
private theorem coe_projIcc_of_mem {h : ℝ} (hh : 0 ≤ h) {z : ℝ} (hz : z ∈ Icc 0 h) :
    (projIcc 0 h hh z : ℝ) = z := by
  rw [projIcc_of_mem hh hz]

/-- Composing a function with `projIcc 0 h hh` preserves its integral over `[0, u]` for
`u ∈ [0, h]`. -/
private theorem intervalIntegral_comp_projIcc {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h) {u : ℝ}
    (hu : u ∈ Icc 0 h) :
    ∫ z in (0 : ℝ)..u, f (projIcc 0 h hh z) = ∫ z in (0 : ℝ)..u, f z :=
  intervalIntegral.integral_congr fun z hz => by
    rw [uIcc_of_le hu.1] at hz
    rw [coe_projIcc_of_mem hh ⟨hz.1, hz.2.trans hu.2⟩]

/-- Composing a monotone function on `[0, h]` with `projIcc 0 h hh` is globally monotone. -/
private theorem monotone_comp_projIcc {f : ℝ → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hf : MonotoneOn f (Icc 0 h)) : Monotone (fun z => f (projIcc 0 h hh z)) :=
  fun _ _ hab => hf (Subtype.prop _) (Subtype.prop _) (monotone_projIcc hh hab)

/-- **Payment identity on an interval.** Incentive compatibility on `[0, h]` determines the payment
curve from the allocation curve and `P(0)`: `P(v) = P(0) + v X(v) − ∫₀ᵛ X`. -/
theorem IsTruthfulOn.payment_eq {X P : ℝ → ℝ} {h : ℝ} (hT : IsTruthfulOn X P (Icc 0 h))
    {v : ℝ} (hv : v ∈ Icc 0 h) :
    P v = P 0 + (v * X v - ∫ z in (0 : ℝ)..v, X z) := by
  have hU := hT.utility_sub_utility_eq_integral hv.1 (Icc_subset_Icc_right hv.2)
  linarith

/-- **Sufficiency on an interval.** A monotone allocation curve on `[0, h]` with the payments of the
payment identity is incentive compatible on `[0, h]`. -/
theorem isTruthfulOn_of_payment_eq {X P : ℝ → ℝ} {h : ℝ} (hX : MonotoneOn X (Icc 0 h))
    (hP : ∀ v ∈ Icc 0 h, P v = P 0 + (v * X v - ∫ z in (0 : ℝ)..v, X z)) :
    IsTruthfulOn X P (Icc 0 h) :=
  isTruthfulOn_of_utility_sub_utility_eq_integral hX ordConnected_Icc fun a ha b hb hab => by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (uIcc_of_le ha.1 ▸ hX.mono (Icc_subset_Icc_right ha.2)).intervalIntegrable
      (uIcc_of_le hab ▸ hX.mono (Icc_subset_Icc ha.1 hb.2)).intervalIntegrable
    linarith [hP a ha, hP b hb]

/-! ### Bayes–Nash equilibrium -/

namespace Mechanism

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **interim allocation** `x̃ᵢ(z)` of bidder `i` at bid `z` ([Hartline2021], §2.4): the
expected allocation of `i` when it bids `z` and every other bidder `j` bids `β j (v j)` with
`v ∼ Measure.pi μ`. -/
@[expose] noncomputable def interimAllocation (M : Mechanism ι) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ)
    (i : ι) (z : ℝ) : ℝ :=
  ∫ v, M.allocation (Function.update (fun j => β j (v j)) i z) i ∂Measure.pi μ

/-- The **interim payment** `p̃ᵢ(z)` of bidder `i` at bid `z` ([Hartline2021], §2.4): the expected
payment of `i` when it bids `z` and every other bidder `j` bids `β j (v j)` with
`v ∼ Measure.pi μ`. -/
@[expose] noncomputable def interimPayment (M : Mechanism ι) (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ)
    (i : ι) (z : ℝ) : ℝ :=
  ∫ v, M.payment (Function.update (fun j => β j (v j)) i z) i ∂Measure.pi μ

/-- The interim inequalities alone. At every type in the announced interval the prescribed bid
is legal and dominates every nonnegative bid. Without integrability a nonintegrable deviation
can have integral zero. Use `IsBayesNash` for the probabilistic interpretation. -/
@[expose] def InterimOptimal (M : Mechanism ι) (μ : ι → Measure ℝ) (h : ι → ℝ) (β : ι → ℝ → ℝ) :
    Prop :=
  ∀ i, ∀ v ∈ Icc 0 (h i), 0 ≤ β i v ∧ ∀ z, 0 ≤ z →
    v * M.interimAllocation μ β i z - M.interimPayment μ β i z ≤
      v * M.interimAllocation μ β i (β i v) - M.interimPayment μ β i (β i v)

variable {M : Mechanism ι} {μ : ι → Measure ℝ} {h : ι → ℝ} {β : ι → ℝ → ℝ}

/-- Bayes–Nash equilibrium with well-defined interim expectations, including off-path bids.
Checking integrability only on the equilibrium path would allow a deviation paying the
reciprocal of a uniform opponent's value to be evaluated as zero. -/
structure IsBayesNash (M : Mechanism ι) (μ : ι → Measure ℝ) (h : ι → ℝ)
    (β : ι → ℝ → ℝ) : Prop where
  /-- Each bidder has a probability law. -/
  probability : ∀ i, IsProbabilityMeasure (μ i)
  /-- Each law is concentrated on the announced interval. -/
  supported : ∀ i, ∀ᵐ v ∂μ i, v ∈ Icc 0 (h i)
  /-- The winning probability exists for every admissible bid. -/
  allocation : ∀ i z, 0 ≤ z → Integrable
    (fun v => M.allocation (Function.update (fun j => β j (v j)) i z) i) (Measure.pi μ)
  /-- The interim transfer has finite absolute expectation for every admissible bid. -/
  payment : ∀ i z, 0 ≤ z → Integrable
    (fun v => M.payment (Function.update (fun j => β j (v j)) i z) i) (Measure.pi μ)
  /-- The prescribed legal bid maximizes expected utility. -/
  optimal : M.InterimOptimal μ h β

theorem InterimOptimal.nonneg (hM : M.InterimOptimal μ h β) {i : ι} {v : ℝ} (hv : v ∈ Icc 0 (h i)) :
    0 ≤ β i v :=
  (hM i v hv).1

/-- In a Bayes–Nash equilibrium the interim rules indexed by values, `xᵢ = x̃ᵢ ∘ βᵢ` and
`pᵢ = p̃ᵢ ∘ βᵢ`, are incentive compatible on the support. -/
theorem InterimOptimal.isTruthfulOn (hM : M.InterimOptimal μ h β) (i : ι) :
    IsTruthfulOn (fun v => M.interimAllocation μ β i (β i v))
      (fun v => M.interimPayment μ β i (β i v)) (Icc 0 (h i)) :=
  fun v hv _ hw => (hM i v hv).2 _ (hM.nonneg hw)

/-- **Bayes–Nash equilibrium, monotonicity** ([Hartline2021], Theorem 2.5.1 (i)): each interim
allocation rule `xᵢ(v) = x̃ᵢ(βᵢ(v))` is nondecreasing on `[0, hᵢ]`. -/
theorem InterimOptimal.monotoneOn (hM : M.InterimOptimal μ h β) (i : ι) :
    MonotoneOn (fun v => M.interimAllocation μ β i (β i v)) (Icc 0 (h i)) :=
  (hM.isTruthfulOn i).monotoneOn

/-- **Bayes–Nash equilibrium, payment identity** ([Hartline2021], Theorem 2.5.1 (ii)):
`pᵢ(v) = pᵢ(0) + v xᵢ(v) − ∫₀ᵛ xᵢ(z) dz` for every type `v ∈ [0, hᵢ]`. -/
theorem InterimOptimal.interimPayment_eq (hM : M.InterimOptimal μ h β) {i : ι} {v : ℝ}
    (hv : v ∈ Icc 0 (h i)) :
    M.interimPayment μ β i (β i v) = M.interimPayment μ β i (β i 0) +
      (v * M.interimAllocation μ β i (β i v) -
        ∫ z in (0 : ℝ)..v, M.interimAllocation μ β i (β i z)) :=
  (hM.isTruthfulOn i).payment_eq hv

/-- The interim inequalities hold iff it prescribes legal bids, the interim rules
indexed by values are incentive compatible on the support, and every legal bid is weakly dominated,
for each type, by the bid of some type in the support. The last condition replaces Hartline's
assumption that strategies are onto ([Hartline2021], Proposition 2.4.1). -/
theorem interimOptimal_iff_isTruthfulOn :
    M.InterimOptimal μ h β ↔ ∀ i,
      (∀ v ∈ Icc 0 (h i), 0 ≤ β i v) ∧
      IsTruthfulOn (fun v => M.interimAllocation μ β i (β i v))
        (fun v => M.interimPayment μ β i (β i v)) (Icc 0 (h i)) ∧
      ∀ v ∈ Icc 0 (h i), ∀ z, 0 ≤ z → ∃ w ∈ Icc 0 (h i),
        v * M.interimAllocation μ β i z - M.interimPayment μ β i z ≤
          v * M.interimAllocation μ β i (β i w) - M.interimPayment μ β i (β i w) := by
  refine ⟨fun hM i => ⟨fun v hv => hM.nonneg hv, hM.isTruthfulOn i,
    fun v hv z hz => ⟨v, hv, (hM i v hv).2 z hz⟩⟩, fun H i v hv => ⟨(H i).1 v hv, fun z hz => ?_⟩⟩
  obtain ⟨w, hw, hle⟩ := (H i).2.2 v hv z hz
  exact hle.trans ((H i).2.1 v hv w hw)

/-- **Characterization of the interim inequalities** ([Hartline2021], Theorem 2.5.1, both
directions): a strategy profile prescribing legal bids satisfies `InterimOptimal` iff each
interim allocation rule is monotone on the support, the payment identity holds, and every legal bid
is weakly dominated by the bid of some type in the support. Hartline's converse assumes onto
strategies, which satisfy the domination condition with equality. -/
theorem interimOptimal_iff :
    M.InterimOptimal μ h β ↔ ∀ i,
      (∀ v ∈ Icc 0 (h i), 0 ≤ β i v) ∧
      MonotoneOn (fun v => M.interimAllocation μ β i (β i v)) (Icc 0 (h i)) ∧
      (∀ v ∈ Icc 0 (h i), M.interimPayment μ β i (β i v) = M.interimPayment μ β i (β i 0) +
        (v * M.interimAllocation μ β i (β i v) -
          ∫ z in (0 : ℝ)..v, M.interimAllocation μ β i (β i z))) ∧
      ∀ v ∈ Icc 0 (h i), ∀ z, 0 ≤ z → ∃ w ∈ Icc 0 (h i),
        v * M.interimAllocation μ β i z - M.interimPayment μ β i z ≤
          v * M.interimAllocation μ β i (β i w) - M.interimPayment μ β i (β i w) := by
  rw [interimOptimal_iff_isTruthfulOn]
  refine forall_congr' fun i => and_congr_right fun _ => ?_
  refine ⟨fun ⟨hT, hD⟩ => ⟨hT.monotoneOn, fun _ hv => hT.payment_eq hv, hD⟩,
    fun ⟨hX, hP, hD⟩ => ⟨isTruthfulOn_of_payment_eq hX hP, hD⟩⟩

/-! ### Revenue -/

variable [∀ i, IsProbabilityMeasure (μ i)] {f : ι → ℝ → NNReal}

/-- **Interim optimality of truthful bidding under DSIC**: under any product of
probability measures supported on `[0, ∞)` for which the interim allocation and payment integrands
are integrable, bidding truthfully (`fun _ v => v`) satisfies the interim inequalities on any `[0,
h i]`.
Pointwise dominant-strategy incentive compatibility integrates directly over the other bidders'
valuations. -/
theorem IsDSIC.interimOptimal_id (hM : M.IsDSIC) (hμ : ∀ i, ∀ᵐ v ∂μ i, 0 ≤ v)
    (hx : ∀ i z, 0 ≤ z →
      Integrable (fun w => M.allocation (Function.update w i z) i) (Measure.pi μ))
    (hp : ∀ i z, 0 ≤ z →
      Integrable (fun w => M.payment (Function.update w i z) i) (Measure.pi μ)) :
    M.InterimOptimal μ h (fun _ v => v) := by
  have hae : ∀ᵐ w ∂Measure.pi μ, 0 ≤ w :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval μ j).ae (hμ j)
  intro i v hv
  refine ⟨hv.1, fun z hz => ?_⟩
  simp only [interimAllocation, interimPayment]
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_sub ((hx i z hz).const_mul v) (hp i z hz),
    ← integral_sub ((hx i v hv.1).const_mul v) (hp i v hv.1)]
  exact integral_mono_ae (((hx i z hz).const_mul v).sub (hp i z hz))
    (((hx i v hv.1).const_mul v).sub (hp i v hv.1))
    (hae.mono fun w hw => hM.utility_update_le i hw hv.1 hz)

/-- Truthful play in a DSIC mechanism gives a full equilibrium when each value law is
supported on the corresponding interval and all legal bid integrands are integrable. -/
theorem IsDSIC.isBayesNash_id (hM : M.IsDSIC) (hμ : ∀ i, ∀ᵐ v ∂μ i, v ∈ Icc 0 (h i))
    (hx : ∀ i z, 0 ≤ z →
      Integrable (fun w => M.allocation (Function.update w i z) i) (Measure.pi μ))
    (hp : ∀ i z, 0 ≤ z →
      Integrable (fun w => M.payment (Function.update w i z) i) (Measure.pi μ)) :
    M.IsBayesNash μ h (fun _ v => v) :=
  ⟨fun _ => inferInstance, hμ, hx, hp,
    hM.interimOptimal_id (fun i => (hμ i).mono fun _ hv => hv.1) hx hp⟩

/-- Bidder `i`'s expected payment is the expectation of its interim payment `pᵢ(vᵢ)` over its own
valuation (Fubini over coordinate `i`). -/
theorem integral_payment_eq_integral_interimPayment (M : Mechanism ι) (β : ι → ℝ → ℝ) (i : ι)
    (hp : Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ)) :
    ∫ v, M.payment (fun j => β j (v j)) i ∂Measure.pi μ =
      ∫ z, M.interimPayment μ β i (β i z) ∂μ i := by
  rw [← integral_integral_update_swap μ hp i]
  simp only [interimPayment, Function.apply_update]

private theorem integrable_interimPayment (M : Mechanism ι) (β : ι → ℝ → ℝ) (i : ι)
    (hp : Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ)) :
    Integrable (fun z => M.interimPayment μ β i (β i z)) (μ i) := by
  simpa only [Function.comp_apply, interimPayment, Function.apply_update] using
    ((measurePreserving_update μ i).integrable_comp_of_integrable hp).integral_prod_right

private theorem integrable_virtualValue_mul_comp (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hM : M.InterimOptimal μ h β) (i : ι)
    (hx : Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → |M.allocation b i| ≤ B) :
    Integrable (fun v => virtualValue (μ i) (f i) (v i) * M.allocation (fun j => β j (v j)) i)
      (Measure.pi μ) := by
  have hφ : Integrable (fun v : ι → ℝ => virtualValue (μ i) (f i) (v i)) (Measure.pi μ) :=
    integrable_comp_eval (hμ i).integrable_virtualValue
  refine Integrable.mono' (hφ.norm.mul_const B)
    (((hμ i).measurable_virtualValue.comp (measurable_pi_apply i)).mul hx).aestronglyMeasurable ?_
  filter_upwards [ae_mem_box hμ] with v hv
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _ fun j => hM.nonneg (hv j)) (norm_nonneg _)

/-- **Expected payment in a Bayes–Nash equilibrium, interim form.** Bidder `i`'s expected payment is
the payment `pᵢ(0)` of its zero type plus `E[φᵢ(vᵢ) xᵢ(vᵢ)]`, where `xᵢ(v) = x̃ᵢ(βᵢ(v))` is its
interim allocation rule. This is the payment identity integrated against the prior, followed by the
one-dimensional revenue identity `HasValueDensity.integral_payment_eq_integral_virtualValue_mul`. -/
theorem InterimOptimal.integral_payment_eq_integral_interimAllocation
    (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i)) (hM : M.InterimOptimal μ h β) (i : ι)
    (hp : Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ)) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → |M.allocation b i| ≤ B) :
    ∫ v, M.payment (fun j => β j (v j)) i ∂Measure.pi μ =
      M.interimPayment μ β i (β i 0) +
        ∫ z, virtualValue (μ i) (f i) z * M.interimAllocation μ β i (β i z) ∂μ i := by
  have hh : 0 ≤ h i := (hμ i).h_pos.le
  set g := fun z => M.interimAllocation μ β i (β i (projIcc 0 (h i) hh z)) with hgdef
  have hg : Monotone g := monotone_comp_projIcc hh (hM.monotoneOn i)
  have hgB : ∀ z ∈ Icc 0 (h i), |g z| ≤ B := by
    intro z _
    have hc : (projIcc 0 (h i) hh z : ℝ) ∈ Icc 0 (h i) := Subtype.prop _
    simp only [hgdef, interimAllocation]
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const ?_).trans_eq (by rw [probReal_univ, mul_one])
    filter_upwards [ae_mem_box hμ] with v hv
    rw [Real.norm_eq_abs]
    refine hB _ fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · rw [Function.update_self]; exact hM.nonneg hc
    · rw [Function.update_of_ne hj]; exact hM.nonneg (hv j)
  have key := (hμ i).integral_payment_eq_integral_virtualValue_mul hg.measurable hgB
  have hPint := integrable_interimPayment M β i hp
  have hPae : (fun z => M.interimPayment μ β i (β i z)) =ᵐ[μ i]
      fun z => M.interimPayment μ β i (β i 0) + (z * g z - ∫ t in (0 : ℝ)..z, g t) := by
    filter_upwards [(hμ i).ae_mem] with z hz
    simp only [hgdef, hM.interimPayment_eq hz, coe_projIcc_of_mem hh hz]
    rw [intervalIntegral_comp_projIcc (f := fun t => M.interimAllocation μ β i (β i t)) hh hz]
  have hQint : Integrable (fun z => z * g z - ∫ t in (0 : ℝ)..z, g t) (μ i) := by
    refine (hPint.sub (integrable_const (M.interimPayment μ β i (β i 0)))).congr ?_
    filter_upwards [hPae] with z hz
    rw [Pi.sub_apply, hz, add_sub_cancel_left]
  rw [integral_payment_eq_integral_interimPayment M β i hp, integral_congr_ae hPae,
    integral_add (integrable_const _) hQint, integral_const, probReal_univ, one_smul, key]
  congr 1
  exact integral_congr_ae (((hμ i).ae_mem).mono fun z hz => by
    simp only [hgdef, coe_projIcc_of_mem hh hz])

/-- **Expected payment in a Bayes–Nash equilibrium.** Bidder `i`'s expected payment is the payment
`pᵢ(0)` of its zero type plus its expected virtual surplus `E[φᵢ(vᵢ) xᵢ(β(v))]` under the ex post
allocation. -/
theorem InterimOptimal.integral_payment_eq (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hM : M.InterimOptimal μ h β) (i : ι)
    (hp : Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hx : Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → |M.allocation b i| ≤ B) :
    ∫ v, M.payment (fun j => β j (v j)) i ∂Measure.pi μ =
      M.interimPayment μ β i (β i 0) +
        ∫ v, virtualValue (μ i) (f i) (v i) * M.allocation (fun j => β j (v j)) i
          ∂Measure.pi μ := by
  rw [hM.integral_payment_eq_integral_interimAllocation hμ i hp hB,
    ← integral_integral_update_swap μ (integrable_virtualValue_mul_comp hμ hM i hx hB) i]
  simp only [Function.update_self, Function.apply_update, interimAllocation,
    integral_const_mul]

/-- **Expected revenue in a Bayes–Nash equilibrium** ([Myerson1981]; compare
[Roughgarden2013CS364A], Lecture 5, eq. (6), for DSIC mechanisms): the expected revenue is the total
payment `∑ᵢ pᵢ(0)` of the zero types plus the expected virtual welfare `E[∑ᵢ φᵢ(vᵢ) xᵢ(β(v))]` of
the equilibrium allocation. -/
theorem InterimOptimal.integral_sum_payment_eq (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hM : M.InterimOptimal μ h β)
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hx : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i) {B : ℝ}
    (hB : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ B) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ =
      ∑ i, M.interimPayment μ β i (β i 0) +
        ∫ v, ∑ i, virtualValue (μ i) (f i) (v i) * M.allocation (fun j => β j (v j)) i
          ∂Measure.pi μ := by
  rw [integral_finsetSum _ fun i _ => hp i, integral_finsetSum _ fun i _ =>
    integrable_virtualValue_mul_comp hμ hM i (hx i) fun b hb => hB b hb i, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => hM.integral_payment_eq hμ i (hp i) (hx i)
    fun b hb => hB b hb i

/-- **Revenue equivalence, ex post form** ([Hartline2021], Corollary 2.7.1). Two Bayes–Nash
equilibria, possibly of different mechanisms, whose ex post allocations agree almost surely and
whose zero types make the same interim payments, have the same expected revenue. Hartline states
it for zero types paying zero. Almost sure equality of the ex post allocations is stronger than
Hartline's "same BNE allocation", which is about interim allocation rules; that reading is
`InterimOptimal.integral_sum_payment_eq_of_interimAllocation_ae_eq`. -/
theorem InterimOptimal.integral_sum_payment_eq_of_allocation_ae_eq {M' : Mechanism ι}
    {β' : ι → ℝ → ℝ} (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hM : M.InterimOptimal μ h β) (hM' : M'.InterimOptimal μ h β')
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hp' : ∀ i, Integrable (fun v => M'.payment (fun j => β' j (v j)) i) (Measure.pi μ))
    (hx : ∀ i, Measurable fun v : ι → ℝ => M.allocation (fun j => β j (v j)) i)
    (hx' : ∀ i, Measurable fun v : ι → ℝ => M'.allocation (fun j => β' j (v j)) i) {B B' : ℝ}
    (hB : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ B)
    (hB' : ∀ b, 0 ≤ b → ∀ i, |M'.allocation b i| ≤ B')
    (hxx : ∀ᵐ v ∂Measure.pi μ, ∀ i,
      M.allocation (fun j => β j (v j)) i = M'.allocation (fun j => β' j (v j)) i)
    (h0 : ∀ i, M.interimPayment μ β i (β i 0) = M'.interimPayment μ β' i (β' i 0)) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ =
      ∫ v, ∑ i, M'.payment (fun j => β' j (v j)) i ∂Measure.pi μ := by
  rw [hM.integral_sum_payment_eq hμ hp hx hB, hM'.integral_sum_payment_eq hμ hp' hx' hB',
    Finset.sum_congr rfl fun i _ => h0 i]
  congr 1
  exact integral_congr_ae (hxx.mono fun v hv => Finset.sum_congr rfl fun i _ => by rw [hv i])

/-- **Revenue equivalence** ([Hartline2021], Corollary 2.7.1). Two Bayes–Nash equilibria, possibly
of different mechanisms, whose interim allocation rules `xᵢ(v) = x̃ᵢ(βᵢ(v))` agree for almost every
type of every bidder and whose zero types make the same interim payments have the same expected
revenue. Hartline states it for zero types paying zero. Unlike the ex post form
`InterimOptimal.integral_sum_payment_eq_of_allocation_ae_eq`, it needs no measurability of the ex
post
allocations. -/
theorem InterimOptimal.integral_sum_payment_eq_of_interimAllocation_ae_eq {M' : Mechanism ι}
    {β' : ι → ℝ → ℝ} (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    (hM : M.InterimOptimal μ h β) (hM' : M'.InterimOptimal μ h β')
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi μ))
    (hp' : ∀ i, Integrable (fun v => M'.payment (fun j => β' j (v j)) i) (Measure.pi μ))
    {B B' : ℝ} (hB : ∀ b, 0 ≤ b → ∀ i, |M.allocation b i| ≤ B)
    (hB' : ∀ b, 0 ≤ b → ∀ i, |M'.allocation b i| ≤ B')
    (hxx : ∀ i, ∀ᵐ z ∂μ i,
      M.interimAllocation μ β i (β i z) = M'.interimAllocation μ β' i (β' i z))
    (h0 : ∀ i, M.interimPayment μ β i (β i 0) = M'.interimPayment μ β' i (β' i 0)) :
    ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi μ =
      ∫ v, ∑ i, M'.payment (fun j => β' j (v j)) i ∂Measure.pi μ := by
  rw [integral_finsetSum _ fun i _ => hp i, integral_finsetSum _ fun i _ => hp' i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hM.integral_payment_eq_integral_interimAllocation hμ i (hp i) fun b hb => hB b hb i,
    hM'.integral_payment_eq_integral_interimAllocation hμ i (hp' i) fun b hb => hB' b hb i, h0 i]
  congr 1
  exact integral_congr_ae ((hxx i).mono fun z hz => by simp only [hz])

omit [∀ i, IsProbabilityMeasure (μ i)] in
/-- **Interim revenue equivalence** ([Hartline2021], §2.7): in two Bayes–Nash equilibria with the
same interim allocation rule for bidder `i` and the same payment for its zero type, every type of
`i` makes the same interim payment. -/
theorem InterimOptimal.interimPayment_eq_of_interimAllocation_eq {M' : Mechanism ι}
    {β' : ι → ℝ → ℝ} (hM : M.InterimOptimal μ h β) (hM' : M'.InterimOptimal μ h β') {i : ι}
    (hxx : ∀ v ∈ Icc 0 (h i),
      M.interimAllocation μ β i (β i v) = M'.interimAllocation μ β' i (β' i v))
    (h0 : M.interimPayment μ β i (β i 0) = M'.interimPayment μ β' i (β' i 0)) {v : ℝ}
    (hv : v ∈ Icc 0 (h i)) :
    M.interimPayment μ β i (β i v) = M'.interimPayment μ β' i (β' i v) := by
  rw [hM.interimPayment_eq hv, hM'.interimPayment_eq hv, h0, hxx v hv,
    intervalIntegral.integral_congr fun z hz => hxx z ?_]
  rw [uIcc_of_le hv.1] at hz
  exact ⟨hz.1, hz.2.trans hv.2⟩

end Mechanism

end Cslib.GameTheory.SingleParameter
