/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Revenue
public import CslibFrontier.GameTheory.Mechanism.Vickrey
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Myerson's optimal auction

Bidders' valuations are independent, drawn from regular distributions with densities. Myerson's
optimal auction maximizes virtual welfare pointwise and charges Myerson's payments. Among all DSIC,
individually rational mechanisms with feasible allocations, it has the largest expected revenue
([Roughgarden2013CS364A], Lecture 5, §3; [Myerson1981]).

The argument has three steps.

1. Expected revenue is at most expected virtual welfare
   (`Mechanism.IsDSIC.integral_sum_payment_le`). This holds with equality for normalized
   mechanisms, in particular for Myerson's payments.
2. A pointwise virtual-welfare maximizer has the largest expected virtual welfare among feasible
   allocation rules.
3. When every `φᵢ` is strictly increasing on `[0, ∞)`, any virtual-welfare maximizer is monotone,
   whatever the tie-breaking (`IsVirtualWelfareMaximizing.isMonotone`, in
   `CslibFrontier.GameTheory.Mechanism.SingleParameter`), so Myerson's payments make it DSIC
   (`myerson_isDSIC_of_isVirtualWelfareMaximizing`). When `fᵢ(0) = 0`, `IsRegular` gives strict
   monotonicity on `(0, ∞)` only (`IsRegular.strictMonoOn_Ioi`), and Lean's `x / 0 = 0` gives the
   division-by-zero artifact `φᵢ(0) = 0`; withholding allocation at `0` restores monotonicity on
   all of `[0, ∞)`.

For a single item and i.i.d. regular bidders, `Vickrey.reserveAllocation` awards the item to the
highest bidder when its bid is positive and its virtual valuation is nonnegative. Requiring a
positive bid prevents a zero bid from winning when `f(0) = 0` makes `φ(0) = 0`; since `φ(0) ≤ 0`
always holds for `virtualValue` (`virtualValue_le`), this rule still maximizes virtual welfare on
all nonnegative profiles (`Vickrey.isVirtualWelfareMaximizing_reserveAllocation`) and is monotone
whenever `φ` is nondecreasing on `(0, ∞)` (`Vickrey.isMonotone_reserveAllocation`). The reserve
price `r = inf {v > 0 | φ(v) ≥ 0}` is `φ⁻¹(0)` when `φ` is continuous on `(0, ∞)` with a zero. The
Myerson payment is `max(r, highest other bid)`, so this is the Vickrey auction with reserve price
`r` (`Vickrey.myersonPayment_reserveAllocation`, Lecture 5, §3.1). For the uniform distribution on
`[0, 1]` the reserve price is `1/2`.

The optimality theorem takes the measurability of the virtual-welfare maximizer as a hypothesis.
For the single-item rule it is proved (`Vickrey.measurable_reserveAllocation`). Optimality is among
DSIC mechanisms. The stronger optimality among Bayesian incentive-compatible mechanisms (Lecture 5,
§3.2) and ironing for irregular distributions are not covered.

## Main definitions

* `SingleParameter.IsReserveThreshold`, `SingleParameter.reservePrice`: the reserve price of a
  virtual valuation.
* `SingleParameter.Vickrey.reserveAllocation`: highest bidder wins if its bid is positive and its
  virtual valuation is nonnegative.

## Main results

* `SingleParameter.myerson_isDSIC_of_isVirtualWelfareMaximizing`: Myerson's optimal auction is
  DSIC.
* `SingleParameter.integral_sum_payment_le_myerson`: **Myerson's optimal auction theorem**.
* `SingleParameter.Vickrey.integral_sum_payment_le_reserve`: for a single item and i.i.d. regular
  bidders, the Vickrey auction with virtual-value reserve is optimal.
* `SingleParameter.Vickrey.myersonPayment_reserveAllocation`: its payments are
  `max(r, highest other bid)`.
* `SingleParameter.Vickrey.integral_sum_payment_le_secondPriceReserve`: the same optimality stated
  directly for the second-price auction with reserve price `r`.
* `SingleParameter.IsRegular.isReserveThreshold`: a regular distribution has a reserve price.
* `SingleParameter.reservePrice_uniform`: the reserve price for the uniform distribution on
  `[0, 1]` is `1/2`.
* `SingleParameter.Vickrey.integral_sum_payment_secondPriceReserve_uniform`,
  `SingleParameter.Vickrey.integral_sum_payment_secondPriceReserve_uniform_two`: for `n` i.i.d.
  uniform `[0, 1]` bidders, the expected revenue of Myerson's optimal auction (second-price with
  reserve `1/2`) is `(n − 1 + (1 / 2) ^ n) / (n + 1)` (`5 / 12` for two bidders).

## References

* [T. Roughgarden, *CS364A: Algorithmic Game Theory*, lecture notes][Roughgarden2013CS364A]
* [R. B. Myerson, *Optimal auction design*][Myerson1981]
-/

open MeasureTheory Set

public section

namespace Cslib.GameTheory.SingleParameter

variable {ι : Type*}

/-! ### Myerson's optimal auction is DSIC -/

/-- **Myerson's optimal auction is DSIC** when each `φᵢ` is strictly increasing on `[0, ∞)`: a
virtual-welfare maximizer is then monotone for any tie-breaking, so Myerson's payments make it
DSIC. -/
theorem myerson_isDSIC_of_isVirtualWelfareMaximizing [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ → ℝ} {X : Set (ι → ℝ)} {x : (ι → ℝ) → ι → ℝ}
    (hx : IsVirtualWelfareMaximizing φ X x) (hφ : ∀ i, StrictMonoOn (φ i) (Ici 0)) :
    (myerson x).IsDSIC :=
  myerson_isDSIC (hx.isMonotone hφ)

/-- Myerson's optimal auction is individually rational when feasible allocations are
nonnegative. -/
theorem myerson_isIR_of_isVirtualWelfareMaximizing [Fintype ι] [DecidableEq ι]
    {φ : ι → ℝ → ℝ} {X : Set (ι → ℝ)} {x : (ι → ℝ) → ι → ℝ}
    (hx : IsVirtualWelfareMaximizing φ X x) (hX : ∀ y ∈ X, 0 ≤ y) : (myerson x).IsIR :=
  myerson_isIR fun b hb => hX _ (hx b hb).1

/-! ### Optimality -/

section Optimality

variable [Fintype ι] [DecidableEq ι] {μ : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (μ i)]
  {f : ι → ℝ → NNReal} {h : ι → ℝ}

/-- **Myerson's optimal auction theorem** ([Roughgarden2013CS364A], Lecture 5, §3.1;
[Myerson1981]).

Setting: valuations are independent; bidder `i`'s valuation has density `f i` on `[0, h i]`. The
feasible allocations `X` lie in `[0, 1]^ι`, and `x` is a measurable rule that maximizes virtual
welfare over `X` at every nonnegative profile.

Conclusion: every DSIC, individually rational mechanism `M` whose allocations are measurable and
feasible on nonnegative profiles has expected revenue at most that of Myerson's mechanism
`myerson x`. When each `φᵢ` is strictly increasing on `[0, ∞)`, `myerson x` is itself DSIC
(`myerson_isDSIC_of_isVirtualWelfareMaximizing`), and for nonnegative feasible allocations it is
individually rational (`myerson_isIR_of_isVirtualWelfareMaximizing`); for a single item under
`IsRegular` alone, see `Vickrey.integral_sum_payment_le_reserve` and
`Vickrey.isMonotone_reserveAllocation`. The inequality itself does not use regularity. As in
`Mechanism.IsDSIC.integral_sum_payment_le`, no `Integrable` hypothesis is required on `M.payment`:
if `fun v => ∑ i, M.payment v i` is not integrable (for example, due to a non-integrable negative
subsidy), the Bochner integral on the left is `0` by `MeasureTheory.integral_undef` and the bound
still holds because the right-hand side is nonnegative and integrable. -/
theorem integral_sum_payment_le_myerson (hμ : ∀ i, HasValueDensity (μ i) (f i) (h i))
    {X : Set (ι → ℝ)} (hX : ∀ y ∈ X, ∀ i, 0 ≤ y i ∧ y i ≤ 1) {x : (ι → ℝ) → ι → ℝ}
    (hx : IsVirtualWelfareMaximizing (fun i => virtualValue (μ i) (f i)) X x)
    (hxm : ∀ i, Measurable fun v => x v i) {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ X) (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi μ ≤ ∫ v, ∑ i, (myerson x).payment v i ∂Measure.pi μ := by
  have hbound : ∀ y ∈ X, ∀ i, |y i| ≤ 1 := fun y hy i =>
    (abs_of_nonneg (hX y hy i).1).trans_le (hX y hy i).2
  have hMB : ∀ v, 0 ≤ v → ∀ i, |M.allocation v i| ≤ 1 := fun v hv => hbound _ (hMX v hv)
  have hxB : ∀ v, 0 ≤ v → ∀ i, |x v i| ≤ 1 := fun v hv => hbound _ (hx v hv).1
  refine (hM.integral_sum_payment_le hIR hμ hMm hMB).trans ?_
  change _ ≤ ∫ v, ∑ i, myersonPayment x v i ∂Measure.pi μ
  rw [integral_sum_myersonPayment_eq hμ hxm hxB]
  refine integral_mono_ae
    (integrable_finsetSum _ fun i _ => integrable_virtualValue_mul hμ i (hMm i) fun v hv =>
      hMB v hv i)
    (integrable_finsetSum _ fun i _ => integrable_virtualValue_mul hμ i (hxm i) fun v hv =>
      hxB v hv i) ?_
  filter_upwards [ae_nonneg hμ] with v hv
  exact (hx v hv).2 _ (hMX v hv)

end Optimality

/-! ### Reserve prices -/

/-- `r ≥ 0` is a **reserve threshold** for `φ` if every bid above `r` has nonnegative virtual
valuation and every positive bid with nonnegative virtual valuation is at least `r`. Restricting to
positive bids `v > 0` ignores the division-by-zero value `φ(0) = 0` when a density vanishes at `0`.
For a continuous, strictly increasing `φ` on `(0, ∞)` with a zero, `r = φ⁻¹(0)`
([Roughgarden2013CS364A], Lecture 5, §3.1). The definition also covers a discontinuous `φ` that
jumps over `0`. -/
@[expose] def IsReserveThreshold (φ : ℝ → ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ (∀ v, r < v → 0 ≤ φ v) ∧ ∀ v, 0 < v → 0 ≤ φ v → r ≤ v

/-- A reserve threshold is unique. -/
theorem IsReserveThreshold.unique {φ : ℝ → ℝ} {r r' : ℝ} (hr : IsReserveThreshold φ r)
    (hr' : IsReserveThreshold φ r') : r = r' := by
  have key {s s' : ℝ} (hs : IsReserveThreshold φ s) (hs' : IsReserveThreshold φ s') : s ≤ s' :=
    le_of_not_gt fun hlt => by
      have h1 : s' < (s' + s) / 2 := by linarith
      linarith [hs.2.2 _ (hs'.1.trans_lt h1) (hs'.2.1 _ h1)]
  exact le_antisymm (key hr hr') (key hr' hr)

/-- The **reserve price**, defined as the infimum of positive bids with nonnegative virtual value.
It is zero when there is no such bid; threshold theorems separately assume nonemptiness. -/
noncomputable def reservePrice (φ : ℝ → ℝ) : ℝ :=
  sInf {v | 0 < v ∧ 0 ≤ φ v}

/-- If `φ` is nondecreasing on `(0, ∞)` and nonnegative somewhere there, `reservePrice φ` is its
reserve threshold. No continuity is needed. -/
theorem isReserveThreshold_reservePrice {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ioi 0))
    (hne : ∃ v, 0 < v ∧ 0 ≤ φ v) : IsReserveThreshold φ (reservePrice φ) := by
  have hbdd : BddBelow {v : ℝ | 0 < v ∧ 0 ≤ φ v} := ⟨0, fun _ hv => hv.1.le⟩
  refine ⟨le_csInf hne fun _ hv => hv.1.le, fun v hv => ?_,
    fun v hv0 hv => csInf_le hbdd ⟨hv0, hv⟩⟩
  obtain ⟨w, hw, hwv⟩ := exists_lt_of_csInf_lt (s := {v : ℝ | 0 < v ∧ 0 ≤ φ v}) hne hv
  exact hw.2.trans (hφ hw.1 (hw.1.trans hwv) hwv.le)

/-- With a density on `[0, h]`, the virtual valuation is nonnegative somewhere on `(0, ∞)`: it is
the identity above `h`. -/
theorem HasValueDensity.exists_virtualValue_nonneg {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}
    (hμ : HasValueDensity μ f h) : ∃ v, 0 < v ∧ 0 ≤ virtualValue μ f v :=
  ⟨max h 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), by
    rw [hμ.virtualValue_eq_self (le_max_left _ _)]
    exact zero_le_one.trans (le_max_right _ _)⟩

/-- A regular distribution with a density has a reserve threshold, its reserve price. -/
theorem IsRegular.isReserveThreshold {μ : Measure ℝ} {f : ℝ → NNReal} {h : ℝ}
    (hreg : IsRegular μ f h) (hμ : HasValueDensity μ f h) :
    IsReserveThreshold (virtualValue μ f) (reservePrice (virtualValue μ f)) :=
  isReserveThreshold_reservePrice (hreg.strictMonoOn_Ioi hμ).monotoneOn
    hμ.exists_virtualValue_nonneg

/-- For the uniform distribution on `[0, 1]`, the reserve threshold is `1/2`
([Roughgarden2013CS364A], Lecture 5, §3.1). -/
theorem isReserveThreshold_uniform :
    IsReserveThreshold (virtualValue (volume.restrict (Icc 0 1)) (fun _ => 1)) (1 / 2) := by
  have hφ : ∀ v : ℝ, 0 ≤ v →
      (0 ≤ virtualValue (volume.restrict (Icc 0 1)) (fun _ => 1) v ↔ 1 / 2 ≤ v) := by
    intro v hv
    rcases le_total v 1 with hv1 | hv1
    · rw [virtualValue_uniform ⟨hv, hv1⟩]
      constructor <;> intro _ <;> linarith
    · rw [hasValueDensity_uniform.virtualValue_eq_self hv1]
      constructor <;> intro _ <;> linarith
  exact ⟨by norm_num, fun v hv => (hφ v (by linarith)).2 hv.le, fun v hv0 hv => (hφ v hv0.le).1 hv⟩

/-- The reserve price for the uniform distribution on `[0, 1]` is `1/2`. -/
theorem reservePrice_uniform :
    reservePrice (virtualValue (volume.restrict (Icc 0 1)) (fun _ => 1)) = 1 / 2 :=
  (isRegular_uniform.isReserveThreshold hasValueDensity_uniform).unique isReserveThreshold_uniform

/-! ### A single item: the Vickrey auction with a reserve price -/

namespace Vickrey

variable [LinearOrder ι]

open Classical in
/-- The single-item virtual-welfare maximizer for a common virtual valuation `φ`: the highest
bidder (ties to the smallest index) wins, provided its bid is positive and its virtual valuation is
nonnegative. Requiring `0 < b i` prevents a zero bid from winning via the division-by-zero value
`φ(0) = 0` when a density vanishes at `0`. -/
@[expose] noncomputable def reserveAllocation (φ : ℝ → ℝ) (b : ι → ℝ) (i : ι) : ℝ :=
  if Wins b i ∧ 0 < b i ∧ 0 ≤ φ (b i) then 1 else 0

theorem reserveAllocation_binary (φ : ℝ → ℝ) (b : ι → ℝ) (i : ι) :
    reserveAllocation φ b i = 0 ∨ reserveAllocation φ b i = 1 := by
  unfold reserveAllocation
  split_ifs <;> simp

theorem reserveAllocation_eq_one_iff {φ : ℝ → ℝ} {b : ι → ℝ} {i : ι} :
    reserveAllocation φ b i = 1 ↔ Wins b i ∧ 0 < b i ∧ 0 ≤ φ (b i) := by
  simp [reserveAllocation]

theorem reserveAllocation_eq_zero_iff {φ : ℝ → ℝ} {b : ι → ℝ} {i : ι} :
    reserveAllocation φ b i = 0 ↔ ¬ (Wins b i ∧ 0 < b i ∧ 0 ≤ φ (b i)) := by
  simp [reserveAllocation]

theorem reserveAllocation_nonneg (φ : ℝ → ℝ) (b : ι → ℝ) (i : ι) :
    0 ≤ reserveAllocation φ b i := by
  unfold reserveAllocation
  split_ifs <;> norm_num

theorem isBinary_reserveAllocation (φ : ℝ → ℝ) : IsBinary (reserveAllocation (ι := ι) φ) :=
  fun b _ i => reserveAllocation_binary φ b i

/-- The reserve rule awards the item only to the Vickrey winner. -/
theorem reserveAllocation_le_allocation (φ : ℝ → ℝ) (b : ι → ℝ) (i : ι) :
    reserveAllocation φ b i ≤ allocation b i := by
  unfold reserveAllocation allocation
  split_ifs <;> simp_all

/-- The reserve rule is monotone when `φ` is nondecreasing on `(0, ∞)`. -/
theorem isMonotone_reserveAllocation {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ioi 0)) :
    IsMonotone (reserveAllocation (ι := ι) φ) := by
  intro i b _ z _ z' _ hzz'
  change reserveAllocation φ (Function.update b i z) i ≤
    reserveAllocation φ (Function.update b i z') i
  rcases reserveAllocation_binary φ (Function.update b i z) i with h | h
  · exact h ▸ reserveAllocation_nonneg φ _ i
  · obtain ⟨hW, hzpos, h0⟩ := reserveAllocation_eq_one_iff.1 h
    rw [Function.update_self] at hzpos h0
    rw [h, reserveAllocation_eq_one_iff.2 ⟨hW.update_of_le hzz', ?_, ?_⟩]
    · simpa only [Function.update_self] using hzpos.trans_le hzz'
    · simpa only [Function.update_self] using h0.trans (hφ hzpos (hzpos.trans_le hzz') hzz')

/-- The set of bid profiles at which bidder `i` wins is measurable. -/
theorem measurableSet_wins [Countable ι] (i : ι) : MeasurableSet {b : ι → ℝ | Wins b i} :=
  (Measurable.forall fun j => Measurable.imp measurable_const <|
    (measurableSet_le (measurable_pi_apply j) (measurable_pi_apply i)).mem.and <|
      Measurable.imp measurable_const
        (measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)).mem).setOf

/-- The Vickrey allocation is measurable in the bid profile. -/
theorem measurable_allocation [Countable ι] (i : ι) :
    Measurable fun b : ι → ℝ => allocation b i :=
  Measurable.ite (measurableSet_wins i) measurable_const measurable_const

/-- The reserve rule is measurable in the bid profile. -/
theorem measurable_reserveAllocation [Countable ι] {φ : ℝ → ℝ} (hφ : Measurable φ) (i : ι) :
    Measurable fun b : ι → ℝ => reserveAllocation φ b i :=
  Measurable.ite ((measurableSet_wins i).inter
    ((measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_le measurable_const (hφ.comp (measurable_pi_apply i)))))
    measurable_const measurable_const

variable [Fintype ι]

theorem reserveAllocation_mem_singleItemFeasible (φ : ℝ → ℝ) (b : ι → ℝ) :
    reserveAllocation φ b ∈ singleItemFeasible :=
  ⟨reserveAllocation_binary φ b,
    (Finset.sum_le_sum fun i _ => reserveAllocation_le_allocation φ b i).trans
      (allocation_mem_singleItemFeasible b).2⟩

/-- For i.i.d. bidders with a common virtual valuation `φ`, nondecreasing on `(0, ∞)` with
`φ(0) ≤ 0` (which holds for every `virtualValue` by `virtualValue_le`), awarding the item
deterministically to the highest bidder when its bid is positive and its virtual valuation is
nonnegative maximizes virtual welfare over all (possibly randomized) single-item allocations in
`singleItemSimplex` ([Myerson1981], §3 eq. (3.3); [Roughgarden2013CS364A], Lecture 5, §3.1). -/
theorem isVirtualWelfareMaximizing_reserveAllocation {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ioi 0))
    (hφ0 : φ 0 ≤ 0) :
    IsVirtualWelfareMaximizing (fun _ => φ) singleItemSimplex (reserveAllocation (ι := ι) φ) := by
  intro b hb
  refine ⟨singleItemFeasible_subset_singleItemSimplex
      (reserveAllocation_mem_singleItemFeasible φ b), fun y hy => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, le_refl]
  obtain ⟨w, hw⟩ := exists_wins b
  have hle (j : ι) : φ (b j) ≤ max 0 (φ (b w)) := by
    rcases (hb j).eq_or_lt with hj0 | hjpos
    · exact hj0 ▸ hφ0.trans (le_max_left _ _)
    · rcases eq_or_ne j w with rfl | hj
      · exact le_max_right _ _
      · have hbw : b j ≤ b w := (hw j hj).1
        exact (hφ hjpos (hjpos.trans_le hbw) hbw).trans (le_max_right _ _)
  have hL : ∑ j, φ (b j) * y j ≤ max 0 (φ (b w)) :=
    calc ∑ j, φ (b j) * y j ≤ ∑ j, max 0 (φ (b w)) * y j :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hle j) (hy.1 j)
      _ = max 0 (φ (b w)) * ∑ j, y j := (Finset.mul_sum _ _ _).symm
      _ ≤ max 0 (φ (b w)) * 1 := mul_le_mul_of_nonneg_left hy.2 (le_max_left _ _)
      _ = max 0 (φ (b w)) := mul_one _
  have hR : ∑ j, φ (b j) * reserveAllocation φ b j = max 0 (φ (b w)) := by
    rw [Finset.sum_eq_single_of_mem w (Finset.mem_univ w) fun j _ hj => by
      rw [reserveAllocation_eq_zero_iff.2 fun h => hj (h.1.unique hw), mul_zero]]
    by_cases h0 : 0 < b w ∧ 0 ≤ φ (b w)
    · rw [reserveAllocation_eq_one_iff.2 ⟨hw, h0.1, h0.2⟩, mul_one, max_eq_right h0.2]
    · have hφle : φ (b w) ≤ 0 := (hb w).eq_or_lt.elim (fun h => h ▸ hφ0) fun h =>
        le_of_not_ge fun h' => h0 ⟨h, h'⟩
      rw [reserveAllocation_eq_zero_iff.2 fun h => h0 h.2, mul_zero, max_eq_left hφle]
  exact hR ▸ hL

/-- **Myerson's optimal single-item auction** ([Myerson1981], §3; [Roughgarden2013CS364A],
Lecture 5, §3.1).

Setting: bidders are i.i.d. with a regular distribution `μ` that has density `f` on `[0, h]`.

Conclusion: every DSIC, individually rational (possibly randomized) single-item mechanism with
allocations in the probability simplex `singleItemSimplex` (`0 ≤ xᵢ`, `∑ᵢ xᵢ ≤ 1`) has expected
revenue at most that of deterministically awarding the item to the highest bidder when its bid is
positive and its virtual valuation is nonnegative, and charging Myerson's payments (which is itself
DSIC by `isMonotone_reserveAllocation` and `myerson_isDSIC`, and individually rational by
`myerson_isIR`). By `myersonPayment_reserveAllocation` and `IsRegular.isReserveThreshold` this is
the Vickrey auction with reserve price `reservePrice (virtualValue μ f)`. As in
`integral_sum_payment_le_myerson`, if `fun v => ∑ i, M.payment v i` is not integrable, the Bochner
integral on the left is `0` by `MeasureTheory.integral_undef` and the bound still holds. -/
theorem integral_sum_payment_le_reserve {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) (hreg : IsRegular μ f h) {M : Mechanism ι}
    (hM : M.IsDSIC) (hIR : M.IsIR) (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi (fun _ : ι => μ) ≤
      ∫ v, ∑ i, (myerson (reserveAllocation (virtualValue μ f))).payment v i
        ∂Measure.pi (fun _ : ι => μ) :=
  integral_sum_payment_le_myerson (X := singleItemSimplex) (fun _ => hμ)
    (fun _ hy i => ⟨hy.1 i, (abs_le.1 (abs_le_one_of_mem_singleItemSimplex hy i)).2⟩)
    (isVirtualWelfareMaximizing_reserveAllocation (hreg.strictMonoOn_Ioi hμ).monotoneOn
      (virtualValue_le μ f 0))
    (fun i => measurable_reserveAllocation hμ.measurable_virtualValue i) hM hIR hMX hMm

/-- With reserve threshold `r`, bidder `i`'s critical bid is `max(r, highest other bid)`. -/
theorem criticalBid_reserveAllocation {φ : ℝ → ℝ} {r : ℝ} (hr : IsReserveThreshold φ r)
    (b : ι → ℝ) (i : ι) :
    criticalBid (reserveAllocation φ) b i = max r (highestOtherBid b i) := by
  refine criticalBid_eq_of_threshold (le_max_of_le_left hr.1) (fun z hz => ?_) fun z hz h => ?_
  · refine reserveAllocation_eq_one_iff.2
      ⟨wins_update_of_lt ((le_max_right _ _).trans_lt hz), ?_, ?_⟩
    · simpa only [Function.update_self] using (hr.1.trans (le_max_left _ _)).trans_lt hz
    · simpa only [Function.update_self] using hr.2.1 z ((le_max_left _ _).trans_lt hz)
  · obtain ⟨hW, hzpos, h0⟩ := reserveAllocation_eq_one_iff.1 h
    rw [Function.update_self] at hzpos h0
    exact max_le (hr.2.2 z hzpos h0) (highestOtherBid_le_of_wins hz hW)

/-- **The optimal single-item auction is the Vickrey auction with reserve price `r`**
([Roughgarden2013CS364A], Lecture 5, §3.1). If `r` is a reserve threshold for `φ`, the winner pays
`max(r, highest other bid)` and losers pay nothing. -/
theorem myersonPayment_reserveAllocation {φ : ℝ → ℝ} (hφ : MonotoneOn φ (Ioi 0)) {r : ℝ}
    (hr : IsReserveThreshold φ r) {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    myersonPayment (reserveAllocation φ) b i = max r (highestOtherBid b i) *
      reserveAllocation φ b i := by
  rw [← criticalBid_mul_eq_myersonPayment (isMonotone_reserveAllocation hφ)
    (isBinary_reserveAllocation φ) hb i, criticalBid_reserveAllocation hr]

/-- **The second-price auction with reserve price `r` is optimal** ([Myerson1981], §3;
[Roughgarden2013CS364A], Lecture 5, §3.1). Bidders are i.i.d. with a regular distribution `μ` that
has density `f` on `[0, h]`, and `r = reservePrice (virtualValue μ f)`. Every DSIC, individually
rational (possibly randomized) single-item mechanism with allocations in `singleItemSimplex` has
expected revenue at most that of deterministically selling to the highest bidder, if its bid is
positive with nonnegative virtual valuation, at price `max(r, highest other bid)`. As in
`integral_sum_payment_le_myerson`, if `fun v => ∑ i, M.payment v i` is not integrable, the Bochner
integral on the left is `0` by `MeasureTheory.integral_undef` and the bound still holds. -/
theorem integral_sum_payment_le_secondPriceReserve {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (hreg : IsRegular μ f h)
    {M : Mechanism ι} (hM : M.IsDSIC) (hIR : M.IsIR)
    (hMX : ∀ v, 0 ≤ v → M.allocation v ∈ singleItemSimplex)
    (hMm : ∀ i, Measurable fun v => M.allocation v i) :
    ∫ v, ∑ i, M.payment v i ∂Measure.pi (fun _ : ι => μ) ≤
      ∫ v, ∑ i, max (reservePrice (virtualValue μ f))
        (highestOtherBid v i) *
        reserveAllocation (virtualValue μ f) v i ∂Measure.pi (fun _ : ι => μ) := by
  refine (integral_sum_payment_le_reserve hμ hreg hM hIR hMX hMm).trans_eq (integral_congr_ae ?_)
  filter_upwards [ae_nonneg fun _ : ι => hμ] with v hv
  exact Finset.sum_congr rfl fun i _ => myersonPayment_reserveAllocation
    (hreg.strictMonoOn_Ioi hμ).monotoneOn (hreg.isReserveThreshold hμ) hv i

/-- The highest other bid is measurable in the bid profile. -/
theorem measurable_highestOtherBid (i : ι) :
    Measurable fun b : ι → ℝ => highestOtherBid b i := by
  refine measurable_of_Iic fun c => ?_
  have hpre : (fun b : ι → ℝ => highestOtherBid b i) ⁻¹' Iic c =
      {b : ι → ℝ | 0 ≤ c ∧ ∀ j, j ≠ i → b j ≤ c} := by
    ext b
    exact highestOtherBid_le_iff
  rw [hpre]
  exact (Measurable.and measurable_const <|
    Measurable.forall fun j => Measurable.imp measurable_const
      (measurableSet_le (measurable_pi_apply j) measurable_const).mem).setOf

/-- Against i.i.d. bidders drawn from a distribution `μ` with density `f` on `[0, h]` who all play
the same strategy `β` that is strictly increasing on `[0, h]`, bidder `i`'s expected Vickrey
allocation when bidding `β v` (`v ∈ [0, h]`) is `μ((-∞, v]) ^ (n - 1)`. -/
theorem integral_allocation_update_of_strictMonoOn {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (Icc 0 h)) (i : ι) {v : ℝ} (hv : v ∈ Icc 0 h) :
    ∫ w, allocation (Function.update (fun j => β (w j)) i (β v)) i
        ∂Measure.pi (fun _ : ι => μ) =
      μ.real (Iic v) ^ (Fintype.card ι - 1) := by
  have := hμ.nullSingletonClass
  set s : ι → Set ℝ := fun j => if j = i then univ else if j < i then Iio v else Iic v with hs
  have hsm : ∀ j, MeasurableSet (s j) := fun j => by
    simp only [hs]
    split_ifs
    exacts [.univ, measurableSet_Iio, measurableSet_Iic]
  have hae : (fun w : ι → ℝ => allocation (Function.update (fun j => β (w j)) i (β v)) i) =ᵐ[
      Measure.pi fun _ : ι => μ] (univ.pi s).indicator 1 := by
    filter_upwards [ae_mem_box fun _ : ι => hμ] with w hw
    have hwin : Wins (Function.update (fun j => β (w j)) i (β v)) i ↔ w ∈ univ.pi s := by
      simp only [Wins, mem_univ_pi, hs]
      refine forall_congr' fun j => ?_
      rcases eq_or_ne j i with rfl | hj
      · simp
      · rw [Function.update_self, Function.update_of_ne hj, ite_eq_right hj,
          hβ.le_iff_le (hw j) hv, hβ.lt_iff_lt (hw j) hv]
        rcases lt_or_gt_of_ne hj with hlt | hgt
        · simp +contextual [hj, hlt, le_of_lt]
        · simp [hj, not_lt.2 hgt.le]
    by_cases hmem : w ∈ univ.pi s
    · simp [hmem, allocation_eq_one_iff.2 (hwin.2 hmem)]
    · simp [hmem, allocation_eq_zero_iff.2 (mt hwin.1 hmem)]
  rw [integral_congr_ae hae, integral_indicator_one (MeasurableSet.univ_pi hsm), measureReal_def,
    Measure.pi_pi, ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [hs, ↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  have hsj : ∀ j ∈ Finset.univ.erase i, (μ (s j)).toReal = μ.real (Iic v) := fun j hj => by
    have hne : j ≠ i := Finset.ne_of_mem_erase hj
    simp only [hs, ite_eq_right hne, ← measureReal_def]
    split_ifs
    · exact measureReal_congr Iio_ae_eq_Iic
    · rfl
  rw [Finset.prod_congr rfl hsj, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

/-- Against i.i.d. bidders drawn from a distribution `μ` with density `f` on `[0, h]` who all play
a strictly increasing strategy `β` on `[0, h]`, any bid `z ≥ β h` wins with probability `1`. -/
theorem integral_allocation_update_of_strictMonoOn_ge {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (Icc 0 h)) (i : ι) {z : ℝ} (hz : β h ≤ z) :
    ∫ w, allocation (Function.update (fun j => β (w j)) i z) i
        ∂Measure.pi (fun _ : ι => μ) = 1 := by
  have := hμ.nullSingletonClass
  have hne : ∀ j : ι, ∀ᵐ w ∂Measure.pi (fun _ : ι => μ), w j ≠ h := fun j =>
    (Measure.quasiMeasurePreserving_eval (fun _ : ι => μ) j).ae
      (show ∀ᵐ x ∂μ, x ≠ h by simp [ae_iff])
  have hae : (fun w : ι → ℝ => allocation (Function.update (fun j => β (w j)) i z) i) =ᵐ[
      Measure.pi fun _ : ι => μ] fun _ => 1 := by
    filter_upwards [ae_mem_box fun _ : ι => hμ, ae_all_iff.2 hne] with w hw hwh
    refine allocation_eq_one_iff.2 fun j hj => ?_
    rw [Function.update_self, Function.update_of_ne hj]
    have hlt : w j < h := lt_of_le_of_ne (hw j).2 (hwh j)
    have hh : h ∈ Icc 0 h := ⟨(hw j).1.trans (hw j).2, le_rfl⟩
    have hblt : β (w j) < z := (hβ (hw j) hh hlt).trans_le hz
    exact ⟨hblt.le, fun _ => hblt⟩
  rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]

/-- **Exact optimal revenue for `n` i.i.d. uniform `[0, 1]` bidders**: the expected revenue of
Myerson's optimal auction (second-price auction with reserve price `1 / 2`) is
`(n − 1 + (1 / 2) ^ n) / (n + 1)`. The proof uses the virtual-welfare identity
`integral_sum_myersonPayment_eq` and integrates `φ(z) · z ^ (n − 1) = (2 z − 1) z ^ (n − 1)` over
`[1 / 2, 1]` for each of the `n` bidders. -/
theorem integral_sum_payment_secondPriceReserve_uniform :
    ∫ v, ∑ i : ι, max (1 / 2 : ℝ) (highestOtherBid v i) *
        reserveAllocation (virtualValue (volume.restrict (Icc 0 1)) (fun _ => 1)) v i
        ∂Measure.pi (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) =
      ((Fintype.card ι : ℝ) - 1 + (1 / 2) ^ Fintype.card ι) / (Fintype.card ι + 1) := by
  set unif : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have hunifProb : IsProbabilityMeasure unif :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  set φ : ℝ → ℝ := virtualValue unif (fun _ => 1)
  have hφm : Measurable φ := hasValueDensity_uniform.measurable_virtualValue
  have hB : ∀ v : ι → ℝ, 0 ≤ v → ∀ i, |reserveAllocation φ v i| ≤ 1 := fun v _ i => by
    rcases reserveAllocation_binary φ v i with h | h <;> rw [h] <;> norm_num
  have hpay : ∫ v, ∑ i : ι, max (1 / 2 : ℝ) (highestOtherBid v i) * reserveAllocation φ v i
        ∂Measure.pi (fun _ : ι => unif) =
      ∫ v, ∑ i : ι, φ (v i) * reserveAllocation φ v i ∂Measure.pi (fun _ : ι => unif) := by
    rw [← integral_sum_myersonPayment_eq (fun _ : ι => hasValueDensity_uniform)
      (fun i => measurable_reserveAllocation hφm i) hB]
    refine integral_congr_ae ((ae_nonneg fun _ : ι => hasValueDensity_uniform).mono fun v hv => ?_)
    exact Finset.sum_congr rfl fun i _ => (myersonPayment_reserveAllocation
      (isRegular_uniform.strictMonoOn_Ioi hasValueDensity_uniform).monotoneOn
      isReserveThreshold_uniform hv i).symm
  rw [hpay]
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [Fintype.card_eq_zero]
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  have hint : ∀ i : ι, Integrable (fun v : ι → ℝ => φ (v i) * reserveAllocation φ v i)
      (Measure.pi fun _ : ι => unif) := fun i =>
    integrable_virtualValue_mul (fun _ : ι => hasValueDensity_uniform) i
      (measurable_reserveAllocation hφm i) fun v hv => hB v hv i
  rw [integral_finsetSum _ fun i _ => hint i]
  have hi : ∀ i : ι, ∫ v : ι → ℝ, φ (v i) * reserveAllocation φ v i
        ∂Measure.pi (fun _ : ι => unif) =
      (2 * (1 - (1 / 2 : ℝ) ^ (Fintype.card ι + 1)) / (Fintype.card ι + 1) -
        (1 - (1 / 2 : ℝ) ^ Fintype.card ι) / Fintype.card ι) := by
    intro i
    rw [← integral_integral_update_swap (fun _ : ι => unif) (hint i) i]
    have hinner : ∀ z ∈ Icc (0 : ℝ) 1,
        ∫ v : ι → ℝ, φ (Function.update v i z i) * reserveAllocation φ (Function.update v i z) i
            ∂Measure.pi (fun _ : ι => unif) =
          if (1 / 2 : ℝ) ≤ z then (2 * z - 1) * z ^ (Fintype.card ι - 1) else 0 := by
      intro z hz
      have hφeq : φ z = 2 * z - 1 := virtualValue_uniform hz
      simp only [Function.update_self, integral_const_mul]
      by_cases hz2 : (1 / 2 : ℝ) ≤ z
      · have heq : (fun v : ι → ℝ => reserveAllocation φ (Function.update v i z) i) =
            fun v => allocation (Function.update v i z) i := funext fun v => by
          have hpos : 0 < Function.update v i z i := by rw [Function.update_self]; linarith
          have hφz : 0 ≤ φ (Function.update v i z i) := by
            rw [Function.update_self, hφeq]; linarith
          by_cases hw : Wins (Function.update v i z) i
          · rw [reserveAllocation_eq_one_iff.2 ⟨hw, hpos, hφz⟩, allocation_eq_one_iff.2 hw]
          · rw [reserveAllocation_eq_zero_iff.2 fun h => hw h.1, allocation_eq_zero_iff.2 hw]
        have hIic : unif.real (Iic z) = z := by
          have hset : Iic z ∩ Icc (0 : ℝ) 1 = Icc 0 z :=
            Set.ext fun x => by
              simp only [mem_inter_iff, mem_Iic, mem_Icc]
              exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hz.2⟩⟩
          rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc,
            sub_zero, ENNReal.toReal_ofReal hz.1]
        have halloc : ∫ v : ι → ℝ, allocation (Function.update v i z) i
              ∂Measure.pi (fun _ : ι => unif) = z ^ (Fintype.card ι - 1) := by
          have h := integral_allocation_update_of_strictMonoOn (μ := unif) (β := id)
            hasValueDensity_uniform (strictMono_id.strictMonoOn _) i hz
          simpa only [id_eq, hIic] using h
        rw [heq, halloc, hφeq, ite_eq_left hz2]
      · have hneg : ¬ (0 ≤ φ z) := by rw [hφeq]; linarith
        have hzero : (fun v : ι → ℝ => reserveAllocation φ (Function.update v i z) i) =
            fun _ => 0 := funext fun v =>
          reserveAllocation_eq_zero_iff.2 fun h => by
            rw [Function.update_self] at h; exact hneg h.2.2
        rw [hzero, integral_zero, mul_zero, ite_eq_right hz2]
    have hind : (fun z : ℝ =>
          if (1 / 2 : ℝ) ≤ z then (2 * z - 1) * z ^ (Fintype.card ι - 1) else 0) =
        (Ici (1 / 2 : ℝ)).indicator (fun z : ℝ => (2 * z - 1) * z ^ (Fintype.card ι - 1)) :=
      funext fun z => by simp only [Set.indicator, mem_Ici]
    have hset : Icc (0 : ℝ) 1 ∩ Ici (1 / 2 : ℝ) = Icc (1 / 2 : ℝ) 1 :=
      Set.ext fun z => by
        simp only [mem_inter_iff, mem_Icc, mem_Ici]
        exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨⟨by linarith, h2⟩, h1⟩⟩
    rw [integral_congr_ae ((ae_restrict_mem measurableSet_Icc).mono hinner), hind,
      setIntegral_indicator measurableSet_Ici, hset, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
    have hrew : ∫ z in (1 / 2 : ℝ)..1, (2 * z - 1) * z ^ (Fintype.card ι - 1) =
        ∫ z in (1 / 2 : ℝ)..1, (2 * z ^ Fintype.card ι - z ^ (Fintype.card ι - 1)) :=
      intervalIntegral.integral_congr fun z _ => by
        have hpow : z * z ^ (Fintype.card ι - 1) = z ^ Fintype.card ι := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
        linarith
    rw [hrew, intervalIntegral.integral_sub
        (f := fun z : ℝ => 2 * z ^ Fintype.card ι) (g := fun z : ℝ => z ^ (Fintype.card ι - 1))
        ((continuous_const.mul (continuous_pow _)).intervalIntegrable _ _)
        ((continuous_pow _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_pow, integral_pow, one_pow, one_pow,
      Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel]
    ring
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hn0 : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1 : (Fintype.card ι : ℝ) + 1 ≠ 0 := by positivity
  rw [pow_succ]
  field_simp
  ring

/-- **Exact optimal revenue for two i.i.d. uniform `[0, 1]` bidders**: Myerson's optimal auction
(second-price with reserve `1 / 2`) earns `5 / 12`, strictly exceeding the plain Vickrey auction's
`1 / 3` (`CslibFrontier.GameTheory.Mechanism.FirstPrice`). -/
theorem integral_sum_payment_secondPriceReserve_uniform_two :
    ∫ v, ∑ i : Fin 2, max (1 / 2 : ℝ) (highestOtherBid v i) *
        reserveAllocation (virtualValue (volume.restrict (Icc 0 1)) (fun _ => 1)) v i
        ∂Measure.pi (fun _ : Fin 2 => volume.restrict (Icc (0 : ℝ) 1)) = 5 / 12 := by
  rw [integral_sum_payment_secondPriceReserve_uniform, Fintype.card_fin]
  norm_num

end Vickrey

end Cslib.GameTheory.SingleParameter
