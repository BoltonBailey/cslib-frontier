/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.Bayesian
public import CslibFrontier.GameTheory.Mechanism.Vickrey
public import Mathlib.Probability.ConditionalProbability
import CslibFrontier.Foundations.MeasureTheory.Integral.IntervalPrimitive
import CslibFrontier.Foundations.MeasureTheory.Integral.DyadicThresholds
import CslibFrontier.GameTheory.Mechanism.OptimalAuction
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The first-price auction

A single item is sold to the highest bidder, ties being broken in favour of the smallest index as
in `SingleParameter.Vickrey.allocation`; the winner pays its own bid and losers pay nothing
(winner-pays-bid, [Hartline2021], Chapter 2, §2.3 and equation (2.7.1)). Unlike the second-price
auction, the first-price auction is not DSIC, and bidders shade their bids below their values.

For `n` bidders with independent valuations uniform on `[0, 1]`, bidding `β(v) = (n − 1) v / n`
satisfies `FirstPrice.interimOptimal_uniformBid`, with expected revenue
`(n − 1) / (n + 1)` (`FirstPrice.integral_sum_payment_uniformBid`), the same as the second-price
auction's. For two bidders this is [Hartline2021], §2.3 and Example 2.8.1, where each bidder bids
half its value, and the revenue comparison `1/3 = 1/3` of §2.7. The `n`-bidder statement is the
standard generalization of that example. We derive it with Hartline's method of revenue
equivalence (§2.8) and do not quote it from a source.

The proof of the equilibrium goes through the characterization `Mechanism.interimOptimal_iff` of
`CslibFrontier.GameTheory.Mechanism.Bayesian`. Under `β` (for `n ≥ 2`) a bid `z` wins with
probability `min(z / c, 1)^(n − 1)` where `c = (n − 1) / n`
(`FirstPrice.interimAllocation_uniformBid`), so the interim allocation of the type `v` is
`v^(n − 1)`: monotone, and its payment `β(v) v^(n − 1)` is the payment identity's
`v^n − ∫₀^v z^(n − 1) dz`. Bids above `c` are dominated by the bid `c`, which also wins for sure
(Example 2.8.1 (v)(b) for `n = 2`).

## Main definitions

* `SingleParameter.FirstPrice.mechanism`: the first-price auction.
* `SingleParameter.FirstPrice.equilibriumBid μ n`: the general symmetric Bayes–Nash equilibrium
  bid function `v ↦ v − (∫₀^v F(z)^(n − 1) dz) / F(v)^(n − 1)`, where `F(z) = μ((-∞, z])`.
* `SingleParameter.FirstPrice.uniformBid n`: the uniform specialization `v ↦ (n − 1) v / n`.

## Main results

* `SingleParameter.FirstPrice.equilibriumBid_eq_cond_highestOtherBid`: on `(0, h]`, the
  equilibrium bid equals the conditional expectation of the highest other valuation given that
  it is at most `v` ([Hartline2021], §2.8).
* `SingleParameter.FirstPrice.interimOptimal_equilibriumBid`: for `n` i.i.d. bidders with a common
  distribution `μ` having density `f` positive on `(0, h)`, bidding `equilibriumBid μ n` satisfies
  the interim inequalities ([Hartline2021], §2.8). Deviation integrability is separate.
* `SingleParameter.FirstPrice.integral_sum_payment_equilibriumBid_eq_vickrey`: **revenue
  equivalence of the first- and second-price auctions** for general i.i.d. priors with densities
  ([Hartline2021], Corollary 2.7.2).
* `SingleParameter.FirstPrice.eq_equilibriumBid_of_interimOptimal`: with `n ≥ 2` i.i.d. bidders,
  any strictly increasing symmetric strategy satisfying the interim inequalities on `[0, h]`
  agrees there with `equilibriumBid μ n` ([Hartline2021], §2.9). No continuity or zero-boundary
  hypothesis is needed.
* `SingleParameter.FirstPrice.equilibriumBid_uniform`: for `n ≥ 1` bidders on `[0, 1]` under the
  uniform distribution, `equilibriumBid` specializes to `uniformBid n`.
* `SingleParameter.FirstPrice.interimOptimal_uniformBid`: for `n` bidders with values uniform on
  `[0, 1]`, bidding `uniformBid n` satisfies the interim optimality inequalities.
* `SingleParameter.FirstPrice.not_interimOptimal_id`: with at least two bidders, truthful bidding is
  not a Bayes–Nash equilibrium of the first-price auction.
* `SingleParameter.FirstPrice.integral_sum_payment_uniformBid`: its expected revenue is
  `(n − 1) / (n + 1)`.
* `SingleParameter.FirstPrice.integral_sum_payment_uniformBid_eq_vickrey`: revenue equivalence for
  the uniform distribution.
* `SingleParameter.FirstPrice.integral_sum_payment_vickrey`: the expected revenue of the
  second-price auction for `n` uniform bidders is `(n − 1) / (n + 1)`, the expected second-highest
  value (`1/3` for two bidders, [Hartline2021], §2.7).

## References

* [J. D. Hartline, *Mechanism Design and Approximation*][Hartline2021]
-/

open MeasureTheory Set
open Cslib.ForMathlib.MeasureTheory (measurable_intervalIntegral)

public section

namespace Cslib.GameTheory.SingleParameter.FirstPrice

open Vickrey

variable {ι : Type*} [LinearOrder ι]

/-- The **first-price auction**: the highest bidder wins, ties going to the smallest index, and pays
its bid; losers pay nothing ([Hartline2021], §2.3). -/
@[expose] noncomputable def mechanism : Mechanism ι where
  allocation := Vickrey.allocation
  payment b i := b i * Vickrey.allocation b i

/-- The bidding strategy `v ↦ (n − 1) v / n`, the symmetric Bayes–Nash equilibrium of the
first-price auction with `n` bidders whose values are uniform on `[0, 1]`. -/
@[expose] noncomputable def uniformBid (n : ℕ) (v : ℝ) : ℝ := (n - 1) / n * v

theorem measurable_uniformBid (n : ℕ) : Measurable (uniformBid n) :=
  measurable_const.mul measurable_id

/-- With two bidders each bids half its value ([Hartline2021], §2.3). -/
theorem uniformBid_two (v : ℝ) : uniformBid 2 v = v / 2 := by
  simp only [uniformBid, Nat.cast_ofNat]; ring

private theorem unif_isProb : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

private theorem unif_Iic {a : ℝ} (ha : 0 ≤ a) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iic a) = min a 1 := by
  have hset : Iic a ∩ Icc (0 : ℝ) 1 = Icc 0 (min a 1) :=
    Set.ext fun _ => by grind
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (le_min ha zero_le_one)]

private theorem coeff_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ((n : ℝ) - 1) / n :=
  div_pos (by cast_linarith [hn]) (by cast_linarith)

private theorem coeff_nonneg {n : ℕ} (hn : 1 ≤ n) : 0 ≤ ((n : ℝ) - 1) / n :=
  div_nonneg (by cast_linarith [hn]) (Nat.cast_nonneg n)

private theorem coeff_le_one {n : ℕ} (hn : 1 ≤ n) : ((n : ℝ) - 1) / n ≤ 1 := by
  rw [div_le_one (by exact_mod_cast hn)]; linarith

/-- For `n ≥ 1` bidders and `v ≥ 0`, `uniformBid n v ≥ 0`. -/
theorem uniformBid_nonneg {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ uniformBid n v :=
  mul_nonneg (coeff_nonneg hn) hv

variable [Fintype ι]

omit [Fintype ι] in
theorem mechanism_allocation : (mechanism (ι := ι)).allocation = Vickrey.allocation := rfl

/-- **Winner pays bid** ([Hartline2021], equation (2.7.1)): the interim payment at bid `z` is `z`
times the interim allocation at `z`. -/
theorem interimPayment_eq (μ : ι → Measure ℝ) (β : ι → ℝ → ℝ) (i : ι) (z : ℝ) :
    mechanism.interimPayment μ β i z = z * mechanism.interimAllocation μ β i z := by
  simp only [Mechanism.interimPayment, Mechanism.interimAllocation, mechanism,
    Function.update_self]
  exact integral_const_mul z _

/-- With a single bidder, every bid wins with probability `1`. -/
private theorem interimAllocation_of_subsingleton [Subsingleton ι] (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (β : ι → ℝ → ℝ) (i : ι) (z : ℝ) :
    mechanism.interimAllocation μ β i z = 1 := by
  simp only [Mechanism.interimAllocation, mechanism_allocation]
  have h1 : (fun v : ι → ℝ => allocation (Function.update (fun j => β j (v j)) i z) i) =
      fun _ => 1 := funext fun _ => allocation_eq_one_iff.2 (wins_of_subsingleton _ i)
  rw [h1, integral_const, probReal_univ, one_smul]

/-- Interim allocation of the first-price auction when the other bidders, with values uniform on
`[0, 1]`, bid the strictly positive linear strategy `v ↦ c v` (`0 < c`). -/
private theorem interimAllocation_mul {c : ℝ} (hc : 0 < c) (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1)) (fun _ v => c * v) i z =
      min (z / c) 1 ^ (Fintype.card ι - 1) := by
  have := unif_isProb
  have hβ : StrictMonoOn (fun v : ℝ => c * v) (Icc 0 1) :=
    (strictMono_mul_left_of_pos hc).strictMonoOn _
  simp only [Mechanism.interimAllocation, mechanism_allocation]
  rcases le_total (z / c) 1 with hle | hge
  · have hzc : 0 ≤ z / c := div_nonneg hz hc.le
    have h := integral_allocation_update_of_strictMonoOn hasValueDensity_uniform hβ i ⟨hzc, hle⟩
    simpa only [mul_div_cancel₀ z hc.ne', unif_Iic hzc] using h
  · rw [min_eq_right hge, one_pow]
    exact integral_allocation_update_of_strictMonoOn_ge hasValueDensity_uniform hβ i
      (by simpa only [one_mul, mul_one] using (le_div_iff₀ hc).1 hge)

/-- **Interim allocation** of the first-price auction under `uniformBid`: for `n ≥ 2` bidders with
values uniform on `[0, 1]` bidding `c v`, `c = (n − 1) / n > 0`, a bid `z ≥ 0` wins with
probability `min(z / c, 1)^(n − 1)`. -/
theorem interimAllocation_uniformBid (hn : 2 ≤ Fintype.card ι) (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => uniformBid (Fintype.card ι)) i z =
      min (z / ((Fintype.card ι - 1) / Fintype.card ι)) 1 ^ (Fintype.card ι - 1) :=
  interimAllocation_mul (coeff_pos hn) i hz

/-- At a valuation `v ∈ [0, 1]`, the interim allocation under `uniformBid` is `v^(n−1)`, the
probability that `v` is the highest of `n` uniform values. -/
theorem interimAllocation_uniformBid_uniformBid (i : ι) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => uniformBid (Fintype.card ι)) i (uniformBid (Fintype.card ι) v) =
      v ^ (Fintype.card ι - 1) := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rcases eq_or_lt_of_le hn with h1 | h2
  · have := unif_isProb
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
    rw [interimAllocation_of_subsingleton, ← h1, Nat.sub_self, pow_zero]
  · rw [interimAllocation_uniformBid h2 i (uniformBid_nonneg hn hv.1),
      uniformBid, mul_div_cancel_left₀ _ (coeff_pos h2).ne', min_eq_left hv.2]

/-- A bid of at least `(n − 1) / n` wins for sure against `uniformBid`. -/
theorem interimAllocation_uniformBid_of_le (i : ι) {z : ℝ}
    (hz : ((Fintype.card ι : ℝ) - 1) / Fintype.card ι ≤ z) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => uniformBid (Fintype.card ι)) i z = 1 := by
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rcases eq_or_lt_of_le hn with h1 | h2
  · have := unif_isProb
    have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
    exact interimAllocation_of_subsingleton _ _ i z
  · rw [interimAllocation_uniformBid h2 i ((coeff_nonneg hn).trans hz),
      min_eq_right ((one_le_div (coeff_pos h2)).2 hz), one_pow]

/-- **Interim optimality for uniform values** ([Hartline2021], §2.3 and Example 2.8.1 for
two bidders). With `n` bidders whose values are independent and uniform on `[0, 1]`, every bidder
bidding `(n − 1) v / n` satisfies the interim inequalities of the first-price auction. -/
theorem interimOptimal_uniformBid :
    mechanism.InterimOptimal (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) (fun _ => 1)
      (fun _ => uniformBid (Fintype.card ι)) := by
  rw [Mechanism.interimOptimal_iff]
  intro i
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hX (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) := interimAllocation_uniformBid_uniformBid i hv
  refine ⟨fun v hv => uniformBid_nonneg hn hv.1,
    fun w hw v hv hwv => by simpa only [hX v hv, hX w hw] using pow_le_pow_left₀ hw.1 hwv _,
    fun v hv => ?_, fun _ _ z hz => ?_⟩
  · rw [interimPayment_eq, interimPayment_eq, hX v hv,
      intervalIntegral.integral_congr fun z hz =>
        hX z ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩,
      integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
      zero_pow hn.ne', sub_zero, uniformBid, uniformBid, mul_zero, zero_mul, zero_add,
      mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    have : (Fintype.card ι : ℝ) ≠ 0 := by positivity
    field_simp
  · rcases lt_or_ge z (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) with hzc | hzc
    · have hcpos : 0 < ((Fintype.card ι : ℝ) - 1) / Fintype.card ι := hz.trans_lt hzc
      exact ⟨z / (((Fintype.card ι : ℝ) - 1) / Fintype.card ι),
        ⟨by positivity, (div_le_one hcpos).2 hzc.le⟩,
        by rw [uniformBid, mul_div_cancel₀ _ hcpos.ne']⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by
        rw [uniformBid, mul_one, interimPayment_eq, interimPayment_eq,
          interimAllocation_uniformBid_of_le i hzc, interimAllocation_uniformBid_of_le i le_rfl]
        linarith⟩

/-- **Bid shading.** With at least two bidders whose values are uniform on `[0, 1]`, truthful
bidding is not a Bayes–Nash equilibrium of the first-price auction: by bidding `1/2` instead of
its value, which leaves it nothing, the type `1` wins with probability `2^(1 − n)` and gains
utility `(1 − 1/2) · 2^(1 − n) = 2^(−n) > 0`. -/
theorem not_interimOptimal_id (hn : 1 < Fintype.card ι) :
    ¬ mechanism.InterimOptimal (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) (fun _ => 1)
      (fun _ v => v) := by
  intro hM
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hX : ∀ z, 0 ≤ z → mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
      (fun _ v => v) i z = min z 1 ^ (Fintype.card ι - 1) := fun z hz => by
    simpa only [one_mul, div_one] using interimAllocation_mul (ι := ι) one_pos i hz
  have h := (hM i 1 ⟨zero_le_one, le_rfl⟩).2 (1 / 2) (by norm_num)
  rw [interimPayment_eq, interimPayment_eq, hX _ (by norm_num), hX _ zero_le_one,
    min_eq_left (by norm_num), min_self, one_pow] at h
  linarith [pow_pos (one_half_pos (α := ℝ)) (Fintype.card ι - 1)]

theorem integrable_payment_uniformBid (i : ι) :
    Integrable (fun v : ι → ℝ => mechanism.payment (fun j => uniformBid (Fintype.card ι) (v j)) i)
      (Measure.pi fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) := by
  have := unif_isProb
  have hm : Measurable fun v : ι → ℝ => Vickrey.allocation
      (fun j => uniformBid (Fintype.card ι) (v j)) i :=
    (measurable_allocation i).comp
      (measurable_pi_iff.2 fun j => (measurable_uniformBid _).comp (measurable_pi_apply j))
  refine Integrable.of_bound
    (((measurable_uniformBid _).comp (measurable_pi_apply i)).mul hm).aestronglyMeasurable 1 ?_
  have hn : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  filter_upwards [ae_mem_box fun _ : ι => hasValueDensity_uniform] with v hv
  have h1 : uniformBid (Fintype.card ι) (v i) ≤ 1 :=
    (mul_le_of_le_one_left (hv i).1 (coeff_le_one hn)).trans (hv i).2
  rcases allocation_binary (fun j => uniformBid (Fintype.card ι) (v j)) i with h | h <;>
    simp [mechanism, h, abs_of_nonneg (uniformBid_nonneg hn (hv i).1), h1]

/-- **Expected revenue of the first-price auction** for `n` uniform bidders in the equilibrium
`uniformBid n`: `(n − 1) / (n + 1)`. Each bidder pays
`E[β(v) v^(n − 1)] = (n − 1) / (n (n + 1))`. -/
theorem integral_sum_payment_uniformBid [Nonempty ι] :
    ∫ v, ∑ i, mechanism.payment (fun j => uniformBid (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) := by
  have := unif_isProb
  have hn : 0 < Fintype.card ι := Fintype.card_pos
  rw [integral_finsetSum _ fun i _ => integrable_payment_uniformBid i]
  have hi : ∀ i, ∫ v, mechanism.payment (fun j => uniformBid (Fintype.card ι) (v j)) i
      ∂Measure.pi (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) =
        ((Fintype.card ι : ℝ) - 1) / Fintype.card ι / (Fintype.card ι + 1) := by
    intro i
    rw [Mechanism.integral_payment_eq_integral_interimPayment _ _ i
      (integrable_payment_uniformBid i)]
    have hae : ∀ᵐ z ∂(volume.restrict (Icc (0 : ℝ) 1)),
        mechanism.interimPayment (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1))
          (fun _ => uniformBid (Fintype.card ι)) i (uniformBid (Fintype.card ι) z) =
        ((Fintype.card ι : ℝ) - 1) / Fintype.card ι * z ^ Fintype.card ι := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      rw [interimPayment_eq, interimAllocation_uniformBid_uniformBid i hz, uniformBid, mul_assoc,
        ← pow_succ', Nat.sub_add_cancel hn]
    rw [integral_congr_ae hae, integral_const_mul, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero]
    ring
  rw [Finset.sum_congr rfl fun i _ => hi i, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- **Revenue equivalence of the first- and second-price auctions** for values uniform on
`[0, 1]` ([Hartline2021], Corollary 2.7.2, for the uniform distribution): the first-price auction
in the equilibrium `uniformBid n` and the second-price auction with truthful bids have the same
expected revenue. The proof is the method of revenue equivalence: both equilibria allocate to the
highest-valued bidder and the zero type pays nothing in both, so both revenues equal the expected
virtual welfare of the highest-value allocation (`Mechanism.InterimOptimal.integral_sum_payment_eq`
and `Mechanism.IsDSIC.integral_sum_payment_eq`). -/
theorem integral_sum_payment_uniformBid_eq_vickrey :
    ∫ v, ∑ i, mechanism.payment (fun j => uniformBid (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) =
      ∫ v, ∑ i, Vickrey.mechanism.payment v i
        ∂Measure.pi (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) := by
  have := unif_isProb
  have hB : ∀ b : ι → ℝ, 0 ≤ b → ∀ i, |Vickrey.allocation b i| ≤ 1 := fun b _ i => by
    rcases allocation_binary b i with h | h <;> rw [h] <;> norm_num
  have hm : ∀ i, Measurable fun v : ι → ℝ => Vickrey.allocation
      (fun j => uniformBid (Fintype.card ι) (v j)) i := fun i =>
    (measurable_allocation i).comp
      (measurable_pi_iff.2 fun j => (measurable_uniformBid _).comp (measurable_pi_apply j))
  rw [interimOptimal_uniformBid.integral_sum_payment_eq (fun _ => hasValueDensity_uniform)
      integrable_payment_uniformBid hm hB,
    Vickrey.mechanism_isDSIC.integral_sum_payment_eq Vickrey.mechanism_isNormalized
      (fun _ => hasValueDensity_uniform) (fun i => measurable_allocation i) hB]
  simp only [interimPayment_eq, uniformBid, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
  congr 1 with v : 1
  refine Finset.sum_congr rfl fun i _ => mul_eq_mul_left_iff.mpr (.inl ?_)
  dsimp only [mechanism, Vickrey.mechanism]
  rcases le_or_gt (Fintype.card ι) 1 with h1 | h2
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1
    rw [allocation_eq_one_iff.2 (wins_of_subsingleton _ i),
      allocation_eq_one_iff.2 (wins_of_subsingleton _ i)]
  · exact allocation_comp (φ := uniformBid (Fintype.card ι))
      (strictMono_mul_left_of_pos (coeff_pos h2)) v i

/-- **Expected revenue of the second-price auction** for `n` bidders with values uniform on
`[0, 1]` and truthful bids: `(n − 1) / (n + 1)`, the expected second-highest value (`1/3` for two
bidders, [Hartline2021], §2.7). -/
theorem integral_sum_payment_vickrey [Nonempty ι] :
    ∫ v, ∑ i, Vickrey.mechanism.payment v i
        ∂Measure.pi (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) =
      ((Fintype.card ι : ℝ) - 1) / (Fintype.card ι + 1) := by
  rw [← integral_sum_payment_uniformBid_eq_vickrey, integral_sum_payment_uniformBid]

/-! ### General i.i.d. priors with densities -/

section GeneralIID

open ProbabilityTheory

/-- The CDF `v ↦ μ((-∞, v])` vanishes at and below `0`. -/
private theorem hasValueDensity_measureReal_Iic_eq_zero {μ : Measure ℝ}
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {v : ℝ} (hv : v ≤ 0) :
    μ.real (Iic v) = 0 := by
  have := hμ.nullSingletonClass
  have hsub : Iic v ⊆ ({0} : Set ℝ) ∪ {w | w ∉ Icc 0 h} := fun w hw =>
    (em (w = 0)).imp_right fun hw0 hm => hw0 (le_antisymm (hw.trans hv) hm.1)
  simp [measureReal_def,
    measure_mono_null hsub (measure_union_null (measure_singleton 0) (ae_iff.1 hμ.ae_mem))]

/-- The CDF `v ↦ μ((-∞, v])` is strictly increasing on `[0, h]` when the density is positive on
`(0, h)`. -/
theorem hasValueDensity_strictMonoOn_measureReal_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    StrictMonoOn (fun v => μ.real (Iic v)) (Icc 0 h) := by
  intro a ha b hb hab
  have hpos : 0 < μ.real (Ioo a b) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
    have hIoo_sub : Ioo a b ⊆ Icc 0 h := fun x hx => ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩
    rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hIoo_sub]
    refine ne_of_gt <| (setLIntegral_pos_iff hμ.measurable.coe_nnreal_ennreal).2 ?_
    have hsupp : Ioo a b ⊆ Function.support (fun x => (f x : ENNReal)) ∩ Ioo a b := fun x hx =>
      ⟨by simpa only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero] using
        (hμ.pos x ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩).ne', hx⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab))
      (measure_mono (μ := volume) hsupp)
  have hdisj : Disjoint (Iic a) (Ioo a b) :=
    Set.disjoint_left.2 fun _ hx1 hx2 => not_lt.2 hx1 hx2.1
  have hle : μ.real (Iic a) + μ.real (Ioo a b) ≤ μ.real (Iic b) := by
    rw [← measureReal_union hdisj measurableSet_Ioo]
    exact measureReal_mono (union_subset (Iic_subset_Iic.2 hab.le) fun _ hx => hx.2.le)
  linarith

/-- The CDF `v ↦ μ((-∞, v])` is strictly positive on `(0, ∞)`. -/
theorem hasValueDensity_measureReal_Iic_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {v : ℝ} (hv : 0 < v) :
    0 < μ.real (Iic v) := by
  have hh := hμ.h_pos
  have hw0 : 0 < min v h := lt_min hv hh
  have hlt := hasValueDensity_strictMonoOn_measureReal_Iic hμ ⟨le_rfl, hh.le⟩
    ⟨hw0.le, min_le_right v h⟩ hw0
  dsimp only at hlt
  rw [hasValueDensity_measureReal_Iic_eq_zero hμ le_rfl] at hlt
  exact hlt.trans_le (measureReal_mono (Iic_subset_Iic.2 (min_le_left v h)))

/-- The CDF `v ↦ μ((-∞, v])` is continuous on `[0, h]`. -/
theorem hasValueDensity_continuousOn_measureReal_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    ContinuousOn (fun v => μ.real (Iic v)) (Icc 0 h) := by
  have hh := hμ.h_pos.le
  have hint : IntegrableOn (fun x : ℝ => (f x : ℝ)) (Icc 0 h) volume := by
    refine ⟨hμ.measurable.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    have hnorm : ∫⁻ x in Icc 0 h, ‖(f x : ℝ)‖ₑ = μ univ := by
      rw [hμ.eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      exact setLIntegral_congr_fun measurableSet_Icc fun x _ => by
        rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [HasFiniteIntegral, hnorm, measure_univ]
    exact ENNReal.one_lt_top
  refine (uIcc_of_le hh ▸
    intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hh ▸ hint)).congr fun v hv => ?_
  have hset : Iic v ∩ Icc 0 h = Icc 0 v := by ext; grind
  have hintv : IntegrableOn (fun x : ℝ => (f x : ℝ)) (Ioc 0 v) volume :=
    hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hv.2))
  rw [measureReal_def, hμ.eq_withDensity, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hset,
    setLIntegral_congr Ioc_ae_eq_Icc.symm,
    show (∫⁻ x in Ioc 0 v, (f x : ENNReal)) = ∫⁻ x in Ioc 0 v, ENNReal.ofReal (f x : ℝ) from
      setLIntegral_congr_fun measurableSet_Ioc fun x _ => ENNReal.ofReal_coe_nnreal.symm,
    ← ofReal_integral_eq_lintegral_ofReal hintv
      (Filter.Eventually.of_forall fun _ => by positivity),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ => by positivity),
    ← intervalIntegral.integral_of_le hv.1]

/-- The **symmetric Bayes–Nash equilibrium bid function** of the `n`-bidder first-price auction
for a common valuation distribution `μ` ([Hartline2021], §2.8–2.9):
`b(v) = v − (∫₀^v F(z)^(n − 1) dz) / F(v)^(n − 1)`, where `F(z) = μ((-∞, z])`. At `v = 0` (and
for `n = 1`), this evaluates to `0`. -/
@[expose] noncomputable def equilibriumBid (μ : Measure ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  v - (∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1)) / μ.real (Iic v) ^ (n - 1)

@[simp]
theorem equilibriumBid_zero (μ : Measure ℝ) (n : ℕ) : equilibriumBid μ n 0 = 0 := by
  simp [equilibriumBid]

@[simp]
theorem equilibriumBid_one (μ : Measure ℝ) (v : ℝ) : equilibriumBid μ 1 v = 0 := by
  simp [equilibriumBid]

private theorem monotone_measureReal_Iic_pow (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Monotone fun z : ℝ => μ.real (Iic z) ^ (n - 1) :=
  fun _ _ hab => pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Iic_subset_Iic.2 hab)) _

theorem measurable_equilibriumBid (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Measurable (equilibriumBid μ n) := by
  have hG : Measurable fun z : ℝ => μ.real (Iic z) ^ (n - 1) :=
    (monotone_measureReal_Iic_pow μ n).measurable
  exact measurable_id.sub
    ((measurable_intervalIntegral (G := fun _ z => μ.real (Iic z) ^ (n - 1))
      (hG.comp measurable_snd) measurable_const measurable_id).div hG)

/-- The equilibrium bid is nonnegative and does not exceed the valuation on `[0, h]`. -/
theorem equilibriumBid_bounds {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal} {h : ℝ}
    (hμ : HasValueDensity μ f h) (n : ℕ) {v : ℝ} (hv : v ∈ Icc 0 h) :
    0 ≤ equilibriumBid μ n v ∧ equilibriumBid μ n v ≤ v := by
  rcases hv.1.eq_or_lt with rfl | hvpos
  · simp
  have hGpos : 0 < μ.real (Iic v) ^ (n - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ hvpos) _
  have hnonneg : 0 ≤ ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1) :=
    intervalIntegral.integral_nonneg hv.1 fun _ _ => by positivity
  have hle : ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1) ≤ v * μ.real (Iic v) ^ (n - 1) := by
    simpa only [sub_zero] using
      (((monotone_measureReal_Iic_pow μ n).monotoneOn _).intervalIntegral_bounds hv.1).2
  unfold equilibriumBid
  exact ⟨sub_nonneg.2 ((div_le_iff₀ hGpos).2 hle), sub_le_self _ (by positivity)⟩

/-- For `n ≥ 2` bidders, the equilibrium bid is strictly positive on `(0, h]`. -/
private theorem equilibriumBid_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) {n : ℕ} (hn : 1 < n) {v : ℝ} (hv : v ∈ Ioc 0 h) :
    0 < equilibriumBid μ n v := by
  have hGmono := monotone_measureReal_Iic_pow μ n
  have hGpos : 0 < μ.real (Iic v) ^ (n - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ hv.1) _
  have hGlt : μ.real (Iic (v / 2)) ^ (n - 1) < μ.real (Iic v) ^ (n - 1) :=
    pow_lt_pow_left₀
      (hasValueDensity_strictMonoOn_measureReal_Iic hμ
        ⟨by linarith [hv.1], by linarith [hv.1, hv.2]⟩
        ⟨hv.1.le, hv.2⟩ (by linarith [hv.1]))
      measureReal_nonneg (Nat.sub_ne_zero_of_lt hn)
  have h1 :=
    ((hGmono.monotoneOn _).intervalIntegral_bounds (by linarith [hv.1] : (0 : ℝ) ≤ v / 2)).2
  have h2 := ((hGmono.monotoneOn _).intervalIntegral_bounds (by linarith [hv.1] : v / 2 ≤ v)).2
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := v / 2) (c := v)
    (hGmono.intervalIntegrable (μ := volume)) (hGmono.intervalIntegrable (μ := volume))
  have hlt : ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1) < v * μ.real (Iic v) ^ (n - 1) := by
    linarith [mul_lt_mul_of_pos_left hGlt (half_pos hv.1)]
  unfold equilibriumBid
  exact sub_pos.2 ((div_lt_iff₀ hGpos).2 hlt)

/-- For `n ≥ 2` bidders, `equilibriumBid μ n` is strictly increasing on `[0, h]`. -/
theorem strictMonoOn_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) {n : ℕ} (hn : 1 < n) :
    StrictMonoOn (equilibriumBid μ n) (Icc 0 h) := by
  intro u hu v hv huv
  rcases hu.1.eq_or_lt with rfl | hupos
  · rw [equilibriumBid_zero]
    exact equilibriumBid_pos hμ hn ⟨huv, hv.2⟩
  have hGmono := monotone_measureReal_Iic_pow μ n
  have hGu : 0 < μ.real (Iic u) ^ (n - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ hupos) _
  have hGv : 0 < μ.real (Iic v) ^ (n - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ (hupos.trans huv)) _
  have hGlt : μ.real (Iic u) ^ (n - 1) < μ.real (Iic v) ^ (n - 1) :=
    pow_lt_pow_left₀ (hasValueDensity_strictMonoOn_measureReal_Iic hμ hu hv huv)
      measureReal_nonneg (Nat.sub_ne_zero_of_lt hn)
  have hIu_pos : 0 < ∫ z in (0 : ℝ)..u, μ.real (Iic z) ^ (n - 1) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (a := (0 : ℝ)) (b := u / 2) (c := u)
      (hGmono.intervalIntegrable (μ := volume)) (hGmono.intervalIntegrable (μ := volume))
    have h1 : 0 ≤ ∫ z in (0 : ℝ)..u / 2, μ.real (Iic z) ^ (n - 1) :=
      intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity
    have h2 := ((hGmono.monotoneOn _).intervalIntegral_bounds (by linarith : u / 2 ≤ u)).1
    have hpos : 0 < (u / 2) * μ.real (Iic (u / 2)) ^ (n - 1) :=
      mul_pos (half_pos hupos) (pow_pos (hasValueDensity_measureReal_Iic_pos hμ (half_pos hupos)) _)
    linarith
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := u) (c := v)
    (hGmono.intervalIntegrable (μ := volume)) (hGmono.intervalIntegrable (μ := volume))
  unfold equilibriumBid
  rw [← hsplit, add_div]
  have hterm1 : (∫ z in u..v, μ.real (Iic z) ^ (n - 1)) / μ.real (Iic v) ^ (n - 1) ≤ v - u :=
    (div_le_iff₀ hGv).2 ((hGmono.monotoneOn _).intervalIntegral_bounds huv.le).2
  have hterm2 := div_lt_div_of_pos_left hIu_pos hGu hGlt
  linarith

/-- `equilibriumBid μ n` is continuous on `[0, h]`. -/
theorem continuousOn_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) (n : ℕ) :
    ContinuousOn (equilibriumBid μ n) (Icc 0 h) := by
  have hh := hμ.h_pos.le
  have hGcont : ContinuousOn (fun v : ℝ => μ.real (Iic v) ^ (n - 1)) (Icc 0 h) :=
    (hasValueDensity_continuousOn_measureReal_Iic hμ).pow (n - 1)
  have hIint : IntegrableOn (fun z : ℝ => μ.real (Iic z) ^ (n - 1)) (uIcc 0 h) volume :=
    uIcc_of_le hh ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le hh).1
      ((monotone_measureReal_Iic_pow μ n).intervalIntegrable (μ := volume))
  have hIcont : ContinuousOn (fun v : ℝ => ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1)) (Icc 0 h) :=
    uIcc_of_le hh ▸ intervalIntegral.continuousOn_primitive_interval hIint
  intro v hv
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [ContinuousWithinAt, equilibriumBid_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuousWithinAt_id (s := Icc 0 h) (x := 0))
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx => (equilibriumBid_bounds hμ n hx).1)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hx => (equilibriumBid_bounds hμ n hx).2)
  · exact continuousWithinAt_id.sub
      ((hIcont v hv).div (hGcont v hv)
        (pow_pos (hasValueDensity_measureReal_Iic_pos hμ hvpos) _).ne')

/-- For `z ≥ 0`, the probability that all other bidders' i.i.d. valuations are at most `z` is
`μ((-∞, z]) ^ (n - 1)`. -/
private theorem pi_measureReal_highestOtherBid_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    (Measure.pi fun _ : ι => μ).real {w : ι → ℝ | highestOtherBid w i ≤ z} =
      μ.real (Iic z) ^ (Fintype.card ι - 1) := by
  set s : ι → Set ℝ := fun j => if j = i then univ else Iic z
  have hset : {w : ι → ℝ | highestOtherBid w i ≤ z} = univ.pi s := Set.ext fun w => by
    simp only [mem_ofPred_eq, highestOtherBid_le_iff, mem_univ_pi, s, hz, true_and]
    exact forall_congr' fun j => by by_cases hj : j = i <;> simp [hj]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [s, ↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  rw [Finset.prod_congr rfl (g := fun _ => μ.real (Iic z)) fun j hj => by
      simp only [ite_eq_right (Finset.ne_of_mem_erase hj), ← measureReal_def],
    Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **Conditional-expectation characterization of the first-price equilibrium bid**
([Hartline2021], §2.8): for i.i.d. bidders drawn from `μ` with a density on `[0, h]` and any
valuation `v ∈ (0, h]`, `equilibriumBid μ n v` equals the conditional expectation of the highest
other valuation given that it does not exceed `v`. -/
theorem equilibriumBid_eq_cond_highestOtherBid {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (i : ι) {v : ℝ} (hv : v ∈ Ioc 0 h) :
    equilibriumBid μ (Fintype.card ι) v =
      ∫ w, highestOtherBid w i
        ∂((Measure.pi fun _ : ι => μ)[|{w | highestOtherBid w i ≤ v}]) := by
  set ν : Measure (ι → ℝ) := Measure.pi fun _ : ι => μ
  set A : Set (ι → ℝ) := {w | highestOtherBid w i ≤ v}
  have hA_meas : MeasurableSet A := measurableSet_le (measurable_highestOtherBid i) measurable_const
  have hA_real : ν.real A = μ.real (Iic v) ^ (Fintype.card ι - 1) :=
    pi_measureReal_highestOtherBid_le i hv.1.le
  have hGpos : 0 < μ.real (Iic v) ^ (Fintype.card ι - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ hv.1) _
  rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
    ← measureReal_def, ← div_eq_inv_mul, hA_real]
  -- Pointwise layer-cake on `[0, v]`: `m = v - ∫ z in Ioc 0 v, 1_{m ≤ z}`.
  have hpt : ∀ w ∈ A, highestOtherBid w i =
      v - ∫ z in Ioc (0 : ℝ) v, (Ici (highestOtherBid w i)).indicator (fun _ => (1 : ℝ)) z := by
    intro w hw
    have hm0 : 0 ≤ highestOtherBid w i := highestOtherBid_nonneg w i
    have hae : (Ioc (0 : ℝ) v ∩ Ici (highestOtherBid w i) : Set ℝ) =ᵐ[volume]
        Ioc (highestOtherBid w i) v := by
      filter_upwards [compl_mem_ae_iff.2 (measure_singleton (highestOtherBid w i))] with z hz
      exact ⟨fun ⟨⟨_, h2⟩, h3⟩ => ⟨lt_of_le_of_ne h3 (Ne.symm hz), h2⟩,
        fun ⟨h1, h2⟩ => ⟨⟨hm0.trans_lt h1, h2⟩, h1.le⟩⟩
    rw [setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one,
      measureReal_congr hae, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.2 hw)]
    ring
  -- Swap the order of integration over `(A, Ioc 0 v)` via Fubini.
  have hF_int : Integrable
      (fun p : (ι → ℝ) × ℝ => (Ici (highestOtherBid p.1 i)).indicator (fun _ => (1 : ℝ)) p.2)
      ((ν.restrict A).prod (volume.restrict (Ioc (0 : ℝ) v))) := by
    have hS : MeasurableSet {p : (ι → ℝ) × ℝ | highestOtherBid p.1 i ≤ p.2} :=
      measurableSet_le ((measurable_highestOtherBid i).comp measurable_fst) measurable_snd
    refine Integrable.of_bound
      (((measurable_const (a := (1 : ℝ))).indicator hS).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun p => by simp only [Set.indicator, mem_Ici, mem_ofPred_eq]))
      1 (Filter.Eventually.of_forall fun p => by simp only [Set.indicator]; split_ifs <;> norm_num)
  have hdouble :
      ∫ w in A, (∫ z in Ioc (0 : ℝ) v,
          (Ici (highestOtherBid w i)).indicator (fun _ => (1 : ℝ)) z) ∂ν =
        ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (Fintype.card ι - 1) := by
    rw [integral_integral_swap hF_int, intervalIntegral.integral_of_le hv.1.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
    have hind : (fun w : ι → ℝ => (Ici (highestOtherBid w i)).indicator (fun _ => (1 : ℝ)) z) =
        {w | highestOtherBid w i ≤ z}.indicator (fun _ => (1 : ℝ)) :=
      funext fun _ => by simp only [Set.indicator, mem_Ici, mem_ofPred_eq]
    have hsub : {w : ι → ℝ | highestOtherBid w i ≤ z} ⊆ A := fun _ hw => hw.trans hz.2
    rw [hind,
      setIntegral_indicator (measurableSet_le (measurable_highestOtherBid i) measurable_const),
      inter_eq_right.2 hsub, setIntegral_const, smul_eq_mul, mul_one,
      pi_measureReal_highestOtherBid_le i hz.1.le]
  rw [setIntegral_congr_fun hA_meas hpt, integral_sub integrableOn_const hF_int.integral_prod_left,
    setIntegral_const, smul_eq_mul, mul_comm, hA_real, hdouble, sub_div,
    mul_div_cancel_right₀ _ hGpos.ne']
  rfl

/-- **Interim optimality for highest-bidder auctions**: if `M` allocates
via `Vickrey.allocation` and `β` is a continuous strategy on `[0, h]` with `β 0 = 0`, nonnegative
on `[0, h]`, strictly increasing when `n ≥ 2`, satisfying the payment identity and never rewarding
overbidding above `β h` (or above `0` when `n = 1`), then `β` satisfies `InterimOptimal`.
A Bayes–Nash conclusion also needs integrability for every legal bid. -/
theorem interimOptimal_of_vickrey_allocation {M : Mechanism ι}
    (halloc : M.allocation = Vickrey.allocation) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {β : ℝ → ℝ}
    (hβ0 : β 0 = 0) (hnonneg : ∀ v ∈ Icc 0 h, 0 ≤ β v)
    (hstrict : 1 < Fintype.card ι → StrictMonoOn β (Icc 0 h))
    (hcont : ContinuousOn β (Icc 0 h))
    (hpay : ∀ i, ∀ v ∈ Icc 0 h,
      M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β v) =
        M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β 0) +
          (v * μ.real (Iic v) ^ (Fintype.card ι - 1) -
            ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (Fintype.card ι - 1)))
    (hpay_one : Fintype.card ι = 1 → ∀ i, ∀ z, 0 ≤ z →
      M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β 0) ≤
        M.interimPayment (fun _ : ι => μ) (fun _ => β) i z)
    (hpay_ge : 1 < Fintype.card ι → ∀ i, ∀ z, β h ≤ z →
      M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β h) ≤
        M.interimPayment (fun _ : ι => μ) (fun _ => β) i z) :
    M.InterimOptimal (fun _ : ι => μ) (fun _ => h) (fun _ => β) := by
  have hh := hμ.h_pos.le
  rw [Mechanism.interimOptimal_iff]
  intro i
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.2 ⟨i⟩)) with h1 | h2
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
    have hX (z : ℝ) : M.interimAllocation (fun _ : ι => μ) (fun _ => β) i z = 1 := by
      simpa only [Mechanism.interimAllocation, halloc, mechanism_allocation] using
        interimAllocation_of_subsingleton (fun _ : ι => μ) (fun _ => β) i z
    refine ⟨hnonneg, fun _ _ _ _ _ => by simp [hX], fun v hv => ?_, fun _ _ z hz => ?_⟩
    · have hp := hpay i v hv
      rw [← h1] at hp
      simpa [hX] using hp
    · exact ⟨0, ⟨le_rfl, hh⟩, by rw [hX, hX]; linarith [hpay_one h1.symm i z hz]⟩
  · have hX (v : ℝ) (hv : v ∈ Icc 0 h) :
        M.interimAllocation (fun _ : ι => μ) (fun _ => β) i (β v) =
          μ.real (Iic v) ^ (Fintype.card ι - 1) := by
      simpa only [Mechanism.interimAllocation, halloc] using
        integral_allocation_update_of_strictMonoOn hμ (hstrict h2) i hv
    refine ⟨hnonneg, fun w hw v hv hwv => ?_, fun v hv => ?_, fun _ _ z hz => ?_⟩
    · dsimp only
      rw [hX w hw, hX v hv]
      exact monotone_measureReal_Iic_pow μ _ hwv
    · rw [hX v hv, intervalIntegral.integral_congr fun z hz =>
        hX z ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩]
      exact hpay i v hv
    · rcases le_or_gt z (β h) with hzh | hzh
      · obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc hh hcont (by rw [hβ0]; exact ⟨hz, hzh⟩)
        exact ⟨w, hw, by rw [hwz]⟩
      · refine ⟨h, ⟨hh, le_rfl⟩, ?_⟩
        have hz1 : M.interimAllocation (fun _ : ι => μ) (fun _ => β) i z = 1 := by
          simpa only [Mechanism.interimAllocation, halloc] using
            integral_allocation_update_of_strictMonoOn_ge hμ (hstrict h2) i hzh.le
        have hh1 : M.interimAllocation (fun _ : ι => μ) (fun _ => β) i (β h) = 1 := by
          simpa only [Mechanism.interimAllocation, halloc] using
            integral_allocation_update_of_strictMonoOn_ge hμ (hstrict h2) i le_rfl
        rw [hz1, hh1]
        linarith [hpay_ge h2 i z hzh.le]

/-- **Interim payment identity for strictly increasing symmetric BNEs of highest-bidder auctions**:
if `M` uses `Vickrey.allocation` and `β` is a strictly increasing symmetric Bayes–Nash equilibrium
on `[0, h]`, then bidder `i`'s interim payment at `β v` is determined by `pᵢ(β 0)` and the CDF
`F(z) = μ((-∞, z])`. -/
theorem interimPayment_eq_of_interimOptimal_strictMonoOn {M : Mechanism ι}
    (halloc : M.allocation = Vickrey.allocation) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (Icc 0 h))
    (hBNE : M.InterimOptimal (fun _ : ι => μ) (fun _ => h) (fun _ => β))
    (i : ι) {v : ℝ} (hv : v ∈ Icc 0 h) :
    M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β v) =
      M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β 0) +
        (v * μ.real (Iic v) ^ (Fintype.card ι - 1) -
          ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (Fintype.card ι - 1)) := by
  have hX : ∀ w ∈ Icc 0 h,
      M.interimAllocation (fun _ : ι => μ) (fun _ => β) i (β w) =
        μ.real (Iic w) ^ (Fintype.card ι - 1) := fun w hw => by
    simp only [Mechanism.interimAllocation, halloc]
    exact integral_allocation_update_of_strictMonoOn hμ hβ i hw
  have hP := hBNE.interimPayment_eq (i := i) hv
  rw [hX v hv, intervalIntegral.integral_congr fun z hz =>
    hX z ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩] at hP
  exact hP

/-- **General i.i.d. first-price interim optimality** ([Hartline2021], §2.8): for `n` i.i.d.
bidders whose common valuation distribution `μ` has a density `f` positive on `(0, h)`, every
bidder bidding `equilibriumBid μ n` satisfies the interim inequalities of `FirstPrice.mechanism`. -/
theorem interimOptimal_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) :
    mechanism.InterimOptimal (fun _ : ι => μ) (fun _ => h)
      (fun _ => equilibriumBid μ (Fintype.card ι)) := by
  refine interimOptimal_of_vickrey_allocation mechanism_allocation hμ (equilibriumBid_zero μ _)
    (fun v hv => (equilibriumBid_bounds hμ _ hv).1)
    (fun hn => strictMonoOn_equilibriumBid hμ hn) (continuousOn_equilibriumBid hμ _)
    (fun i v hv => ?_) (fun _ i z hz => ?_) (fun h2 i z hz => ?_)
  · rw [interimPayment_eq, interimPayment_eq, equilibriumBid_zero, zero_mul, zero_add]
    rcases hv.1.eq_or_lt with rfl | hvpos
    · simp
    · have hGpos : 0 < μ.real (Iic v) ^ (Fintype.card ι - 1) :=
        pow_pos (hasValueDensity_measureReal_Iic_pos hμ hvpos) _
      have hX : mechanism.interimAllocation (fun _ : ι => μ)
          (fun _ => equilibriumBid μ (Fintype.card ι)) i
          (equilibriumBid μ (Fintype.card ι) v) = μ.real (Iic v) ^ (Fintype.card ι - 1) := by
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.2 ⟨i⟩)) with h1 | h2
        · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
          rw [interimAllocation_of_subsingleton, ← h1, Nat.sub_self, pow_zero]
        · exact integral_allocation_update_of_strictMonoOn hμ
            (strictMonoOn_equilibriumBid hμ h2) i hv
      rw [hX, equilibriumBid, sub_mul, div_mul_cancel₀ _ hGpos.ne']
  · rw [interimPayment_eq, interimPayment_eq, equilibriumBid_zero, zero_mul]
    exact mul_nonneg hz (integral_nonneg fun w =>
      (singleItemFeasible_subset_singleItemSimplex (allocation_mem_singleItemFeasible _)).1 i)
  · rw [interimPayment_eq, interimPayment_eq]
    simp only [Mechanism.interimAllocation, mechanism_allocation]
    rw [integral_allocation_update_of_strictMonoOn_ge hμ
        (strictMonoOn_equilibriumBid hμ h2) i hz,
      integral_allocation_update_of_strictMonoOn_ge hμ
        (strictMonoOn_equilibriumBid hμ h2) i le_rfl]
    linarith

/-- **Uniqueness of the symmetric first-price equilibrium** ([Hartline2021], §2.9): with `n ≥ 2`
i.i.d. bidders drawn from `μ` (with a density positive on `(0, h)`), any symmetric Bayes–Nash
equilibrium `β` that is strictly increasing on `[0, h]` agrees with `equilibriumBid μ n` on all of
`[0, h]`. Neither continuity of `β` nor the boundary condition `β 0 = 0` needs to be assumed. -/
theorem eq_equilibriumBid_of_interimOptimal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (hn : 1 < Fintype.card ι)
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h))
    (hBNE : mechanism.InterimOptimal (fun _ : ι => μ) (fun _ => h) (fun _ => β))
    {v : ℝ} (hv : v ∈ Icc 0 h) :
    β v = equilibriumBid μ (Fintype.card ι) v := by
  have hh := hμ.h_pos
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hP0 : mechanism.interimPayment (fun _ : ι => μ) (fun _ => β) i (β 0) = 0 := by
    rw [interimPayment_eq]
    simp only [Mechanism.interimAllocation, mechanism_allocation]
    rw [integral_allocation_update_of_strictMonoOn hμ hβ i ⟨le_rfl, hh.le⟩,
      hasValueDensity_measureReal_Iic_eq_zero hμ le_rfl,
      zero_pow (Nat.sub_ne_zero_of_lt hn), mul_zero]
  have hpos (w : ℝ) (hw : w ∈ Ioc 0 h) : β w = equilibriumBid μ (Fintype.card ι) w := by
    have hP := interimPayment_eq_of_interimOptimal_strictMonoOn mechanism_allocation hμ hβ hBNE i
      ⟨hw.1.le, hw.2⟩
    rw [interimPayment_eq, hP0, zero_add] at hP
    simp only [Mechanism.interimAllocation, mechanism_allocation] at hP
    rw [integral_allocation_update_of_strictMonoOn hμ hβ i ⟨hw.1.le, hw.2⟩] at hP
    have hGpos : 0 < μ.real (Iic w) ^ (Fintype.card ι - 1) :=
      pow_pos (hasValueDensity_measureReal_Iic_pos hμ hw.1) _
    rw [equilibriumBid, eq_sub_iff_add_eq, ← mul_right_inj' hGpos.ne', mul_add,
      mul_div_cancel₀ _ hGpos.ne']
    linarith
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [equilibriumBid_zero]
    by_contra hne
    have h0pos : 0 < β 0 := lt_of_le_of_ne (hBNE.nonneg (i := i) ⟨le_rfl, hh.le⟩) (Ne.symm hne)
    set w := min (β 0) h / 2
    have hwpos : 0 < w := half_pos (lt_min h0pos hh)
    have hwh : w ≤ h := (half_le_self (lt_min h0pos hh).le).trans (min_le_right _ _)
    have hwlt : w < β 0 := (half_lt_self (lt_min h0pos hh)).trans_le (min_le_left _ _)
    have h1 : β 0 < β w := hβ ⟨le_rfl, hh.le⟩ ⟨hwpos.le, hwh⟩ hwpos
    have h2 : β w ≤ w := hpos w ⟨hwpos, hwh⟩ ▸ (equilibriumBid_bounds hμ _ ⟨hwpos.le, hwh⟩).2
    linarith
  · exact hpos v ⟨hvpos, hv.2⟩

/-- The first-price payment under `equilibriumBid` is integrable for any i.i.d. prior with a
density on `[0, h]`. -/
theorem integrable_payment_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (i : ι) :
    Integrable (fun v : ι → ℝ =>
        mechanism.payment (fun j => equilibriumBid μ (Fintype.card ι) (v j)) i)
      (Measure.pi fun _ : ι => μ) := by
  have hm : Measurable fun v : ι → ℝ =>
      Vickrey.allocation (fun j => equilibriumBid μ (Fintype.card ι) (v j)) i :=
    (measurable_allocation i).comp
      (measurable_pi_iff.2 fun j => (measurable_equilibriumBid μ _).comp (measurable_pi_apply j))
  refine Integrable.of_bound
    (((measurable_equilibriumBid μ _).comp (measurable_pi_apply i)).mul hm).aestronglyMeasurable
    h ?_
  filter_upwards [ae_mem_box fun _ : ι => hμ] with v hv
  have hb := equilibriumBid_bounds hμ (Fintype.card ι) (hv i)
  dsimp only [mechanism]
  rcases allocation_binary (fun j => equilibriumBid μ (Fintype.card ι) (v j)) i with h0 | h1
  · simp [h0, hμ.h_pos.le]
  · rw [h1, mul_one, Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2.trans (hv i).2

/-- The Vickrey payment is integrable for any i.i.d. prior with a density on `[0, h]`. -/
private theorem integrable_payment_vickrey {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (i : ι) :
    Integrable (fun v : ι → ℝ => Vickrey.mechanism.payment v i) (Measure.pi fun _ : ι => μ) := by
  have hh := hμ.h_pos.le
  refine Integrable.of_bound
    ((measurable_highestOtherBid i).mul (measurable_allocation i)).aestronglyMeasurable h ?_
  filter_upwards [ae_mem_box fun _ : ι => hμ] with v hv
  have hhi : highestOtherBid v i ≤ h := highestOtherBid_le_iff.2 ⟨hh, fun j _ => (hv j).2⟩
  dsimp only [Vickrey.mechanism]
  rcases allocation_binary v i with h0 | h1
  · simp [h0, hh]
  · rw [h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (highestOtherBid_nonneg _ i)]
    exact hhi

/-- Truthful bidding is a Bayes–Nash equilibrium of the Vickrey auction for any i.i.d. prior with
a density on `[0, h]` (an instance of `Mechanism.IsDSIC.isBayesNash_id`). -/
theorem vickrey_isBayesNash_id {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) :
    Vickrey.mechanism.IsBayesNash (fun _ : ι => μ) (fun _ => h) (fun _ v => v) := by
  have hh := hμ.h_pos.le
  refine Vickrey.mechanism_isDSIC.isBayesNash_id
    (fun _ => hμ.ae_mem) (fun i z _ => ?_) (fun i z _ => ?_)
  · have hupd : Measurable fun w : ι → ℝ => Function.update w i z :=
      (measurable_update' (a := i)).comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound ((measurable_allocation i).comp hupd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => ?_)
    dsimp only [Vickrey.mechanism]
    rcases allocation_binary (Function.update w i z) i with h | h <;> simp [h]
  · have hupd : Measurable fun w : ι → ℝ => Function.update w i z :=
      (measurable_update' (a := i)).comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound
      (((measurable_highestOtherBid i).comp hupd).mul
        ((measurable_allocation i).comp hupd)).aestronglyMeasurable h
      ((ae_mem_box fun _ : ι => hμ).mono fun w hw => ?_)
    have hhi : highestOtherBid (Function.update w i z) i ≤ h := by
      rw [highestOtherBid_update]
      exact highestOtherBid_le_iff.2 ⟨hh, fun j _ => (hw j).2⟩
    dsimp only [Vickrey.mechanism]
    rcases allocation_binary (Function.update w i z) i with h0 | h1
    · simp [h0, hh]
    · rw [h1, mul_one, Real.norm_eq_abs, abs_of_nonneg (highestOtherBid_nonneg _ i)]
      exact hhi

/-- **Revenue equivalence with Vickrey for symmetric equilibria of highest-bidder auctions**:
if `M` uses `Vickrey.allocation` and `β` is a symmetric Bayes–Nash equilibrium for an i.i.d. prior
`μ` with density `f` on `[0, h]` that is strictly increasing on `[0, h]` (when `n ≥ 2`), with
integrable payments and zero interim payment for type `0`, then `M` under `β` earns the same
expected revenue as the truthful Vickrey auction. -/
theorem integral_sum_payment_eq_vickrey_of_interimOptimal {M : Mechanism ι}
    (halloc : M.allocation = Vickrey.allocation) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {β : ℝ → ℝ}
    (hBNE : M.InterimOptimal (fun _ : ι => μ) (fun _ => h) (fun _ => β))
    (hstrict : 1 < Fintype.card ι → StrictMonoOn β (Icc 0 h))
    (hp : ∀ i, Integrable (fun v : ι → ℝ => M.payment (fun j => β (v j)) i)
      (Measure.pi fun _ : ι => μ))
    (h0 : ∀ i, M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β 0) = 0) :
    ∫ v, ∑ i, M.payment (fun j => β (v j)) i ∂Measure.pi (fun _ : ι => μ) =
      ∫ v, ∑ i, Vickrey.mechanism.payment v i ∂Measure.pi (fun _ : ι => μ) := by
  have hB : ∀ b : ι → ℝ, 0 ≤ b → ∀ i, |Vickrey.allocation b i| ≤ 1 := fun b _ i =>
    abs_le_one_of_mem_singleItemSimplex
      (singleItemFeasible_subset_singleItemSimplex (allocation_mem_singleItemFeasible b)) i
  refine hBNE.integral_sum_payment_eq_of_interimAllocation_ae_eq
    (fun _ => hμ) (vickrey_isBayesNash_id hμ).optimal hp (integrable_payment_vickrey hμ)
    (halloc ▸ hB) hB (fun i => ?_) (fun i => ?_)
  · filter_upwards [hμ.ae_mem] with v hv
    simp only [Mechanism.interimAllocation, halloc, Vickrey.mechanism]
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos_iff.2 ⟨i⟩)) with h1 | h2
    · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
      rw [show (∫ w, allocation (Function.update (fun j => β (w j)) i (β v)) i
            ∂Measure.pi fun _ : ι => μ) = 1 from interimAllocation_of_subsingleton _ _ i _,
        show (∫ w, allocation (Function.update w i v) i
            ∂Measure.pi fun _ : ι => μ) = 1 from
          interimAllocation_of_subsingleton _ (fun _ => id) i _]
    · rw [integral_allocation_update_of_strictMonoOn hμ (hstrict h2) i hv]
      simpa only [id_eq] using
        (integral_allocation_update_of_strictMonoOn (β := id) hμ
          (strictMono_id.strictMonoOn _) i hv).symm
  · rw [h0 i]
    symm
    change ∫ w, Vickrey.mechanism.payment (Function.update w i 0) i ∂Measure.pi (fun _ : ι => μ) = 0
    rw [integral_congr_ae ((ae_nonneg fun _ : ι => hμ).mono fun w hw =>
      Vickrey.mechanism_isNormalized i w hw), integral_zero]

/-- **General i.i.d. revenue equivalence of the first- and second-price auctions**
([Hartline2021], Corollary 2.7.2): for `n` i.i.d. bidders drawn from any distribution `μ` with a
density `f` positive on `(0, h)`, the first-price auction in its symmetric equilibrium
`equilibriumBid μ n` earns the same expected revenue as the truthful Vickrey auction. -/
theorem integral_sum_payment_equilibriumBid_eq_vickrey {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    ∫ v, ∑ i, mechanism.payment (fun j => equilibriumBid μ (Fintype.card ι) (v j)) i
        ∂Measure.pi (fun _ : ι => μ) =
      ∫ v, ∑ i, Vickrey.mechanism.payment v i ∂Measure.pi (fun _ : ι => μ) :=
  integral_sum_payment_eq_vickrey_of_interimOptimal mechanism_allocation hμ
    (interimOptimal_equilibriumBid hμ) (fun hn => strictMonoOn_equilibriumBid hμ hn)
    (integrable_payment_equilibriumBid hμ) fun i => by
      rw [interimPayment_eq, equilibriumBid_zero, zero_mul]

omit [LinearOrder ι] [Fintype ι] in
/-- **Uniform specialization**: for `n ≥ 1` bidders and the uniform distribution on `[0, 1]`, the
general equilibrium bid `equilibriumBid` reduces to `uniformBid n v = (n − 1) v / n` on `[0, 1]`. -/
theorem equilibriumBid_uniform {n : ℕ} (hn : 1 ≤ n) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) n v = uniformBid n v := by
  rcases hv.1.eq_or_lt with rfl | hvpos
  · simp [uniformBid]
  have hIic (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) :
      (volume.restrict (Icc (0 : ℝ) 1)).real (Iic z) = z := by
    rw [unif_Iic hz.1, min_eq_left hz.2]
  have hint : ∫ z in (0 : ℝ)..v, (volume.restrict (Icc (0 : ℝ) 1)).real (Iic z) ^ (n - 1) =
      v ^ n / n := by
    rw [intervalIntegral.integral_congr (g := fun z : ℝ => z ^ (n - 1)) fun z hz => by
          rw [uIcc_of_le hv.1] at hz
          rw [hIic z ⟨hz.1, hz.2.trans hv.2⟩],
      integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one,
      sub_add_cancel, zero_pow (by omega), sub_zero]
  rw [equilibriumBid, hint, hIic v hv, uniformBid,
    show v ^ n = v * v ^ (n - 1) by rw [← pow_succ', Nat.sub_add_cancel hn]]
  have hvp : v ^ (n - 1) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  field_simp

end GeneralIID

end Cslib.GameTheory.SingleParameter.FirstPrice
