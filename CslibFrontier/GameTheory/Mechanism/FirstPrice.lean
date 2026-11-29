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
import CslibFrontier.GameTheory.Mechanism.OptimalAuction
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Order.IntermediateValue

/-!
# The first-price auction

A single item is sold to the highest bidder, ties being broken in favour of the smallest index as
in `SingleParameter.Vickrey.allocation`; the winner pays its own bid and losers pay nothing
(winner-pays-bid, [Hartline2021], Chapter 2, §2.3 and equation (2.7.1)). Unlike the second-price
auction, the first-price auction is not DSIC, and bidders shade their bids below their values.

For `n` bidders with independent valuations uniform on `[0, 1]`, bidding `β(v) = (n − 1) v / n`
is a Bayes–Nash equilibrium (`FirstPrice.isBayesNash_uniformBid`), with expected revenue
`(n − 1) / (n + 1)` (`FirstPrice.integral_sum_payment_uniformBid`), the same as the second-price
auction's. For two bidders this is [Hartline2021], §2.3 and Example 2.8.1, where each bidder bids
half its value, and the revenue comparison `1/3 = 1/3` of §2.7. The `n`-bidder statement is the
standard generalization of that example. We derive it with Hartline's method of revenue
equivalence (§2.8) and do not quote it from a source.

The proof of the equilibrium goes through the characterization `Mechanism.isBayesNash_iff` of
`CslibFrontier.GameTheory.Mechanism.Bayesian`. Under `β` a bid `z` wins with probability
`min(z / c, 1)^(n − 1)` where `c = (n − 1) / n` (`FirstPrice.interimAllocation_uniformBid`), so the
interim allocation of the type `v` is `v^(n − 1)`: monotone, and its payment `β(v) v^(n − 1)` is the
payment identity's `v^n − ∫₀^v z^(n − 1) dz`. Bids above `c` are dominated by the bid `c`, which
also wins for sure (Example 2.8.1 (v)(b) for `n = 2`).

## Main definitions

* `SingleParameter.FirstPrice.mechanism`: the first-price auction.
* `SingleParameter.FirstPrice.equilibriumBid μ n`: the general symmetric Bayes–Nash equilibrium
  bid function `v ↦ v − (∫₀^v F(z)^(n − 1) dz) / F(v)^(n − 1)`, where `F(z) = μ((-∞, z])`.
* `SingleParameter.FirstPrice.uniformBid n`: the uniform specialization `v ↦ (n − 1) v / n`.

## Main results

* `SingleParameter.FirstPrice.equilibriumBid_eq_cond_highestOtherBid`: on `(0, h]`, the
  equilibrium bid equals the conditional expectation of the highest other valuation given that
  it is at most `v` ([Hartline2021], §2.8).
* `SingleParameter.FirstPrice.isBayesNash_equilibriumBid`: for `n` i.i.d. bidders with a common
  distribution `μ` having density `f` positive on `(0, h)`, all bidding `equilibriumBid μ n` is
  a Bayes–Nash equilibrium ([Hartline2021], §2.8).
* `SingleParameter.FirstPrice.integral_sum_payment_equilibriumBid_eq_vickrey`: **revenue
  equivalence of the first- and second-price auctions** for general i.i.d. priors with densities
  ([Hartline2021], Corollary 2.7.2).
* `SingleParameter.FirstPrice.eq_equilibriumBid_of_isBayesNash`: **uniqueness of the symmetric
  first-price equilibrium** ([Hartline2021], §2.9): with `n ≥ 2` i.i.d. bidders, any symmetric
  Bayes–Nash equilibrium that is strictly increasing on `[0, h]` agrees with `equilibriumBid μ n`
  on all of `[0, h]` (no continuity or zero-boundary hypothesis is needed).
* `SingleParameter.FirstPrice.equilibriumBid_uniform`: on `[0, 1]` for the uniform distribution,
  `equilibriumBid` specializes to `uniformBid n`.
* `SingleParameter.FirstPrice.isBayesNash_uniformBid`: for `n` bidders with values uniform on
  `[0, 1]`, all bidding `uniformBid n` is a Bayes–Nash equilibrium.
* `SingleParameter.FirstPrice.not_isBayesNash_id`: with at least two bidders, truthful bidding is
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
    Set.ext fun _ => by simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iic, hset, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal (le_min ha zero_le_one)]

private theorem unif_Iio {a : ℝ} (ha : 0 ≤ a) :
    (volume.restrict (Icc (0 : ℝ) 1)).real (Iio a) = min a 1 := by
  rw [measureReal_congr Iio_ae_eq_Iic, unif_Iic ha]

private theorem coeff_pos {n : ℕ} (hn : 2 ≤ n) : 0 < ((n : ℝ) - 1) / n := by
  exact div_pos (by cast_linarith [hn]) (by cast_linarith)

private theorem coeff_nonneg (n : ℕ) : 0 ≤ ((n : ℝ) - 1) / n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact div_nonneg (by cast_linarith [hn]) (Nat.cast_nonneg n)

private theorem coeff_le_one (n : ℕ) : ((n : ℝ) - 1) / n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [div_le_one (by exact_mod_cast hn)]; linarith

theorem uniformBid_nonneg (n : ℕ) {v : ℝ} (hv : 0 ≤ v) : 0 ≤ uniformBid n v :=
  mul_nonneg (coeff_nonneg n) hv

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

/-- Interim allocation of the first-price auction when the other bidders, with values uniform on
`[0, 1]`, bid the linear strategy `v ↦ c v`. -/
private theorem interimAllocation_mul (c : ℝ) (hc : 1 < Fintype.card ι → 0 < c) (i : ι) {z : ℝ}
    (hz : 0 ≤ z) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1)) (fun _ v => c * v) i z =
      min (z / c) 1 ^ (Fintype.card ι - 1) := by
  have := unif_isProb
  have hmc : Measurable fun v : ℝ => c * v := measurable_const.mul measurable_id
  set s : ι → Set ℝ := fun j => if j = i then univ else
    if j < i then {t | c * t < z} else {t | c * t ≤ z} with hs
  have hwin : ∀ v : ι → ℝ, Wins (Function.update (fun j => c * v j) i z) i ↔
      v ∈ univ.pi s := fun v => by
    simp only [Wins, mem_univ_pi, hs]
    refine forall_congr' fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · rw [Function.update_self, Function.update_of_ne hj, ite_eq_right hj]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · simp +contextual [hj, hlt, le_of_lt]
      · simp [hj, not_lt.2 hgt.le]
  have hind : (fun v : ι → ℝ => mechanism.allocation
      (Function.update (fun j => c * v j) i z) i) = (univ.pi s).indicator 1 := by
    ext v
    by_cases h : v ∈ univ.pi s
    · simp [h, mechanism_allocation, allocation_eq_one_iff.2 ((hwin v).2 h)]
    · simp [h, mechanism_allocation, allocation_eq_zero_iff.2 (mt (hwin v).1 h)]
  have hsm : ∀ j, MeasurableSet (s j) := fun j => by
    simp only [hs]
    split_ifs
    exacts [.univ, measurableSet_lt hmc measurable_const, measurableSet_le hmc measurable_const]
  have hsj : ∀ j ≠ i, (volume.restrict (Icc (0 : ℝ) 1)).real (s j) = min (z / c) 1 := by
    intro j hj
    have hcpos : 0 < c := hc (Fintype.one_lt_card_iff.2 ⟨j, i, hj⟩)
    have hzc : 0 ≤ z / c := div_nonneg hz hcpos.le
    have hlo : Iio (z / c) ⊆ s j := fun t ht => by
      simp only [hs, ite_eq_right hj, mem_Iio, lt_div_iff₀ hcpos] at ht ⊢
      split_ifs <;> simp only [mem_ofPred_eq] <;> linarith
    have hhi : s j ⊆ Iic (z / c) := fun t ht => by
      simp only [hs, ite_eq_right hj, mem_Iic, le_div_iff₀ hcpos] at ht ⊢
      split_ifs at ht <;> simp only [mem_ofPred_eq] at ht <;> linarith
    exact le_antisymm ((measureReal_mono hhi).trans_eq (unif_Iic hzc))
      ((unif_Iio hzc).symm.trans_le (measureReal_mono hlo))
  simp only [Mechanism.interimAllocation]
  rw [hind, integral_indicator_one (MeasurableSet.univ_pi hsm), measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [hs, ↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  rw [Finset.prod_congr rfl fun j hj => (measureReal_def _ _).symm.trans
      (hsj j (Finset.ne_of_mem_erase hj)), Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]

/-- **Interim allocation** of the first-price auction under `uniformBid`: against `n − 1` bidders
with values uniform on `[0, 1]` bidding `c v`, `c = (n − 1) / n`, a bid `z ≥ 0` wins with
probability `min(z / c, 1)^(n − 1)`. -/
theorem interimAllocation_uniformBid (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => uniformBid (Fintype.card ι)) i z =
      min (z / ((Fintype.card ι - 1) / Fintype.card ι)) 1 ^ (Fintype.card ι - 1) :=
  interimAllocation_mul (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) (fun h => coeff_pos h) i hz

/-- At a valuation `v ∈ [0, 1]`, the interim allocation under `uniformBid` is `v^(n−1)`, the
probability that `v` is the highest of `n` uniform values. -/
theorem interimAllocation_uniformBid_uniformBid (i : ι) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => uniformBid (Fintype.card ι)) i (uniformBid (Fintype.card ι) v) =
      v ^ (Fintype.card ι - 1) := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [interimAllocation_uniformBid i (uniformBid_nonneg _ hv.1)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h2
  · rw [← h1, Nat.sub_self, pow_zero, pow_zero]
  · rw [uniformBid, mul_div_cancel_left₀ _ (coeff_pos h2).ne', min_eq_left hv.2]

/-- A bid of at least `(n − 1) / n` wins for sure against `uniformBid`. -/
theorem interimAllocation_uniformBid_of_le (i : ι) {z : ℝ}
    (hz : ((Fintype.card ι : ℝ) - 1) / Fintype.card ι ≤ z) :
    mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
        (fun _ => uniformBid (Fintype.card ι)) i z = 1 := by
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rw [interimAllocation_uniformBid i ((coeff_nonneg _).trans hz)]
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h2
  · rw [← h1, Nat.sub_self, pow_zero]
  · rw [min_eq_right ((one_le_div (coeff_pos h2)).2 hz), one_pow]

/-- **The first-price equilibrium for uniform values** ([Hartline2021], §2.3 and Example 2.8.1 for
two bidders). With `n` bidders whose values are independent and uniform on `[0, 1]`, every bidder
bidding `(n − 1) v / n` is a Bayes–Nash equilibrium of the first-price auction. -/
theorem isBayesNash_uniformBid :
    mechanism.IsBayesNash (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) (fun _ => 1)
      (fun _ => uniformBid (Fintype.card ι)) := by
  rw [Mechanism.isBayesNash_iff]
  intro i
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  have hX := fun v (hv : v ∈ Icc (0 : ℝ) 1) => interimAllocation_uniformBid_uniformBid i hv
  refine ⟨fun v hv => uniformBid_nonneg _ hv.1, ?_, ?_, ?_⟩
  · intro w hw v hv hwv
    simp only [hX v hv, hX w hw]
    exact pow_le_pow_left₀ hw.1 hwv _
  · intro v hv
    rw [interimPayment_eq, interimPayment_eq, hX v hv,
      intervalIntegral.integral_congr fun z hz =>
        hX z ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩,
      integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one, sub_add_cancel,
      zero_pow hn.ne', sub_zero, uniformBid, uniformBid, mul_zero, zero_mul, zero_add,
      mul_assoc, ← pow_succ', Nat.sub_add_cancel hn]
    have : (Fintype.card ι : ℝ) ≠ 0 := mod_cast hn.ne'
    field_simp
  · intro v hv z hz
    rcases lt_or_ge z (((Fintype.card ι : ℝ) - 1) / Fintype.card ι) with hzc | hzc
    · have hcpos : 0 < ((Fintype.card ι : ℝ) - 1) / Fintype.card ι := hz.trans_lt hzc
      refine ⟨z / (((Fintype.card ι : ℝ) - 1) / Fintype.card ι),
        ⟨div_nonneg hz hcpos.le, (div_le_one hcpos).2 hzc.le⟩, ?_⟩
      rw [uniformBid, mul_div_cancel₀ _ hcpos.ne']
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [uniformBid, mul_one, interimPayment_eq, interimPayment_eq,
        interimAllocation_uniformBid_of_le i hzc, interimAllocation_uniformBid_of_le i le_rfl]
      linarith

/-- **Bid shading.** With at least two bidders whose values are uniform on `[0, 1]`, truthful
bidding is not a Bayes–Nash equilibrium of the first-price auction: by bidding `1/2` instead of
its value, which leaves it nothing, the type `1` wins with probability `2^(1 − n)` and gains
utility `(1 − 1/2) · 2^(1 − n) = 2^(−n) > 0`. -/
theorem not_isBayesNash_id (hn : 1 < Fintype.card ι) :
    ¬ mechanism.IsBayesNash (fun _ : ι => volume.restrict (Icc (0 : ℝ) 1)) (fun _ => 1)
      (fun _ v => v) := by
  intro hM
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hX : ∀ z, 0 ≤ z → mechanism.interimAllocation (fun _ => volume.restrict (Icc (0 : ℝ) 1))
      (fun _ v => v) i z = min z 1 ^ (Fintype.card ι - 1) := fun z hz => by
    simpa only [one_mul, div_one] using interimAllocation_mul (ι := ι) 1 (fun _ => one_pos) i hz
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
  filter_upwards [ae_mem_box fun _ : ι => hasValueDensity_uniform] with v hv
  have h1 : uniformBid (Fintype.card ι) (v i) ≤ 1 :=
    (mul_le_of_le_one_left (hv i).1 (coeff_le_one _)).trans (hv i).2
  rcases allocation_binary (fun j => uniformBid (Fintype.card ι) (v j)) i with h | h <;>
    simp [mechanism, h, abs_of_nonneg (uniformBid_nonneg _ (hv i).1), h1]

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
virtual welfare of the highest-value allocation (`Mechanism.IsBayesNash.integral_sum_payment_eq`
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
  rw [isBayesNash_uniformBid.integral_sum_payment_eq (fun _ => hasValueDensity_uniform)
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

/-- A probability distribution with a density on `[0, h]` has strictly positive upper support
`h`. -/
theorem hasValueDensity_h_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal} {h : ℝ}
    (hμ : HasValueDensity μ f h) : 0 < h := by
  by_contra hle
  have hsub : Icc (0 : ℝ) h ⊆ {0} := fun x hx =>
    Set.mem_singleton_iff.2 (le_antisymm (hx.2.trans (not_lt.1 hle)) hx.1)
  have hvol : volume (Icc (0 : ℝ) h) = 0 := measure_mono_null hsub (measure_singleton 0)
  have hzero : μ univ = 0 := by
    rw [hμ.eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact setLIntegral_measure_zero (Icc 0 h) (fun x => (f x : ENNReal)) hvol
  rw [measure_univ] at hzero
  exact one_ne_zero hzero

/-- The CDF `v ↦ μ((-∞, v])` vanishes at and below `0`. -/
private theorem hasValueDensity_measureReal_Iic_eq_zero {μ : Measure ℝ}
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {v : ℝ} (hv : v ≤ 0) :
    μ.real (Iic v) = 0 := by
  have := hμ.nullSingletonClass
  have hnull : μ (Iic v) = 0 := by
    have hsub : Iic v ⊆ ({0} : Set ℝ) ∪ {w | w ∉ Icc 0 h} := fun w hw => by
      by_cases hw0 : w = 0
      · exact Or.inl hw0
      · exact Or.inr fun hmem => hw0 (le_antisymm (hw.trans hv) hmem.1)
    exact measure_mono_null hsub (measure_union_null (measure_singleton 0) (ae_iff.1 hμ.ae_mem))
  rw [measureReal_def, hnull, ENNReal.toReal_zero]

/-- The CDF `v ↦ μ((-∞, v])` is strictly increasing on `[0, h]` when the density is positive on
`(0, h)`. -/
theorem hasValueDensity_strictMonoOn_measureReal_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    StrictMonoOn (fun v => μ.real (Iic v)) (Icc 0 h) := by
  intro a ha b hb hab
  have hdisj : Disjoint (Iic a) (Ioo a b) :=
    Set.disjoint_left.2 fun _ hx1 hx2 => not_lt.2 hx1 hx2.1
  have hsub : Iic a ∪ Ioo a b ⊆ Iic b :=
    Set.union_subset (Iic_subset_Iic.2 hab.le) fun _ hx => hx.2.le
  have hpos : 0 < μ.real (Ioo a b) := by
    refine ENNReal.toReal_pos ?_ (measure_ne_top μ _)
    have hIoo_sub : Ioo a b ⊆ Icc 0 h := fun x hx => ⟨ha.1.trans hx.1.le, hx.2.le.trans hb.2⟩
    rw [hμ.eq_withDensity, withDensity_apply _ measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.2 hIoo_sub]
    refine ne_of_gt <| (setLIntegral_pos_iff (hμ.measurable.coe_nnreal_ennreal)).2 ?_
    have hsupp : Ioo a b ⊆ Function.support (fun x => (f x : ENNReal)) ∩ Ioo a b := fun x hx =>
      ⟨by
        simp only [Function.mem_support, ne_eq, ENNReal.coe_eq_zero]
        exact (hμ.pos x ⟨ha.1.trans_lt hx.1, hx.2.trans_le hb.2⟩).ne', hx⟩
    refine lt_of_lt_of_le ?_ (measure_mono (μ := volume) hsupp)
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  have hle : μ.real (Iic a) + μ.real (Ioo a b) ≤ μ.real (Iic b) := by
    rw [← measureReal_union hdisj measurableSet_Ioo]
    exact measureReal_mono hsub
  linarith

/-- The CDF `v ↦ μ((-∞, v])` is strictly positive on `(0, ∞)`. -/
theorem hasValueDensity_measureReal_Iic_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {v : ℝ} (hv : 0 < v) :
    0 < μ.real (Iic v) := by
  have hh := hasValueDensity_h_pos hμ
  set w := min v h
  have hw0 : 0 < w := lt_min hv hh
  have hlt := hasValueDensity_strictMonoOn_measureReal_Iic hμ ⟨le_rfl, hh.le⟩
    ⟨hw0.le, min_le_right v h⟩ hw0
  dsimp only at hlt
  rw [hasValueDensity_measureReal_Iic_eq_zero hμ le_rfl] at hlt
  exact hlt.trans_le (measureReal_mono (Iic_subset_Iic.2 (min_le_left v h)))

/-- The CDF `v ↦ μ((-∞, v])` is continuous on `[0, h]`. -/
theorem hasValueDensity_continuousOn_measureReal_Iic {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) :
    ContinuousOn (fun v => μ.real (Iic v)) (Icc 0 h) := by
  have hh := (hasValueDensity_h_pos hμ).le
  have hint : IntegrableOn (fun x : ℝ => (f x : ℝ)) (Icc 0 h) volume := by
    refine ⟨hμ.measurable.coe_nnreal_real.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have hnorm : ∫⁻ x in Icc 0 h, ‖(f x : ℝ)‖ₑ = ∫⁻ x in Icc 0 h, (f x : ENNReal) :=
      setLIntegral_congr_fun measurableSet_Icc fun x _ => by
        rw [Real.eNorm_eq_ofReal (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]
    rw [hnorm]
    have h1 : ∫⁻ x in Icc 0 h, (f x : ENNReal) = μ univ := by
      rw [hμ.eq_withDensity, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [h1, measure_univ]
    exact ENNReal.one_lt_top
  have hcont : ContinuousOn (fun v : ℝ => ∫ x in (0 : ℝ)..v, (f x : ℝ)) (Icc 0 h) :=
    uIcc_of_le hh ▸ intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hh ▸ hint)
  refine hcont.congr fun v hv => ?_
  dsimp only
  have hset : Iic v ∩ Icc 0 h = Icc 0 v := Set.ext fun x => by
    simp only [mem_inter_iff, mem_Iic, mem_Icc]
    exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, h2.trans hv.2⟩⟩
  have hintv : IntegrableOn (fun x : ℝ => (f x : ℝ)) (Ioc 0 v) volume :=
    hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hv.2))
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 v)] fun x : ℝ => (f x : ℝ) :=
    Filter.Eventually.of_forall fun x => NNReal.coe_nonneg _
  rw [measureReal_def, hμ.eq_withDensity, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, hset,
    setLIntegral_congr Ioc_ae_eq_Icc.symm,
    show (∫⁻ x in Ioc 0 v, (f x : ENNReal)) = ∫⁻ x in Ioc 0 v, ENNReal.ofReal (f x : ℝ) from
      setLIntegral_congr_fun measurableSet_Ioc fun x _ => (ENNReal.ofReal_coe_nnreal).symm,
    ← ofReal_integral_eq_lintegral_ofReal hintv hnn,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun x _ => NNReal.coe_nonneg _),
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

theorem measurable_equilibriumBid (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Measurable (equilibriumBid μ n) := by
  have hF : Measurable fun z : ℝ => μ.real (Iic z) :=
    Monotone.measurable fun _ _ hab => measureReal_mono (Iic_subset_Iic.2 hab)
  have hG : Measurable fun z : ℝ => μ.real (Iic z) ^ (n - 1) := hF.pow_const (n - 1)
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
  have hGmono : Monotone fun z : ℝ => μ.real (Iic z) ^ (n - 1) :=
    fun _ _ hab => pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Iic_subset_Iic.2 hab)) _
  have hInt : IntervalIntegrable (fun z : ℝ => μ.real (Iic z) ^ (n - 1)) volume 0 v :=
    hGmono.intervalIntegrable
  have hnonneg : 0 ≤ ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1) :=
    intervalIntegral.integral_nonneg hv.1 fun _ _ => pow_nonneg measureReal_nonneg _
  have hle : ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1) ≤ v * μ.real (Iic v) ^ (n - 1) := by
    have := intervalIntegral.integral_mono_on hv.1 hInt intervalIntegrable_const fun z hz =>
      hGmono hz.2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using this
  unfold equilibriumBid
  exact ⟨sub_nonneg.2 ((div_le_iff₀ hGpos).2 hle), sub_le_self _ (div_nonneg hnonneg hGpos.le)⟩

private theorem monotone_measureReal_Iic_pow (μ : Measure ℝ) [IsFiniteMeasure μ] (n : ℕ) :
    Monotone fun z : ℝ => μ.real (Iic z) ^ (n - 1) :=
  fun _ _ hab => pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Iic_subset_Iic.2 hab)) _

/-- For `n ≥ 2` bidders, the equilibrium bid is strictly positive on `(0, h]`. -/
private theorem equilibriumBid_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) {n : ℕ} (hn : 1 < n) {v : ℝ} (hv : v ∈ Ioc 0 h) :
    0 < equilibriumBid μ n v := by
  have hGmono := monotone_measureReal_Iic_pow μ n
  have hGpos : 0 < μ.real (Iic v) ^ (n - 1) :=
    pow_pos (hasValueDensity_measureReal_Iic_pos hμ hv.1) _
  have hhalf_mem : v / 2 ∈ Icc 0 h := ⟨by linarith [hv.1], by linarith [hv.1, hv.2]⟩
  have hGlt : μ.real (Iic (v / 2)) ^ (n - 1) < μ.real (Iic v) ^ (n - 1) :=
    pow_lt_pow_left₀
      (hasValueDensity_strictMonoOn_measureReal_Iic hμ hhalf_mem ⟨hv.1.le, hv.2⟩
        (by linarith [hv.1]))
      measureReal_nonneg (Nat.sub_ne_zero_of_lt hn)
  have h1 : ∫ z in (0 : ℝ)..v / 2, μ.real (Iic z) ^ (n - 1) ≤
      (v / 2) * μ.real (Iic (v / 2)) ^ (n - 1) := by
    have := intervalIntegral.integral_mono_on (by linarith [hv.1] : (0 : ℝ) ≤ v / 2)
      (hGmono.intervalIntegrable (μ := volume)) intervalIntegrable_const fun z hz => hGmono hz.2
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using this
  have h2 : ∫ z in (v / 2 : ℝ)..v, μ.real (Iic z) ^ (n - 1) ≤
      (v / 2) * μ.real (Iic v) ^ (n - 1) := by
    have := intervalIntegral.integral_mono_on (by linarith [hv.1] : v / 2 ≤ v)
      (hGmono.intervalIntegrable (μ := volume)) intervalIntegrable_const fun z hz => hGmono hz.2
    simpa only [intervalIntegral.integral_const, smul_eq_mul, show v - v / 2 = v / 2 by ring]
      using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := v / 2) (c := v)
    (hGmono.intervalIntegrable (μ := volume)) (hGmono.intervalIntegrable (μ := volume))
  have hlt : ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1) < v * μ.real (Iic v) ^ (n - 1) := by
    have : (v / 2) * μ.real (Iic (v / 2)) ^ (n - 1) < (v / 2) * μ.real (Iic v) ^ (n - 1) :=
      mul_lt_mul_of_pos_left hGlt (by linarith [hv.1])
    linarith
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
      intervalIntegral.integral_nonneg (by linarith) fun _ _ => pow_nonneg measureReal_nonneg _
    have h2 : (u / 2) * μ.real (Iic (u / 2)) ^ (n - 1) ≤
        ∫ z in (u / 2 : ℝ)..u, μ.real (Iic z) ^ (n - 1) := by
      have := intervalIntegral.integral_mono_on (by linarith : u / 2 ≤ u) intervalIntegrable_const
        (hGmono.intervalIntegrable (μ := volume)) fun z hz => hGmono hz.1
      simpa only [intervalIntegral.integral_const, smul_eq_mul, show u - u / 2 = u / 2 by ring]
        using this
    have hpos : 0 < (u / 2) * μ.real (Iic (u / 2)) ^ (n - 1) :=
      mul_pos (by linarith) (pow_pos (hasValueDensity_measureReal_Iic_pos hμ (by linarith)) _)
    linarith
  have hIuv : ∫ z in u..v, μ.real (Iic z) ^ (n - 1) ≤ (v - u) * μ.real (Iic v) ^ (n - 1) := by
    have := intervalIntegral.integral_mono_on huv.le (hGmono.intervalIntegrable (μ := volume))
      intervalIntegrable_const fun z hz => hGmono hz.2
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using this
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (a := (0 : ℝ)) (b := u) (c := v)
    (hGmono.intervalIntegrable (μ := volume)) (hGmono.intervalIntegrable (μ := volume))
  unfold equilibriumBid
  rw [← hsplit, add_div]
  have hterm1 : (∫ z in u..v, μ.real (Iic z) ^ (n - 1)) / μ.real (Iic v) ^ (n - 1) ≤ v - u :=
    (div_le_iff₀ hGv).2 hIuv
  have hterm2 : (∫ z in (0 : ℝ)..u, μ.real (Iic z) ^ (n - 1)) / μ.real (Iic v) ^ (n - 1) <
      (∫ z in (0 : ℝ)..u, μ.real (Iic z) ^ (n - 1)) / μ.real (Iic u) ^ (n - 1) :=
    div_lt_div_of_pos_left hIu_pos hGu hGlt
  linarith

/-- `equilibriumBid μ n` is continuous on `[0, h]`. -/
theorem continuousOn_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) (n : ℕ) :
    ContinuousOn (equilibriumBid μ n) (Icc 0 h) := by
  have hh := (hasValueDensity_h_pos hμ).le
  have hGcont : ContinuousOn (fun v : ℝ => μ.real (Iic v) ^ (n - 1)) (Icc 0 h) :=
    (hasValueDensity_continuousOn_measureReal_Iic hμ).pow (n - 1)
  have hGmono : Monotone fun z : ℝ => μ.real (Iic z) ^ (n - 1) :=
    fun _ _ hab => pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Iic_subset_Iic.2 hab)) _
  have hIint : IntegrableOn (fun z : ℝ => μ.real (Iic z) ^ (n - 1)) (uIcc 0 h) volume :=
    uIcc_of_le hh ▸ (intervalIntegrable_iff_integrableOn_Icc_of_le hh).1
      (hGmono.intervalIntegrable (μ := volume))
  have hIcont : ContinuousOn (fun v : ℝ => ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (n - 1)) (Icc 0 h) :=
    uIcc_of_le hh ▸ intervalIntegral.continuousOn_primitive_interval hIint
  intro v hv
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [ContinuousWithinAt, equilibriumBid_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (continuousWithinAt_id (s := Icc 0 h) (x := 0)) ?_ ?_
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (equilibriumBid_bounds hμ n hx).1
    · exact Filter.eventually_of_mem self_mem_nhdsWithin fun x hx =>
        (equilibriumBid_bounds hμ n hx).2
  · exact continuousWithinAt_id.sub
      ((hIcont v hv).div (hGcont v hv)
        (pow_pos (hasValueDensity_measureReal_Iic_pos hμ hvpos) _).ne')

/-- For `z ≥ 0`, the probability that all other bidders' i.i.d. valuations are at most `z` is
`μ((-∞, z]) ^ (n - 1)`. -/
private theorem pi_measureReal_highestOtherBid_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (i : ι) {z : ℝ} (hz : 0 ≤ z) :
    (Measure.pi fun _ : ι => μ).real {w : ι → ℝ | highestOtherBid w i ≤ z} =
      μ.real (Iic z) ^ (Fintype.card ι - 1) := by
  set s : ι → Set ℝ := fun j => if j = i then univ else Iic z with hs
  have hset : {w : ι → ℝ | highestOtherBid w i ≤ z} = univ.pi s := Set.ext fun w => by
    simp only [mem_ofPred_eq, highestOtherBid_le_iff, mem_univ_pi, hs, hz, true_and]
    refine forall_congr' fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · simp
    · simp [hj]
  rw [hset, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [hs, ↓reduceIte, measure_univ, ENNReal.toReal_one, one_mul]
  have hsj : ∀ j ∈ Finset.univ.erase i, (μ (s j)).toReal = μ.real (Iic z) := fun j hj => by
    simp only [hs, ite_eq_right (Finset.ne_of_mem_erase hj), ← measureReal_def]
  rw [Finset.prod_congr rfl hsj, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ]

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
  have hcond : ∫ w, highestOtherBid w i ∂(ν[|A]) =
      (∫ w in A, highestOtherBid w i ∂ν) / ν.real A := by
    rw [ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
      ← measureReal_def, div_eq_inv_mul]
  rw [hcond, hA_real]
  -- Pointwise layer-cake on `[0, v]`: `m = v - ∫ z in Ioc 0 v, 1_{m ≤ z}`.
  have hpt : ∀ w ∈ A, highestOtherBid w i =
      v - ∫ z in Ioc (0 : ℝ) v, (if highestOtherBid w i ≤ z then (1 : ℝ) else 0) := by
    intro w hw
    have hm0 : 0 ≤ highestOtherBid w i := highestOtherBid_nonneg w i
    have hmv : highestOtherBid w i ≤ v := hw
    have hind : (fun z : ℝ => if highestOtherBid w i ≤ z then (1 : ℝ) else 0) =
        (Ici (highestOtherBid w i)).indicator fun _ => (1 : ℝ) :=
      funext fun z => by simp only [Set.indicator, mem_Ici]
    rw [hind, setIntegral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
    have hlo : Ioc (highestOtherBid w i) v ⊆ Ioc 0 v ∩ Ici (highestOtherBid w i) := fun z hz =>
      ⟨⟨hm0.trans_lt hz.1, hz.2⟩, hz.1.le⟩
    have hhi : Ioc 0 v ∩ Ici (highestOtherBid w i) ⊆ Icc (highestOtherBid w i) v := fun z hz =>
      ⟨hz.2, hz.1.2⟩
    have hvol : volume.real (Ioc 0 v ∩ Ici (highestOtherBid w i)) = v - highestOtherBid w i := by
      have hfin_Icc : volume (Icc (highestOtherBid w i) v) ≠ ⊤ := by
        rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
      have hfin_inter : volume (Ioc 0 v ∩ Ici (highestOtherBid w i)) ≠ ⊤ :=
        ne_of_lt (lt_of_le_of_lt (measure_mono hhi) hfin_Icc.lt_top)
      refine le_antisymm ?_ ?_
      · refine (measureReal_mono hhi hfin_Icc).trans_eq ?_
        rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.2 hmv)]
      · refine (le_of_eq ?_).trans (measureReal_mono hlo hfin_inter)
        rw [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 hmv)]
    rw [hvol]
    ring
  -- Swap the order of integration over `(A, Ioc 0 v)` via Fubini.
  set S : Set ((ι → ℝ) × ℝ) := {p | highestOtherBid p.1 i ≤ p.2}
  have hS_meas : MeasurableSet S :=
    measurableSet_le ((measurable_highestOtherBid i).comp measurable_fst) measurable_snd
  have hF_int : Integrable
      (fun p : (ι → ℝ) × ℝ => if highestOtherBid p.1 i ≤ p.2 then (1 : ℝ) else 0)
      ((ν.restrict A).prod (volume.restrict (Ioc (0 : ℝ) v))) := by
    have hmeas : Measurable (fun p : (ι → ℝ) × ℝ =>
        if highestOtherBid p.1 i ≤ p.2 then (1 : ℝ) else 0) :=
      Measurable.ite hS_meas measurable_const measurable_const
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => ?_)
    split_ifs <;> norm_num
  have hswap := integral_integral_swap
    (f := fun (w : ι → ℝ) (z : ℝ) => if highestOtherBid w i ≤ z then (1 : ℝ) else 0) hF_int
  have hinner_z : ∀ z ∈ Ioc (0 : ℝ) v,
      ∫ w in A, (if highestOtherBid w i ≤ z then (1 : ℝ) else 0) ∂ν =
        μ.real (Iic z) ^ (Fintype.card ι - 1) := by
    intro z hz
    have hind : (fun w : ι → ℝ => if highestOtherBid w i ≤ z then (1 : ℝ) else 0) =
        {w | highestOtherBid w i ≤ z}.indicator (fun _ => (1 : ℝ)) :=
      funext fun w => by simp only [Set.indicator, mem_ofPred_eq]
    have hsub : {w : ι → ℝ | highestOtherBid w i ≤ z} ⊆ A := fun w hw => hw.trans hz.2
    rw [hind,
      setIntegral_indicator (measurableSet_le (measurable_highestOtherBid i) measurable_const),
      inter_eq_right.2 hsub, setIntegral_const, smul_eq_mul, mul_one,
      pi_measureReal_highestOtherBid_le i hz.1.le]
  have hdouble :
      ∫ w in A, (∫ z in Ioc (0 : ℝ) v, if highestOtherBid w i ≤ z then (1 : ℝ) else 0) ∂ν =
        ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (Fintype.card ι - 1) := by
    rw [hswap, setIntegral_congr_fun measurableSet_Ioc hinner_z,
      intervalIntegral.integral_of_le hv.1.le]
  have hsub_int : IntegrableOn
      (fun w : ι → ℝ => ∫ z in Ioc (0 : ℝ) v, if highestOtherBid w i ≤ z then (1 : ℝ) else 0)
      A ν :=
    hF_int.integral_prod_left
  have hnum : ∫ w in A, highestOtherBid w i ∂ν =
      v * μ.real (Iic v) ^ (Fintype.card ι - 1) -
        ∫ z in (0 : ℝ)..v, μ.real (Iic z) ^ (Fintype.card ι - 1) := by
    rw [setIntegral_congr_fun hA_meas hpt, integral_sub (integrableOn_const) hsub_int,
      setIntegral_const, smul_eq_mul, mul_comm, hA_real, hdouble]
  rw [hnum, sub_div, mul_div_cancel_right₀ _ hGpos.ne']
  rfl

/-- **Symmetric Bayes–Nash equilibrium sufficiency for highest-bidder auctions**: if `M` allocates
via `Vickrey.allocation` and `β` is a continuous strategy on `[0, h]` with `β 0 = 0`, nonnegative
on `[0, h]`, strictly increasing when `n ≥ 2`, satisfying the payment identity and never rewarding
overbidding above `β h` (or above `0` when `n = 1`), then `β` is a symmetric Bayes–Nash
equilibrium. -/
theorem isBayesNash_of_vickrey_allocation {M : Mechanism ι}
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
    M.IsBayesNash (fun _ : ι => μ) (fun _ => h) (fun _ => β) := by
  have hh := (hasValueDensity_h_pos hμ).le
  rw [Mechanism.isBayesNash_iff]
  intro i
  have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h2
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
    have hX : ∀ z, M.interimAllocation (fun _ : ι => μ) (fun _ => β) i z = 1 := fun z => by
      simp only [Mechanism.interimAllocation, halloc]
      have : (fun v : ι → ℝ => allocation (Function.update (fun j => β (v j)) i z) i) =
          fun _ => 1 := funext fun _ => allocation_eq_one_iff.2 (wins_of_subsingleton _ i)
      rw [this, integral_const, probReal_univ, one_smul]
    refine ⟨hnonneg, fun _ _ _ _ _ => by simp [hX], fun v hv => ?_, fun v _ z hz => ?_⟩
    · have hp := hpay i v hv
      rw [← h1] at hp
      simp only [Nat.sub_self, pow_zero, mul_one, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, sub_self, add_zero] at hp
      rw [hX, intervalIntegral.integral_congr fun _ _ => hX _, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, mul_one, sub_self, add_zero]
      exact hp
    · refine ⟨0, ⟨le_rfl, hh⟩, ?_⟩
      rw [hX, hX]
      linarith [hpay_one h1.symm i z hz]
  · have hX : ∀ v ∈ Icc 0 h,
        M.interimAllocation (fun _ : ι => μ) (fun _ => β) i (β v) =
          μ.real (Iic v) ^ (Fintype.card ι - 1) := fun v hv => by
      simp only [Mechanism.interimAllocation, halloc]
      exact integral_allocation_update_of_strictMonoOn hμ (hstrict h2) i hv
    refine ⟨hnonneg, ?_, ?_, ?_⟩
    · intro w hw v hv hwv
      dsimp only
      rw [hX w hw, hX v hv]
      exact pow_le_pow_left₀ measureReal_nonneg (measureReal_mono (Iic_subset_Iic.2 hwv)) _
    · intro v hv
      rw [hX v hv, intervalIntegral.integral_congr fun z hz =>
        hX z ⟨(uIcc_of_le hv.1 ▸ hz).1, (uIcc_of_le hv.1 ▸ hz).2.trans hv.2⟩]
      exact hpay i v hv
    · intro v _ z hz
      rcases le_or_gt z (β h) with hzh | hzh
      · have hmem : z ∈ Icc (β 0) (β h) := by rw [hβ0]; exact ⟨hz, hzh⟩
        obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc hh hcont hmem
        exact ⟨w, hw, by rw [hwz]⟩
      · refine ⟨h, ⟨hh, le_rfl⟩, ?_⟩
        have hz1 : M.interimAllocation (fun _ : ι => μ) (fun _ => β) i z = 1 := by
          simp only [Mechanism.interimAllocation, halloc]
          exact integral_allocation_update_of_strictMonoOn_ge hμ (hstrict h2) i hzh.le
        have hh1 : M.interimAllocation (fun _ : ι => μ) (fun _ => β) i (β h) = 1 := by
          simp only [Mechanism.interimAllocation, halloc]
          exact integral_allocation_update_of_strictMonoOn_ge hμ (hstrict h2) i le_rfl
        rw [hz1, hh1]
        linarith [hpay_ge h2 i z hzh.le]

/-- **Interim payment identity for strictly increasing symmetric BNEs of highest-bidder auctions**:
if `M` uses `Vickrey.allocation` and `β` is a strictly increasing symmetric Bayes–Nash equilibrium
on `[0, h]`, then bidder `i`'s interim payment at `β v` is determined by `pᵢ(β 0)` and the CDF
`F(z) = μ((-∞, z])`. -/
theorem interimPayment_eq_of_isBayesNash_strictMonoOn {M : Mechanism ι}
    (halloc : M.allocation = Vickrey.allocation) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {β : ℝ → ℝ}
    (hβ : StrictMonoOn β (Icc 0 h))
    (hBNE : M.IsBayesNash (fun _ : ι => μ) (fun _ => h) (fun _ => β))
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

/-- **General i.i.d. first-price Bayes–Nash equilibrium** ([Hartline2021], §2.8): for `n` i.i.d.
bidders whose common valuation distribution `μ` has a density `f` positive on `(0, h)`, every
bidder bidding `equilibriumBid μ n` is a Bayes–Nash equilibrium of `FirstPrice.mechanism`. -/
theorem isBayesNash_equilibriumBid {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → NNReal}
    {h : ℝ} (hμ : HasValueDensity μ f h) :
    mechanism.IsBayesNash (fun _ : ι => μ) (fun _ => h)
      (fun _ => equilibriumBid μ (Fintype.card ι)) := by
  refine isBayesNash_of_vickrey_allocation mechanism_allocation hμ (equilibriumBid_zero μ _)
    (fun v hv => (equilibriumBid_bounds hμ _ hv).1)
    (fun hn => strictMonoOn_equilibriumBid hμ hn) (continuousOn_equilibriumBid hμ _)
    (fun i v hv => ?_) (fun h1 i z hz => ?_) (fun h2 i z hz => ?_)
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
          have h1' : Fintype.card ι = 1 := h1.symm
          rw [h1', Nat.sub_self, pow_zero]
          simp only [Mechanism.interimAllocation, mechanism_allocation]
          rw [show (fun w : ι → ℝ => allocation (Function.update
              (fun j => equilibriumBid μ 1 (w j)) i _) i) = fun _ => 1 from
            funext fun _ => allocation_eq_one_iff.2 (wins_of_subsingleton _ i),
            integral_const, probReal_univ, one_smul]
        · exact integral_allocation_update_of_strictMonoOn hμ
            (strictMonoOn_equilibriumBid hμ h2) i hv
      rw [hX]
      unfold equilibriumBid
      rw [sub_mul, div_mul_cancel₀ _ hGpos.ne']
  · rw [interimPayment_eq, interimPayment_eq, equilibriumBid_zero, zero_mul]
    exact mul_nonneg hz (integral_nonneg fun w => by
      dsimp only [mechanism]
      rcases allocation_binary
        (Function.update (fun j => equilibriumBid μ (Fintype.card ι) (w j)) i z) i with h | h <;>
        simp [h])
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
theorem eq_equilibriumBid_of_isBayesNash {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (hn : 1 < Fintype.card ι)
    {β : ℝ → ℝ} (hβ : StrictMonoOn β (Icc 0 h))
    (hBNE : mechanism.IsBayesNash (fun _ : ι => μ) (fun _ => h) (fun _ => β))
    {v : ℝ} (hv : v ∈ Icc 0 h) :
    β v = equilibriumBid μ (Fintype.card ι) v := by
  have hh := hasValueDensity_h_pos hμ
  obtain ⟨i⟩ : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hP0 : mechanism.interimPayment (fun _ : ι => μ) (fun _ => β) i (β 0) = 0 := by
    rw [interimPayment_eq]
    simp only [Mechanism.interimAllocation, mechanism_allocation]
    rw [integral_allocation_update_of_strictMonoOn hμ hβ i ⟨le_rfl, hh.le⟩,
      hasValueDensity_measureReal_Iic_eq_zero hμ le_rfl,
      zero_pow (Nat.sub_ne_zero_of_lt hn), mul_zero]
  have hpos : ∀ w ∈ Ioc 0 h, β w = equilibriumBid μ (Fintype.card ι) w := by
    intro w hw
    have hP := interimPayment_eq_of_isBayesNash_strictMonoOn mechanism_allocation hμ hβ hBNE i
      ⟨hw.1.le, hw.2⟩
    rw [interimPayment_eq, hP0, zero_add] at hP
    simp only [Mechanism.interimAllocation, mechanism_allocation] at hP
    rw [integral_allocation_update_of_strictMonoOn hμ hβ i ⟨hw.1.le, hw.2⟩] at hP
    have hGpos : 0 < μ.real (Iic w) ^ (Fintype.card ι - 1) :=
      pow_pos (hasValueDensity_measureReal_Iic_pos hμ hw.1) _
    unfold equilibriumBid
    rw [eq_sub_iff_add_eq, ← mul_right_inj' hGpos.ne', mul_add, mul_div_cancel₀ _ hGpos.ne']
    linarith
  rcases hv.1.eq_or_lt with rfl | hvpos
  · rw [equilibriumBid_zero]
    have h0nonneg : 0 ≤ β 0 := hBNE.nonneg (i := i) ⟨le_rfl, hh.le⟩
    by_contra hne
    have h0pos : 0 < β 0 := lt_of_le_of_ne h0nonneg (Ne.symm hne)
    set w := min (β 0) h / 2
    have hwpos : 0 < w := half_pos (lt_min h0pos hh)
    have hwh : w ≤ h := (half_le_self (lt_min h0pos hh).le).trans (min_le_right _ _)
    have hwlt : w < β 0 := (half_lt_self (lt_min h0pos hh)).trans_le (min_le_left _ _)
    have h1 : β 0 < β w := hβ ⟨le_rfl, hh.le⟩ ⟨hwpos.le, hwh⟩ hwpos
    have h2 : β w ≤ w := by
      rw [hpos w ⟨hwpos, hwh⟩]
      exact (equilibriumBid_bounds hμ _ ⟨hwpos.le, hwh⟩).2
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
  · simp [h0, (hasValueDensity_h_pos hμ).le]
  · rw [h1, mul_one, Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2.trans (hv i).2

/-- The Vickrey payment is integrable for any i.i.d. prior with a density on `[0, h]`. -/
private theorem integrable_payment_vickrey {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) (i : ι) :
    Integrable (fun v : ι → ℝ => Vickrey.mechanism.payment v i) (Measure.pi fun _ : ι => μ) := by
  have hh := (hasValueDensity_h_pos hμ).le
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
  have hh := (hasValueDensity_h_pos hμ).le
  refine Vickrey.mechanism_isDSIC.isBayesNash_id
    (fun _ => hμ.ae_mem.mono fun _ hv => hv.1) (fun i z _ => ?_) (fun i z _ => ?_)
  · have hupd : Measurable fun w : ι → ℝ => Function.update w i z :=
      (measurable_update' (a := i)).comp (measurable_id.prodMk measurable_const)
    refine Integrable.of_bound ((measurable_allocation i).comp hupd).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun w => ?_)
    dsimp only [Vickrey.mechanism]
    rcases allocation_binary (Function.update w i z) i with h | h <;> simp [h]
  · have hupd : Measurable fun w : ι → ℝ => Function.update w i z :=
      (measurable_update' (a := i)).comp (measurable_id.prodMk measurable_const)
    have hmeas : Measurable fun w : ι → ℝ =>
        Vickrey.mechanism.payment (Function.update w i z) i :=
      ((measurable_highestOtherBid i).comp hupd).mul ((measurable_allocation i).comp hupd)
    refine Integrable.of_bound hmeas.aestronglyMeasurable h ?_
    filter_upwards [ae_mem_box fun _ : ι => hμ] with w hw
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
theorem integral_sum_payment_eq_vickrey_of_isBayesNash {M : Mechanism ι}
    (halloc : M.allocation = Vickrey.allocation) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f : ℝ → NNReal} {h : ℝ} (hμ : HasValueDensity μ f h) {β : ℝ → ℝ}
    (hBNE : M.IsBayesNash (fun _ : ι => μ) (fun _ => h) (fun _ => β))
    (hstrict : 1 < Fintype.card ι → StrictMonoOn β (Icc 0 h))
    (hp : ∀ i, Integrable (fun v : ι → ℝ => M.payment (fun j => β (v j)) i)
      (Measure.pi fun _ : ι => μ))
    (h0 : ∀ i, M.interimPayment (fun _ : ι => μ) (fun _ => β) i (β 0) = 0) :
    ∫ v, ∑ i, M.payment (fun j => β (v j)) i ∂Measure.pi (fun _ : ι => μ) =
      ∫ v, ∑ i, Vickrey.mechanism.payment v i ∂Measure.pi (fun _ : ι => μ) := by
  have hB : ∀ b : ι → ℝ, 0 ≤ b → ∀ i, |Vickrey.allocation b i| ≤ 1 := fun b _ i => by
    rcases allocation_binary b i with h | h <;> rw [h] <;> norm_num
  have hBM : ∀ b : ι → ℝ, 0 ≤ b → ∀ i, |M.allocation b i| ≤ 1 := fun b hb i => by
    rw [halloc]; exact hB b hb i
  refine hBNE.integral_sum_payment_eq_of_interimAllocation_ae_eq
    (fun _ => hμ) (vickrey_isBayesNash_id hμ) hp (integrable_payment_vickrey hμ) hBM hB
    (fun i => ?_) (fun i => ?_)
  · filter_upwards [hμ.ae_mem] with v hv
    have hn : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i⟩
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | h2
    · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.symm.le
      simp only [Mechanism.interimAllocation, halloc, Vickrey.mechanism]
      congr 1 with w
      rw [allocation_eq_one_iff.2 (wins_of_subsingleton _ i),
        allocation_eq_one_iff.2 (wins_of_subsingleton _ i)]
    · simp only [Mechanism.interimAllocation, halloc, Vickrey.mechanism]
      rw [integral_allocation_update_of_strictMonoOn hμ (hstrict h2) i hv]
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
  integral_sum_payment_eq_vickrey_of_isBayesNash mechanism_allocation hμ
    (isBayesNash_equilibriumBid hμ) (fun hn => strictMonoOn_equilibriumBid hμ hn)
    (integrable_payment_equilibriumBid hμ) fun i => by
      rw [interimPayment_eq, equilibriumBid_zero, zero_mul]

omit [LinearOrder ι] [Fintype ι] in
/-- **Uniform specialization**: for the uniform distribution on `[0, 1]`, the general equilibrium
bid `equilibriumBid` reduces to `uniformBid n v = (n − 1) v / n` on `[0, 1]`. -/
theorem equilibriumBid_uniform (n : ℕ) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    equilibriumBid (volume.restrict (Icc (0 : ℝ) 1)) n v = uniformBid n v := by
  rcases hv.1.eq_or_lt with rfl | hvpos
  · simp [uniformBid]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [equilibriumBid, uniformBid]
  have hIic : ∀ z ∈ Icc (0 : ℝ) 1, (volume.restrict (Icc (0 : ℝ) 1)).real (Iic z) = z := fun z hz =>
    by rw [unif_Iic hz.1, min_eq_left hz.2]
  have hcongr : ∫ z in (0 : ℝ)..v, (volume.restrict (Icc (0 : ℝ) 1)).real (Iic z) ^ (n - 1) =
      ∫ z in (0 : ℝ)..v, z ^ (n - 1) :=
    intervalIntegral.integral_congr fun z hz => by
      rw [uIcc_of_le hv.1] at hz
      rw [hIic z ⟨hz.1, hz.2.trans hv.2⟩]
  have hint : ∫ z in (0 : ℝ)..v, (volume.restrict (Icc (0 : ℝ) 1)).real (Iic z) ^ (n - 1) =
      v ^ n / n := by
    rw [hcongr, integral_pow, Nat.sub_add_cancel hn, Nat.cast_sub hn, Nat.cast_one,
      sub_add_cancel, zero_pow hn.ne', sub_zero]
  rw [equilibriumBid, hint, hIic v hv, uniformBid]
  have hvpow : v ^ n = v * v ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have hvp : v ^ (n - 1) ≠ 0 := (pow_pos hvpos _).ne'
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [hvpow]
  field_simp

end GeneralIID

end Cslib.GameTheory.SingleParameter.FirstPrice
