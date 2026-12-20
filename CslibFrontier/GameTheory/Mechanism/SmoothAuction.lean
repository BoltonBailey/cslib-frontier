/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Mechanism.FirstPrice
public import CslibFrontier.GameTheory.Strategic.SmoothHierarchy
import CslibFrontier.Foundations.MeasureTheory.Integral.PiUpdate
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth mechanisms and the price of anarchy of first- and second-price auctions

Syrgkanis and Tardos [SyrgkanisTardos2013] adapted Roughgarden's smoothness framework
[Roughgarden2015] from cost-minimization games to sealed-bid quasilinear mechanisms. A
single-parameter mechanism `M` is **`(λ, μ)`-smooth** with respect to feasible allocations `X`
(`Mechanism.IsSmoothMechanism`) if for every nonnegative valuation profile `v` and benchmark
`x ∈ X`, each bidder `i` has a finitely supported deviation distribution `D i` over nonnegative bids
(depending only on `v` and `x`, never on `b`) such that against every nonnegative bid profile `b`,
`λ * socialWelfare v x - μ * ∑ i, M.payment b i` is at most
`∑ i, E_{z ∼ D i}[M.utility i (v i) (update b i z)]`.

Charging revenue `∑ i, M.payment b i` on the right-hand side rather than social welfare makes two
transfers immediate:

1. **Complete-information equilibria** (`IsSmoothMechanism.welfare_ge`,
   `welfare_ge_of_isCorrelated`, `welfare_ge_of_isPureNash`): when bidding `0` guarantees
   nonnegative utility (`HasZeroBidFloor`) and total payments are nonnegative (`0 ≤ μ`), every
   coarse correlated, correlated, or pure Nash equilibrium of `M.toCostGame v` (over nonnegative
   bids `ℝ≥0`) achieves expected welfare at least `λ / max 1 μ * socialWelfare v x`, with **no**
   no-overbidding assumption.
2. **Incomplete-information Bayes–Nash equilibria** (`integral_welfare_ge_of_interimOptimal`): for
   arbitrary independent valuation priors `Measure.pi ν` on `∏ i, [0, h i]`, every Bayes–Nash
   equilibrium (`Mechanism.InterimOptimal`) achieves expected social welfare at least
   `λ / max 1 μ * E_{v ∼ ν}[socialWelfare v (x v)]`.

We instantiate this framework on the two canonical single-item auctions:

* **First-price auction (`FirstPrice.mechanism`)**: via a uniform `K`-level geometric shading grid
  `z_k = v_i * (1 - exp (-k / K))`, `FirstPrice.mechanism` is
  `(exp (-1 / K) * (1 - exp (-1)), 1)`-smooth for every `K ≥ 1`
  (`FirstPrice.isSmoothMechanism_grid`, and `(1 / 2, 1)`-smooth at midpoint `v_i / 2`). Passing
  `K → ∞` via the Archimedean property establishes the unconditional **`1 - 1 / e` price of
  anarchy** across coarse correlated, correlated, pure Nash, and arbitrary independent-prior
  Bayes–Nash equilibria (`FirstPrice.welfare_ge_one_sub_exp_neg_one`,
  `FirstPrice.integral_welfare_ge_one_sub_exp_neg_one`).
* **Vickrey second-price auction (`Vickrey.mechanism`)**: truthful deviation gives
  `u_i(v_i, b_{-i}) ≥ v_i - highestOtherBid b i` (`Vickrey.utility_truthful_ge`), yielding the
  Christodoulou–Kovács–Schapira [ChristodoulouKovacsSchapira2008] **`1 / 2` price of anarchy under
  no-overbidding** for coarse correlated and Bayes–Nash equilibria
  (`Vickrey.welfare_ge_half_of_noOverbidding`,
  `Vickrey.integral_welfare_ge_half_of_interimOptimal_noOverbidding`), paired with a checked
  two-bidder
  overbidding pure Nash witness (`Vickrey.exists_overbidding_isPureNash_welfare_zero`) showing why
  the no-overbidding hypothesis is indispensable in second-price auctions.

## Main definitions

* `Cslib.GameTheory.SingleParameter.socialWelfare`,
  `Cslib.GameTheory.SingleParameter.Mechanism.welfare`: social welfare `∑ i, v i * x i`.
* `Cslib.GameTheory.SingleParameter.Mechanism.toCostGame`: complete-information strategic game of a
  sealed-bid mechanism over nonnegative bids `ℝ≥0`, with `cost i b = -M.utility i (v i) b`.
* `Cslib.GameTheory.SingleParameter.Mechanism.HasZeroBidFloor`: bidding `0` yields nonnegative
  allocation and nonpositive payment.
* `Cslib.GameTheory.SingleParameter.Mechanism.IsSmoothMechanism`: Syrgkanis–Tardos `(λ, μ)`-smooth
  mechanisms.

## Main results

* `Cslib.GameTheory.SingleParameter.Mechanism.IsSmoothMechanism.welfare_ge`,
  `Cslib.GameTheory.SingleParameter.Mechanism.IsSmoothMechanism.welfare_ge_of_isCorrelated`,
  `Cslib.GameTheory.SingleParameter.Mechanism.IsSmoothMechanism.welfare_ge_of_isPureNash`:
  `λ / max 1 μ` welfare guarantee across complete-information equilibria.
* `SingleParameter.Mechanism.IsSmoothMechanism.integral_welfare_ge_of_interimOptimal`:
  `λ / max 1 μ` welfare guarantee for independent-prior Bayes–Nash equilibria.
* `Cslib.GameTheory.SingleParameter.FirstPrice.isSmoothMechanism_half`,
  `Cslib.GameTheory.SingleParameter.FirstPrice.isSmoothMechanism_grid`,
  `Cslib.GameTheory.SingleParameter.FirstPrice.welfare_ge_one_sub_exp_neg_one`,
  `Cslib.GameTheory.SingleParameter.FirstPrice.integral_welfare_ge_one_sub_exp_neg_one`:
  `(1 / 2, 1)` deterministic smoothness, `(exp (-1 / K) * (1 - exp (-1)), 1)` grid smoothness, and
  unconditional `1 - 1 / e` price of anarchy of the first-price auction.
* `Cslib.GameTheory.SingleParameter.Vickrey.utility_truthful_ge`,
  `Cslib.GameTheory.SingleParameter.Vickrey.welfare_ge_half_of_noOverbidding`,
  `Vickrey.integral_welfare_ge_half_of_interimOptimal_noOverbidding`,
  `Cslib.GameTheory.SingleParameter.Vickrey.exists_overbidding_isPureNash_welfare_zero`:
  `1 / 2` price of anarchy of the second-price auction under no-overbidding and zero-welfare
  overbidding pure Nash witness.

## References

* [ChristodoulouKovacsSchapira2008]
* [Roughgarden2015]
* [SyrgkanisTardos2013]
-/

open MeasureTheory Finset Function
open scoped NNReal

public section

namespace Cslib.GameTheory.SingleParameter

/-- Social welfare `∑ i, v i * x i` of allocation `x` under valuation profile `v`. -/
@[expose] def socialWelfare {ι : Type*} [Fintype ι] (v x : ι → ℝ) : ℝ :=
  ∑ i, v i * x i

private theorem socialWelfare_eq_of_eq_one {ι : Type*} [Fintype ι] (v x : ι → ℝ) {i₀ : ι}
    (hi₀ : x i₀ = 1) (hj0 : ∀ j, j ≠ i₀ → x j = 0) :
    socialWelfare v x = v i₀ := by
  rw [socialWelfare, sum_eq_single i₀ (fun j _ hj => by rw [hj0 j hj, mul_zero])
    (fun h => absurd (Finset.mem_univ i₀) h), hi₀, mul_one]

private theorem ae_mem_Icc_pi {ι : Type*} [Fintype ι] {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {h : ι → ℝ}
    (hsupp : ∀ i, ∀ᵐ t ∂ν i, t ∈ Set.Icc 0 (h i)) :
    ∀ᵐ v ∂Measure.pi ν, ∀ i, v i ∈ Set.Icc 0 (h i) :=
  Filter.eventually_all.2 fun i =>
    (measurePreserving_eval ν i).quasiMeasurePreserving.ae (hsupp i)

namespace Mechanism

variable {ι : Type*}

/-- Realized social welfare `∑ i, v i * M.allocation b i` of mechanism `M` on bid profile `b`. -/
@[expose] def welfare [Fintype ι] (M : Mechanism ι) (v b : ι → ℝ) : ℝ :=
  socialWelfare v (M.allocation b)

/-- Quasilinear accounting identity: utilities plus payments equal realized social welfare. -/
theorem sum_utility_add_sum_payment [Fintype ι] (M : Mechanism ι) (v b : ι → ℝ) :
    (∑ i, M.utility i (v i) b) + ∑ i, M.payment b i = M.welfare v b := by
  simp only [utility, welfare, socialWelfare, sum_sub_distrib]
  ring

/-- Complete-information strategic game induced by a sealed-bid mechanism `M` at valuation profile
`v`: each bidder `i` submits a nonnegative bid `b i : ℝ≥0`, and minimizing cost `-M.utility` is
equivalent to maximizing quasilinear utility. -/
@[expose] def toCostGame (M : Mechanism ι) (v : ι → ℝ) : CostGame ι (fun _ => ℝ≥0) where
  cost i b := -M.utility i (v i) (fun j => (b j : ℝ))

/-- Bidding `0` guarantees nonnegative allocation and nonpositive payment against nonnegative
opponent bids, so every equilibrium type has a zero-bid outside option of utility at least `0`. -/
@[expose] def HasZeroBidFloor [DecidableEq ι] (M : Mechanism ι) : Prop :=
  ∀ i (b : ι → ℝ), 0 ≤ b →
    0 ≤ M.allocation (update b i 0) i ∧ M.payment (update b i 0) i ≤ 0

theorem HasZeroBidFloor.utility_zero_nonneg [DecidableEq ι] {M : Mechanism ι}
    (h0 : M.HasZeroBidFloor) {i : ι} {b : ι → ℝ} (hb : 0 ≤ b) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ M.utility i v (update b i 0) := by
  obtain ⟨hx, hp⟩ := h0 i b hb
  rw [utility]; nlinarith

/-- **Syrgkanis–Tardos `(λ, μ)`-smooth mechanism** ([SyrgkanisTardos2013]): for every nonnegative
valuation profile `v` and feasible benchmark allocation `x ∈ X`, there exist finitely supported bid
distributions `D i` (independent of `b`) such that for every nonnegative bid profile `b`,
`λ * socialWelfare v x - μ * ∑ i, M.payment b i` is at most
`∑ i, E_{z ∼ D i}[M.utility i (v i) (update b i z)]`. -/
@[expose] def IsSmoothMechanism [Fintype ι] [DecidableEq ι] (M : Mechanism ι)
    (X : Set (ι → ℝ)) (lam μ : ℝ) : Prop :=
  ∀ (v : ι → ℝ), 0 ≤ v → ∀ x ∈ X, ∃ D : ι → Convexity.StdSimplex ℝ ℝ≥0,
    ∀ (b : ι → ℝ), 0 ≤ b →
      lam * socialWelfare v x - μ * ∑ i, M.payment b i ≤
        ∑ i, (D i).weights.sum fun z w =>
          w * M.utility i (v i) (update b i (z : ℝ))

section CompleteInfo

/-- Coercing `Function.update` on `ℝ≥0` bid profiles commutes with `(↑) : ℝ≥0 → ℝ`. -/
theorem coe_update_nnreal [DecidableEq ι] (b : ι → ℝ≥0) (i : ι) (z : ℝ≥0) :
    (fun j => ((update b i z j : ℝ≥0) : ℝ)) = update (fun j => (b j : ℝ)) i (z : ℝ) :=
  funext <| apply_update (fun _ => ((↑) : ℝ≥0 → ℝ)) b i z

theorem expected_utility_ge_of_cce [DecidableEq ι] {M : Mechanism ι}
    {v : ι → ℝ} {σ : Convexity.StdSimplex ℝ (ι → ℝ≥0)}
    (hσ : (M.toCostGame v).IsCoarseCorrelatedEquilibrium σ) (i : ι) (z : ℝ≥0) :
    σ.weights.sum (fun b w => w * M.utility i (v i) (update (fun j => (b j : ℝ)) i (z : ℝ))) ≤
      σ.weights.sum (fun b w => w * M.utility i (v i) (fun j => (b j : ℝ))) := by
  simpa only [toCostGame, mul_neg, Finsupp.sum, sum_neg_distrib, neg_le_neg_iff,
    coe_update_nnreal] using hσ i z

private theorem div_max_one_mul_le {lam μ W U P E : ℝ} (hsm : lam * W - μ * P ≤ U)
    (hU : 0 ≤ U) (hP : 0 ≤ P) (hwel : E = U + P) : lam / max 1 μ * W ≤ E := by
  rw [div_mul_eq_mul_div, div_le_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_left 1 μ))]
  nlinarith [le_max_left 1 μ, le_max_right 1 μ]

private theorem cce_utility_nonneg [DecidableEq ι] {M : Mechanism ι} (h0 : M.HasZeroBidFloor)
    {v : ι → ℝ} (hv : 0 ≤ v) {σ : Convexity.StdSimplex ℝ (ι → ℝ≥0)}
    (hσ : (M.toCostGame v).IsCoarseCorrelatedEquilibrium σ) (i : ι) :
    0 ≤ σ.weights.sum (fun b w => w * M.utility i (v i) (fun j => (b j : ℝ))) :=
  le_trans (by
    simp only [Finsupp.sum, NNReal.coe_zero]
    exact sum_nonneg fun b _ => mul_nonneg (Convexity.StdSimplex.weights_nonneg b)
      (h0.utility_zero_nonneg (fun j => (b j).coe_nonneg) (hv i)))
    (expected_utility_ge_of_cce hσ i 0)

private theorem expected_welfare_eq_sum_utility_add_payment [Fintype ι] (M : Mechanism ι)
    (v : ι → ℝ) (σ : Convexity.StdSimplex ℝ (ι → ℝ≥0)) :
    σ.weights.sum (fun b w => w * M.welfare v (fun j => (b j : ℝ))) =
      (∑ i, σ.weights.sum fun b w => w * M.utility i (v i) (fun j => (b j : ℝ))) +
        σ.weights.sum fun b w => w * ∑ i, M.payment (fun j => (b j : ℝ)) i := by
  simp only [Finsupp.sum, ← M.sum_utility_add_sum_payment v, mul_add, sum_add_distrib, mul_sum]
  rw [sum_comm]

variable [Fintype ι] [DecidableEq ι] {M : Mechanism ι}

/-- **Complete-information robust price of anarchy for smooth mechanisms** ([SyrgkanisTardos2013]):
if `M` is `(λ, μ)`-smooth, satisfies `HasZeroBidFloor`, and collects nonnegative total payments on
nonnegative bids, then every coarse correlated equilibrium `σ` of `M.toCostGame v` (`0 ≤ v`)
satisfies `λ / max 1 μ * socialWelfare v x ≤ E_{b ∼ σ}[M.welfare v b]` for all `x ∈ X`. -/
theorem IsSmoothMechanism.welfare_ge {X : Set (ι → ℝ)}
    {lam μ : ℝ} (hM : M.IsSmoothMechanism X lam μ) (h0 : M.HasZeroBidFloor)
    (hpay : ∀ b : ι → ℝ, 0 ≤ b → 0 ≤ ∑ i, M.payment b i) {v : ι → ℝ} (hv : 0 ≤ v)
    {x : ι → ℝ} (hx : x ∈ X) {σ : Convexity.StdSimplex ℝ (ι → ℝ≥0)}
    (hσ : (M.toCostGame v).IsCoarseCorrelatedEquilibrium σ) :
    lam / max 1 μ * socialWelfare v x ≤
      σ.weights.sum (fun b w => w * M.welfare v (fun j => (b j : ℝ))) := by
  obtain ⟨D, hD⟩ := hM v hv x hx
  have hdev_le (i : ι) :
      σ.weights.sum (fun b w => w * (D i).weights.sum fun z wt =>
        wt * M.utility i (v i) (update (fun j => (b j : ℝ)) i (z : ℝ))) ≤
      σ.weights.sum (fun b w => w * M.utility i (v i) (fun j => (b j : ℝ))) := by
    calc σ.weights.sum (fun b w => w * (D i).weights.sum fun z wt =>
            wt * M.utility i (v i) (update (fun j => (b j : ℝ)) i (z : ℝ)))
        = (D i).weights.sum fun z wt => wt * σ.weights.sum fun b w =>
            w * M.utility i (v i) (update (fun j => (b j : ℝ)) i (z : ℝ)) := by
          simp only [Finsupp.sum, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ ≤ (D i).weights.sum fun _ wt => wt * σ.weights.sum fun b w =>
            w * M.utility i (v i) (fun j => (b j : ℝ)) :=
          sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (expected_utility_ge_of_cce hσ i z)
            (Convexity.StdSimplex.weights_nonneg z)
      _ = σ.weights.sum (fun b w => w * M.utility i (v i) (fun j => (b j : ℝ))) := by
          rw [← Finsupp.sum_mul, (D i).total, one_mul]
  have hsm_exp : lam * socialWelfare v x -
        μ * σ.weights.sum (fun b w => w * ∑ i, M.payment (fun j => (b j : ℝ)) i) ≤
      ∑ i, σ.weights.sum fun b w => w * M.utility i (v i) (fun j => (b j : ℝ)) :=
    calc lam * socialWelfare v x -
            μ * σ.weights.sum (fun b w => w * ∑ i, M.payment (fun j => (b j : ℝ)) i)
        = σ.weights.sum (fun b w =>
            w * (lam * socialWelfare v x - μ * ∑ i, M.payment (fun j => (b j : ℝ)) i)) := by
          simp only [Finsupp.sum, mul_sub, mul_left_comm _ μ, sum_sub_distrib, ← sum_mul, ← mul_sum]
          rw [show ∑ b ∈ σ.weights.support, σ.weights b = 1 from σ.total, one_mul]
      _ ≤ σ.weights.sum (fun b w => w * ∑ i, (D i).weights.sum fun z wt =>
            wt * M.utility i (v i) (update (fun j => (b j : ℝ)) i (z : ℝ))) :=
          sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            (hD _ fun j => (b j).coe_nonneg) (Convexity.StdSimplex.weights_nonneg b)
      _ = ∑ i, σ.weights.sum (fun b w => w * (D i).weights.sum fun z wt =>
            wt * M.utility i (v i) (update (fun j => (b j : ℝ)) i (z : ℝ))) :=
          (sum_congr rfl fun _ _ => mul_sum ..).trans sum_comm
      _ ≤ _ := sum_le_sum fun i _ => hdev_le i
  exact div_max_one_mul_le hsm_exp
    (sum_nonneg fun i _ => cce_utility_nonneg h0 hv hσ i)
    (sum_nonneg fun b _ => mul_nonneg (Convexity.StdSimplex.weights_nonneg b)
      (hpay _ fun j => (b j).coe_nonneg))
    (M.expected_welfare_eq_sum_utility_add_payment v σ)

/-- Correlated-equilibrium welfare bound for `(λ, μ)`-smooth mechanisms. -/
theorem IsSmoothMechanism.welfare_ge_of_isCorrelated {X : Set (ι → ℝ)}
    {lam μ : ℝ} (hM : M.IsSmoothMechanism X lam μ) (h0 : M.HasZeroBidFloor)
    (hpay : ∀ b : ι → ℝ, 0 ≤ b → 0 ≤ ∑ i, M.payment b i) {v : ι → ℝ} (hv : 0 ≤ v)
    {x : ι → ℝ} (hx : x ∈ X) {σ : Convexity.StdSimplex ℝ (ι → ℝ≥0)}
    (hσ : (M.toCostGame v).IsCorrelatedEquilibrium σ) :
    lam / max 1 μ * socialWelfare v x ≤
      σ.weights.sum (fun b w => w * M.welfare v (fun j => (b j : ℝ))) :=
  hM.welfare_ge h0 hpay hv hx hσ.isCoarseCorrelatedEquilibrium

/-- Pure Nash welfare bound for `(λ, μ)`-smooth mechanisms. -/
theorem IsSmoothMechanism.welfare_ge_of_isPureNash {X : Set (ι → ℝ)}
    {lam μ : ℝ} (hM : M.IsSmoothMechanism X lam μ) (h0 : M.HasZeroBidFloor)
    (hpay : ∀ b : ι → ℝ, 0 ≤ b → 0 ≤ ∑ i, M.payment b i) {v : ι → ℝ} (hv : 0 ≤ v)
    {x : ι → ℝ} (hx : x ∈ X) {b : ι → ℝ≥0} (hb : (M.toCostGame v).IsPureNash b) :
    lam / max 1 μ * socialWelfare v x ≤ M.welfare v (fun j => (b j : ℝ)) := by
  simpa only [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index, zero_mul,
    one_mul] using hM.welfare_ge h0 hpay hv hx hb.isCoarseCorrelatedEquilibrium

end CompleteInfo

section Bayesian

variable [Fintype ι] [DecidableEq ι] {M : Mechanism ι}

private theorem integral_utility_update_eq (M : Mechanism ι) {ν : ι → Measure ℝ} {β : ι → ℝ → ℝ}
    {i : ι} {z : ℝ}
    (ha : Integrable (fun w => M.allocation (update (fun j => β j (w j)) i z) i) (Measure.pi ν))
    (hp : Integrable (fun w => M.payment (update (fun j => β j (w j)) i z) i) (Measure.pi ν))
    (c : ℝ) :
    (∫ w, M.utility i c (update (fun j => β j (w j)) i z) ∂Measure.pi ν) =
      c * M.interimAllocation ν β i z - M.interimPayment ν β i z := by
  simp only [utility, interimAllocation, interimPayment]
  rw [integral_sub (ha.const_mul c) hp, integral_const_mul]

private noncomputable def interimSliceUtil (M : Mechanism ι) (ν : ι → Measure ℝ) (β : ι → ℝ → ℝ)
    (i : ι) (t : ℝ) : ℝ :=
  ∫ w, M.utility i (update w i t i) (fun j => β j (update w i t j)) ∂Measure.pi ν

private theorem interimSliceUtil_comp_integrable (M : Mechanism ι) {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {β : ι → ℝ → ℝ} {i : ι}
    (hu : Integrable (fun v => M.utility i (v i) (fun j => β j (v j))) (Measure.pi ν)) :
    Integrable (fun v : ι → ℝ => M.interimSliceUtil ν β i (v i)) (Measure.pi ν) :=
  integrable_comp_eval
    ((measurePreserving_update ν i).integrable_comp_of_integrable hu).integral_prod_right

private theorem integral_interimSliceUtil_eq (M : Mechanism ι) {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {β : ι → ℝ → ℝ} {i : ι}
    (hu : Integrable (fun v => M.utility i (v i) (fun j => β j (v j))) (Measure.pi ν)) :
    (∫ v, M.interimSliceUtil ν β i (v i) ∂Measure.pi ν) =
      ∫ v, M.utility i (v i) (fun j => β j (v j)) ∂Measure.pi ν := by
  rw [integral_apply_eval_eq_integral_integral ν (Φ := fun _ t => M.interimSliceUtil ν β i t)
      (fun _ _ => rfl) (M.interimSliceUtil_comp_integrable hu),
    integral_const, probReal_univ, one_smul]
  exact integral_integral_update_swap ν hu i

private theorem interimSliceUtil_eq_interim (M : Mechanism ι) {ν : ι → Measure ℝ} {β : ι → ℝ → ℝ}
    {i : ι} {t : ℝ}
    (ha : Integrable (fun w => M.allocation (update (fun j => β j (w j)) i (β i t)) i)
      (Measure.pi ν))
    (hp : Integrable (fun w => M.payment (update (fun j => β j (w j)) i (β i t)) i)
      (Measure.pi ν)) :
    M.interimSliceUtil ν β i t =
      t * M.interimAllocation ν β i (β i t) - M.interimPayment ν β i (β i t) := by
  have hupd (w : ι → ℝ) :
      M.utility i (update w i t i) (fun j => β j (update w i t j)) =
        M.utility i t (update (fun j => β j (w j)) i (β i t)) := by
    rw [update_self, funext (apply_update β w i t)]
  simp only [interimSliceUtil, hupd]
  exact M.integral_utility_update_eq ha hp t

private theorem interimSliceUtil_nonneg (M : Mechanism ι) (h0 : M.HasZeroBidFloor)
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {h : ι → ℝ}
    (hsupp : ∀ i, ∀ᵐ t ∂ν i, t ∈ Set.Icc 0 (h i)) {β : ι → ℝ → ℝ} (hβ : M.InterimOptimal ν h β)
    (halloc_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => M.allocation (update (fun j => β j (w j)) i z) i) (Measure.pi ν))
    (hpay_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => M.payment (update (fun j => β j (w j)) i z) i) (Measure.pi ν))
    {i : ι} {t : ℝ} (ht : t ∈ Set.Icc 0 (h i)) :
    0 ≤ M.interimSliceUtil ν β i t := by
  rw [M.interimSliceUtil_eq_interim (halloc_dev i _ (hβ.nonneg ht)) (hpay_dev i _ (hβ.nonneg ht))]
  have h0_nn : 0 ≤ ∫ w, M.utility i t (update (fun j => β j (w j)) i 0) ∂Measure.pi ν :=
    integral_nonneg_of_ae <| (ae_mem_Icc_pi hsupp).mono fun _ hw =>
      h0.utility_zero_nonneg (fun j => hβ.nonneg (hw j)) ht.1
  linarith [(hβ i t ht).2 0 le_rfl,
    M.integral_utility_update_eq (halloc_dev i 0 le_rfl) (hpay_dev i 0 le_rfl) t]

private theorem integral_sum_utility_ge_of_ae_slice (M : Mechanism ι) {ν : ι → Measure ℝ}
    [∀ i, IsProbabilityMeasure (ν i)] {β : ι → ℝ → ℝ}
    (hutil_eq : ∀ i, Integrable (fun v => M.utility i (v i) (fun j => β j (v j))) (Measure.pi ν))
    {x : (ι → ℝ) → ι → ℝ} (hx_int : Integrable (fun v => socialWelfare v (x v)) (Measure.pi ν))
    {c C : ℝ}
    (hpt : ∀ᵐ v ∂Measure.pi ν,
      c * socialWelfare v (x v) - C ≤ ∑ i, M.interimSliceUtil ν β i (v i)) :
    c * (∫ v, socialWelfare v (x v) ∂Measure.pi ν) - C ≤
      ∫ v, ∑ i, M.utility i (v i) (fun j => β j (v j)) ∂Measure.pi ν := by
  have hmain := integral_mono_ae ((hx_int.const_mul c).sub (integrable_const C))
    (integrable_finsetSum _ fun i _ => M.interimSliceUtil_comp_integrable (hutil_eq i)) hpt
  dsimp only [Pi.sub_apply] at hmain
  rwa [integral_sub (hx_int.const_mul c) (integrable_const C), integral_const_mul,
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun i _ => M.interimSliceUtil_comp_integrable (hutil_eq i),
    sum_congr rfl fun i _ => M.integral_interimSliceUtil_eq (hutil_eq i),
    ← integral_finsetSum _ fun i _ => hutil_eq i] at hmain

omit [DecidableEq ι] in
private theorem integral_welfare_eq_add_payment (M : Mechanism ι) {ν : ι → Measure ℝ}
    {β : ι → ℝ → ℝ}
    (hu : ∀ i, Integrable (fun v => M.utility i (v i) (fun j => β j (v j))) (Measure.pi ν))
    (hp : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi ν)) :
    (∫ v, M.welfare v (fun j => β j (v j)) ∂Measure.pi ν) =
      (∫ v, ∑ i, M.utility i (v i) (fun j => β j (v j)) ∂Measure.pi ν) +
        ∫ v, ∑ i, M.payment (fun j => β j (v j)) i ∂Measure.pi ν := by
  simp_rw [← M.sum_utility_add_sum_payment]
  exact integral_add (integrable_finsetSum _ fun i _ => hu i)
    (integrable_finsetSum _ fun i _ => hp i)

/-- **Bayesian price of anarchy for smooth mechanisms** ([SyrgkanisTardos2013]): if `M` is
`(λ, μ)`-smooth, satisfies `HasZeroBidFloor`, and collects nonnegative total payments on
nonnegative bids, then for any independent probability measures `ν i` supported on `[0, h i]` and
any Bayes–Nash equilibrium `β` (`M.InterimOptimal ν h β`), every integrable benchmark allocation
rule
`x : (ι → ℝ) → ι → ℝ` with `x v ∈ X` on `∏ i, [0, h i]` achieves expected equilibrium welfare at
least `λ / max 1 μ * ∫ v, socialWelfare v (x v) ∂Measure.pi ν`. -/
theorem IsSmoothMechanism.integral_welfare_ge_of_interimOptimal {X : Set (ι → ℝ)} {lam μ : ℝ}
    (hM : M.IsSmoothMechanism X lam μ) (h0 : M.HasZeroBidFloor)
    (hpay : ∀ b : ι → ℝ, 0 ≤ b → 0 ≤ ∑ i, M.payment b i)
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {h : ι → ℝ}
    (hsupp : ∀ i, ∀ᵐ t ∂ν i, t ∈ Set.Icc 0 (h i))
    {β : ι → ℝ → ℝ} (hβ : M.InterimOptimal ν h β)
    (halloc_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => M.allocation (update (fun j => β j (w j)) i z) i) (Measure.pi ν))
    (hpay_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => M.payment (update (fun j => β j (w j)) i z) i) (Measure.pi ν))
    (hutil_eq : ∀ i, Integrable (fun v => M.utility i (v i) (fun j => β j (v j))) (Measure.pi ν))
    (hpay_eq : ∀ i, Integrable (fun v => M.payment (fun j => β j (v j)) i) (Measure.pi ν))
    {x : (ι → ℝ) → ι → ℝ} (hx_mem : ∀ v, (∀ i, v i ∈ Set.Icc 0 (h i)) → x v ∈ X)
    (hx_int : Integrable (fun v => socialWelfare v (x v)) (Measure.pi ν)) :
    lam / max 1 μ * ∫ v, socialWelfare v (x v) ∂Measure.pi ν ≤
      ∫ v, M.welfare v (fun j => β j (v j)) ∂Measure.pi ν := by
  have hbox := ae_mem_Icc_pi hsupp
  have hpay_sum_int : Integrable (fun w => ∑ i, M.payment (fun j => β j (w j)) i) (Measure.pi ν) :=
    integrable_finsetSum _ fun i _ => hpay_eq i
  have hpay_nonneg : 0 ≤ ∫ w, ∑ i, M.payment (fun j => β j (w j)) i ∂Measure.pi ν :=
    integral_nonneg_of_ae <| hbox.mono fun _ hw => hpay _ fun j => hβ.nonneg (hw j)
  set P := ∫ w, ∑ i, M.payment (fun j => β j (w j)) i ∂Measure.pi ν
  have hpt : ∀ᵐ v ∂Measure.pi ν,
      lam * socialWelfare v (x v) - μ * P ≤ ∑ i, M.interimSliceUtil ν β i (v i) := by
    filter_upwards [hbox] with v hv
    obtain ⟨D, hD⟩ := hM v (fun i => (hv i).1) (x v) (hx_mem v hv)
    have hdev_int (i : ι) (z : ℝ≥0) :
        Integrable (fun w => (D i).weights z *
          M.utility i (v i) (update (fun j => β j (w j)) i (z : ℝ))) (Measure.pi ν) :=
      (((halloc_dev i z z.coe_nonneg).const_mul (v i)).sub
        (hpay_dev i z z.coe_nonneg)).const_mul _
    have hR_int (i : ι) : Integrable (fun w => (D i).weights.sum fun z wt =>
        wt * M.utility i (v i) (update (fun j => β j (w j)) i (z : ℝ))) (Measure.pi ν) :=
      integrable_finsetSum _ fun z _ => hdev_int i z
    have hint_le := integral_mono_ae ((integrable_const _).sub (hpay_sum_int.const_mul μ))
      (integrable_finsetSum _ fun i _ => hR_int i) <|
        hbox.mono fun _ hw => hD _ fun j => hβ.nonneg (hw j)
    dsimp only [Pi.sub_apply] at hint_le
    rw [integral_sub (integrable_const _) (hpay_sum_int.const_mul μ), integral_const,
      probReal_univ, one_smul, integral_const_mul,
      integral_finsetSum _ fun i _ => hR_int i] at hint_le
    refine hint_le.trans (sum_le_sum fun i _ => ?_)
    rw [M.interimSliceUtil_eq_interim (halloc_dev i _ (hβ.nonneg (hv i)))
      (hpay_dev i _ (hβ.nonneg (hv i)))]
    simp only [Finsupp.sum]
    rw [integral_finsetSum _ fun z _ => hdev_int i z]
    calc ∑ z ∈ (D i).weights.support,
            ∫ w, (D i).weights z * M.utility i (v i) (update (fun j => β j (w j)) i (z : ℝ))
              ∂Measure.pi ν
        ≤ ∑ z ∈ (D i).weights.support, (D i).weights z *
            (v i * M.interimAllocation ν β i (β i (v i)) - M.interimPayment ν β i (β i (v i))) :=
          sum_le_sum fun z _ => by
            rw [integral_const_mul, M.integral_utility_update_eq
              (halloc_dev i z z.coe_nonneg) (hpay_dev i z z.coe_nonneg) (v i)]
            exact mul_le_mul_of_nonneg_left ((hβ i (v i) (hv i)).2 z z.coe_nonneg)
              (Convexity.StdSimplex.weights_nonneg z)
      _ = _ := by
          rw [← sum_mul]
          exact (congrArg (· * _) (D i).total).trans (one_mul _)
  have hir_tot : 0 ≤ ∫ v, ∑ i, M.utility i (v i) (fun j => β j (v j)) ∂Measure.pi ν := by
    rw [integral_finsetSum _ fun i _ => hutil_eq i]
    exact sum_nonneg fun i _ => by
      rw [← M.integral_interimSliceUtil_eq (hutil_eq i)]
      exact integral_nonneg_of_ae <| hbox.mono fun v hv =>
        M.interimSliceUtil_nonneg h0 hsupp hβ halloc_dev hpay_dev (hv i)
  exact div_max_one_mul_le (M.integral_sum_utility_ge_of_ae_slice hutil_eq hx_int hpt)
    hir_tot hpay_nonneg (M.integral_welfare_eq_add_payment hutil_eq hpay_eq)

end Bayesian

end Mechanism

private theorem vickrey_allocation_nonneg {ι : Type*} [LinearOrder ι] (b : ι → ℝ) (i : ι) :
    0 ≤ Vickrey.allocation b i := by
  rcases Vickrey.allocation_binary b i with h | h <;> simp [h]

/-! ### First-price auction: `(1 - 1 / e, 1)`-smoothness and unconditional PoA -/

namespace FirstPrice

section Smoothness

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

omit [Fintype ι] in
theorem hasZeroBidFloor : (FirstPrice.mechanism (ι := ι)).HasZeroBidFloor :=
  fun i b _ => ⟨vickrey_allocation_nonneg (update b i 0) i, by simp [FirstPrice.mechanism]⟩

theorem sum_payment_nonneg {b : ι → ℝ} (hb : 0 ≤ b) :
    0 ≤ ∑ i, FirstPrice.mechanism.payment b i :=
  sum_nonneg fun i _ => mul_nonneg (hb i) (vickrey_allocation_nonneg b i)

private theorem sum_mul_allocation_eq_of_wins {b f : ι → ℝ} {w : ι} (hw : Vickrey.Wins b w) :
    ∑ j, f j * Vickrey.allocation b j = f w := by
  rw [sum_eq_single w (fun j _ hj => by
      rw [Vickrey.allocation_eq_zero_iff.2 fun h => hj (h.unique hw), mul_zero])
    (fun h => absurd (Finset.mem_univ w) h), Vickrey.allocation_eq_one_iff.2 hw, mul_one]

theorem highestOtherBid_le_sum_payment {b : ι → ℝ} (hb : 0 ≤ b) (i : ι) :
    Vickrey.highestOtherBid b i ≤ ∑ j, FirstPrice.mechanism.payment b j := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := Vickrey.exists_wins b
  dsimp only [FirstPrice.mechanism]
  rw [sum_mul_allocation_eq_of_wins hw]
  exact Vickrey.highestOtherBid_le_iff.2 ⟨hb w, fun j _ =>
    (eq_or_ne j w).elim (· ▸ le_rfl) fun hjw => (hw j hjw).1⟩

omit [Fintype ι] in
theorem utility_nonneg_of_le (b : ι → ℝ) (i : ι) {v z : ℝ} (hzv : z ≤ v) :
    0 ≤ FirstPrice.mechanism.utility i v (update b i z) := by
  simp only [Mechanism.utility, FirstPrice.mechanism, update_self]
  rcases Vickrey.allocation_binary (update b i z) i with h | h <;> simp [h, hzv]

theorem utility_eq_sub_of_highestOtherBid_lt (b : ι → ℝ) (i : ι) (v : ℝ) {z : ℝ}
    (hlt : Vickrey.highestOtherBid b i < z) :
    FirstPrice.mechanism.utility i v (update b i z) = v - z := by
  simp only [Mechanism.utility, FirstPrice.mechanism, update_self,
    Vickrey.allocation_eq_one_iff.2 (Vickrey.wins_update_of_lt hlt), mul_one]

/-- Draw a uniform index from `Fin K` and return its image under `f`. Repeated images receive
the sum of the masses of their indices. -/
private noncomputable def uniformSimplex {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ≥0) :
    Convexity.StdSimplex ℝ ℝ≥0 :=
  letI : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  Convexity.StdSimplex.map f (Convexity.StdSimplex.barycenter (K := ℝ))

private theorem uniformSimplex_sum {K : ℕ} (hK : 1 ≤ K) (f : Fin K → ℝ≥0) (g : ℝ≥0 → ℝ) :
    (uniformSimplex hK f).weights.sum (fun z w => w * g z) =
      ∑ k : Fin K, 1 / (K : ℝ) * g (f k) := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  simp [uniformSimplex, Finsupp.sum_mapDomain_index, add_mul, Finsupp.sum_fintype,
    Convexity.StdSimplex.weights_barycenter_apply]

omit [LinearOrder ι] in
theorem singleItemFeasible_cases {x : ι → ℝ}
    (hx : x ∈ Vickrey.singleItemFeasible (ι := ι)) :
    (∀ i, x i = 0) ∨ ∃ i, x i = 1 ∧ ∀ j, j ≠ i → x j = 0 := by
  classical
  refine (em (∀ i, x i = 0)).imp_right fun hall => ?_
  obtain ⟨i, hi0⟩ := not_forall.1 hall
  have hi1 : x i = 1 := (hx.1 i).resolve_left hi0
  refine ⟨i, hi1, fun j hj => by_contra fun hj0 => ?_⟩
  have hge2 :=
    sum_le_sum_of_subset_of_nonneg (f := x) (subset_univ ({i, j} : Finset ι)) fun k _ _ =>
    by rcases hx.1 k with h | h <;> simp [h]
  rw [sum_pair hj.symm, hi1, (hx.1 j).resolve_left hj0] at hge2
  linarith [hx.2]

private theorem isSmoothMechanism_of_winner {lam : ℝ}
    (hwin_dev : ∀ (v : ι → ℝ), 0 ≤ v → ∀ i₀ : ι, ∃ D₀ : Convexity.StdSimplex ℝ ℝ≥0,
      ∀ b : ι → ℝ, 0 ≤ b →
        lam * v i₀ - ∑ j, FirstPrice.mechanism.payment b j ≤
          D₀.weights.sum (fun z w =>
            w * FirstPrice.mechanism.utility i₀ (v i₀) (update b i₀ (z : ℝ)))) :
    (FirstPrice.mechanism (ι := ι)).IsSmoothMechanism Vickrey.singleItemFeasible lam 1 := by
  classical
  intro v hv x hx
  have hu0 (b : ι → ℝ) (j : ι) :
      0 ≤ (Convexity.StdSimplex.single (0 : ℝ≥0)).weights.sum fun z w =>
        w * FirstPrice.mechanism.utility j (v j) (update b j (z : ℝ)) := by
    simpa only [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index, zero_mul, one_mul,
      NNReal.coe_zero] using utility_nonneg_of_le b j (show 0 ≤ v j from hv j)
  rcases singleItemFeasible_cases hx with hall0 | ⟨i₀, hi₀, hj0⟩
  · refine ⟨fun _ => Convexity.StdSimplex.single 0, fun b hb => ?_⟩
    have hsw : socialWelfare v x = 0 := sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hall0 i)
    rw [hsw, mul_zero, one_mul]
    linarith [sum_payment_nonneg hb, sum_nonneg fun i (_ : i ∈ univ) => hu0 b i]
  · obtain ⟨D₀, hD₀⟩ := hwin_dev v hv i₀
    refine ⟨fun i => if i = i₀ then D₀ else Convexity.StdSimplex.single 0, fun b hb => ?_⟩
    rw [socialWelfare_eq_of_eq_one v x hi₀ hj0, one_mul]
    conv_rhs => rw [← add_sum_erase _ _ (Finset.mem_univ i₀)]
    have htail : 0 ≤ ∑ j ∈ univ.erase i₀,
        (if j = i₀ then D₀ else Convexity.StdSimplex.single 0).weights.sum
          (fun z w => w * FirstPrice.mechanism.utility j (v j) (update b j (z : ℝ))) :=
      sum_nonneg fun j hj => by simpa only [ne_of_mem_erase hj, ↓reduceIte] using hu0 b j
    simp only [↓reduceIte]
    linarith [hD₀ b hb]

/-- **Deterministic `(1 / 2, 1)`-smoothness of the first-price auction**: shading by `1 / 2` on the
benchmark winner gives total deviation utility at least
`1 / 2 * socialWelfare v x - ∑ i, payment b i`. -/
theorem isSmoothMechanism_half :
    (FirstPrice.mechanism (ι := ι)).IsSmoothMechanism Vickrey.singleItemFeasible (1 / 2) 1 := by
  refine isSmoothMechanism_of_winner fun v hv i₀ => ?_
  let mid : ℝ≥0 := ⟨v i₀ / 2, div_nonneg (hv i₀) zero_le_two⟩
  refine ⟨Convexity.StdSimplex.single mid, fun b hb => ?_⟩
  simp only [Convexity.StdSimplex.weights_single, Finsupp.sum_single_index, zero_mul, one_mul]
  change 1 / 2 * v i₀ - ∑ j, FirstPrice.mechanism.payment b j ≤
    FirstPrice.mechanism.utility i₀ (v i₀) (update b i₀ (v i₀ / 2))
  have hB := highestOtherBid_le_sum_payment hb i₀
  by_cases hlt : Vickrey.highestOtherBid b i₀ < v i₀ / 2
  · linarith [utility_eq_sub_of_highestOtherBid_lt b i₀ (v i₀) hlt, sum_payment_nonneg hb]
  · linarith [not_lt.1 hlt, utility_nonneg_of_le b i₀ (div_le_self (hv i₀) one_le_two)]

/-- **Uniform `K`-grid `(exp (-1 / K) * (1 - exp (-1)), 1)`-smoothness of the first-price auction**
(finitely supported discretization of the geometric-shading distribution of
[SyrgkanisTardos2013]). -/
theorem isSmoothMechanism_grid {K : ℕ} (hK : 1 ≤ K) :
    (FirstPrice.mechanism (ι := ι)).IsSmoothMechanism Vickrey.singleItemFeasible
      (Real.exp (-1 / (K : ℝ)) * (1 - Real.exp (-1))) 1 := by
  set q : ℝ := Real.exp (-1 / (K : ℝ))
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.2 (by omega)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos neg_one_lt_zero hK_pos)
  have hqK : q ^ K = Real.exp (-1) := by
    rw [← Real.exp_natCast_mul]
    exact congrArg Real.exp (by field_simp)
  have h1q_le : 1 - q ≤ 1 / (K : ℝ) := by
    linarith [Real.add_one_le_exp (-1 / (K : ℝ)), neg_div (K : ℝ) 1]
  refine isSmoothMechanism_of_winner fun v hv i₀ => ?_
  let grid (k : Fin K) : ℝ≥0 :=
    ⟨v i₀ * (1 - q ^ (k.val + 1)),
      mul_nonneg (hv i₀) (sub_nonneg.2 (pow_le_one₀ hq_pos.le hq_lt1.le))⟩
  have hgrid (k : Fin K) : (grid k : ℝ) = v i₀ * (1 - q ^ (k.val + 1)) := rfl
  refine ⟨uniformSimplex hK grid, fun b hb => ?_⟩
  rw [uniformSimplex_sum]
  set B := Vickrey.highestOtherBid b i₀
  have hB_nn : 0 ≤ B := Vickrey.highestOtherBid_nonneg b i₀
  have hB_le_pay : B ≤ ∑ j, FirstPrice.mechanism.payment b j := highestOtherBid_le_sum_payment hb i₀
  let F (m : ℕ) : ℝ := max (v i₀ * (1 - q ^ m) - B) 0
  have hstep (k : Fin K) :
      q * (F (k.val + 1) - F k.val) ≤
        1 / (K : ℝ) * FirstPrice.mechanism.utility i₀ (v i₀) (update b i₀ (grid k : ℝ)) := by
    by_cases hBk : B < (grid k : ℝ)
    · rw [utility_eq_sub_of_highestOtherBid_lt b i₀ (v i₀) hBk, hgrid]
      have hF1 : F (k.val + 1) = v i₀ * (1 - q ^ (k.val + 1)) - B :=
        max_eq_left (sub_nonneg.2 hBk.le)
      have hFk : v i₀ * (1 - q ^ k.val) - B ≤ F k.val := le_max_left _ _
      have hdiff : q * (F (k.val + 1) - F k.val) ≤ (1 - q) * (v i₀ * q ^ (k.val + 1)) := by
        have hsub : F (k.val + 1) - F k.val ≤ v i₀ * (q ^ k.val - q ^ (k.val + 1)) := by linarith
        calc q * (F (k.val + 1) - F k.val)
            ≤ q * (v i₀ * (q ^ k.val - q ^ (k.val + 1))) := mul_le_mul_of_nonneg_left hsub hq_pos.le
          _ = (1 - q) * (v i₀ * q ^ (k.val + 1)) := by
              rw [pow_succ]
              ring
      have hpow : (1 - q) * (v i₀ * q ^ (k.val + 1)) ≤ 1 / (K : ℝ) * (v i₀ * q ^ (k.val + 1)) :=
        mul_le_mul_of_nonneg_right h1q_le (mul_nonneg (hv i₀) (by positivity))
      linarith
    · have hle : v i₀ * (1 - q ^ (k.val + 1)) ≤ B := not_lt.1 hBk
      have hle' : v i₀ * (1 - q ^ k.val) ≤ B :=
        (mul_le_mul_of_nonneg_left (sub_le_sub_left
          (pow_le_pow_of_le_one hq_pos.le hq_lt1.le (Nat.le_succ k.val)) 1) (hv i₀)).trans hle
      have hF1 : F (k.val + 1) = 0 := max_eq_right (by linarith)
      have hFk : F k.val = 0 := max_eq_right (by linarith)
      rw [hF1, hFk, sub_self, mul_zero]
      exact mul_nonneg (by positivity) (utility_nonneg_of_le b i₀
        (mul_le_of_le_one_right (hv i₀) (by linarith [pow_nonneg hq_pos.le (k.val + 1)])))
  have hsum : q * (v i₀ * (1 - q ^ K) - B) ≤
      ∑ k : Fin K, 1 / (K : ℝ) *
        FirstPrice.mechanism.utility i₀ (v i₀) (update b i₀ (grid k : ℝ)) := by
    have hF0 : F 0 = 0 := by simp [F, hB_nn]
    calc q * (v i₀ * (1 - q ^ K) - B)
        ≤ q * (F K - F 0) :=
          mul_le_mul_of_nonneg_left ((le_max_left _ _).trans_eq (by rw [hF0, sub_zero])) hq_pos.le
      _ = ∑ k : Fin K, q * (F (k.val + 1) - F k.val) := by
          rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun m => F (m + 1) - F m), Finset.sum_range_sub]
      _ ≤ _ := sum_le_sum fun k _ => hstep k
  rw [hqK] at hsum
  nlinarith [hq_lt1.le]

private theorem le_of_forall_exp_neg_inv_mul_le {A W : ℝ} (hW : 0 ≤ W)
    (hK : ∀ K : ℕ, 1 ≤ K → Real.exp (-1 / (K : ℝ)) * W ≤ A) : W ≤ A := by
  by_contra! hlt
  have hW_pos : 0 < W := hW.lt_of_ne' fun h0 => by
    simpa [h0] using (hK 1 le_rfl).trans_lt hlt
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (W / (W - A))
  have hKR : (0 : ℝ) < K := (div_pos hW_pos (sub_pos.2 hlt)).trans hK_gt
  have hexp_ge : 1 - 1 / (K : ℝ) ≤ Real.exp (-1 / (K : ℝ)) := by
    rw [neg_div]
    linarith [Real.add_one_le_exp (-(1 / (K : ℝ)))]
  have hstep1 := (mul_le_mul_of_nonneg_right hexp_ge hW).trans (hK K (Nat.cast_pos.1 hKR))
  have hstep2 : W - A ≤ W / (K : ℝ) := by
    linarith [show (1 - 1 / (K : ℝ)) * W = W - W / (K : ℝ) by ring]
  linarith [(le_div_iff₀ hKR).1 hstep2, (div_lt_iff₀ (sub_pos.2 hlt)).1 hK_gt]

omit [LinearOrder ι] in
private theorem socialWelfare_nonneg_of_singleItemFeasible {v x : ι → ℝ} (hv : 0 ≤ v)
    (hx : x ∈ Vickrey.singleItemFeasible (ι := ι)) : 0 ≤ socialWelfare v x :=
  sum_nonneg fun i _ => mul_nonneg (hv i) (by rcases hx.1 i with h | h <;> simp [h])

/-- **Unconditional `1 - 1 / e` robust price of anarchy of the first-price auction**
([SyrgkanisTardos2013]): for every nonnegative valuation profile `v`, every feasible single-item
allocation `x ∈ singleItemFeasible`, and every coarse correlated equilibrium `σ` of
`mechanism.toCostGame v` (without any no-overbidding assumption),
`(1 - exp (-1)) * socialWelfare v x ≤ E_{b ∼ σ}[mechanism.welfare v b]`. -/
theorem welfare_ge_one_sub_exp_neg_one {v : ι → ℝ} (hv : 0 ≤ v)
    {x : ι → ℝ} (hx : x ∈ Vickrey.singleItemFeasible) {σ : Convexity.StdSimplex ℝ (ι → ℝ≥0)}
    (hσ : (FirstPrice.mechanism.toCostGame v).IsCoarseCorrelatedEquilibrium σ) :
    (1 - Real.exp (-1)) * socialWelfare v x ≤
      σ.weights.sum (fun b w => w * FirstPrice.mechanism.welfare v (fun j => (b j : ℝ))) := by
  classical
  have hW_nonneg : 0 ≤ (1 - Real.exp (-1)) * socialWelfare v x :=
    mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num)))
      (socialWelfare_nonneg_of_singleItemFeasible hv hx)
  refine le_of_forall_exp_neg_inv_mul_le hW_nonneg fun K hK => ?_
  simpa only [max_self, div_one, mul_assoc] using (isSmoothMechanism_grid (ι := ι) hK).welfare_ge
    hasZeroBidFloor (fun _ hb => sum_payment_nonneg hb) hv hx hσ

/-- **Unconditional `1 - 1 / e` Bayesian price of anarchy of the first-price auction**
([SyrgkanisTardos2013]): for arbitrary independent valuation distributions `ν i` on `[0, h i]` and
any Bayes–Nash equilibrium `β` of `FirstPrice.mechanism`, expected equilibrium welfare is at least
`1 - exp (-1)` times the expected welfare of any integrable benchmark rule `x` valued in
`singleItemFeasible`. -/
theorem integral_welfare_ge_one_sub_exp_neg_one
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {h : ι → ℝ}
    (hsupp : ∀ i, ∀ᵐ t ∂ν i, t ∈ Set.Icc 0 (h i))
    {β : ι → ℝ → ℝ} (hβ : FirstPrice.mechanism.InterimOptimal ν h β)
    (halloc_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => FirstPrice.mechanism.allocation (update (fun j => β j (w j)) i z) i)
        (Measure.pi ν))
    (hpay_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => FirstPrice.mechanism.payment (update (fun j => β j (w j)) i z) i)
        (Measure.pi ν))
    (hutil_eq : ∀ i,
      Integrable (fun v => FirstPrice.mechanism.utility i (v i) (fun j => β j (v j)))
        (Measure.pi ν))
    (hpay_eq : ∀ i,
      Integrable (fun v => FirstPrice.mechanism.payment (fun j => β j (v j)) i) (Measure.pi ν))
    {x : (ι → ℝ) → ι → ℝ}
    (hx_mem : ∀ v, (∀ i, v i ∈ Set.Icc 0 (h i)) → x v ∈ Vickrey.singleItemFeasible)
    (hx_int : Integrable (fun v => socialWelfare v (x v)) (Measure.pi ν)) :
    (1 - Real.exp (-1)) * ∫ v, socialWelfare v (x v) ∂Measure.pi ν ≤
      ∫ v, FirstPrice.mechanism.welfare v (fun j => β j (v j)) ∂Measure.pi ν := by
  classical
  have hint_nonneg : 0 ≤ ∫ v, socialWelfare v (x v) ∂Measure.pi ν :=
    integral_nonneg_of_ae <| (ae_mem_Icc_pi hsupp).mono fun v hv =>
      socialWelfare_nonneg_of_singleItemFeasible (fun i => (hv i).1) (hx_mem v hv)
  refine le_of_forall_exp_neg_inv_mul_le
    (mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 (by norm_num))) hint_nonneg) fun K hK => ?_
  simpa only [max_self, div_one, mul_assoc] using
    (isSmoothMechanism_grid (ι := ι) hK).integral_welfare_ge_of_interimOptimal
      hasZeroBidFloor (fun _ hb => sum_payment_nonneg hb) hsupp hβ halloc_dev hpay_dev
      hutil_eq hpay_eq hx_mem hx_int

end Smoothness

end FirstPrice

/-! ### Second-price (Vickrey) auction: `1 / 2` PoA under no-overbidding and necessity witness -/

namespace Vickrey

section Smoothness

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- **Truthful deviation lower bound in the second-price auction**: for every bidder `i`, valuation
`v`, and bid profile `b`, bidding `v` guarantees utility at least `v - highestOtherBid b i`. -/
theorem utility_truthful_ge (b : ι → ℝ) (i : ι) (v : ℝ) :
    v - highestOtherBid b i ≤ Vickrey.mechanism.utility i v (update b i v) := by
  by_cases hwin : Wins (update b i v) i
  · simp only [Mechanism.utility, Vickrey.mechanism, allocation_eq_one_iff.2 hwin, mul_one,
      highestOtherBid_update, le_refl]
  · have hob : v ≤ highestOtherBid b i := not_lt.1 fun hlt => hwin (wins_update_of_lt hlt)
    simp only [Mechanism.utility, Vickrey.mechanism, allocation_eq_zero_iff.2 hwin, mul_zero,
      sub_self]
    linarith

private theorem sub_welfare_le_utility_truthful {v b : ι → ℝ} (hv : 0 ≤ v)
    (hnob : ∀ j, b j ≤ v j) (i : ι) (t : ℝ) :
    t - Vickrey.mechanism.welfare v b ≤ Vickrey.mechanism.utility i t (update b i t) := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨w, hw⟩ := exists_wins b
  have hle : highestOtherBid b i ≤ Vickrey.mechanism.welfare v b := by
    rw [show Vickrey.mechanism.welfare v b = v w from FirstPrice.sum_mul_allocation_eq_of_wins hw]
    exact highestOtherBid_le_iff.2 ⟨hv w, fun j _ =>
      (eq_or_ne j w).elim (fun h => (hnob j).trans_eq (congrArg v h))
        fun hjw => (hw j hjw).1.trans (hnob w)⟩
  linarith [utility_truthful_ge b i t]

private theorem vickrey_hasZeroBidFloor : (Vickrey.mechanism (ι := ι)).HasZeroBidFloor :=
  fun i b hb => ⟨vickrey_allocation_nonneg _ i, (mechanism_isNormalized i b hb).le⟩

private theorem sum_payment_nonneg_vickrey (b : ι → ℝ) :
    0 ≤ ∑ i, Vickrey.mechanism.payment b i :=
  sum_nonneg fun i _ => mul_nonneg (highestOtherBid_nonneg b i) (vickrey_allocation_nonneg b i)

/-- **`1 / 2` robust price of anarchy of the second-price auction under no-overbidding**
([ChristodoulouKovacsSchapira2008]): for every coarse correlated equilibrium `σ` of
`Vickrey.mechanism.toCostGame v` (`0 ≤ v`) supported on bid profiles satisfying `b j ≤ v j`,
`1 / 2 * socialWelfare v x ≤ E_{b ∼ σ}[mechanism.welfare v b]` for all `x ∈ singleItemFeasible`. -/
theorem welfare_ge_half_of_noOverbidding {v : ι → ℝ} (hv : 0 ≤ v) {x : ι → ℝ}
    (hx : x ∈ singleItemFeasible) {σ : Convexity.StdSimplex ℝ (ι → ℝ≥0)}
    (hσ : (Vickrey.mechanism.toCostGame v).IsCoarseCorrelatedEquilibrium σ)
    (hnob : ∀ b ∈ σ.weights.support, ∀ j, (b j : ℝ) ≤ v j) :
    1 / 2 * socialWelfare v x ≤
      σ.weights.sum (fun b w => w * Vickrey.mechanism.welfare v (fun j => (b j : ℝ))) := by
  classical
  rcases FirstPrice.singleItemFeasible_cases hx with hall0 | ⟨i₀, hi₀, hj0⟩
  · have hsw : socialWelfare v x = 0 := sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hall0 i)
    simp only [hsw, mul_zero, Finsupp.sum]
    exact sum_nonneg fun b _ => mul_nonneg (Convexity.StdSimplex.weights_nonneg b)
      (sum_nonneg fun i _ => mul_nonneg (hv i) (vickrey_allocation_nonneg _ i))
  · have hpt : σ.weights.sum (fun b w =>
          w * (v i₀ - Vickrey.mechanism.welfare v (fun j => (b j : ℝ)))) ≤
        σ.weights.sum (fun b w =>
          w * Vickrey.mechanism.utility i₀ (v i₀) (fun j => (b j : ℝ))) :=
      (sum_le_sum fun b hb => mul_le_mul_of_nonneg_left
        (sub_welfare_le_utility_truthful hv (hnob b hb) i₀ (v i₀))
        (Convexity.StdSimplex.weights_nonneg b)).trans
          (Mechanism.expected_utility_ge_of_cce hσ i₀ ⟨v i₀, hv i₀⟩)
    simp only [Finsupp.sum, mul_sub, sum_sub_distrib, ← sum_mul] at hpt
    rw [show ∑ b ∈ σ.weights.support, σ.weights b = 1 from σ.total, one_mul] at hpt
    have hi₀_le := single_le_sum
      (fun j _ => Mechanism.cce_utility_nonneg vickrey_hasZeroBidFloor hv hσ j) (Finset.mem_univ i₀)
    have hpay0 : 0 ≤ σ.weights.sum fun b w =>
        w * ∑ j, Vickrey.mechanism.payment (fun k => (b k : ℝ)) j :=
      sum_nonneg fun b _ => mul_nonneg (Convexity.StdSimplex.weights_nonneg b)
        (sum_payment_nonneg_vickrey _)
    have hwel := Vickrey.mechanism.expected_welfare_eq_sum_utility_add_payment v σ
    change v i₀ - σ.weights.sum (fun b w => w * Vickrey.mechanism.welfare v (fun j => (b j : ℝ))) ≤
      σ.weights.sum (fun b w => w * Vickrey.mechanism.utility i₀ (v i₀) (fun j => (b j : ℝ))) at hpt
    rw [socialWelfare_eq_of_eq_one v x hi₀ hj0]
    linarith

/-- **`1 / 2` Bayesian price of anarchy of the second-price auction under no-overbidding**
([ChristodoulouKovacsSchapira2008]): for independent valuation priors `ν i` on `[0, h i]` and any
Bayes–Nash equilibrium `β` satisfying `β i t ≤ t` on `[0, h i]`, expected equilibrium welfare is at
least `1 / 2` of any integrable `singleItemFeasible` benchmark. -/
theorem integral_welfare_ge_half_of_interimOptimal_noOverbidding
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)] {h : ι → ℝ}
    (hsupp : ∀ i, ∀ᵐ t ∂ν i, t ∈ Set.Icc 0 (h i))
    {β : ι → ℝ → ℝ} (hβ : Vickrey.mechanism.InterimOptimal ν h β)
    (hnob : ∀ i, ∀ t ∈ Set.Icc 0 (h i), β i t ≤ t)
    (halloc_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => Vickrey.mechanism.allocation (update (fun j => β j (w j)) i z) i)
        (Measure.pi ν))
    (hpay_dev : ∀ i (z : ℝ), 0 ≤ z →
      Integrable (fun w => Vickrey.mechanism.payment (update (fun j => β j (w j)) i z) i)
        (Measure.pi ν))
    (hutil_eq : ∀ i,
      Integrable (fun v => Vickrey.mechanism.utility i (v i) (fun j => β j (v j)))
        (Measure.pi ν))
    (hpay_eq : ∀ i,
      Integrable (fun v => Vickrey.mechanism.payment (fun j => β j (v j)) i) (Measure.pi ν))
    {x : (ι → ℝ) → ι → ℝ}
    (hx_mem : ∀ v, (∀ i, v i ∈ Set.Icc 0 (h i)) → x v ∈ singleItemFeasible)
    (hx_int : Integrable (fun v => socialWelfare v (x v)) (Measure.pi ν)) :
    1 / 2 * ∫ v, socialWelfare v (x v) ∂Measure.pi ν ≤
      ∫ v, Vickrey.mechanism.welfare v (fun j => β j (v j)) ∂Measure.pi ν := by
  classical
  have hbox := ae_mem_Icc_pi hsupp
  have hwel_int : Integrable (fun w => Vickrey.mechanism.welfare w (fun j => β j (w j)))
      (Measure.pi ν) := by
    simp_rw [← Vickrey.mechanism.sum_utility_add_sum_payment]
    exact (integrable_finsetSum _ fun i _ => hutil_eq i).add
      (integrable_finsetSum _ fun i _ => hpay_eq i)
  set W_eq := ∫ w, Vickrey.mechanism.welfare w (fun j => β j (w j)) ∂Measure.pi ν
  have hslice_nn (i : ι) {t : ℝ} (ht : t ∈ Set.Icc 0 (h i)) :=
    Vickrey.mechanism.interimSliceUtil_nonneg vickrey_hasZeroBidFloor hsupp hβ
      halloc_dev hpay_dev ht
  have hpt : ∀ᵐ v ∂Measure.pi ν,
      1 * socialWelfare v (x v) - W_eq ≤ ∑ i, Vickrey.mechanism.interimSliceUtil ν β i (v i) := by
    filter_upwards [hbox] with v hv
    rw [one_mul]
    rcases FirstPrice.singleItemFeasible_cases (hx_mem v hv) with hall0 | ⟨i₀, hi₀, hj0⟩
    · have hsw : socialWelfare v (x v) = 0 :=
        sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hall0 i)
      have hwel_nn : 0 ≤ W_eq := integral_nonneg_of_ae <| hbox.mono fun _ hw =>
        sum_nonneg fun i _ => mul_nonneg (hw i).1 (vickrey_allocation_nonneg _ i)
      linarith [sum_nonneg fun i (_ : i ∈ univ) => hslice_nn i (hv i)]
    · have hdev_i₀ : Integrable
          (fun w => Vickrey.mechanism.utility i₀ (v i₀) (update (fun j => β j (w j)) i₀ (v i₀)))
          (Measure.pi ν) :=
        ((halloc_dev i₀ (v i₀) (hv i₀).1).const_mul (v i₀)).sub (hpay_dev i₀ (v i₀) (hv i₀).1)
      have hint_w := integral_mono_ae ((integrable_const (v i₀)).sub hwel_int) hdev_i₀ <|
        hbox.mono fun w hw => sub_welfare_le_utility_truthful
          (fun j => (hw j).1) (fun j => hnob j (w j) (hw j)) i₀ (v i₀)
      dsimp only [Pi.sub_apply] at hint_w
      rw [integral_sub (integrable_const _) hwel_int, integral_const, probReal_univ, one_smul,
        Vickrey.mechanism.integral_utility_update_eq (halloc_dev i₀ (v i₀) (hv i₀).1)
          (hpay_dev i₀ (v i₀) (hv i₀).1) (v i₀)] at hint_w
      have hi₀_le := single_le_sum (fun j _ => hslice_nn j (hv j)) (Finset.mem_univ i₀)
      linarith [socialWelfare_eq_of_eq_one v (x v) hi₀ hj0,
        (hβ i₀ (v i₀) (hv i₀)).2 (v i₀) (hv i₀).1,
        Vickrey.mechanism.interimSliceUtil_eq_interim (halloc_dev i₀ _ (hβ.nonneg (hv i₀)))
          (hpay_dev i₀ _ (hβ.nonneg (hv i₀)))]
  have hmain := Vickrey.mechanism.integral_sum_utility_ge_of_ae_slice hutil_eq hx_int hpt
  have hpay_nonneg :
      0 ≤ ∫ w, ∑ i, Vickrey.mechanism.payment (fun j => β j (w j)) i ∂Measure.pi ν :=
    integral_nonneg fun _ => sum_payment_nonneg_vickrey _
  linarith [Vickrey.mechanism.integral_welfare_eq_add_payment hutil_eq hpay_eq]

/-- **Necessity of no-overbidding in the second-price auction**: with two bidders of valuations
`v 0 = 0` and `v 1 = 1`, the overbidding profile `b 0 = 2`, `b 1 = 0` is a pure Nash equilibrium of
`Vickrey.mechanism.toCostGame v` whose realized social welfare is `0` while optimal single-item
welfare is `1`. -/
theorem exists_overbidding_isPureNash_welfare_zero :
    ∃ (v : Fin 2 → ℝ) (b : Fin 2 → ℝ≥0) (x : Fin 2 → ℝ),
      0 ≤ v ∧ x ∈ singleItemFeasible ∧ socialWelfare v x = 1 ∧
        (Vickrey.mechanism.toCostGame v).IsPureNash b ∧
        Vickrey.mechanism.welfare v (fun j => (b j : ℝ)) = 0 := by
  let v : Fin 2 → ℝ := fun i => if i = 0 then 0 else 1
  let b : Fin 2 → ℝ≥0 := fun i => if i = 0 then 2 else 0
  have hw0 : Wins (fun j : Fin 2 => (b j : ℝ)) 0 := fun j hj => by fin_cases j <;> simp_all [b]
  have hlose : allocation (fun j : Fin 2 => (b j : ℝ)) 1 = 0 :=
    allocation_eq_zero_iff.2 fun h1 => absurd (h1.unique hw0) (by decide)
  refine ⟨v, b, v, fun i => by fin_cases i <;> simp [v],
    ⟨fun i => by fin_cases i <;> simp [v], by simp [Fin.sum_univ_two, v]⟩,
    by simp [socialWelfare, Fin.sum_univ_two, v], fun i z => ?_,
    FirstPrice.sum_mul_allocation_eq_of_wins hw0⟩
  fin_cases i
  · have hob0 : highestOtherBid (fun j : Fin 2 => (b j : ℝ)) 0 = 0 :=
      le_antisymm (highestOtherBid_le_iff.2 ⟨le_rfl, fun j hj => by fin_cases j <;> simp_all [b]⟩)
        (highestOtherBid_nonneg _ _)
    simp [Mechanism.toCostGame, Mechanism.coe_update_nnreal, Mechanism.utility, Vickrey.mechanism,
      v, hob0]
  · have hob1 : highestOtherBid (fun j : Fin 2 => (b j : ℝ)) 1 = 2 :=
      le_antisymm
        (highestOtherBid_le_iff.2 ⟨zero_le_two, fun j hj => by fin_cases j <;> simp_all [b]⟩)
        (by simpa [b] using
          le_highestOtherBid (b := fun j : Fin 2 => (b j : ℝ)) (i := 1) (j := 0) (by decide))
    rcases allocation_binary (update (fun j : Fin 2 => (b j : ℝ)) 1 (z : ℝ)) 1 with h | h <;>
      simp [Mechanism.toCostGame, Mechanism.coe_update_nnreal, Mechanism.utility, Vickrey.mechanism,
        hlose, v, hob1, h]

end Smoothness

end Vickrey

end Cslib.GameTheory.SingleParameter
