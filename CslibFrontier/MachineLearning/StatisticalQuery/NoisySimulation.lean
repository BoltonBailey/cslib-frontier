/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.MachineLearning.StatisticalQuery.Simulation
public import Cslib.MachineLearning.PACLearning.VersionSpace
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Simulating statistical query learners under random classification noise

This module provides unregistered finite-sample semantic simulation steps after [Kearns1998]
advancing `#2910` (matching the unregistered sibling
`CslibFrontier.MachineLearning.StatisticalQuery.Simulation`), without claiming registered cited
theorem or lemma endpoints from [Kearns1998].

In the random classification noise model [AngluinLaird1988], each labelled example `(x, c x)` from
`D` has its label flipped independently with probability `η` (`noisyLabelled`). Any
`[-1, 1]`-valued statistical query `φ` can be estimated via the linear-channel debiased estimator
`rcnEstimator η φ x y = ((1 - η) * φ x y - η * φ x (!y)) / (1 - 2 * η)` (after [Kearns1998]): it
is unbiased for `η ∈ [0, 1] \ {1 / 2}` (`expect_noisyLabelled_rcnEstimator`), bounded by
`1 / (1 - 2 * η)` for `0 ≤ η < 1 / 2` (`abs_rcnEstimator_le`), and has misspecified-rate bias at
most `2 * |η' - η| / (1 - 2 * η')` for `η' < 1 / 2`
(`abs_expect_noisyLabelled_rcnEstimator_sub_le`).

For known `η ∈ [0, 1] \ {1 / 2}`, answering each of at most `q` queries from a fresh block of
`m > 0` noisy examples (`simulateNoisy`) succeeds with clean disagreement at most `ε` except with
probability at most `2 * q * exp (-m * (1 - 2 * η)² * τ² / 2)`
(`Learns.toOuterMeasure_lt_disagreement_simulateNoisy_le`).

For unknown `η ≤ η_b < 1 / 2` (following the grid-search and validation scheme of [Kearns1998]),
`simulateUnknownNoise` runs `simulateNoisy` across a uniform midpoint grid of `K` candidate rates
in `[0, η_b]` (`noiseRateGrid`) on shared training blocks of size `m > 0` and selects the candidate
minimizing empirical miscount on an independent noisy validation sample of size `m_test`. By
`noisyDisagreement_eq`, if `A` learns `C` with tolerance `τ` and error `ε / 2` and
`2 * η_b ≤ K * (1 - 2 * η_b) * τ`, the output has clean disagreement above `ε` with probability at
most
`2 * q * exp (-m * (1 - 2 * η_b)² * τ² / 8) + 2 * K * exp (-m_test * (1 - 2 * η_b)² * ε² / 8)`
(`Learns.toOuterMeasure_lt_disagreement_simulateUnknownNoise_le`).

### Scope and model boundaries

* Queries are `[-1, 1]`-valued `Query X` (containing `{0, 1}` predicates), and simulation uses
  fresh blocks per query [Reyzin2020, Section 2.1] as in
  `CslibFrontier.MachineLearning.StatisticalQuery.Simulation` rather than a single-sample union
  bound.
* Learners are deterministic query-bounded semantic `OracleComp` programs with no running-time
  bound (`selectMinMiscount` is noncomputable via `Function.argminOn`).
* Learning is formalized over a fixed finite distribution `D : PMF X` (`[Fintype X]`) rather than
  distribution-free PAC learning.
* The theorems give finite-sample exponential failure-probability bounds in `(m, m_test, K)` rather
  than asymptotic polynomial sample-complexity or running-time theorems, and are left unregistered
  alongside `CslibFrontier.MachineLearning.StatisticalQuery.Simulation`.

## Main definitions

All declarations below live in `Cslib.MachineLearning.StatisticalQuery`.

* `StatisticalQuery.noisyLabelled`, `StatisticalQuery.rcnEstimator`,
  `StatisticalQuery.noisyEmpirical`
* `StatisticalQuery.simulateNoisy`, `StatisticalQuery.noiseRateGrid`,
  `StatisticalQuery.selectMinMiscount`, `StatisticalQuery.simulateUnknownNoise`

## Main results

* `StatisticalQuery.noisyDisagreement_eq`
* `StatisticalQuery.expect_noisyLabelled_rcnEstimator`,
  `StatisticalQuery.abs_rcnEstimator_le`,
  `StatisticalQuery.abs_expect_noisyLabelled_rcnEstimator_sub_le`
* `StatisticalQuery.Learns.toOuterMeasure_lt_disagreement_simulateNoisy_le`
* `StatisticalQuery.toOuterMeasure_lt_disagreement_selectMinMiscount_le`
* `StatisticalQuery.Learns.toOuterMeasure_lt_disagreement_simulateUnknownNoise_le`

## References

* [D. Angluin, P. Laird, *Learning from noisy examples*][AngluinLaird1988]
* [M. Kearns, *Efficient noise-tolerant learning from statistical queries*][Kearns1998]
* [L. Reyzin, *Statistical queries and statistical algorithms: foundations and
  applications*][Reyzin2020]
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset MeasureTheory PACLearning Cslib.Probability
open scoped ENNReal

variable {X : Type}

/-! ### Random classification noise -/

/-- The random classification noise distribution [AngluinLaird1988]: draw `x ∼ D` and flip the
label `c x` independently with probability `η ∈ [0, 1]`. -/
noncomputable def noisyLabelled (D : PMF X) (c : X → Bool) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    PMF (X × Bool) :=
  D.bind fun x => (PMF.coin ⟨η, hη0, hη1⟩).map fun flip => (x, if flip then !c x else c x)

/-- Point mass of `noisyLabelled D c η`: `D p.1 * (1 - η)` when `p.2 = c p.1`, else `D p.1 * η`. -/
@[simp] theorem noisyLabelled_apply (D : PMF X) (c : X → Bool) (η : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (p : X × Bool) :
    noisyLabelled D c η hη0 hη1 p = D p.1 * ENNReal.ofReal (if p.2 = c p.1 then 1 - η else η) := by
  rcases p with ⟨x, y⟩
  rw [noisyLabelled, PMF.bind_apply, tsum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_bool]
    simp only [PMF.coin_apply, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    cases c x <;> cases y <;> simp
  · intro x' hx'
    simp [PMF.map_apply, hx'.symm]

/-- Real-valued point mass of `noisyLabelled D c η`. -/
theorem noisyLabelled_apply_toReal (D : PMF X) (c : X → Bool) (η : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (p : X × Bool) :
    (noisyLabelled D c η hη0 hη1 p).toReal =
      (D p.1).toReal * (if p.2 = c p.1 then 1 - η else η) := by
  have h1 : 0 ≤ 1 - η := sub_nonneg.mpr hη1
  rw [noisyLabelled_apply]
  split_ifs <;> ennreal_to_real

/-- Zero noise recovers the clean labelled distribution. -/
@[simp] theorem noisyLabelled_zero (D : PMF X) (c : X → Bool) :
    noisyLabelled D c 0 le_rfl zero_le_one = labelled D c := by
  ext ⟨x, y⟩
  rw [noisyLabelled_apply, labelled, PMF.map_apply, tsum_eq_single x]
  · by_cases hy : y = c x <;> simp [hy]
  · intro x' hx'
    exact ite_eq_right fun h => hx' (Prod.mk.inj h).1.symm

/-- Expectation of a real-valued score under `noisyLabelled D c η`. -/
theorem sum_noisyLabelled_mul [Fintype X] (D : PMF X) (c : X → Bool) (η : ℝ) (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) (f : X × Bool → ℝ) :
    ∑ p, (noisyLabelled D c η hη0 hη1 p).toReal * f p =
      ∑ x, (D x).toReal * ((1 - η) * f (x, c x) + η * f (x, !c x)) := by
  rw [noisyLabelled, PMF.sum_bind_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [PMF.sum_map_mul, Fintype.sum_bool]
  simp only [PMF.coin_apply_toReal, Bool.false_eq_true, ↓reduceIte]
  ring

/-- Expected noisy disagreement of `h` equals `η + (1 - 2 * η) * disagreement D c h`. -/
theorem noisyDisagreement_eq [Fintype X] (D : PMF X) (c h : X → Bool) {η : ℝ} (hη0 : 0 ≤ η)
    (hη1 : η ≤ 1) :
    ∑ p, (noisyLabelled D c η hη0 hη1 p).toReal * (if h p.1 = p.2 then 0 else 1) =
      η + (1 - 2 * η) * disagreement D c h := by
  rw [sum_noisyLabelled_mul, disagreement, ← PMF.sum_affine D η (1 - 2 * η)]
  refine sum_congr rfl fun x _ => congrArg ((D x).toReal * ·) ?_
  cases h x <;> cases c x <;> simp <;> ring

/-! ### Debiased estimator -/

/-- Debiased linear-channel estimator (after [Kearns1998]) for a `[-1, 1]`-valued statistical query
`φ` under random classification noise of rate `η`. -/
@[expose] noncomputable def rcnEstimator (η : ℝ) (φ : Query X) (x : X) (y : Bool) : ℝ :=
  ((1 - η) * φ x y - η * φ x (!y)) / (1 - 2 * η)

private theorem expect_noisyLabelled_rcnEstimator_sub [Fintype X] (D : PMF X) (c : X → Bool)
    (φ : Query X) {η η' : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη' : η' ≠ 1 / 2) :
    ∑ p, (noisyLabelled D c η hη0 hη1 p).toReal * rcnEstimator η' φ p.1 p.2 - expect D c φ =
      (η' - η) / (1 - 2 * η') * ∑ x, (D x).toReal * (φ x (c x) - φ x (!c x)) := by
  have hdenom : 1 - 2 * η' ≠ 0 := fun h => hη' (by linarith)
  have hpt (a b : ℝ) :
      (1 - η) * (((1 - η') * a - η' * b) / (1 - 2 * η')) +
        η * (((1 - η') * b - η' * a) / (1 - 2 * η')) - a =
        (η' - η) / (1 - 2 * η') * (a - b) := by
    refine mul_right_cancel₀ hdenom ?_
    rw [sub_mul, add_mul, mul_assoc, div_mul_cancel₀ _ hdenom,
      mul_assoc, div_mul_cancel₀ _ hdenom, mul_right_comm, div_mul_cancel₀ _ hdenom]
    ring
  rw [sum_noisyLabelled_mul, expect, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [rcnEstimator, Bool.not_not, ← mul_sub, hpt]
  ring

/-- **Unbiasedness of `rcnEstimator`** (after [Kearns1998]): under random classification noise of
rate `η ∈ [0, 1] \ {1 / 2}`, the debiased estimator has expectation `expect D c φ`. -/
theorem expect_noisyLabelled_rcnEstimator [Fintype X] (D : PMF X) (c : X → Bool) (φ : Query X)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη : η ≠ 1 / 2) :
    ∑ p, (noisyLabelled D c η hη0 hη1 p).toReal * rcnEstimator η φ p.1 p.2 = expect D c φ := by
  have h := expect_noisyLabelled_rcnEstimator_sub D c φ hη0 hη1 hη
  rw [sub_self, zero_div, zero_mul] at h
  exact sub_eq_zero.mp h

private def rcnScale (η : ℝ) : ℝ := |1 - η| + |η|

private theorem one_le_rcnScale (η : ℝ) : 1 ≤ rcnScale η := by
  simpa [rcnScale] using abs_add_le (1 - η) η

private theorem rcnScale_eq_one {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : rcnScale η = 1 := by
  rw [rcnScale, abs_of_nonneg (sub_nonneg.mpr hη1), abs_of_nonneg hη0]
  ring

private theorem abs_rcnNumerator_le (φ : Query X) (η : ℝ) (x : X) (y : Bool) :
    |(1 - η) * φ x y - η * φ x (!y)| ≤ rcnScale η :=
  calc |(1 - η) * φ x y - η * φ x (!y)|
      ≤ |1 - η| * |φ x y| + |η| * |φ x (!y)| := by
        simpa only [abs_mul] using abs_sub ((1 - η) * φ x y) (η * φ x (!y))
    _ ≤ |1 - η| * 1 + |η| * 1 := by
        gcongr
        · exact φ.abs_le_one x y
        · exact φ.abs_le_one x (!y)
    _ = rcnScale η := by simp [rcnScale]

/-- Pointwise bound on `rcnEstimator`: for `0 ≤ η < 1 / 2`,
`|rcnEstimator η φ x y| ≤ 1 / (1 - 2 * η)`. -/
theorem abs_rcnEstimator_le (φ : Query X) {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 2)
    (x : X) (y : Bool) :
    |rcnEstimator η φ x y| ≤ 1 / (1 - 2 * η) := by
  have hpos : 0 < 1 - 2 * η := by linarith
  rw [rcnEstimator, abs_div, abs_of_pos hpos]
  exact div_le_div_of_nonneg_right
    ((abs_rcnNumerator_le φ η x y).trans_eq (rcnScale_eq_one hη0 (by linarith))) hpos.le

private theorem abs_expect_noisyLabelled_rcnEstimator_sub_le_abs [Fintype X] (D : PMF X)
    (c : X → Bool) (φ : Query X) {η η' : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη' : η' ≠ 1 / 2) :
    |∑ p, (noisyLabelled D c η hη0 hη1 p).toReal * rcnEstimator η' φ p.1 p.2 - expect D c φ| ≤
      2 * |η' - η| / |1 - 2 * η'| := by
  rw [expect_noisyLabelled_rcnEstimator_sub D c φ hη0 hη1 hη', abs_mul, abs_div]
  have hsum : |∑ x, (D x).toReal * (φ x (c x) - φ x (!c x))| ≤ 2 := by
    calc |∑ x, (D x).toReal * (φ x (c x) - φ x (!c x))|
        ≤ ∑ x, (D x).toReal * 2 := (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun x _ => by
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) ENNReal.toReal_nonneg
          linarith [φ.abs_le_one x (c x), φ.abs_le_one x (!c x)]
      _ = 2 := by rw [← sum_mul, PMF.sum_toReal, one_mul]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by ring)

/-- **Misspecified noise-rate bias** (after [Kearns1998]): evaluating `rcnEstimator η'`
(`η' < 1 / 2`) under true noise rate `η ∈ [0, 1]` introduces bias at most
`2 * |η' - η| / (1 - 2 * η')`. -/
theorem abs_expect_noisyLabelled_rcnEstimator_sub_le [Fintype X] (D : PMF X) (c : X → Bool)
    (φ : Query X) {η η' : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη' : η' < 1 / 2) :
    |∑ p, (noisyLabelled D c η hη0 hη1 p).toReal * rcnEstimator η' φ p.1 p.2 - expect D c φ| ≤
      2 * |η' - η| / (1 - 2 * η') := by
  have hpos : 0 < 1 - 2 * η' := by linarith
  simpa only [abs_of_pos hpos] using
    abs_expect_noisyLabelled_rcnEstimator_sub_le_abs D c φ hη0 hη1 (ne_of_lt hη')

/-! ### Known-noise-rate simulation -/

/-- The empirical mean of `rcnEstimator η φ` on a block `s` of `m` noisy labelled examples. -/
@[expose] noncomputable def noisyEmpirical {m : ℕ} (η : ℝ) (φ : Query X)
    (s : Fin m → X × Bool) : ℝ :=
  (∑ k, rcnEstimator η φ (s k).1 (s k).2) / m

private noncomputable def rcnQuery (η : ℝ) (φ : Query X) : Query X where
  toFun x y := ((1 - η) * φ x y - η * φ x (!y)) / rcnScale η
  abs_le_one' x y := by
    have hpos : 0 < rcnScale η := lt_of_lt_of_le zero_lt_one (one_le_rcnScale η)
    rw [abs_div, abs_of_pos hpos, div_le_one hpos]
    exact abs_rcnNumerator_le φ η x y

private theorem rcnQuery_mul_scale_div (η : ℝ) (φ : Query X) (x : X) (y : Bool) :
    rcnQuery η φ x y * (rcnScale η / (1 - 2 * η)) = rcnEstimator η φ x y := by
  have hne : rcnScale η ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_rcnScale η))
  simp only [rcnQuery, rcnEstimator]
  rw [div_mul_div_comm, mul_comm _ (rcnScale η), mul_div_mul_left _ _ hne]

private theorem empirical_rcnQuery_mul_eq {m : ℕ} (η : ℝ) (φ : Query X)
    (s : Fin m → X × Bool) :
    empirical (rcnQuery η φ) s * (rcnScale η / (1 - 2 * η)) = noisyEmpirical η φ s := by
  simp only [empirical, noisyEmpirical, div_mul_eq_mul_div, sum_mul, rcnQuery_mul_scale_div]

private noncomputable def rcnLift {α : Type} (η : ℝ) (A : OracleComp (spec X) α) :
    OracleComp (spec X) α :=
  OracleComp.interpret
    (fun φ => (· * (rcnScale η / (1 - 2 * η))) <$> OracleComp.query (rcnQuery η φ)) A

private theorem isQueryBounded_rcnLift {α : Type} (η : ℝ) {A : OracleComp (spec X) α} {q : ℕ}
    (hA : OracleComp.IsQueryBounded A q) :
    OracleComp.IsQueryBounded (rcnLift η A) q :=
  OracleComp.IsCostBounded.interpret (fun φ => by
    rw [OracleComp.isCostBounded_map_iff]
    exact OracleComp.IsCostBounded.query (rcnQuery η φ)) hA

private theorem rcnLift_zero {α : Type} (A : OracleComp (spec X) α) : rcnLift 0 A = A := by
  induction A using PFunctor.FreeM.induction with
  | pure a => rfl
  | lift_bind φ cont ih =>
    have hq : rcnQuery 0 φ = φ := by
      cases φ
      simp [rcnQuery, rcnScale]
    change ((· * (rcnScale 0 / (1 - 2 * 0))) <$> OracleComp.query (rcnQuery 0 φ)) >>=
        (fun r => rcnLift 0 (cont r)) = OracleComp.query φ >>= cont
    rw [hq, rcnScale_eq_one le_rfl zero_le_one]
    simp only [mul_zero, sub_zero, div_one, mul_one, id_map']
    exact congrArg (OracleComp.query φ >>= ·) (funext ih)

/-- Run the statistical query program `A` on blocks of noisy labelled examples using
`rcnEstimator η`: its `i`-th call `φ` is answered by `noisyEmpirical η φ` on the `i`-th block. -/
noncomputable def simulateNoisy {m : ℕ} {α : Type} (η : ℝ) (n : ℕ)
    (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) : α :=
  simulate n blocks (rcnLift η A)

@[simp] theorem simulateNoisy_pure {m : ℕ} {α : Type} (η : ℝ) (n : ℕ)
    (blocks : Fin n → Fin m → X × Bool) (a : α) :
    simulateNoisy η n blocks (pure a : OracleComp (spec X) α) = a := by
  simp [simulateNoisy, rcnLift]

@[simp] theorem simulateNoisy_query_bind {m : ℕ} {α : Type} (η : ℝ) (n : ℕ)
    (blocks : Fin (n + 1) → Fin m → X × Bool) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    simulateNoisy η (n + 1) blocks (OracleComp.query φ >>= next) =
      simulateNoisy η n (Fin.tail blocks) (next (noisyEmpirical η φ (blocks 0))) := by
  change simulate (n + 1) blocks
    (((· * (rcnScale η / (1 - 2 * η))) <$> OracleComp.query (rcnQuery η φ)) >>=
      fun r => rcnLift η (next r)) = _
  rw [← bind_pure_comp, bind_assoc]
  simp only [pure_bind, simulate_query_bind, empirical_rcnQuery_mul_eq]
  rfl

/-- At noise rate `0`, `simulateNoisy` coincides with the clean block simulator `simulate`. -/
@[simp] theorem simulateNoisy_zero {m : ℕ} {α : Type} (n : ℕ)
    (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) :
    simulateNoisy 0 n blocks A = simulate n blocks A := by
  rw [simulateNoisy, rcnLift_zero]

private theorem toOuterMeasure_empirical_rcn_notMem_le [Fintype X] (D : PMF X) (c : X → Bool)
    (m : ℕ) (hm : 0 < m) (ψ : Query X) {η η' γ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 ≤ γ) :
    let P := noisyLabelled D c η hη0 hη1
    (PMF.pi fun _ : Fin m => P).toOuterMeasure
      {s | |1 - 2 * η'| * γ < |empirical ψ s - ∑ p, (P p).toReal * ψ p.1 p.2|} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * (1 - 2 * η') ^ 2 * γ ^ 2) / 2)) := by
  intro P
  have h := PMF.pi_abs_sum_div_sub_sum_mul_ge_le hm P (fun p => ψ p.1 p.2)
    (fun p => ψ.abs_le_one p.1 p.2) (mul_nonneg (abs_nonneg (1 - 2 * η')) hγ)
  refine (measure_mono fun s hs => ?_).trans (h.trans_eq ?_)
  · exact le_of_lt (Set.mem_ofPred_eq.mp hs)
  · congr 3
    rw [mul_pow, sq_abs]
    ring

private theorem supportWith_rcnLift_subset [Fintype X] {α : Type} (D : PMF X) (c : X → Bool)
    {η η' τ γ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη'0 : 0 ≤ η') (hη'1 : η' ≤ 1) (hη' : η' ≠ 1 / 2)
    (hbias : 2 * |η' - η| + |1 - 2 * η'| * γ ≤ |1 - 2 * η'| * τ) (A : OracleComp (spec X) α) :
    let P := noisyLabelled D c η hη0 hη1
    OracleComp.supportWith
        (fun ψ => {v | |v - ∑ p, (P p).toReal * ψ p.1 p.2| ≤ |1 - 2 * η'| * γ}) (rcnLift η' A) ⊆
      OracleComp.supportWith (valid D c τ) A := by
  intro P
  have habs_pos : 0 < |1 - 2 * η'| := abs_pos.mpr fun h => hη' (by linarith)
  have hscale : rcnScale η' = 1 := rcnScale_eq_one hη'0 hη'1
  induction A using PFunctor.FreeM.induction with
  | pure a => exact subset_rfl
  | lift_bind φ cont ih =>
    intro x hx
    change x ∈ OracleComp.supportWith _
      (((· * (rcnScale η' / (1 - 2 * η'))) <$> OracleComp.query (rcnQuery η' φ)) >>=
        fun r => rcnLift η' (cont r)) at hx
    rw [← bind_pure_comp, bind_assoc] at hx
    simp only [pure_bind] at hx
    obtain ⟨v, hv, hcont⟩ := Set.mem_iUnion₂.mp hx
    have hv_est : |v * (rcnScale η' / (1 - 2 * η')) -
        ∑ p, (P p).toReal * rcnEstimator η' φ p.1 p.2| ≤ γ := by
      have hmul : v * (rcnScale η' / (1 - 2 * η')) -
          ∑ p, (P p).toReal * rcnEstimator η' φ p.1 p.2 =
            (v - ∑ p, (P p).toReal * rcnQuery η' φ p.1 p.2) / (1 - 2 * η') := by
        simp_rw [← rcnQuery_mul_scale_div η' φ, hscale, one_div, ← mul_assoc, ← sum_mul]
        ring
      rw [hmul, abs_div, div_le_iff₀ habs_pos, mul_comm]
      exact hv
    have hvalid : v * (rcnScale η' / (1 - 2 * η')) ∈ valid D c τ φ := by
      change |v * (rcnScale η' / (1 - 2 * η')) - expect D c φ| ≤ τ
      have hstep : 2 * |η' - η| / |1 - 2 * η'| + γ ≤ τ := by
        rw [div_add' _ _ _ habs_pos.ne', div_le_iff₀ habs_pos]
        linarith
      exact (abs_sub_le _ _ _).trans ((add_le_add hv_est
        (abs_expect_noisyLabelled_rcnEstimator_sub_le_abs D c φ hη0 hη1 hη')).trans (by linarith))
    exact Set.mem_biUnion hvalid (ih _ hcont)

private theorem toOuterMeasure_lt_disagreement_simulateNoisy_of_bias_le [Fintype X]
    {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool} {τ ε : ℝ} (hA : Learns A D C τ ε)
    {q : ℕ} (hq : OracleComp.IsQueryBounded A q) {c : X → Bool} (hc : c ∈ C)
    {η η' γ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη'0 : 0 ≤ η') (hη'1 : η' ≤ 1) (hη' : η' ≠ 1 / 2)
    (hγ : 0 ≤ γ) (hbias : 2 * |η' - η| + |1 - 2 * η'| * γ ≤ |1 - 2 * η'| * τ) (m : ℕ)
    (hm : 0 < m) :
    (PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => noisyLabelled D c η hη0 hη1).toOuterMeasure
      {b | ε < disagreement D c (simulateNoisy η' q b A)} ≤
        q * ENNReal.ofReal (2 * Real.exp (-(m * (1 - 2 * η') ^ 2 * γ ^ 2) / 2)) := by
  have hsub : OracleComp.supportWith _ (rcnLift η' A) ⊆ {h | disagreement D c h ≤ ε} :=
    fun h hh => hA.2 c hc h (supportWith_rcnLift_subset D c hη0 hη1 hη'0 hη'1 hη' hbias A hh)
  have hsim := toOuterMeasure_simulate_notMem_le (isQueryBounded_rcnLift η' hq) hsub
    (PMF.pi fun _ : Fin m => noisyLabelled D c η hη0 hη1) fun ψ => by
      simpa only [Set.mem_ofPred_eq, not_le] using
        toOuterMeasure_empirical_rcn_notMem_le D c m hm ψ hη0 hη1 hγ
  simpa only [simulateNoisy, Set.mem_ofPred_eq, not_le] using hsim

/-- **Simulating statistical queries under known random classification noise** (unregistered
finite-sample semantic simulation step after [Kearns1998] and [AngluinLaird1988]): if `A` learns
`C` under `D` from at most `q` queries of tolerance `τ ≥ 0` with error `ε`, running
`simulateNoisy η` (`η ∈ [0, 1] \ {1 / 2}`) on `q` independent blocks of `m > 0` examples from
`noisyLabelled D c η` gives clean disagreement above `ε` with probability at most
`2 * q * exp (-m * (1 - 2 * η)² * τ² / 2)`. -/
theorem Learns.toOuterMeasure_lt_disagreement_simulateNoisy_le [Fintype X] {A : Algorithm X}
    {D : PMF X} {C : ConceptClass X Bool} {τ ε : ℝ} (hA : Learns A D C τ ε) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {c : X → Bool} (hc : c ∈ C)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hη : η ≠ 1 / 2) (m : ℕ) (hm : 0 < m) :
    (PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => noisyLabelled D c η hη0 hη1).toOuterMeasure
      {b | ε < disagreement D c (simulateNoisy η q b A)} ≤
        q * ENNReal.ofReal (2 * Real.exp (-(m * (1 - 2 * η) ^ 2 * τ ^ 2) / 2)) :=
  toOuterMeasure_lt_disagreement_simulateNoisy_of_bias_le hA hq hc hη0 hη1 hη0 hη1 hη hA.1
    (by simp) m hm

/-! ### Unknown-noise-rate simulation -/

/-- The `j`-th midpoint `((j : ℝ) + 1 / 2) * η_b / K` of the uniform grid on `[0, η_b]`. -/
@[expose] noncomputable def noiseRateGrid (η_b : ℝ) (K : ℕ) (j : Fin K) : ℝ :=
  ((j : ℝ) + 1 / 2) * η_b / K

private theorem noiseRateGrid_le {η_b : ℝ} (hηb : 0 ≤ η_b) (K : ℕ) (j : Fin K) :
    noiseRateGrid η_b K j ≤ η_b := by
  have hK : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Fin.pos j).ne')
  have hj : (j : ℝ) + 1 / 2 ≤ K := by cast_linarith [j.isLt]
  rw [noiseRateGrid, div_le_iff₀ hK, mul_comm η_b]
  exact mul_le_mul_of_nonneg_right hj hηb

/-- Every noise rate `η ∈ [0, η_b]` lies within `η_b / (2 * K)` of some point in
`noiseRateGrid η_b K`. -/
theorem exists_abs_noiseRateGrid_sub_le {η η_b : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ η_b)
    {K : ℕ} (hK : 0 < K) :
    ∃ j : Fin K, |noiseRateGrid η_b K j - η| ≤ η_b / (2 * K) := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rcases eq_or_lt_of_le (hη0.trans hη) with rfl | hηb_pos
  · exact ⟨⟨0, hK⟩, by simp [noiseRateGrid, le_antisymm hη hη0]⟩
  set t : ℝ := K * η / η_b
  have ht0 : 0 ≤ t := by positivity
  have htK : t ≤ K := (div_le_iff₀ hηb_pos).mpr (mul_le_mul_of_nonneg_left hη hKR.le)
  set k : ℕ := min ⌊t⌋₊ (K - 1)
  have hk_lt : k < K := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK zero_lt_one)
  refine ⟨⟨k, hk_lt⟩, ?_⟩
  have hhalf : |(k : ℝ) + 1 / 2 - t| ≤ 1 / 2 := by
    by_cases hfl : ⌊t⌋₊ < K
    · rw [show k = ⌊t⌋₊ from min_eq_left (Nat.le_sub_one_of_lt hfl), abs_le]
      exact ⟨by linarith [Nat.lt_floor_add_one t], by linarith [Nat.floor_le ht0]⟩
    · have ht_eq : t = K := le_antisymm htK
        ((by exact_mod_cast not_lt.mp hfl : (K : ℝ) ≤ ⌊t⌋₊).trans (Nat.floor_le ht0))
      have hkR : (k : ℝ) = (K : ℝ) - 1 := by
        rw [show k = K - 1 from min_eq_right (by omega), Nat.cast_sub hK, Nat.cast_one]
      rw [hkR, ht_eq, show (K : ℝ) - 1 + 1 / 2 - K = -(1 / 2) by ring]
      norm_num
  have hdiff : noiseRateGrid η_b K ⟨k, hk_lt⟩ - η = ((k : ℝ) + 1 / 2 - t) * (η_b / K) := by
    simp only [noiseRateGrid, t]
    field_simp [hKR.ne', hηb_pos.ne']
  rw [hdiff, abs_mul, abs_of_pos (div_pos hηb_pos hKR)]
  exact (mul_le_mul_of_nonneg_right hhalf (by positivity)).trans_eq (by ring)

/-- Select from a nonempty indexed family `hs : Fin K → X → Bool` a hypothesis minimizing
`PACLearning.empiricalMiscount` on the labelled sample `S`. -/
noncomputable def selectMinMiscount {K m : ℕ} (hK : 0 < K) (hs : Fin K → X → Bool)
    (S : Fin m → X × Bool) : X → Bool :=
  hs (Function.argminOn (fun j => PACLearning.empiricalMiscount (hs j) S) Set.univ
    ⟨⟨0, hK⟩, trivial⟩)

/-- `selectMinMiscount` always returns one of the candidates `hs j`. -/
theorem selectMinMiscount_mem {K m : ℕ} (hK : 0 < K) (hs : Fin K → X → Bool)
    (S : Fin m → X × Bool) : ∃ j : Fin K, selectMinMiscount hK hs S = hs j :=
  ⟨_, rfl⟩

/-- `selectMinMiscount` achieves the minimum empirical miscount among all candidates `hs j`. -/
theorem empiricalMiscount_selectMinMiscount_le {K m : ℕ} (hK : 0 < K) (hs : Fin K → X → Bool)
    (S : Fin m → X × Bool) (j : Fin K) :
    PACLearning.empiricalMiscount (selectMinMiscount hK hs S) S ≤
      PACLearning.empiricalMiscount (hs j) S :=
  Function.argminOn_le (fun j => PACLearning.empiricalMiscount (hs j) S) Set.univ (Set.mem_univ j)

private theorem toOuterMeasure_empiricalMiscount_sub_ge_le [Fintype X] (D : PMF X) (c h : X → Bool)
    {η γ : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hγ : 0 ≤ γ) (m : ℕ) :
    (PMF.pi fun _ : Fin m => noisyLabelled D c η hη0 hη1).toOuterMeasure
      {S | (m : ℝ) * γ ≤ |(PACLearning.empiricalMiscount h S : ℝ) -
        (m : ℝ) * (η + (1 - 2 * η) * disagreement D c h)|} ≤
        ENNReal.ofReal (2 * Real.exp (-2 * (m : ℝ) * γ ^ 2)) := by
  rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  have hsum (S : Fin m → X × Bool) :
      (∑ i : Fin m, if h (S i).1 = (S i).2 then (0 : ℝ) else 1) =
        (PACLearning.empiricalMiscount h S : ℝ) := by
    rw [PACLearning.empiricalMiscount, Finset.card_filter, Nat.cast_sum]
    exact sum_congr rfl fun i _ => by by_cases heq : h (S i).1 = (S i).2 <;> simp [heq]
  simpa only [noisyDisagreement_eq D c h hη0 hη1, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, hsum] using PMF.pi_sum_abs_sub_mean_ge_card_mul
      (fun _ : Fin m => noisyLabelled D c η hη0 hη1)
      (fun _ p => if h p.1 = p.2 then (0 : ℝ) else 1)
      (fun _ p _ => by split_ifs <;> norm_num) hγ

/-- **Noisy validation selection guarantee**: given `K > 0` fixed hypotheses among which some
candidate has clean disagreement at most `ε₀`, selecting the minimizer of empirical miscount on
`m_test` i.i.d. examples from `noisyLabelled D c η` (`0 ≤ η < 1 / 2`) yields clean disagreement
above `ε₀ + δ` (`δ ≥ 0`) with probability at most
`2 * K * exp (-m_test * (1 - 2 * η)² * δ² / 2)`. -/
theorem toOuterMeasure_lt_disagreement_selectMinMiscount_le [Fintype X] (D : PMF X) (c : X → Bool)
    {η : ℝ} (hη0 : 0 ≤ η) (hη : η < 1 / 2) {K : ℕ} (hK : 0 < K) (hs : Fin K → X → Bool)
    {ε₀ δ : ℝ} (hδ : 0 ≤ δ) (hex : ∃ j : Fin K, disagreement D c (hs j) ≤ ε₀) (m_test : ℕ) :
    (PMF.pi fun _ : Fin m_test => noisyLabelled D c η hη0 (by linarith)).toOuterMeasure
      {S | ε₀ + δ < disagreement D c (selectMinMiscount hK hs S)} ≤
        K * ENNReal.ofReal (2 * Real.exp (-(m_test * (1 - 2 * η) ^ 2 * δ ^ 2) / 2)) := by
  have hη1 : η ≤ 1 := by linarith
  set P := PMF.pi fun _ : Fin m_test => noisyLabelled D c η hη0 hη1
  set γ : ℝ := (1 - 2 * η) * δ / 2
  have hpos : 0 < 1 - 2 * η := by linarith
  have hγ : 0 ≤ γ := by positivity
  let bad (j : Fin K) : Set (Fin m_test → X × Bool) :=
    {S | (m_test : ℝ) * γ ≤ |(PACLearning.empiricalMiscount (hs j) S : ℝ) -
      (m_test : ℝ) * (η + (1 - 2 * η) * disagreement D c (hs j))|}
  have hcover : {S | ε₀ + δ < disagreement D c (selectMinMiscount hK hs S)} ⊆
      ⋃ j ∈ (Finset.univ : Finset (Fin K)), bad j := by
    intro S hS
    by_contra hnot
    simp only [Set.mem_iUnion, Finset.mem_univ, forall_const, not_exists, bad,
      Set.mem_ofPred_eq, not_le] at hnot
    obtain ⟨j₀, hj₀⟩ := hex
    obtain ⟨j₁, hj₁⟩ := selectMinMiscount_mem hK hs S
    have hmin : (PACLearning.empiricalMiscount (hs j₁) S : ℝ) ≤
        (PACLearning.empiricalMiscount (hs j₀) S : ℝ) := by
      exact_mod_cast hj₁ ▸ empiricalMiscount_selectMinMiscount_le hK hs S j₀
    have h2γ : 2 * ((m_test : ℝ) * γ) = (m_test : ℝ) * (1 - 2 * η) * δ := by
      simp only [γ]
      ring
    have hlt := lt_of_mul_lt_mul_left (by
        linarith [(abs_lt.mp (hnot j₁)).1, (abs_lt.mp (hnot j₀)).2] :
        (m_test : ℝ) * (1 - 2 * η) * disagreement D c (hs j₁) <
          (m_test : ℝ) * (1 - 2 * η) * (disagreement D c (hs j₀) + δ))
      (mul_nonneg (Nat.cast_nonneg m_test) hpos.le)
    rw [Set.mem_ofPred_eq, hj₁] at hS
    linarith
  calc P.toOuterMeasure {S | ε₀ + δ < disagreement D c (selectMinMiscount hK hs S)}
      ≤ P.toOuterMeasure (⋃ j ∈ (Finset.univ : Finset (Fin K)), bad j) := measure_mono hcover
    _ ≤ ∑ j : Fin K, P.toOuterMeasure (bad j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j : Fin K, ENNReal.ofReal (2 * Real.exp (-(m_test * (1 - 2 * η) ^ 2 * δ ^ 2) / 2)) :=
        sum_le_sum fun j _ => (toOuterMeasure_empiricalMiscount_sub_ge_le D c (hs j) hη0 hη1 hγ
          m_test).trans_eq (by
            congr 3
            simp only [γ]
            ring)
    _ = K * ENNReal.ofReal (2 * Real.exp (-(m_test * (1 - 2 * η) ^ 2 * δ ^ 2) / 2)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Run the statistical query learner `A` under an unknown classification noise rate bounded by
`η_b` (grid-search and validation scheme after [Kearns1998]): evaluate `simulateNoisy` on `train`
across all `K` candidate noise rates of `noiseRateGrid η_b K` and return the candidate minimizing
empirical miscount on `test`. -/
@[expose] noncomputable def simulateUnknownNoise {m m_test : ℕ} (η_b : ℝ) {K : ℕ} (hK : 0 < K)
    (q : ℕ) (train : Fin q → Fin m → X × Bool) (test : Fin m_test → X × Bool)
    (A : Algorithm X) : X → Bool :=
  selectMinMiscount hK (fun j => simulateNoisy (noiseRateGrid η_b K j) q train A) test

private theorem disagreement_nonneg [Fintype X] (D : PMF X) (f g : X → Bool) :
    0 ≤ disagreement D f g :=
  sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

private theorem ennreal_exp_half_le_eighth {m : ℕ} {a b r : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ENNReal.ofReal (2 * Real.exp (-(m * b ^ 2 * (r / 2) ^ 2) / 2)) ≤
      ENNReal.ofReal (2 * Real.exp (-(m * a ^ 2 * r ^ 2) / 8)) := by
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
  have hsq : a ^ 2 ≤ b ^ 2 := by nlinarith
  have hcoef : 0 ≤ (m : ℝ) * r ^ 2 := by positivity
  nlinarith

/-- **Simulating statistical queries under unknown random classification noise** (unregistered
finite-sample semantic simulation step after [Kearns1998] and [AngluinLaird1988]): if `A` learns
`C` under `D` from at most `q` queries of tolerance `τ` with error `ε / 2`, then for any noise-rate
upper bound `η_b < 1 / 2` and grid size `K > 0` satisfying `2 * η_b ≤ K * (1 - 2 * η_b) * τ`,
running `simulateUnknownNoise` on `q` training blocks of size `m > 0` and an independent validation
sample of size `m_test` drawn from `noisyLabelled D c η` succeeds with clean disagreement at most
`ε` for every `η ∈ [0, η_b]`, except with probability at most
`2 * q * exp (-m * (1 - 2 * η_b)² * τ² / 8) + 2 * K * exp (-m_test * (1 - 2 * η_b)² * ε² / 8)`. -/
theorem Learns.toOuterMeasure_lt_disagreement_simulateUnknownNoise_le [Fintype X] {A : Algorithm X}
    {D : PMF X} {C : ConceptClass X Bool} {τ ε : ℝ} (hA : Learns A D C τ (ε / 2)) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {c : X → Bool} (hc : c ∈ C)
    {η η_b : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ η_b) (hηb : η_b < 1 / 2)
    {K : ℕ} (hK : 0 < K) (hgrid : 2 * η_b ≤ K * (1 - 2 * η_b) * τ)
    (m : ℕ) (hm : 0 < m) (m_test : ℕ) :
    ((PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m =>
        noisyLabelled D c η hη0 (by linarith)).bind fun train =>
      (PMF.pi fun _ : Fin m_test => noisyLabelled D c η hη0 (by linarith)).map
        fun test => (train, test)).toOuterMeasure
      {p | ε < disagreement D c (simulateUnknownNoise η_b hK q p.1 p.2 A)} ≤
        q * ENNReal.ofReal (2 * Real.exp (-(m * (1 - 2 * η_b) ^ 2 * τ ^ 2) / 8)) +
          K * ENNReal.ofReal (2 * Real.exp (-(m_test * (1 - 2 * η_b) ^ 2 * ε ^ 2) / 8)) := by
  have hηb0 : 0 ≤ η_b := hη0.trans hη
  have hη1 : η ≤ 1 := by linarith
  have hpos_b : 0 < 1 - 2 * η_b := by linarith
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hτ : 0 ≤ τ := hA.1
  have hε : 0 ≤ ε := by
    have hdis := hA.learnsStateless.2 c hc (expect D c) fun φ => by simp [hτ]
    linarith [disagreement_nonneg D c (run A (expect D c))]
  obtain ⟨j₀, hj₀⟩ := exists_abs_noiseRateGrid_sub_le hη0 hη hK
  set η₀ := noiseRateGrid η_b K j₀
  have hη₀0 : 0 ≤ η₀ := div_nonneg (mul_nonneg (by positivity) hηb0) (Nat.cast_nonneg K)
  have hη₀_le : η₀ ≤ η_b := noiseRateGrid_le hηb0 K j₀
  have hbias : 2 * |η₀ - η| + |1 - 2 * η₀| * (τ / 2) ≤ |1 - 2 * η₀| * τ := by
    rw [abs_of_pos (by linarith : 0 < 1 - 2 * η₀)]
    have hgap : 2 * |η₀ - η| ≤ (1 - 2 * η_b) * τ / 2 := by
      calc 2 * |η₀ - η| ≤ (2 * η_b) / (2 * K) :=
            (mul_le_mul_of_nonneg_left hj₀ zero_le_two).trans_eq (by ring)
        _ ≤ (K * (1 - 2 * η_b) * τ) / (2 * K) := div_le_div_of_nonneg_right hgrid (by positivity)
        _ = (1 - 2 * η_b) * τ / 2 := by field_simp [hKR.ne']
    nlinarith
  let P_train := PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => noisyLabelled D c η hη0 hη1
  let P_test := PMF.pi fun _ : Fin m_test => noisyLabelled D c η hη0 hη1
  let pre : Set (Fin q → Fin m → X × Bool) :=
    {train | disagreement D c (simulateNoisy η₀ q train A) ≤ ε / 2}
  have hstep (train : Fin q → Fin m → X × Bool) (_ : train ∈ P_train.support)
      (htrain : train ∈ pre) :
      (P_test.map fun test => (train, test)).toOuterMeasure
        {p | ε < disagreement D c (simulateUnknownNoise η_b hK q p.1 p.2 A)} ≤
        K * ENNReal.ofReal (2 * Real.exp (-(m_test * (1 - 2 * η_b) ^ 2 * ε ^ 2) / 8)) := by
    rw [PMF.toOuterMeasure_map_apply]
    have hval := toOuterMeasure_lt_disagreement_selectMinMiscount_le D c hη0
      (lt_of_le_of_lt hη hηb) hK (fun j => simulateNoisy (noiseRateGrid η_b K j) q train A)
      (by linarith : 0 ≤ ε / 2) ⟨j₀, htrain⟩ m_test
    rw [add_halves] at hval
    exact hval.trans (mul_le_mul_right (ennreal_exp_half_le_eighth hpos_b.le (by linarith)) _)
  have hpre : P_train.toOuterMeasure preᶜ ≤
      q * ENNReal.ofReal (2 * Real.exp (-(m * (1 - 2 * η_b) ^ 2 * τ ^ 2) / 8)) := by
    have htr := toOuterMeasure_lt_disagreement_simulateNoisy_of_bias_le hA hq hc hη0 hη1 hη₀0
      (by linarith) (ne_of_lt (hη₀_le.trans_lt hηb)) (by linarith : 0 ≤ τ / 2) hbias m hm
    have hcompl : preᶜ = {train | ε / 2 < disagreement D c (simulateNoisy η₀ q train A)} :=
      Set.ext fun _ => by simp [pre, not_le]
    rw [hcompl]
    exact htr.trans (mul_le_mul_right (ennreal_exp_half_le_eighth hpos_b.le (by linarith)) _)
  exact (PMF.toOuterMeasure_bind_failure_le P_train _ pre _ _ hstep).trans (add_le_add hpre le_rfl)

/-! ### Non-vacuity witness -/

/-- Non-vacuity check for `Learns.toOuterMeasure_lt_disagreement_simulateUnknownNoise_le` at
`η_b = τ = ε = 1 / 4`, `K = 4`, `m = 4096`, `m_test = 8192`: a 1-query learner for the two
constant Boolean concepts achieves failure probability `< 1` for every `η ∈ [0, 1 / 4]`. -/
private example :
    ∃ A : Algorithm Bool, OracleComp.IsQueryBounded A 1 ∧
      ∀ {η : ℝ} (hη0 : 0 ≤ η) (hη : η ≤ 1 / 4) {c : Bool → Bool},
        c ∈ ({fun _ => false, fun _ => true} : ConceptClass Bool Bool) →
        ((PMF.pi fun _ : Fin 1 => PMF.pi fun _ : Fin 4096 =>
            noisyLabelled (PMF.uniformOfFintype Bool) c η hη0 (by linarith)).bind fun train =>
          (PMF.pi fun _ : Fin 8192 =>
            noisyLabelled (PMF.uniformOfFintype Bool) c η hη0 (by linarith)).map
              fun test => (train, test)).toOuterMeasure
          {p | (1 / 4 : ℝ) < disagreement (PMF.uniformOfFintype Bool) c
            (simulateUnknownNoise (1 / 4) (by norm_num : 0 < 4) 1 p.1 p.2 A)} < 1 := by
  classical
  let φ : Query Bool := ⟨fun _ y => if y then 1 else -1, fun _ y => by cases y <;> norm_num⟩
  let A : OracleComp (spec Bool) (Bool → Bool) :=
    OracleComp.query φ >>= fun a => pure (fun _ => decide (0 ≤ a))
  have hq : OracleComp.IsQueryBounded A 1 :=
    OracleComp.IsCostBounded.liftBind φ _ 0 fun _ => OracleComp.IsCostBounded.pure _ 0
  have hA : Learns A (PMF.uniformOfFintype Bool) {fun _ => false, fun _ => true}
      (1 / 4) ((1 / 4) / 2) := by
    refine ⟨by norm_num, ?_⟩
    intro c' hc' h hh
    obtain ⟨a, ha, rfl⟩ := Set.mem_iUnion₂.mp hh
    have hconst (b : Bool) (hb : c' = fun _ => b) : disagreement (PMF.uniformOfFintype Bool)
        (fun _ => b) (fun _ => decide (0 ≤ a)) ≤ (1 / 4) / 2 := by
      subst hb
      have hex : expect (PMF.uniformOfFintype Bool) (fun _ => b) φ = if b then 1 else -1 := by
        simp only [expect, PMF.uniformOfFintype_apply, Fintype.card_bool, Fintype.sum_bool, φ]
        cases b <;> norm_num
      have hle := abs_le.mp (show |a - expect (PMF.uniformOfFintype Bool) (fun _ => b) φ| ≤
        1 / 4 from ha)
      rw [hex] at hle
      have hdec : decide (0 ≤ a) = b := by
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not,
          decide_eq_true_eq, not_le] at hle ⊢ <;> linarith
      simp only [disagreement, hdec, ↓reduceIte, mul_zero, sum_const_zero]
      norm_num
    rcases hc' with rfl | rfl
    · exact hconst false rfl
    · exact hconst true rfl
  refine ⟨A, hq, fun {η} hη0 hη {c} hc => ?_⟩
  have hbound := hA.toOuterMeasure_lt_disagreement_simulateUnknownNoise_le hq hc hη0 hη
    (by norm_num : (1 / 4 : ℝ) < 1 / 2) (by norm_num : 0 < 4) (by norm_num) 4096 (by norm_num) 8192
  have hexp (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp x])
  refine lt_of_le_of_lt hbound ?_
  ennreal_to_real
  have h8 := hexp 8 (by norm_num)
  have h16 := hexp 16 (by norm_num)
  norm_num
  linarith

end Cslib.MachineLearning.StatisticalQuery
