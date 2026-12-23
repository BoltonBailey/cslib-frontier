/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.StatisticalQuery.Simulation
public import CslibFrontier.Privacy.DifferentialPrivacy.DiscreteLaplace
public import CslibFrontier.Privacy.DifferentialPrivacy.Hamming
public import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Information-theoretic private statistical query simulation

This module formalizes an **independent finite-sample, information-theoretic** pure-DP simulation
of adaptive statistical query (SQ) learners [Kearns1998] on fresh disjoint blocks, inspired by the
statistical query reduction in [Vadhan2016, §8.2, p. 68] (originally due to Blum, Dwork, McSherry,
and Nissim) using discrete Laplace noise [CanonneKamathSteinke2020].

### Scope and relation to [Vadhan2016, §8.2, Theorem 8.4]

[Vadhan2016, §8.2, Theorem 8.4] asserts that every concept class *efficiently* PAC learnable in the
statistical query model is *efficiently* and privately PAC learnable (over all distributions on
`{0, 1}ᵈ`). This module does **not** claim to formalize Theorem 8.4:

* **No running-time / efficiency bound:** learners are semantic `OracleComp` programs and
  `PMF`-valued Markov kernels; polynomial runtime and exact discrete-Laplace sampler cost are not
  modelled, leaving the computational-efficiency statement of [Vadhan2016, §8.2, Theorem 8.4] open.
* **Domain & distribution quantification:** `privateSimulateLearner` is independent of the
  distribution `D` and is proved simultaneously `(ε_dp, 0)`-DP and `(ε_err, δ_conf)`-accurate both
  for fixed-`D` SQ learners (`realizable D C`, matching `StatisticalQuery.Simulation`) and
  uniformly over all realizable probability measures on a finite measurable domain `X`
  (`realizableDistributions C`, when `∀ D : PMF X, Learns A D C τ ε_err`).
* **Discrete-Laplace quantization on disjoint blocks:** each `[-1, 1]`-valued query sum on an
  `m`-example block is quantized to `⌊(∑ φ) / 2⌋` (Hamming sensitivity `≤ 1`) and perturbed with
  `discreteLaplace (1 / ε_dp)` [CanonneKamathSteinke2020] on `q` fresh disjoint blocks, giving
  pure `(ε_dp, 0)`-DP with zero `q`-factor composition loss in `ε_dp`.

## Main definitions

* `Cslib.Privacy.quantizedQuerySum`: integer-quantized sum of a statistical query on a block.
* `Cslib.Privacy.perturbedEmpirical`: quantized empirical mean perturbed by an integer noise draw.
* `Cslib.Privacy.privateEmpirical`: `(ε, 0)`-differentially private empirical statistical query
  answer on a block of examples.
* `Cslib.Privacy.privateSimulateDet`: deterministic run of an SQ algorithm on blocks given a noise
  vector (via `StatisticalQuery.simulateWith`).
* `Cslib.Privacy.privateSimulate`: randomized private block simulation of an SQ algorithm (via
  `StatisticalQuery.simulatePMF`).
* `Cslib.Privacy.privateSimulateLearnerDet`, `Cslib.Privacy.privateSimulateLearner`: the private
  randomized learner on `q * m` labelled examples.

## Main results

* `Cslib.Privacy.sensitivity_quantizedQuerySum`: `quantizedQuerySum` has Hamming sensitivity `≤ 1`.
* `Cslib.Privacy.differentiallyPrivate_privateEmpirical`: single-block `(ε, 0)`-privacy.
* `Cslib.Privacy.differentiallyPrivate_privateSimulateLearner`,
  `Cslib.Privacy.differentiallyPrivateWithValidBudget_privateSimulateLearner`: worst-case
  `(ε, 0)`-privacy of the adaptive `q`-block simulation.
* `Cslib.Privacy.toOuterMeasure_privateEmpirical_notMem_valid_le`: single-query accuracy tail.
* `Cslib.Privacy.toOuterMeasure_lt_disagreement_privateSimulate_le`: adaptive disagreement tail.
* `Cslib.Privacy.privateSimulateLearner_dp_and_accuracy`,
  `Cslib.Privacy.privateSimulateLearner_dp_and_accuracy_of_sampleSize`: coupled pure-DP and
  `(ε_err, δ_conf)`-accuracy of `privateSimulateLearner` for `realizable D C`.
* `Cslib.Privacy.privateSimulateLearner_dp_and_accuracy_realizable`,
  `Cslib.Privacy.privateSimulateLearner_dp_and_accuracy_realizable_of_sampleSize`:
  distribution-free coupled pure-DP and `(ε_err, δ_conf)`-accuracy of `privateSimulateLearner`
  over all of `realizableDistributions C`.
* `Cslib.Privacy.lintegral_privateSimulateLearnerDet_eq`,
  `Cslib.Privacy.privateSimulateLearner_error_bound`,
  `Cslib.Privacy.privateSimulateLearner_error_bound_realizable`: Fubini bridge equating the
  `IsRPACLearnerFor` randomness-space integral of `(PMF.iid (discreteLaplace (1 / ε_dp) _),
  privateSimulateLearnerDet)` with the kernel failure probability of `privateSimulateLearner`.

## References

* [Vadhan2016] (background: §8.2, p. 68; Theorem 8.4 computational efficiency remains open)
* [Kearns1998]
* [CanonneKamathSteinke2020]
-/

public section

namespace Cslib.Privacy

open Finset MeasureTheory Cslib.MachineLearning Cslib.MachineLearning.StatisticalQuery
open Cslib.MachineLearning.PACLearning Cslib.Probability
open scoped ENNReal NNReal

variable {X : Type}

/-! ### Private single-block empirical statistical query -/

/-- Integer-quantized sum `⌊(∑ k, φ (s k).1 (s k).2) / 2⌋` of a statistical query `φ` on a block
`s` of `m` labelled examples. Since `|φ x y| ≤ 1`, changing one example shifts the unquantized
sum by at most `2`, so this integer query has Hamming sensitivity at most `1`. -/
noncomputable def quantizedQuerySum {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) : ℤ :=
  ⌊(∑ k, φ (s k).1 (s k).2) / 2⌋

/-- Specification equation for `quantizedQuerySum`. -/
@[simp] theorem quantizedQuerySum_eq {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) :
    quantizedQuerySum φ s = ⌊(∑ k, φ (s k).1 (s k).2) / 2⌋ := by
  rfl

private theorem abs_floor_sub_floor_le_one {a b : ℝ} (h : |a - b| ≤ 1) :
    |((⌊a⌋ : ℤ) : ℝ) - ((⌊b⌋ : ℤ) : ℝ)| ≤ 1 := by
  have hab : a ≤ b + 1 := by linarith [(abs_sub_le_iff.mp h).1]
  have hba : b ≤ a + 1 := by linarith [(abs_sub_le_iff.mp h).2]
  have h1 : ⌊a⌋ ≤ ⌊b⌋ + 1 := by
    simpa only [Int.floor_add_one] using Int.floor_mono hab
  have h2 : ⌊b⌋ ≤ ⌊a⌋ + 1 := by
    simpa only [Int.floor_add_one] using Int.floor_mono hba
  rw [abs_sub_le_iff]
  constructor <;> exact_mod_cast (by omega : _ ≤ _)

/-- Changing one labelled example changes `quantizedQuerySum φ` by at most `1`. -/
theorem sensitivity_quantizedQuerySum {m : ℕ} (φ : Query X) :
    Sensitivity HammingAdjacent (fun s : Fin m → X × Bool => (quantizedQuerySum φ s : ℝ)) 1 := by
  intro s₁ s₂ hadj
  refine abs_floor_sub_floor_le_one ?_
  by_cases heq : s₁ = s₂
  · subst heq; simp
  obtain ⟨i, hi⟩ := Function.ne_iff.mp heq
  have hdiff :
      (∑ k, φ (s₁ k).1 (s₁ k).2) - (∑ k, φ (s₂ k).1 (s₂ k).2) =
        φ (s₁ i).1 (s₁ i).2 - φ (s₂ i).1 (s₂ i).2 := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · intro k _ hk
      rw [hadj.eq_of_ne hi hk, sub_self]
    · simp
  have h2 : |φ (s₁ i).1 (s₁ i).2 - φ (s₂ i).1 (s₂ i).2| ≤ 2 :=
    (abs_sub _ _).trans
      (by linarith [φ.abs_le_one (s₁ i).1 (s₁ i).2, φ.abs_le_one (s₂ i).1 (s₂ i).2])
  rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), hdiff]
  linarith

/-- Perturbed empirical mean `(2 * (quantizedQuerySum φ s + z) + 1) / m` obtained from a block `s`
and an integer noise draw `z`. The `+ 1` midpoint keeps quantization error at most `1 / m`. -/
noncomputable def perturbedEmpirical {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) (z : ℤ) : ℝ :=
  (2 * ((quantizedQuerySum φ s + z : ℤ) : ℝ) + 1) / m

/-- Specification equation for `perturbedEmpirical`. -/
@[simp] theorem perturbedEmpirical_eq {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) (z : ℤ) :
    perturbedEmpirical φ s z = (2 * ((quantizedQuerySum φ s + z : ℤ) : ℝ) + 1) / m := by
  rfl

/-- `perturbedEmpirical φ s z` differs from `empirical φ s` by at most `(1 + 2 |z|) / m` (for
`m = 0`, both sides equal `0`). -/
theorem abs_perturbedEmpirical_sub_empirical_le {m : ℕ} (φ : Query X)
    (s : Fin m → X × Bool) (z : ℤ) :
    |perturbedEmpirical φ s z - empirical φ s| ≤ (1 + 2 * |(z : ℝ)|) / m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [perturbedEmpirical, empirical]
  set u : ℝ := ∑ k, φ (s k).1 (s k).2
  have hround : |2 * (⌊u / 2⌋ : ℝ) + 1 - u| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [Int.floor_le (u / 2), Int.lt_floor_add_one (u / 2)]
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnum : perturbedEmpirical φ s z - empirical φ s =
      ((2 * (⌊u / 2⌋ : ℝ) + 1 - u) + 2 * (z : ℝ)) / m := by
    simp only [perturbedEmpirical, empirical, quantizedQuerySum, u, Int.cast_add]
    ring
  rw [hnum, abs_div, abs_of_pos hmR]
  refine div_le_div_of_nonneg_right ?_ hmR.le
  calc |(2 * (⌊u / 2⌋ : ℝ) + 1 - u) + 2 * (z : ℝ)|
      ≤ |2 * (⌊u / 2⌋ : ℝ) + 1 - u| + |2 * (z : ℝ)| := abs_add_le _ _
    _ = |2 * (⌊u / 2⌋ : ℝ) + 1 - u| + 2 * |(z : ℝ)| := by
          rw [abs_mul (2 : ℝ) (z : ℝ), abs_of_pos (a := (2 : ℝ)) (by norm_num)]
    _ ≤ 1 + 2 * |(z : ℝ)| := add_le_add hround le_rfl

/-- The `(ε, 0)`-differentially private empirical answer to a statistical query `φ` on a block `s`
of `m` labelled examples, using discrete Laplace noise of scale `1 / ε`. -/
noncomputable def privateEmpirical {m : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : Query X)
    (s : Fin m → X × Bool) : PMF ℝ :=
  (addNoise (quantizedQuerySum φ) (discreteLaplace (1 / ε) (by positivity)) s).map
    fun w : ℤ => (2 * (w : ℝ) + 1) / m

/-- `privateEmpirical` is the pushforward of `discreteLaplace (1 / ε)` by `perturbedEmpirical`. -/
theorem privateEmpirical_eq_map_discreteLaplace {m : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : Query X)
    (s : Fin m → X × Bool) :
    privateEmpirical hε φ s =
      (discreteLaplace (1 / ε) (by positivity)).map (perturbedEmpirical φ s) := by
  ext r
  rw [privateEmpirical, PMF.map_apply, PMF.map_apply,
    ← (Equiv.addLeft (quantizedQuerySum φ s)).tsum_eq
      (fun w => if r = (2 * (w : ℝ) + 1) / m then
        addNoise (quantizedQuerySum φ) (discreteLaplace (1 / ε) (by positivity)) s w else 0)]
  refine tsum_congr fun z => ?_
  simp only [Equiv.coe_addLeft, addNoise_apply, add_sub_cancel_left, perturbedEmpirical]
  rfl

/-- `privateEmpirical` is `(ε, 0)`-differentially private under `HammingAdjacent`. -/
theorem differentiallyPrivate_privateEmpirical {m : ℕ} {ε : ℝ} (hε : 0 < ε) (φ : Query X) :
    DifferentiallyPrivate HammingAdjacent (privateEmpirical (m := m) hε φ) ε 0 := by
  exact (differentiallyPrivate_addNoise_discreteLaplace (Δ := 1) one_pos
    (sensitivity_quantizedQuerySum φ) hε).map (fun w : ℤ => (2 * (w : ℝ) + 1) / m)

private theorem toOuterMeasure_privateEmpirical_sub_empirical_gt_le {m : ℕ} (hm : 0 < m)
    {ε : ℝ} (hε : 0 < ε) (φ : Query X) (s : Fin m → X × Bool) {η : ℝ} :
    (privateEmpirical hε φ s).toOuterMeasure {a | η < |a - empirical φ s|} ≤
      ENNReal.ofReal (2 * Real.exp (-ε * (m * η / 2 - 1 / 2))) := by
  by_cases ha : 0 ≤ m * η / 2 - 1 / 2
  · have hsub :
        (perturbedEmpirical φ s) ⁻¹' {a | η < |a - empirical φ s|} ⊆
          {z : ℤ | m * η / 2 - 1 / 2 < |(z : ℝ)|} := by
      intro z hz
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hz ⊢
      have hlt : η < (1 + 2 * |(z : ℝ)|) / m :=
        hz.trans_le (abs_perturbedEmpirical_sub_empirical_le φ s z)
      have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have := (lt_div_iff₀ hmR).mp hlt
      linarith
    rw [privateEmpirical_eq_map_discreteLaplace, PMF.toOuterMeasure_map_apply]
    refine (measure_mono hsub).trans ?_
    simpa only [show -(m * η / 2 - 1 / 2) / (1 / ε) = -ε * (m * η / 2 - 1 / 2) by field_simp] using
      discreteLaplace_toOuterMeasure_lt_abs_le (1 / ε) (by positivity) ha
  · push Not at ha
    have hexp : 1 ≤ Real.exp (-ε * (m * η / 2 - 1 / 2)) := Real.one_le_exp (by nlinarith)
    have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * Real.exp (-ε * (m * η / 2 - 1 / 2))) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact (PMF.toOuterMeasure_le_one _ _).trans h2

/-- **Single-query private accuracy**: on `m > 0` independent examples of target `c` under `D`,
`privateEmpirical hε φ` falls outside tolerance `τ ≥ 0` of `expect D c φ` with probability at most
`2 exp (-m τ² / 8) + 2 exp (-ε (m τ / 4 - 1 / 2))`. -/
theorem toOuterMeasure_privateEmpirical_notMem_valid_le [Fintype X] (D : PMF X) (c : X → Bool)
    {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) (φ : Query X) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((PMF.pi fun _ : Fin m => labelled D c).bind fun s => privateEmpirical hε φ s).toOuterMeasure
      {a | a ∉ valid D c τ φ} ≤
        ENNReal.ofReal (2 * Real.exp (-(m * τ ^ 2) / 8)) +
          ENNReal.ofReal (2 * Real.exp (-ε * (m * τ / 4 - 1 / 2))) := by
  have hstep : ∀ s ∈ (PMF.pi fun _ : Fin m => labelled D c).support,
      s ∈ {s | empirical φ s ∈ valid D c (τ / 2) φ} →
      (privateEmpirical hε φ s).toOuterMeasure {a | a ∉ valid D c τ φ} ≤
        ENNReal.ofReal (2 * Real.exp (-ε * (m * τ / 4 - 1 / 2))) := by
    intro s _ hs
    have hsub : {a | a ∉ valid D c τ φ} ⊆ {a | τ / 2 < |a - empirical φ s|} := by
      intro a ha
      simp only [valid, Set.mem_ofPred_eq, not_le] at hs ha ⊢
      linarith [abs_sub_le a (empirical φ s) (expect D c φ)]
    refine (measure_mono hsub).trans ?_
    simpa only [show (m : ℝ) * (τ / 2) / 2 - 1 / 2 = m * τ / 4 - 1 / 2 by ring] using
      toOuterMeasure_privateEmpirical_sub_empirical_gt_le hm hε φ s (η := τ / 2)
  refine (PMF.toOuterMeasure_bind_failure_le _ _ {s | empirical φ s ∈ valid D c (τ / 2) φ} _ _
    hstep).trans ?_
  rw [Set.compl_ofPred]
  refine add_le_add ?_ le_rfl
  simpa only [show -((m : ℝ) * (τ / 2) ^ 2) / 2 = -(m * τ ^ 2) / 8 by ring] using
    toOuterMeasure_empirical_notMem_valid_le D c m hm φ (by linarith : 0 ≤ τ / 2)

/-! ### Adaptive private block simulation -/

/-- Deterministic run of the statistical query program `A` on `n` blocks of `m` labelled examples
using the pre-sampled integer noise vector `noise : Fin n → ℤ`. Once the blocks run out, remaining
calls are answered by `0`. -/
noncomputable def privateSimulateDet {m : ℕ} {α : Type} (n : ℕ) (noise : Fin n → ℤ)
    (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) : α :=
  simulateWith (fun φ (p : (Fin m → X × Bool) × ℤ) => perturbedEmpirical φ p.1 p.2)
    n (fun j => (blocks j, noise j)) A

/-- `privateSimulateDet` is `simulateWith` instantiated with `perturbedEmpirical`. -/
theorem privateSimulateDet_eq_simulateWith {m : ℕ} {α : Type} (n : ℕ) (noise : Fin n → ℤ)
    (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) :
    privateSimulateDet n noise blocks A =
      simulateWith (fun φ (p : (Fin m → X × Bool) × ℤ) => perturbedEmpirical φ p.1 p.2)
        n (fun j => (blocks j, noise j)) A := by
  rfl

@[simp] theorem privateSimulateDet_pure {m : ℕ} {α : Type} (n : ℕ) (noise : Fin n → ℤ)
    (blocks : Fin n → Fin m → X × Bool) (a : α) :
    privateSimulateDet n noise blocks (pure a : OracleComp (spec X) α) = a :=
  simulateWith_pure _ n _ a

@[simp] theorem privateSimulateDet_zero_query_bind {m : ℕ} {α : Type} (noise : Fin 0 → ℤ)
    (blocks : Fin 0 → Fin m → X × Bool) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    privateSimulateDet 0 noise blocks (OracleComp.query φ >>= next) =
      OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0) :=
  simulateWith_zero_query_bind _ _ φ next

@[simp] theorem privateSimulateDet_query_bind {m : ℕ} {α : Type} (n : ℕ)
    (noise : Fin (n + 1) → ℤ) (blocks : Fin (n + 1) → Fin m → X × Bool)
    (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    privateSimulateDet (n + 1) noise blocks (OracleComp.query φ >>= next) =
      privateSimulateDet n (Fin.tail noise) (Fin.tail blocks)
        (next (perturbedEmpirical φ (blocks 0) (noise 0))) := by
  rw [privateSimulateDet, simulateWith_query_bind]
  rfl

/-- Randomized private simulation of the statistical query program `A` on `n` blocks of `m`
labelled examples, perturbing each block's quantized query sum with independent
`discreteLaplace (1 / ε)` noise. -/
noncomputable def privateSimulate {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type}
    (n : ℕ) (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) : PMF α :=
  simulatePMF (privateEmpirical hε) n blocks A

/-- `privateSimulate` is `simulatePMF` instantiated with `privateEmpirical hε`. -/
theorem privateSimulate_eq_simulatePMF {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type}
    (n : ℕ) (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) :
    privateSimulate hε n blocks A = simulatePMF (privateEmpirical hε) n blocks A := by
  rfl

@[simp] theorem privateSimulate_pure {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type} (n : ℕ)
    (blocks : Fin n → Fin m → X × Bool) (a : α) :
    privateSimulate hε n blocks (pure a : OracleComp (spec X) α) = PMF.pure a :=
  simulatePMF_pure _ n blocks a

@[simp] theorem privateSimulate_zero_query_bind {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type}
    (blocks : Fin 0 → Fin m → X × Bool) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    privateSimulate hε 0 blocks (OracleComp.query φ >>= next) =
      PMF.pure (OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0)) :=
  simulatePMF_zero_query_bind (privateEmpirical hε) blocks φ next

@[simp] theorem privateSimulate_query_bind {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type} (n : ℕ)
    (blocks : Fin (n + 1) → Fin m → X × Bool) (φ : Query X)
    (next : ℝ → OracleComp (spec X) α) :
    privateSimulate hε (n + 1) blocks (OracleComp.query φ >>= next) =
      (privateEmpirical hε φ (blocks 0)).bind fun a =>
        privateSimulate hε n (Fin.tail blocks) (next a) :=
  simulatePMF_query_bind (privateEmpirical hε) n blocks φ next

/-- `privateSimulate` is the pushforward of `PMF.iid (discreteLaplace (1 / ε) _) n` through
`privateSimulateDet`. -/
theorem privateSimulate_eq_map_iid {m : ℕ} {ε : ℝ} (hε : 0 < ε) {α : Type} :
    ∀ (n : ℕ) (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α),
      privateSimulate hε n blocks A =
        (PMF.iid (discreteLaplace (1 / ε) (by positivity)) n).map
          fun noise => privateSimulateDet n noise blocks A
  | 0, blocks, .pure a => by
      change privateSimulate hε 0 blocks (pure a) =
        (PMF.iid (discreteLaplace (1 / ε) (by positivity)) 0).map
          fun noise => privateSimulateDet 0 noise blocks (pure a)
      simp [PMF.iid]
  | 0, blocks, .liftBind φ next => by
      change privateSimulate hε 0 blocks (OracleComp.query φ >>= next) =
        (PMF.iid (discreteLaplace (1 / ε) (by positivity)) 0).map
          fun noise => privateSimulateDet 0 noise blocks (OracleComp.query φ >>= next)
      simp [PMF.iid]
  | n + 1, blocks, .pure a => by
      change privateSimulate hε (n + 1) blocks (pure a) =
        (PMF.iid (discreteLaplace (1 / ε) (by positivity)) (n + 1)).map
          fun noise => privateSimulateDet (n + 1) noise blocks (pure a)
      simp [PMF.map, Function.comp_def]
  | n + 1, blocks, .liftBind φ next => by
      change privateSimulate hε (n + 1) blocks (OracleComp.query φ >>= next) =
        (PMF.iid (discreteLaplace (1 / ε) (by positivity)) (n + 1)).map
          fun noise => privateSimulateDet (n + 1) noise blocks (OracleComp.query φ >>= next)
      rw [privateSimulate_query_bind, privateEmpirical_eq_map_discreteLaplace, PMF.bind_map,
        show PMF.iid (discreteLaplace (1 / ε) (by positivity)) (n + 1) =
          (discreteLaplace (1 / ε) (by positivity)).bind fun z =>
            (PMF.iid (discreteLaplace (1 / ε) (by positivity)) n).map (Fin.cons z) from rfl,
        PMF.map_bind]
      refine congrArg ((discreteLaplace (1 / ε) (by positivity)).bind ·) (funext fun z => ?_)
      rw [PMF.map_comp]
      simpa only [Function.comp_def, privateSimulateDet_query_bind, Fin.cons_zero, Fin.tail_cons]
        using privateSimulate_eq_map_iid hε n (Fin.tail blocks)
          (next (perturbedEmpirical φ (blocks 0) z))

/-- The deterministic randomized-learner family on `q * m` labelled examples indexed by noise
vector `noise : Fin q → ℤ`, splitting the sample via `finProdFinEquiv` and running
`privateSimulateDet`. -/
noncomputable def privateSimulateLearnerDet (A : Algorithm X) (q m : ℕ) (noise : Fin q → ℤ) :
    Learner X Bool (q * m) :=
  fun S => privateSimulateDet q noise (fun j k => S (finProdFinEquiv (j, k))) A

/-- Evaluating `privateSimulateLearnerDet` splits the sample via `finProdFinEquiv` and runs
`privateSimulateDet`. -/
@[simp] theorem privateSimulateLearnerDet_apply (A : Algorithm X) (q m : ℕ) (noise : Fin q → ℤ)
    (S : LabeledSample X Bool (q * m)) :
    privateSimulateLearnerDet A q m noise S =
      privateSimulateDet q noise (fun j k => S (finProdFinEquiv (j, k))) A := by
  rfl

/-- The private randomized learner on `q * m` labelled examples induced by simulating the
statistical query algorithm `A` on `q` disjoint blocks of `m` examples with discrete Laplace noise
of scale `1 / ε`. -/
noncomputable def privateSimulateLearner (A : Algorithm X) (q m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    LabeledSample X Bool (q * m) → PMF (X → Bool) :=
  fun S => privateSimulate hε q (fun j k => S (finProdFinEquiv (j, k))) A

/-- `privateSimulateLearner` is `privateSimulate` on the `finProdFinEquiv` block split. -/
@[simp] theorem privateSimulateLearner_eq_privateSimulate (A : Algorithm X) (q m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (S : LabeledSample X Bool (q * m)) :
    privateSimulateLearner A q m hε S =
      privateSimulate hε q (fun j k => S (finProdFinEquiv (j, k))) A := by
  rfl

/-- `privateSimulateLearner` is the pushforward of `PMF.iid (discreteLaplace (1 / ε) _) q` through
`privateSimulateLearnerDet A q m`. -/
theorem privateSimulateLearner_eq_map_iid (A : Algorithm X) (q m : ℕ) {ε : ℝ}
    (hε : 0 < ε) (S : LabeledSample X Bool (q * m)) :
    privateSimulateLearner A q m hε S =
      (PMF.iid (discreteLaplace (1 / ε) (by positivity)) q).map
        fun noise => privateSimulateLearnerDet A q m noise S :=
  privateSimulate_eq_map_iid hε q (fun j k => S (finProdFinEquiv (j, k))) A

/-! ### Differential privacy of the adaptive block simulation -/

private theorem privateSimulate_apply_le_of_block_adjacent {m : ℕ} {ε : ℝ} (hε : 0 < ε)
    {α : Type} :
    ∀ {n : ℕ} {b₁ b₂ : Fin n → Fin m → X × Bool} (A : OracleComp (spec X) α),
      (∃ j₀ : Fin n, (∀ j ≠ j₀, b₁ j = b₂ j) ∧ HammingAdjacent (b₁ j₀) (b₂ j₀)) →
      ∀ r, privateSimulate hε n b₁ A r ≤
        ENNReal.ofReal (Real.exp ε) * privateSimulate hε n b₂ A r
  | 0, _, _, _, ⟨j₀, _, _⟩, _ => Fin.elim0 j₀
  | n + 1, b₁, b₂, .pure a, _, r => by
      change privateSimulate hε (n + 1) b₁ (pure a) r ≤
        ENNReal.ofReal (Real.exp ε) * privateSimulate hε (n + 1) b₂ (pure a) r
      rw [privateSimulate_pure, privateSimulate_pure]
      exact le_mul_of_one_le_left'
        (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le))
  | n + 1, b₁, b₂, .liftBind φ next, ⟨j₀, hother, hadj⟩, r => by
      change privateSimulate hε (n + 1) b₁ (OracleComp.query φ >>= next) r ≤
        ENNReal.ofReal (Real.exp ε) *
          privateSimulate hε (n + 1) b₂ (OracleComp.query φ >>= next) r
      rw [privateSimulate_query_bind, privateSimulate_query_bind,
        PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      rcases Fin.eq_zero_or_eq_succ j₀ with rfl | ⟨j', rfl⟩
      · have htail : Fin.tail b₁ = Fin.tail b₂ :=
          funext fun j => hother j.succ (Fin.succ_ne_zero j)
        rw [htail]
        refine tsum_le_tsum fun a => ?_
        have hdp := (DifferentiallyPrivate.iff_apply_le.mp
          (differentiallyPrivate_privateEmpirical (m := m) hε φ)) hadj a
        calc privateEmpirical hε φ (b₁ 0) a * privateSimulate hε n (Fin.tail b₂) (next a) r
            ≤ (ENNReal.ofReal (Real.exp ε) * privateEmpirical hε φ (b₂ 0) a) *
                privateSimulate hε n (Fin.tail b₂) (next a) r := by gcongr
          _ = ENNReal.ofReal (Real.exp ε) *
                (privateEmpirical hε φ (b₂ 0) a *
                  privateSimulate hε n (Fin.tail b₂) (next a) r) := mul_assoc _ _ _
      · have hhead : b₁ 0 = b₂ 0 := hother 0 (Fin.succ_ne_zero j').symm
        rw [hhead]
        have htail_adj : ∃ j₀' : Fin n,
            (∀ j ≠ j₀', Fin.tail b₁ j = Fin.tail b₂ j) ∧
              HammingAdjacent (Fin.tail b₁ j₀') (Fin.tail b₂ j₀') :=
          ⟨j', fun j hj => hother j.succ (by simpa [Fin.succ_inj] using hj), hadj⟩
        refine tsum_le_tsum fun a => ?_
        have hrec := privateSimulate_apply_le_of_block_adjacent hε (next a) htail_adj r
        calc privateEmpirical hε φ (b₂ 0) a * privateSimulate hε n (Fin.tail b₁) (next a) r
            ≤ privateEmpirical hε φ (b₂ 0) a *
                (ENNReal.ofReal (Real.exp ε) *
                  privateSimulate hε n (Fin.tail b₂) (next a) r) := by gcongr
          _ = ENNReal.ofReal (Real.exp ε) *
                (privateEmpirical hε φ (b₂ 0) a *
                  privateSimulate hε n (Fin.tail b₂) (next a) r) := mul_left_comm _ _ _

/-- **Pure differential privacy of private SQ simulation**: running any statistical query algorithm
`A` on `q` disjoint blocks of `m` labelled examples with `discreteLaplace (1 / ε)` noise is
`(ε, 0)`-differentially private under `HammingAdjacent` on all worst-case neighboring samples of
size `q * m`, with no query-count composition loss in `ε`. -/
theorem differentiallyPrivate_privateSimulateLearner (A : Algorithm X) (q m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivate HammingAdjacent (privateSimulateLearner A q m hε) ε 0 := by
  refine DifferentiallyPrivate.of_apply_le fun S₁ S₂ hadj r => ?_
  by_cases heq : S₁ = S₂
  · subst heq
    exact le_mul_of_one_le_left'
      (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (Real.one_le_exp hε.le))
  obtain ⟨idx, hidx⟩ := Function.ne_iff.mp heq
  set p := finProdFinEquiv.symm idx
  have hj₀ : finProdFinEquiv p = idx := finProdFinEquiv.apply_symm_apply idx
  refine privateSimulate_apply_le_of_block_adjacent hε A ⟨p.1, fun j hj => ?_, ?_⟩ r
  · funext k
    exact hadj.eq_of_ne hidx fun h =>
      hj (congrArg Prod.fst (finProdFinEquiv.injective (h.trans hj₀.symm)))
  · intro k₁ hk₁ k₂ hk₂
    have h1 : finProdFinEquiv (p.1, k₁) = idx :=
      by_contra fun hne => hk₁ (hadj.eq_of_ne hidx hne)
    have h2 : finProdFinEquiv (p.1, k₂) = idx :=
      by_contra fun hne => hk₂ (hadj.eq_of_ne hidx hne)
    exact congrArg Prod.snd (finProdFinEquiv.injective (h1.trans h2.symm))

/-- `privateSimulateLearner A q m hε` satisfies `DifferentiallyPrivateWithValidBudget` at budget
`(ε, 0)` for every `ε > 0`. -/
theorem differentiallyPrivateWithValidBudget_privateSimulateLearner (A : Algorithm X) (q m : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent (privateSimulateLearner A q m hε) ε 0 :=
  ⟨hε.le, zero_lt_one, differentiallyPrivate_privateSimulateLearner A q m hε⟩

/-! ### Accuracy, coupled privacy/accuracy, and `IsRPACLearnerFor` witness -/

/-- **Private SQ simulation disagreement tail**: if `A` learns `C` under `D` with tolerance `τ` and
error `ε_err` using at most `q` queries, then running `privateSimulate hε_dp q` on `q` independent
blocks of `m > 0` examples of `c ∈ C` yields a hypothesis of disagreement above `ε_err` with
probability at most `q * (2 exp (-m τ² / 8) + 2 exp (-ε_dp (m τ / 4 - 1 / 2)))`. -/
theorem toOuterMeasure_lt_disagreement_privateSimulate_le [Fintype X] {A : Algorithm X} {D : PMF X}
    {C : ConceptClass X Bool} {τ ε_err : ℝ} (hA : Learns A D C τ ε_err) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {c : X → Bool} (hc : c ∈ C) {m : ℕ} (hm : 0 < m)
    {ε_dp : ℝ} (hε_dp : 0 < ε_dp) :
    ((PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => labelled D c).bind
      fun b => privateSimulate hε_dp q b A).toOuterMeasure
        {h | ε_err < disagreement D c h} ≤
      q * (ENNReal.ofReal (2 * Real.exp (-(m * τ ^ 2) / 8)) +
        ENNReal.ofReal (2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2)))) := by
  have h := toOuterMeasure_simulatePMF_notMem_le (privateEmpirical hε_dp) hq
    (good := {h | disagreement D c h ≤ ε_err}) (hA.2 c hc)
    (PMF.pi fun _ : Fin m => labelled D c) fun φ =>
      toOuterMeasure_privateEmpirical_notMem_valid_le D c hm hε_dp φ hA.1
  simpa only [privateSimulate, Set.mem_ofPred_eq, not_le] using h

private theorem privateSimulateLearner_accuracy_of_realizable [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool}
    {τ : ℝ} {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε_err.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val)
    {μ : Measure (X × Bool)} [IsProbabilityMeasure μ] (hμ : μ ∈ realizable D C) :
    ∫⁻ S : LabeledSample X Bool (q * m),
      (privateSimulateLearner A q m hε_dp S).toOuterMeasure
        {h | optimalError μ C + ↑ε_err.val < error μ h}
      ∂(Measure.pi fun _ : Fin (q * m) => μ) ≤ ↑δ_conf.val := by
  refine hA.lintegral_simulatePMF_error_le hq (privateEmpirical hε_dp)
    (β := fun k => 2 * Real.exp (-(k * τ ^ 2) / 8) + 2 * Real.exp (-ε_dp * (k * τ / 4 - 1 / 2)))
    ?_ ?_ hm hμ
  · norm_num
    linarith [Real.exp_pos (ε_dp * (1 / 2))]
  · intro hm0 c _ φ
    rw [ENNReal.ofReal_add (by positivity) (by positivity)]
    exact toOuterMeasure_privateEmpirical_notMem_valid_le D c hm0 hε_dp φ hA.1

/-- **Coupled pure-DP and accuracy of private SQ simulation (fixed `D`)** (independent
finite-sample, information-theoretic simulation after [Vadhan2016, §8.2]; computational runtime is
not modelled and Theorem 8.4 remains open): if `A` learns `C` under `D` from at most `q` queries
of tolerance `τ ≥ 0` with error `ε_err` and
`q * (2 exp (-m τ² / 8) + 2 exp (-ε_dp (m τ / 4 - 1 / 2))) ≤ δ_conf`, then the single named
mechanism `privateSimulateLearner A q m hε_dp` is simultaneously `(ε_dp, 0)`-differentially private
with valid budget and achieves expected PAC excess-error failure probability at most `δ_conf` for
every `μ ∈ realizable D C`. -/
theorem privateSimulateLearner_dp_and_accuracy [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool}
    {τ : ℝ} {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε_err.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner A q m hε_dp) ε_dp 0 ∧
    ∀ (μ : Measure (X × Bool)) [IsProbabilityMeasure μ], μ ∈ realizable D C →
      ∫⁻ S : LabeledSample X Bool (q * m),
        (privateSimulateLearner A q m hε_dp S).toOuterMeasure
          {h | optimalError μ C + ↑ε_err.val < error μ h}
        ∂(Measure.pi fun _ : Fin (q * m) => μ) ≤ ↑δ_conf.val :=
  ⟨differentiallyPrivateWithValidBudget_privateSimulateLearner A q m hε_dp,
    fun _ _ hμ => privateSimulateLearner_accuracy_of_realizable hA hq hε_dp hm hμ⟩

/-- **Distribution-free coupled pure-DP and accuracy of private SQ simulation** (independent
finite-sample, information-theoretic simulation after [Vadhan2016, §8.2]; computational runtime is
not modelled and Theorem 8.4 remains open): if `A` learns `C` under *every* `D : PMF X` from at
most `q` queries of tolerance `τ ≥ 0` with error `ε_err` and
`q * (2 exp (-m τ² / 8) + 2 exp (-ε_dp (m τ / 4 - 1 / 2))) ≤ δ_conf`, then the single named
mechanism `privateSimulateLearner A q m hε_dp` is simultaneously `(ε_dp, 0)`-differentially private
with valid budget and achieves expected PAC excess-error failure probability at most `δ_conf` over
every probability measure `μ ∈ realizableDistributions C`. -/
theorem privateSimulateLearner_dp_and_accuracy_realizable [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {C : ConceptClass X Bool}
    {τ : ℝ} {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1}
    (hA : ∀ D : PMF X, Learns A D C τ ε_err.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner A q m hε_dp) ε_dp 0 ∧
    ∀ (μ : Measure (X × Bool)) [IsProbabilityMeasure μ], μ ∈ realizableDistributions C →
      ∫⁻ S : LabeledSample X Bool (q * m),
        (privateSimulateLearner A q m hε_dp S).toOuterMeasure
          {h | optimalError μ C + ↑ε_err.val < error μ h}
        ∂(Measure.pi fun _ : Fin (q * m) => μ) ≤ ↑δ_conf.val := by
  refine ⟨differentiallyPrivateWithValidBudget_privateSimulateLearner A q m hε_dp,
    fun μ _ hμ => ?_⟩
  obtain ⟨D, hD⟩ := exists_mem_realizable_of_mem_realizableDistributions hμ
  exact privateSimulateLearner_accuracy_of_realizable (hA D) hq hε_dp hm hD

private theorem sampleSize_tail_le {τ ε_dp : ℝ} (hτ : 0 < τ) (hε_dp : 0 < ε_dp)
    {δ_conf : Set.Ioo (0 : ℝ≥0) 1} {q m : ℕ}
    (hm_stat : 8 * Real.log (4 * q / δ_conf.val) / τ ^ 2 ≤ m)
    (hm_dp : 4 * (Real.log (4 * q / δ_conf.val) / ε_dp + 1 / 2) / τ ≤ m) :
    q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val := by
  rcases Nat.eq_zero_or_pos q with rfl | hq0
  · simp
  set δR : ℝ := (δ_conf.val : ℝ)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq0
  have hδ0 : 0 < δR := δ_conf.property.1
  have hratio : 0 < 4 * (q : ℝ) / δR := by positivity
  have hexp1 : Real.exp (-(m * τ ^ 2) / 8) ≤ δR / (4 * q) := by
    have hle : Real.log (4 * q / δR) ≤ (m : ℝ) * τ ^ 2 / 8 := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < τ ^ 2)).mp hm_stat
      linarith
    calc Real.exp (-(m * τ ^ 2) / 8)
        ≤ Real.exp (-Real.log (4 * q / δR)) := Real.exp_le_exp.mpr (by linarith)
      _ = (4 * (q : ℝ) / δR)⁻¹ := by rw [Real.exp_neg, Real.exp_log hratio]
      _ = δR / (4 * q) := by field_simp
  have hexp2 : Real.exp (-ε_dp * (m * τ / 4 - 1 / 2)) ≤ δR / (4 * q) := by
    have hle1 : Real.log (4 * q / δR) / ε_dp ≤ (m : ℝ) * τ / 4 - 1 / 2 := by
      have := (div_le_iff₀ hτ).mp hm_dp
      linarith
    have hle2 : Real.log (4 * q / δR) ≤ ε_dp * ((m : ℝ) * τ / 4 - 1 / 2) := by
      have := (div_le_iff₀ hε_dp).mp hle1
      linarith
    calc Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))
        ≤ Real.exp (-Real.log (4 * q / δR)) := Real.exp_le_exp.mpr (by linarith)
      _ = (4 * (q : ℝ) / δR)⁻¹ := by rw [Real.exp_neg, Real.exp_log hratio]
      _ = δR / (4 * q) := by field_simp
  calc (q : ℝ) * (2 * Real.exp (-(m * τ ^ 2) / 8) +
        2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2)))
      ≤ q * (2 * (δR / (4 * q)) + 2 * (δR / (4 * q))) := by gcongr
    _ = δR := by field_simp; ring

/-- **Explicit finite-sample coupled private SQ simulation (fixed `D`)** (independent
finite-sample, information-theoretic simulation after [Vadhan2016, §8.2]; computational runtime is
not modelled and Theorem 8.4 remains open): for `τ > 0` and `ε_dp > 0`, choosing block size
`m ≥ max (8 log (4 q / δ_conf) / τ², 4 (log (4 q / δ_conf) / ε_dp + 1 / 2) / τ)` guarantees both
pure `(ε_dp, 0)`-differential privacy and expected PAC excess-error failure probability at most
`δ_conf` over `realizable D C` for the same named mechanism `privateSimulateLearner A q m hε_dp`. -/
theorem privateSimulateLearner_dp_and_accuracy_of_sampleSize [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool}
    {τ : ℝ} (hτ : 0 < τ) {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε_err.val)
    {q : ℕ} (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm_stat : 8 * Real.log (4 * q / δ_conf.val) / τ ^ 2 ≤ m)
    (hm_dp : 4 * (Real.log (4 * q / δ_conf.val) / ε_dp + 1 / 2) / τ ≤ m) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner A q m hε_dp) ε_dp 0 ∧
    ∀ (μ : Measure (X × Bool)) [IsProbabilityMeasure μ], μ ∈ realizable D C →
      ∫⁻ S : LabeledSample X Bool (q * m),
        (privateSimulateLearner A q m hε_dp S).toOuterMeasure
          {h | optimalError μ C + ↑ε_err.val < error μ h}
        ∂(Measure.pi fun _ : Fin (q * m) => μ) ≤ ↑δ_conf.val :=
  privateSimulateLearner_dp_and_accuracy hA hq hε_dp
    (sampleSize_tail_le hτ hε_dp hm_stat hm_dp)

/-- **Explicit finite-sample distribution-free coupled private SQ simulation** (independent
finite-sample, information-theoretic simulation after [Vadhan2016, §8.2]; computational runtime is
not modelled and Theorem 8.4 remains open): for `τ > 0` and `ε_dp > 0`, choosing block size
`m ≥ max (8 log (4 q / δ_conf) / τ², 4 (log (4 q / δ_conf) / ε_dp + 1 / 2) / τ)` guarantees both
pure `(ε_dp, 0)`-differential privacy and expected PAC excess-error failure probability at most
`δ_conf` over all of `realizableDistributions C` for the same named mechanism
`privateSimulateLearner A q m hε_dp`. -/
theorem privateSimulateLearner_dp_and_accuracy_realizable_of_sampleSize [Fintype X]
    [MeasurableSpace X] [MeasurableSingletonClass X] {A : Algorithm X} {C : ConceptClass X Bool}
    {τ : ℝ} (hτ : 0 < τ) {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1}
    (hA : ∀ D : PMF X, Learns A D C τ ε_err.val) {q : ℕ} (hq : OracleComp.IsQueryBounded A q)
    {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm_stat : 8 * Real.log (4 * q / δ_conf.val) / τ ^ 2 ≤ m)
    (hm_dp : 4 * (Real.log (4 * q / δ_conf.val) / ε_dp + 1 / 2) / τ ≤ m) :
    DifferentiallyPrivateWithValidBudget HammingAdjacent
      (privateSimulateLearner A q m hε_dp) ε_dp 0 ∧
    ∀ (μ : Measure (X × Bool)) [IsProbabilityMeasure μ], μ ∈ realizableDistributions C →
      ∫⁻ S : LabeledSample X Bool (q * m),
        (privateSimulateLearner A q m hε_dp S).toOuterMeasure
          {h | optimalError μ C + ↑ε_err.val < error μ h}
        ∂(Measure.pi fun _ : Fin (q * m) => μ) ≤ ↑δ_conf.val :=
  privateSimulateLearner_dp_and_accuracy_realizable hA hq hε_dp
    (sampleSize_tail_le hτ hε_dp hm_stat hm_dp)

/-- **Fubini bridge between `privateSimulateLearnerDet` and `privateSimulateLearner`**: for any
finite-domain probability measure `μ` on `X × Bool` and any target event `E` on hypotheses, the
expected probability over `noise ∼ PMF.iid (discreteLaplace (1 / ε_dp) _) q` that
`privateSimulateLearnerDet A q m` lands in `E` equals the expected probability over
`S ∼ μ^(q * m)` that `privateSimulateLearner A q m hε_dp S` lands in `E`. -/
theorem lintegral_privateSimulateLearnerDet_eq [Finite X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (A : Algorithm X) (q m : ℕ) {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ] (E : Set (X → Bool)) :
    @lintegral (Fin q → ℤ) ⊤
      (@PMF.toMeasure (Fin q → ℤ) ⊤ (PMF.iid (discreteLaplace (1 / ε_dp) (by positivity)) q))
      (fun noise => (Measure.pi fun _ : Fin (q * m) => μ)
        {S : LabeledSample X Bool (q * m) | privateSimulateLearnerDet A q m noise S ∈ E}) =
    ∫⁻ S : LabeledSample X Bool (q * m),
      (privateSimulateLearner A q m hε_dp S).toOuterMeasure E
      ∂(Measure.pi fun _ : Fin (q * m) => μ) := by
  classical
  set Q := PMF.iid (discreteLaplace (1 / ε_dp) (by positivity)) q
  rw [← μ.toPMF_toMeasure, ← PMF.toMeasure_pi]
  set P := PMF.pi fun _ : Fin (q * m) => μ.toPMF
  rw [@PMF.lintegral_toMeasure (Fin q → ℤ) ⊤ Q _ (@measurable_from_top (Fin q → ℤ) ℝ≥0∞ _ _),
    PMF.lintegral_toMeasure P (measurable_of_countable _)]
  have hL (noise : Fin q → ℤ) :
      P.toMeasure {S | privateSimulateLearnerDet A q m noise S ∈ E} =
        ∑' S, if privateSimulateLearnerDet A q m noise S ∈ E then P S else 0 := by
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ((Set.to_countable _).measurableSet),
      PMF.toOuterMeasure_apply]
    exact tsum_congr fun S => by simp [Set.indicator_apply]
  have hR (S : LabeledSample X Bool (q * m)) :
      (privateSimulateLearner A q m hε_dp S).toOuterMeasure E =
        ∑' noise, if privateSimulateLearnerDet A q m noise S ∈ E then Q noise else 0 := by
    rw [privateSimulateLearner_eq_map_iid, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    exact tsum_congr fun noise => by simp only [Set.indicator_apply, Set.mem_preimage]; rfl
  simp_rw [hL, hR, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun S => tsum_congr fun noise => ?_
  split_ifs <;> simp [mul_comm]

/-- **Explicit `IsRPACLearnerFor` witness bound for `privateSimulateLearnerDet` (fixed `D`)**:
under `PMF.iid (discreteLaplace (1 / ε_dp) _) q` on `Ω = Fin q → ℤ` (with discrete
`MeasurableSpace ⊤`), whose pushforward is `privateSimulateLearner A q m hε_dp`, for every
`μ ∈ realizable D C` the expected PAC excess-error failure probability is at most `δ_conf`. -/
theorem privateSimulateLearner_error_bound [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool}
    {τ : ℝ} {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε_err.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val)
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ] (hμ : μ ∈ realizable D C) :
    @AEMeasurable (Fin q → ℤ) ℝ≥0∞ _ ⊤
      (fun noise => (Measure.pi fun _ : Fin (q * m) => μ)
        {S : LabeledSample X Bool (q * m) |
          optimalError μ C + ↑ε_err.val < error μ (privateSimulateLearnerDet A q m noise S)})
      (@PMF.toMeasure (Fin q → ℤ) ⊤ (PMF.iid (discreteLaplace (1 / ε_dp) (by positivity)) q)) ∧
    @lintegral (Fin q → ℤ) ⊤
      (@PMF.toMeasure (Fin q → ℤ) ⊤ (PMF.iid (discreteLaplace (1 / ε_dp) (by positivity)) q))
      (fun noise => (Measure.pi fun _ : Fin (q * m) => μ)
        {S : LabeledSample X Bool (q * m) |
          optimalError μ C + ↑ε_err.val < error μ (privateSimulateLearnerDet A q m noise S)}) ≤
      ↑δ_conf.val := by
  refine ⟨(@measurable_from_top (Fin q → ℤ) ℝ≥0∞ _ _).aemeasurable, ?_⟩
  exact (lintegral_privateSimulateLearnerDet_eq A q m hε_dp μ
    {h | optimalError μ C + ↑ε_err.val < error μ h}).trans_le
    (privateSimulateLearner_accuracy_of_realizable hA hq hε_dp hm hμ)

/-- **Distribution-free `IsRPACLearnerFor` witness bound for `privateSimulateLearnerDet`**:
under `PMF.iid (discreteLaplace (1 / ε_dp) _) q` on `Ω = Fin q → ℤ` (with discrete
`MeasurableSpace ⊤`), whose pushforward is `privateSimulateLearner A q m hε_dp`, for every
`μ ∈ realizableDistributions C` the expected PAC excess-error failure probability is at most
`δ_conf`. -/
theorem privateSimulateLearner_error_bound_realizable [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {A : Algorithm X} {C : ConceptClass X Bool}
    {τ : ℝ} {ε_err δ_conf : Set.Ioo (0 : ℝ≥0) 1}
    (hA : ∀ D : PMF X, Learns A D C τ ε_err.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ} {ε_dp : ℝ} (hε_dp : 0 < ε_dp)
    (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 8) +
      2 * Real.exp (-ε_dp * (m * τ / 4 - 1 / 2))) ≤ δ_conf.val)
    (μ : Measure (X × Bool)) [IsProbabilityMeasure μ] (hμ : μ ∈ realizableDistributions C) :
    @AEMeasurable (Fin q → ℤ) ℝ≥0∞ _ ⊤
      (fun noise => (Measure.pi fun _ : Fin (q * m) => μ)
        {S : LabeledSample X Bool (q * m) |
          optimalError μ C + ↑ε_err.val < error μ (privateSimulateLearnerDet A q m noise S)})
      (@PMF.toMeasure (Fin q → ℤ) ⊤ (PMF.iid (discreteLaplace (1 / ε_dp) (by positivity)) q)) ∧
    @lintegral (Fin q → ℤ) ⊤
      (@PMF.toMeasure (Fin q → ℤ) ⊤ (PMF.iid (discreteLaplace (1 / ε_dp) (by positivity)) q))
      (fun noise => (Measure.pi fun _ : Fin (q * m) => μ)
        {S : LabeledSample X Bool (q * m) |
          optimalError μ C + ↑ε_err.val < error μ (privateSimulateLearnerDet A q m noise S)}) ≤
      ↑δ_conf.val := by
  obtain ⟨D, hD⟩ := exists_mem_realizable_of_mem_realizableDistributions hμ
  exact privateSimulateLearner_error_bound (hA D) hq hε_dp hm μ hD

end Cslib.Privacy
