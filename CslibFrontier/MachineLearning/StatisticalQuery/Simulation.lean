/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.PACLearning.Realizable
public import CslibFrontier.MachineLearning.StatisticalQuery.Basic
public import CslibFrontier.Probability.Product
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.ToMeasure
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Simulating statistical queries from examples

A statistical query learner can be run on random labelled examples: answer each query `φ` by the
empirical mean of `φ` on a fresh block of `m` examples (`StatisticalQuery.simulate`). By
Hoeffding's inequality an empirical mean is within the tolerance `τ` of the expectation except
with probability `2 exp (-m τ² / 2)`, and by a union bound over the at most `q` queries of the run,
all answers are within tolerance except with probability `2 q exp (-m τ² / 2)`. The run is then a
run of the learner against an oracle answering within tolerance, so the hypothesis has error at
most `ε` whenever the learner learns with tolerance `τ` and error `ε`
(`StatisticalQuery.Learns.toOuterMeasure_lt_disagreement_simulate_le`). Whenever
`2 q exp (-m τ² / 2) ≤ δ`, this is a PAC learner from `q m` examples for the family of the
distributions of a `D`-random point labelled by a concept of the class
(`StatisticalQuery.Learns.isPACLearnerFor`): learnability from statistical queries implies PAC
learnability [Kearns1998, Theorem 1]. The simulation needs a positive tolerance. For `τ > 0` and
`0 < δ < 1` the condition holds once `m ≥ 2 log (2 q / δ) / τ²`. At `τ = 0` it reads `2 q ≤ δ`,
which holds only for a learner making no queries.

The learner may choose its queries adaptively; the union bound runs along the tree of its calls
(`StatisticalQuery.toOuterMeasure_simulatePMF_notMem_le` and
`StatisticalQuery.toOuterMeasure_simulate_notMem_le`): each query of the run is answered from a
block of examples independent of the blocks used before, whatever the earlier answers were. Both
deterministic (`StatisticalQuery.simulateWith`) and randomized (`StatisticalQuery.simulatePMF`)
block simulators share this adaptive union bound and the PAC error transfer
(`StatisticalQuery.Learns.lintegral_simulatePMF_error_le`). This is the block form of the
simulation in [Reyzin, Section 2.1][Reyzin2020], with `m` examples per query. The union bound is
proved by induction on the query budget, splitting off the first block with `PMF.pi_fin_succ`. The
library's presampling theorem (`Cslib.OracleComp.IsQueryBounded.run_interpret_presample`)
transports exact laws from online runs, and there is no online form of this bound to transport.
Kearns's proof of Theorem 1 instead answers every query from a single sample, with sample bounds
for a finite query space and for a query space of finite VC dimension; the single-sample form and
both of its bounds are not formalized here.

## Main definitions

* `Cslib.MachineLearning.StatisticalQuery.empirical`: the empirical mean of a query on a block of
  labelled examples.
* `Cslib.MachineLearning.StatisticalQuery.simulateWith`: running a learner on blocks using a
  deterministic answer function.
* `Cslib.MachineLearning.StatisticalQuery.simulate`: running a learner on blocks of examples.
* `Cslib.MachineLearning.StatisticalQuery.simulatePMF`: running a learner on blocks using a
  randomized answer kernel.
* `Cslib.MachineLearning.StatisticalQuery.labelled`: the distribution of a labelled example.
* `Cslib.MachineLearning.StatisticalQuery.realizable`: the distributions of a `D`-random point
  labelled by a concept of a class.
* `Cslib.MachineLearning.StatisticalQuery.simulateLearner`: the PAC learner from `q m` examples.

## Main results

* `Cslib.MachineLearning.StatisticalQuery.toOuterMeasure_simulatePMF_notMem_le`,
  `Cslib.MachineLearning.StatisticalQuery.toOuterMeasure_simulate_notMem_le`: the union bound along
  an adaptive randomized or deterministic run.
* `Cslib.MachineLearning.StatisticalQuery.toOuterMeasure_empirical_notMem_valid_le`: an empirical
  mean of `m` examples is within tolerance except with probability `2 exp (-m τ² / 2)`.
* `Cslib.MachineLearning.StatisticalQuery.Learns.toOuterMeasure_lt_disagreement_simulate_le`: the
  simulated learner fails with probability at most `2 q exp (-m τ² / 2)`.
* `Cslib.MachineLearning.StatisticalQuery.exists_mem_realizable_of_mem_realizableDistributions`:
  every realizable probability measure on a finite domain comes from `realizable D C` for some `D`.
* `Cslib.MachineLearning.StatisticalQuery.Learns.lintegral_simulatePMF_error_le`: shared PAC error
  transfer for adaptive randomized block simulations.
* `Cslib.MachineLearning.StatisticalQuery.Learns.isPACLearnerFor`: learning from statistical queries
  gives PAC learning from `q m` examples.

## References

* [M. Kearns, *Efficient noise-tolerant learning from statistical queries*][Kearns1998]
* [L. Reyzin, *Statistical queries and statistical algorithms: foundations and
  applications*][Reyzin2020]
-/

public section

namespace Cslib.MachineLearning.StatisticalQuery

open Finset MeasureTheory PACLearning Cslib.Probability
open scoped ENNReal NNReal

variable {X : Type}

/-- The empirical mean of the query `φ` on a block `s` of `m` labelled examples. -/
@[expose] noncomputable def empirical {m : ℕ} (φ : Query X) (s : Fin m → X × Bool) : ℝ :=
  (∑ k, φ (s k).1 (s k).2) / m

/-- Run the statistical query program `A` on `n` blocks of type `β`: its `i`-th call `φ` is
answered by `ans φ (blocks i)`. Once the blocks run out, the remaining calls are answered by `0`. -/
def simulateWith {β α : Type} (ans : Query X → β → ℝ) :
    (n : ℕ) → (Fin n → β) → OracleComp (spec X) α → α
  | _, _, .pure a => a
  | 0, _, .liftBind _ next => OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0)
  | n + 1, blocks, .liftBind φ next =>
      simulateWith ans n (Fin.tail blocks) (next (ans φ (blocks 0)))

@[simp] theorem simulateWith_pure {β α : Type} (ans : Query X → β → ℝ) (n : ℕ)
    (blocks : Fin n → β) (a : α) :
    simulateWith ans n blocks (pure a : OracleComp (spec X) α) = a := by
  cases n <;> rfl

@[simp] theorem simulateWith_zero_query_bind {β α : Type} (ans : Query X → β → ℝ)
    (blocks : Fin 0 → β) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    simulateWith ans 0 blocks (OracleComp.query φ >>= next) =
      OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0) := by
  rfl

@[simp] theorem simulateWith_query_bind {β α : Type} (ans : Query X → β → ℝ) (n : ℕ)
    (blocks : Fin (n + 1) → β) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    simulateWith ans (n + 1) blocks (OracleComp.query φ >>= next) =
      simulateWith ans n (Fin.tail blocks) (next (ans φ (blocks 0))) := by
  rfl

/-- Run the statistical query program `A` on blocks of labelled examples: its `i`-th call `φ` is
answered by the empirical mean of `φ` on the `i`-th block. Once the blocks run out, the remaining
calls are answered by `0`. -/
noncomputable def simulate {m : ℕ} {α : Type} :
    (n : ℕ) → (Fin n → Fin m → X × Bool) → OracleComp (spec X) α → α :=
  simulateWith empirical

/-- `simulate` is `simulateWith` instantiated with the empirical mean `empirical`. -/
theorem simulate_eq_simulateWith {m : ℕ} {α : Type} (n : ℕ)
    (blocks : Fin n → Fin m → X × Bool) (A : OracleComp (spec X) α) :
    simulate n blocks A = simulateWith empirical n blocks A := by
  rfl

@[simp] theorem simulate_pure {m : ℕ} {α : Type} (n : ℕ) (blocks : Fin n → Fin m → X × Bool)
    (a : α) : simulate n blocks (pure a : OracleComp (spec X) α) = a :=
  simulateWith_pure empirical n blocks a

@[simp] theorem simulate_zero_query_bind {m : ℕ} {α : Type}
    (blocks : Fin 0 → Fin m → X × Bool) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    simulate 0 blocks (OracleComp.query φ >>= next) =
      OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0) := by
  rfl

@[simp] theorem simulate_query_bind {m : ℕ} {α : Type} (n : ℕ)
    (blocks : Fin (n + 1) → Fin m → X × Bool) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    simulate (n + 1) blocks (OracleComp.query φ >>= next) =
      simulate n (Fin.tail blocks) (next (empirical φ (blocks 0))) := by
  rfl

/-- Run the statistical query program `A` on `n` blocks of type `β` using a randomized answer
kernel `ans`: its `i`-th call `φ` is answered by drawing from `ans φ (blocks i)`. Once the blocks
run out, remaining calls are answered deterministically by `0`. -/
noncomputable def simulatePMF {β α : Type} (ans : Query X → β → PMF ℝ) :
    (n : ℕ) → (Fin n → β) → OracleComp (spec X) α → PMF α
  | _, _, .pure a => PMF.pure a
  | 0, _, .liftBind _ next =>
      PMF.pure (OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0))
  | n + 1, blocks, .liftBind φ next =>
      (ans φ (blocks 0)).bind fun a => simulatePMF ans n (Fin.tail blocks) (next a)

@[simp] theorem simulatePMF_pure {β α : Type} (ans : Query X → β → PMF ℝ) (n : ℕ)
    (blocks : Fin n → β) (a : α) :
    simulatePMF ans n blocks (pure a : OracleComp (spec X) α) = PMF.pure a := by
  cases n <;> rfl

@[simp] theorem simulatePMF_zero_query_bind {β α : Type} (ans : Query X → β → PMF ℝ)
    (blocks : Fin 0 → β) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    simulatePMF ans 0 blocks (OracleComp.query φ >>= next) =
      PMF.pure (OracleComp.interpret (m := Id) (fun _ => (0 : ℝ)) (next 0)) := by
  rfl

@[simp] theorem simulatePMF_query_bind {β α : Type} (ans : Query X → β → PMF ℝ) (n : ℕ)
    (blocks : Fin (n + 1) → β) (φ : Query X) (next : ℝ → OracleComp (spec X) α) :
    simulatePMF ans (n + 1) blocks (OracleComp.query φ >>= next) =
      (ans φ (blocks 0)).bind fun a => simulatePMF ans n (Fin.tail blocks) (next a) := by
  rfl

/-- A deterministic answer kernel `fun φ b => PMF.pure (ans φ b)` makes `simulatePMF` agree with
`PMF.pure (simulateWith ans ...)`. -/
theorem simulatePMF_pure_ans {β α : Type} (ans : Query X → β → ℝ) (n : ℕ)
    (blocks : Fin n → β) (A : OracleComp (spec X) α) :
    simulatePMF (fun φ b => PMF.pure (ans φ b)) n blocks A =
      PMF.pure (simulateWith ans n blocks A) := by
  induction n generalizing A with
  | zero => cases A <;> rfl
  | succ n ih =>
    cases A with
    | pure a => rfl
    | liftBind φ next =>
      simp only [simulatePMF, simulateWith, PMF.pure_bind]
      exact ih (Fin.tail blocks) (next (ans φ (blocks 0)))

/-- **The union bound along an adaptive randomized run.** Let the program `A` make at most `n`
calls, and let its results be in `good` whenever each call `φ` is answered by an element of
`possible φ`. If drawing a block from `P` and answering `φ` via `ans φ` falls outside `possible φ`
with probability at most `p`, then running `A` on `n` independent samples of `P` via `simulatePMF`
gives a result outside `good` with probability at most `n p`. -/
theorem toOuterMeasure_simulatePMF_notMem_le {β α : Type} [Finite β]
    (ans : Query X → β → PMF ℝ) {A : OracleComp (spec X) α} {n : ℕ}
    (hA : OracleComp.IsQueryBounded A n) {possible : Query X → Set ℝ} {good : Set α}
    (hgood : OracleComp.supportWith possible A ⊆ good) (P : PMF β) {p : ℝ≥0∞}
    (hP : ∀ φ, (P.bind fun s => ans φ s).toOuterMeasure {a | a ∉ possible φ} ≤ p) :
    ((PMF.pi fun _ : Fin n => P).bind fun b => simulatePMF ans n b A).toOuterMeasure
      {a | a ∉ good} ≤ n * p := by
  induction hA generalizing good with
  | pure a n =>
    have hbind :
        ((PMF.pi fun _ : Fin n => P).bind fun b =>
          simulatePMF ans n b (pure a : OracleComp (spec X) α)) = PMF.pure a := by
      simp only [simulatePMF_pure, PMF.bind_const]
    rw [hbind, PMF.toOuterMeasure_pure_apply]
    have ha : a ∈ good := hgood rfl
    simp [ha]
  | liftBind φ next n _ ih =>
    have hbind :
        ((PMF.pi fun _ : Fin (n + 1) => P).bind fun b =>
          simulatePMF ans (n + 1) b (OracleComp.query φ >>= next)) =
        (P.bind fun s => ans φ s).bind fun a =>
          (PMF.pi fun _ : Fin n => P).bind fun tail =>
            simulatePMF ans n tail (next a) := by
      rw [PMF.pi_fin_succ, PMF.bind_bind, PMF.bind_bind]
      refine congrArg (P.bind ·) (funext fun s => ?_)
      rw [PMF.bind_map]
      simp only [Function.comp_def, simulatePMF_query_bind, Fin.cons_zero, Fin.tail_cons]
      rw [PMF.bind_comm]
    rw [hbind]
    refine (PMF.toOuterMeasure_bind_failure_le _ _ (possible φ) _ (↑n * p) fun a _ ha => ?_).trans
      ?_
    · exact ih a fun _ hh => hgood (Set.mem_biUnion ha hh)
    · calc (P.bind fun s => ans φ s).toOuterMeasure (possible φ)ᶜ + ↑n * p
          ≤ p + ↑n * p := add_le_add (hP φ) le_rfl
        _ = ↑(n + 1) * p := by rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- **The union bound along an adaptive run.** Let the program `A` make at most `n` calls, and let
its results be in `good` whenever each call `φ` is answered by an element of `possible φ`. If the
empirical mean of each query on a sample of `P` is outside `possible φ` with probability at most
`β`, then running `A` on `n` independent samples of `P` gives a result outside `good` with
probability at most `n β`. -/
theorem toOuterMeasure_simulate_notMem_le [Finite X] {m : ℕ} {α : Type}
    {A : OracleComp (spec X) α} {n : ℕ} (hA : OracleComp.IsQueryBounded A n)
    {possible : Query X → Set ℝ} {good : Set α}
    (hgood : OracleComp.supportWith possible A ⊆ good) (P : PMF (Fin m → X × Bool)) {β : ℝ≥0∞}
    (hP : ∀ φ, P.toOuterMeasure {s | empirical φ s ∉ possible φ} ≤ β) :
    (PMF.pi fun _ : Fin n => P).toOuterMeasure {b | simulate n b A ∉ good} ≤ n * β := by
  have h := toOuterMeasure_simulatePMF_notMem_le (fun φ s => PMF.pure (empirical φ s)) hA hgood P
    fun φ => by
      change (P.map (empirical φ)).toOuterMeasure {a | a ∉ possible φ} ≤ β
      rw [PMF.toOuterMeasure_map_apply]
      exact hP φ
  have hmap : ((PMF.pi fun _ : Fin n => P).bind fun b =>
      simulatePMF (fun φ s => PMF.pure (empirical φ s)) n b A) =
      (PMF.pi fun _ : Fin n => P).map (fun b => simulate n b A) := by
    simp only [simulatePMF_pure_ans, simulate]
    rfl
  rw [hmap, PMF.toOuterMeasure_map_apply] at h
  exact h

variable [Fintype X]

/-- The distribution of an example: a `D`-random point labelled by the target `c`. -/
@[expose] noncomputable def labelled (D : PMF X) (c : X → Bool) : PMF (X × Bool) :=
  D.map fun x => (x, c x)

/-- **Estimating a statistical query.** The empirical mean of the query `φ` on `m > 0` independent
examples of the target `c` under `D` is outside the tolerance `τ ≥ 0` of its expectation with
probability at most `2 exp (-m τ² / 2)`, by Hoeffding's inequality. -/
theorem toOuterMeasure_empirical_notMem_valid_le (D : PMF X) (c : X → Bool) (m : ℕ) (hm : 0 < m)
    (φ : Query X) {τ : ℝ} (hτ : 0 ≤ τ) :
    (PMF.pi fun _ : Fin m => labelled D c).toOuterMeasure {s | empirical φ s ∉ valid D c τ φ} ≤
      ENNReal.ofReal (2 * Real.exp (-(m * τ ^ 2) / 2)) := by
  have hexpect : ∑ p, (labelled D c p).toReal * φ p.1 p.2 = expect D c φ := by
    rw [labelled, PMF.sum_map_mul]
    rfl
  refine (measure_mono fun s hs => ?_).trans
    (PMF.pi_abs_sum_div_sub_sum_mul_ge_le hm (labelled D c) (fun p => φ p.1 p.2)
      (fun p => φ.abs_le_one p.1 p.2) hτ)
  simp only [valid, empirical, Set.mem_ofPred_eq, not_le] at hs
  rw [Set.mem_ofPred_eq, hexpect]
  exact hs.le

/-- **Statistical queries from examples** [Kearns1998, Theorem 1] [Reyzin, Section 2.1]
[Reyzin2020]. If `A` learns `C` under `D` from statistical queries of tolerance `τ ≥ 0` with error
`ε`, using at most `q` queries, then running `A` on `q` independent blocks of `m > 0` examples of a
target `c ∈ C`, each query answered by the empirical mean on its own block, gives a hypothesis of
error above `ε` with probability at most `2 q exp (-m τ² / 2)`. -/
theorem Learns.toOuterMeasure_lt_disagreement_simulate_le {A : Algorithm X} {D : PMF X}
    {C : ConceptClass X Bool} {τ ε : ℝ} (hA : Learns A D C τ ε) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {c : X → Bool} (hc : c ∈ C) (m : ℕ)
    (hm : 0 < m) :
    (PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => labelled D c).toOuterMeasure
      {b | ε < disagreement D c (simulate q b A)} ≤
        q * ENNReal.ofReal (2 * Real.exp (-(m * τ ^ 2) / 2)) := by
  have h := toOuterMeasure_simulate_notMem_le hq (good := {h | disagreement D c h ≤ ε})
    (hA.2 c hc) _ fun φ => toOuterMeasure_empirical_notMem_valid_le D c m hm φ hA.1
  simpa only [Set.mem_ofPred_eq, not_le] using h

/-! ### PAC learning -/

/-- The distributions of a `D`-random point labelled by a concept of `C`: the family over which
learning under `D` is PAC learning. -/
@[expose] def realizable [MeasurableSpace X] (D : PMF X) (C : ConceptClass X Bool) :
    Set (Measure (X × Bool)) :=
  {μ | ∃ c ∈ C, μ = (labelled D c).toMeasure}

omit [Fintype X] in
/-- On a countable domain with measurable singletons, every probability measure realizable by `C`
belongs to `realizable D C` for some domain distribution `D : PMF X`. -/
theorem exists_mem_realizable_of_mem_realizableDistributions [Countable X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {C : ConceptClass X Bool} {μ : Measure (X × Bool)}
    [IsProbabilityMeasure μ] (hμ : μ ∈ realizableDistributions C) :
    ∃ D : PMF X, μ ∈ realizable D C := by
  obtain ⟨c, hc, hzero⟩ := hμ
  have hbad (x : X) {y : Bool} (hy : y ≠ c x) : μ.toPMF (x, y) = 0 := by
    rw [← PMF.toMeasure_singleton, μ.toPMF_toMeasure]
    exact le_antisymm ((measure_mono fun p hp => by
      rcases Set.mem_singleton_iff.mp hp with rfl; exact Ne.symm hy).trans_eq hzero) zero_le
  refine ⟨μ.toPMF.map Prod.fst, c, hc, ?_⟩
  refine Measure.ext_of_singleton fun ⟨x, y⟩ => ?_
  rw [PMF.toMeasure_singleton, labelled, PMF.map_apply, tsum_eq_single x]
  · by_cases hy : y = c x
    · subst hy
      rw [ite_eq_left rfl, PMF.map_apply, tsum_eq_single (x, c x)]
      · rw [ite_eq_left rfl, ← PMF.toMeasure_singleton, μ.toPMF_toMeasure]
      · rintro ⟨x', y'⟩ hne
        by_cases hx : x = x'
        · subst hx
          have hy' : y' ≠ c x := fun h => hne (by subst h; rfl)
          rw [ite_eq_left rfl, hbad x hy']
        · exact ite_eq_right fun h => (hx h).elim
    · rw [ite_eq_right fun h => hy (Prod.mk.inj h).2, ← μ.toPMF_toMeasure,
        PMF.toMeasure_singleton, hbad x hy]
  · intro x' hx'
    exact ite_eq_right fun h => hx' (Prod.mk.inj h).1.symm

/-- The PAC learner from `q m` examples that runs `A` on `q` blocks of `m` examples, the block `j`
consisting of the examples `finProdFinEquiv (j, k)`. -/
@[expose] noncomputable def simulateLearner (A : Algorithm X) (q m : ℕ) : Learner X Bool (q * m) :=
  fun S => simulate q (fun j k => S (finProdFinEquiv (j, k))) A

omit [Fintype X] in
/-- Evaluating `simulateLearner` splits the sample via `finProdFinEquiv` and runs `simulate`. -/
@[simp] theorem simulateLearner_apply (A : Algorithm X) (q m : ℕ) (S : Fin (q * m) → X × Bool) :
    simulateLearner A q m S = simulate q (fun j k => S (finProdFinEquiv (j, k))) A := by
  rfl

/-- Under a `D`-random point labelled by `c`, the error of `h` is its disagreement with `c`. -/
theorem error_labelled [MeasurableSpace X] [MeasurableSingletonClass X] (D : PMF X)
    (c h : X → Bool) :
    error (labelled D c).toMeasure h = ENNReal.ofReal (disagreement D c h) := by
  rw [error, PMF.toMeasure_apply_eq_toOuterMeasure_apply _ ((Set.to_countable _).measurableSet),
    labelled, PMF.toOuterMeasure_map_apply,
    ← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _), PMF.toOuterMeasure_apply_toReal]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : c x = h x
  · simp [hx]
  · simp [hx, Ne.symm hx]

/-- **Shared PAC error transfer for adaptive block simulations**: if `A` learns `C` under `D` from
at most `q` queries of tolerance `τ` with error `ε`, and answering each query on `m > 0` fresh
examples from `labelled D c` via `ans` falls outside `valid D c τ` with probability at most `β m`
(with `1 ≤ β 0` and `q * β m ≤ δ`), then for every `μ ∈ realizable D C` the expected PAC
excess-error failure probability of running `simulatePMF ans q` on the `finProdFinEquiv` block
split of `q * m` examples is at most `δ`. -/
theorem Learns.lintegral_simulatePMF_error_le [MeasurableSpace X] [MeasurableSingletonClass X]
    {A : Algorithm X} {D : PMF X} {C : ConceptClass X Bool} {τ : ℝ}
    {ε δ : Set.Ioo (0 : ℝ≥0) 1} (hA : Learns A D C τ ε.val) {q : ℕ}
    (hq : OracleComp.IsQueryBounded A q) {m : ℕ}
    (ans : Query X → (Fin m → X × Bool) → PMF ℝ) {β : ℕ → ℝ}
    (hβ_zero : 1 ≤ β 0)
    (hquery : 0 < m → ∀ c ∈ C, ∀ φ,
      ((PMF.pi fun _ : Fin m => labelled D c).bind fun s => ans φ s).toOuterMeasure
        {a | a ∉ valid D c τ φ} ≤ ENNReal.ofReal (β m))
    (hm : (q : ℝ) * β m ≤ δ.val)
    {μ : Measure (X × Bool)} [IsProbabilityMeasure μ] (hμ : μ ∈ realizable D C) :
    ∫⁻ S : LabeledSample X Bool (q * m),
      (simulatePMF ans q (fun j k => S (finProdFinEquiv (j, k))) A).toOuterMeasure
        {h | optimalError μ C + ↑ε.val < error μ h}
      ∂(Measure.pi fun _ : Fin (q * m) => μ) ≤ ↑δ.val := by
  obtain ⟨c, hc, rfl⟩ := hμ
  have hopt : optimalError (labelled D c).toMeasure C = 0 :=
    le_antisymm ((iInf₂_le c hc).trans (by simp [error_labelled, disagreement])) zero_le
  have hpoint (S : LabeledSample X Bool (q * m)) :
      (simulatePMF ans q (fun j k => S (finProdFinEquiv (j, k))) A).toOuterMeasure
        {h | optimalError (labelled D c).toMeasure C + ↑ε.val <
          error (labelled D c).toMeasure h} ≤
      (simulatePMF ans q (fun j k => S (finProdFinEquiv (j, k))) A).toOuterMeasure
        {h | (ε.val : ℝ) < disagreement D c h} := by
    refine measure_mono fun h hh => ?_
    simp only [Set.mem_ofPred_eq, hopt, zero_add, error_labelled] at hh
    ennreal_to_real using hh
  rw [← PMF.toMeasure_pi]
  calc ∫⁻ S, (simulatePMF ans q (fun j k => S (finProdFinEquiv (j, k))) A).toOuterMeasure
          {h | optimalError (labelled D c).toMeasure C + ↑ε.val <
            error (labelled D c).toMeasure h}
          ∂(PMF.pi fun _ : Fin (q * m) => labelled D c).toMeasure
      ≤ ∫⁻ S, (simulatePMF ans q (fun j k => S (finProdFinEquiv (j, k))) A).toOuterMeasure
          {h | (ε.val : ℝ) < disagreement D c h}
          ∂(PMF.pi fun _ : Fin (q * m) => labelled D c).toMeasure := lintegral_mono hpoint
    _ = ((PMF.pi fun _ : Fin (q * m) => labelled D c).bind fun S =>
          simulatePMF ans q (fun j k => S (finProdFinEquiv (j, k))) A).toOuterMeasure
          {h | (ε.val : ℝ) < disagreement D c h} := by
        rw [PMF.lintegral_toMeasure _ (measurable_of_countable _), PMF.toOuterMeasure_bind_apply]
    _ = ((PMF.pi fun _ : Fin q => PMF.pi fun _ : Fin m => labelled D c).bind fun b =>
          simulatePMF ans q b A).toOuterMeasure
          {h | (ε.val : ℝ) < disagreement D c h} := by
        rw [← PMF.pi_map_finProdFinEquiv (labelled D c) q m, PMF.bind_map]
        rfl
    _ ≤ q * ENNReal.ofReal (β m) := by
        rcases Nat.eq_zero_or_pos q with rfl | hq0
        · have h0 := toOuterMeasure_simulatePMF_notMem_le ans hq
            (good := {h | disagreement D c h ≤ (ε.val : ℝ)}) (hA.2 c hc)
            (PMF.pi fun _ : Fin m => labelled D c) fun _ => PMF.toOuterMeasure_le_one _ _
          simpa only [Set.mem_ofPred_eq, not_le, Nat.cast_zero, zero_mul] using h0
        have hm0 : 0 < m := by
          by_contra! hm0
          rw [Nat.le_zero.mp hm0] at hm
          have hq1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq0
          have hδ1 : (δ.val : ℝ) < 1 := δ.property.2
          nlinarith
        have h := toOuterMeasure_simulatePMF_notMem_le ans hq
          (good := {h | disagreement D c h ≤ (ε.val : ℝ)}) (hA.2 c hc)
          (PMF.pi fun _ : Fin m => labelled D c) (hquery hm0 c hc)
        simpa only [Set.mem_ofPred_eq, not_le] using h
    _ ≤ ↑δ.val := by
        by_cases hβm : 0 ≤ β m
        · ennreal_to_real using hm
        · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hβm), mul_zero]
          exact zero_le

/-- **Learning from statistical queries gives PAC learning** [Kearns1998, Theorem 1]
[Reyzin, Section 2.1][Reyzin2020]. If `A` learns `C` under `D` from statistical queries of
tolerance `τ ≥ 0` with error `ε`, using at most `q` queries, and `2 q exp (-m τ² / 2) ≤ δ`, then
running `A` on `q` blocks of `m` examples is a PAC learner with error `ε` and confidence `1 - δ`
from `q m` examples, for the distributions of a `D`-random point labelled by a concept of `C`. -/
theorem Learns.isPACLearnerFor [MeasurableSpace X] [MeasurableSingletonClass X] {A : Algorithm X}
    {D : PMF X} {C : ConceptClass X Bool} {τ : ℝ} {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hA : Learns A D C τ ε.val) {q : ℕ} (hq : OracleComp.IsQueryBounded A q)
    {m : ℕ} (hm : q * (2 * Real.exp (-(m * τ ^ 2) / 2)) ≤ δ.val) :
    IsPACLearnerFor (q * m) ε δ C (realizable D C) := by
  refine ⟨simulateLearner A q m, fun μ _ hμ => ?_⟩
  have h := hA.lintegral_simulatePMF_error_le hq (ans := fun φ s => PMF.pure (empirical φ s))
    (β := fun m => 2 * Real.exp (-(m * τ ^ 2) / 2)) (by norm_num)
    (fun hm0 c _ φ => by
      change ((PMF.pi fun _ : Fin m => labelled D c).map (empirical φ)).toOuterMeasure
        {a | a ∉ valid D c τ φ} ≤ _
      rw [PMF.toOuterMeasure_map_apply]
      exact toOuterMeasure_empirical_notMem_valid_le D c m hm0 φ hA.1)
    hm hμ
  have hpoint (S : LabeledSample X Bool (q * m)) :
      (simulatePMF (fun φ s => PMF.pure (empirical φ s)) q
        (fun j k => S (finProdFinEquiv (j, k))) A).toOuterMeasure
          {h | optimalError μ C + ↑ε.val < error μ h} =
        ({S | optimalError μ C + ↑ε.val < error μ (simulateLearner A q m S)}).indicator 1 S := by
    rw [simulatePMF_pure_ans, PMF.toOuterMeasure_pure_apply]
    simp [Set.indicator_apply, simulateLearner, simulate]
  simpa only [hpoint, lintegral_indicator_one ((Set.to_countable _).measurableSet)] using h

end Cslib.MachineLearning.StatisticalQuery
