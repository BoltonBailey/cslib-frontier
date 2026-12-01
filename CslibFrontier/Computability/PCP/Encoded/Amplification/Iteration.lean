/-
Copyright (c) 2026 Bolton Bailey, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.PCP.Encoded.Amplification
public import CslibFrontier.Computability.PCP.Encoded.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain

/-!
# Iterating executable amplification rounds

Normalized constraint tables keep the alphabet and representation fixed across rounds. A fixed
round multiplies the sum of vertices and edges by a constant and creates well-formed endpoints;
every stored constraint has the same bounded table encoding. The existing iteration calculus
therefore certifies any efficiently computed schedule of at most logarithmically many complete
rounds, charging all intermediate states. The edge count grows by an exact factor each round.

The degree, walk length and killing rate are fixed before the runtime graph, and every round
enumerates its finite parameters completely, so the rounds need no completeness hypotheses.

## Main definitions

* `Cslib.PCP.Encoded.Graph.amplifyIter`: repeated normalized amplification.

## Main results

* `Cslib.PCP.Encoded.Graph.length_edges_amplifyIter`: the exact edge count after any number of
  rounds.
* `Cslib.PCP.Encoded.Graph.isPolyTime_amplifyIter`: a certificate for a bounded logarithmic round
  schedule, including the full intermediate and output table encodings.
* `Cslib.PCP.Encoded.Graph.satisfiable_amplifyIter_iff`: complete rounds preserve satisfiability.
* `Cslib.PCP.Encoded.Graph.min_le_unsatVal_amplifyIter`,
  `Cslib.PCP.Encoded.Graph.gap_le_unsatVal_amplifyIter`: complete rounds double the value up to
  the fixed threshold, so `k` rounds with at most `2 ^ k` edges reach the gap.
* `Cslib.PCP.Encoded.Graph.gap_le_unsatVal_amplifyIter_clog`: logarithmically many complete rounds
  give a fixed positive gap on every unsatisfiable input.

## References

* [I. Dinur, *The PCP theorem by gap amplification*][Dinur2007]
-/

@[expose] public section

namespace Cslib.PCP.Encoded.Graph

open Turing.MultiTapeTM ComputableInPolyTime Cslib.PCP.HadamardTester

local notation "Constraint" => (SelectedAlphabet → SelectedAlphabet → Bool)

attribute [local instance] HadamardTester.instFinEnumBool HadamardTester.Rand.finEnum
  SelectedComposeSlot.finEnum

variable {D : Type} [FinEnum D]

/-- Iterate the same normalized round over its fixed answer alphabet. Irreducibility keeps
failed certificate search from unfolding the complete loop; clients use its resource and semantic
contracts, or unfold the definition explicitly when reasoning about the program. -/
@[irreducible]
def amplifyIter (fallback : Constraint) (rotate : ℕ × (ℕ × D) → ℕ × D) (T q : ℕ) [NeZero q]
    (k : ℕ) : Graph Constraint → Graph Constraint :=
  (amplify id fallback rotate T q)^[k]

/-- Each round multiplies the number of edges by the same factor, including for empty graphs. -/
theorem length_edges_amplifyIter (fallback : Constraint)
    (rotate : ℕ × (ℕ × D) → ℕ × D) (T q : ℕ) [NeZero q] (k : ℕ) (g : Graph Constraint) :
    (amplifyIter fallback rotate T q k g).edges.length =
      amplifyEdgeFactor SelectedAlphabet D T q ^ k * g.edges.length := by
  unfold amplifyIter
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [Function.iterate_succ_apply', length_edges_amplify, ih, pow_succ', Nat.mul_assoc]

/-- A polynomial-time schedule of at most `⌈log₂ |E|⌉` normalized rounds has polynomial cost
in the original input encoding. Well-formed endpoints and the full table bound supply the
loop's size invariant. -/
theorem isPolyTime_amplifyIter {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {rounds : Input → ℕ} {labelEncoding : D ↪ List Bool}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (hrounds : ComputableInPolyTime rounds input encUnary)
    (hrounds_le : ∀ x, rounds x ≤ Nat.clog 2 (graph x).edges.length)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (hcost : ComputableInPolyTime rotate
      (encPair encUnary (encPair encUnary labelEncoding)) (encPair encUnary labelEncoding))
    (fallback : Constraint) (T q : ℕ) [NeZero q] :
    ComputableInPolyTime (fun x => amplifyIter fallback rotate T q (rounds x) (graph x))
      input (encoding encConstraintTable) := by
  let factor := amplifySizeFactor SelectedAlphabet D T q
  let descriptorBound := Fintype.card SelectedAlphabet * (6 * Fintype.card SelectedAlphabet + 1)
  have heval :=
    isPolyTime_constraintTableEval (α := SelectedAlphabet) (encPair encBool (encPi encBool))
  have hamplify := isPolyTime_amplify (graph := id) (eval := id)
    (alphabet := encPair encBool (encPi encBool)) .id' hcost heval fallback T q
  unfold amplifyIter
  apply ComputableInPolyTime.iterate hrounds hgraph hamplify
    (polyBounded_iterationSize_clog hgraph factor descriptorBound)
  exact fun x _ hi => iterate_length_encoding_le (valid := WellFormed) factor descriptorBound
    (fun g _ => g.wellFormed_amplify id fallback family rotate hrotate T q)
    (fun _ h => h) (fun _ _ edge _ => length_constraintTable_le edge.constraint)
    (fun g _ => vertices_add_edges_amplify_le id fallback rotate T q g)
    (hwellFormed x) (hi.trans (hrounds_le x))

/-- The full ceiling-log schedule is inferred automatically from the graph certificate. -/
@[fun_prop]
theorem isPolyTime_amplifyIter_clog {Input : Type} {input : Input ↪ List Bool}
    {graph : Input → Graph Constraint} {labelEncoding : D ↪ List Bool}
    (hgraph : ComputableInPolyTime graph input (encoding encConstraintTable))
    (hwellFormed : ∀ x, (graph x).WellFormed)
    (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
    (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
      (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
    (hcost : ComputableInPolyTime rotate
      (encPair encUnary (encPair encUnary labelEncoding)) (encPair encUnary labelEncoding))
    (fallback : Constraint) (T q : ℕ) [NeZero q] :
    ComputableInPolyTime
      (fun x => amplifyIter fallback rotate T q (Nat.clog 2 (graph x).edges.length) (graph x))
      input (encoding encConstraintTable) :=
  isPolyTime_amplifyIter hgraph hwellFormed (by fun_prop) (fun _ => le_rfl)
    family rotate hrotate hcost fallback T q

section Correctness

variable [Nonempty D] (fallback : Constraint)
  (family : (n : ℕ) → RotationMap (Fin n) D) (rotate : ℕ × (ℕ × D) → ℕ × D)
  (hrotate : ∀ n (v : Fin n) d, rotate (n, v.val, d) =
    (((family n).rot (v, d)).1.val, ((family n).rot (v, d)).2))
  (T q : ℕ) [NeZero q]
  (μ : ℝ) (hgap : ∀ n, (family n).spectralExpansion ≤ μ) (hμ : μ < 1)

include hrotate hgap hμ in
/-- Every round preserves satisfiability, hence so does their iteration. -/
theorem satisfiable_amplifyIter_iff (hT : 1 ≤ T) (hq : 2 ≤ q) (k : ℕ)
    (g : Graph Constraint) :
    ((amplifyIter fallback rotate T q k g).toGraph id).Satisfiable ↔
      (g.toGraph id).Satisfiable := by
  unfold amplifyIter
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',
      satisfiable_amplify_iff _ id fallback family rotate hrotate T q μ hgap hμ hT hq]
    exact ih

include hrotate hgap hμ in
/-- The rounds double the value until the fixed threshold is reached. -/
theorem min_le_unsatVal_amplifyIter (hq : 2 ≤ q)
    (hT : T = 4 * Fintype.card SelectedAlphabet * (q - 1))
    {γ : ℝ} (hγ : 0 ≤ γ)
    (hgain : 2 ≤ ConstraintGraph.Amplification.gain 840
      (Fintype.card SelectedAlphabet) (Fintype.card D) T q μ γ)
    (k : ℕ) (g : Graph Constraint) :
    min (2 ^ k * (g.toGraph id).unsatVal) γ ≤
      ((amplifyIter fallback rotate T q k g).toGraph id).unsatVal := by
  unfold amplifyIter
  exact min_two_pow_mul_le_iterate _ (fun graph : Graph Constraint => (graph.toGraph id).unsatVal)
      hγ (fun graph => graph.min_le_unsatVal_amplify id fallback family rotate hrotate
        T q μ hgap hμ hq (by simpa only [Fintype.card_eq_nat_card] using hT) hγ
        (by simpa only [Fintype.card_eq_nat_card] using hgain)) k g

include hrotate hgap hμ in
/-- Enough rounds turn every unsatisfiable input into a graph above the fixed gap. -/
theorem gap_le_unsatVal_amplifyIter (hq : 2 ≤ q)
    (hT : T = 4 * Fintype.card SelectedAlphabet * (q - 1))
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hgain : 2 ≤ ConstraintGraph.Amplification.gain 840
      (Fintype.card SelectedAlphabet) (Fintype.card D) T q μ γ)
    {g : Graph Constraint} (hunsat : ¬ (g.toGraph id).Satisfiable) {k : ℕ}
    (hk : g.edges.length ≤ 2 ^ k) :
    γ ≤ ((amplifyIter fallback rotate T q k g).toGraph id).unsatVal :=
  (g.toGraph id).gap_le_of_min_two_pow_mul_le hγ₁ hunsat
    (by simpa only [Fintype.card_fin] using hk)
    (min_le_unsatVal_amplifyIter fallback family rotate hrotate T q μ hgap hμ hq hT hγ hgain k g)

include hrotate hgap hμ in
/-- The logarithmic program has a constant soundness gap on every unsatisfiable input. -/
theorem gap_le_unsatVal_amplifyIter_clog (hq : 2 ≤ q)
    (hT : T = 4 * Fintype.card SelectedAlphabet * (q - 1))
    {γ : ℝ} (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (hgain : 2 ≤ ConstraintGraph.Amplification.gain 840
      (Fintype.card SelectedAlphabet) (Fintype.card D) T q μ γ)
    {g : Graph Constraint} (hunsat : ¬ (g.toGraph id).Satisfiable) :
    γ ≤ ((amplifyIter fallback rotate T q (Nat.clog 2 g.edges.length) g).toGraph id).unsatVal :=
  gap_le_unsatVal_amplifyIter fallback family rotate hrotate T q μ hgap hμ hq hT hγ hγ₁ hgain
    hunsat (Nat.le_pow_clog (by decide) _)

end Correctness

end Cslib.PCP.Encoded.Graph
