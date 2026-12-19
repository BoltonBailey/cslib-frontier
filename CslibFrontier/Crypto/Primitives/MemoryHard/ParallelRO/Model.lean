/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Primitives.MemoryHard.CMC
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Languages.Probabilistic.Notation

/-!
# Parallel random oracle model, DAG labeling, and ex-post-facto pebbling

This module defines the data-independent memory-hard function (`iMHF`) model in the parallel
random oracle model (`pROM`) and the ex-post-facto parallel black pebbling extraction of
[AlwenSerbinenko2015] (background provenance; internal theorem/page locators not verified).

Given an ordered acyclic graph `G : OrderedDAG V` and an oracle `H : Oracle G w`, `graphLabel G H`
evaluates each vertex recursively from its predecessors' labels and `graphFunction G T H` outputs
the labels of the target set `T`. Any valid parallel pebbling `P` induces an `honestEvaluator`
that wins `evalGame` with probability `1` and cumulative state `pebblingCMC P * w`. Conversely,
from any execution trace of a `pROM` adversary `A` on `H`, `exPostFactoPebbling A H` extracts a
parallel pebbling sequence that is valid whenever `noLuckyGuess A H` holds.

## Main definitions

* `Cslib.Crypto.MemoryHard.OrderedDAG`, `Cslib.Crypto.MemoryHard.completeOrderedDAG`
* `Cslib.Crypto.MemoryHard.NodeQuery`, `Cslib.Crypto.MemoryHard.Oracle`,
  `Cslib.Crypto.MemoryHard.graphLabel`, `Cslib.Crypto.MemoryHard.graphFunction`
* `Cslib.Crypto.MemoryHard.ParallelROAdversary`, `Cslib.Crypto.MemoryHard.evalGame`,
  `Cslib.Crypto.MemoryHard.honestEvaluator`
* `Cslib.Crypto.MemoryHard.exPostFactoConfig`, `Cslib.Crypto.MemoryHard.exPostFactoPebbling`,
  `Cslib.Crypto.MemoryHard.noLuckyGuess`

## Main results

* `Cslib.Crypto.MemoryHard.evalGame_prob_eq`
* `Cslib.Crypto.MemoryHard.honestEvaluator_cumulativeState`,
  `Cslib.Crypto.MemoryHard.honestEvaluator_isQueryBounded`,
  `Cslib.Crypto.MemoryHard.honestEvaluator_succeeds`,
  `Cslib.Crypto.MemoryHard.honestEvaluator_evalGame_prob`
* `Cslib.Crypto.MemoryHard.exPostFactoPebbling_valid`

## References

* [J. Alwen and V. Serbinenko, *High Parallel Complexity Graphs and Memory-Hard
  Functions*][AlwenSerbinenko2015] (background provenance; internal locators not verified).
-/

public section

namespace Cslib.Crypto.MemoryHard

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-! ## Ordered DAGs and graph-labeling functions (`iMHF`) -/

/-- A directed acyclic graph equipped with an ordered, duplicate-free predecessor list for each
vertex, determining the argument order to the random oracle at every node. -/
structure OrderedDAG (V : Type*) where
  /-- Immediate predecessors of each vertex in fixed argument order. -/
  preds : V → List V
  /-- Predecessor lists contain no duplicate vertices. -/
  preds_nodup : ∀ v, (preds v).Nodup
  /-- Acyclicity: the immediate-predecessor relation is well-founded. -/
  wf : WellFounded (fun u v => u ∈ preds v)

namespace OrderedDAG

/-- The underlying `Digraph` of an `OrderedDAG`, with `Adj u v ↔ u ∈ G.preds v`. -/
@[expose] def toDigraph {V : Type*} (G : OrderedDAG V) : Digraph V where
  Adj u v := u ∈ G.preds v

@[simp] theorem toDigraph_adj {V : Type*} (G : OrderedDAG V) {u v : V} :
    G.toDigraph.Adj u v ↔ u ∈ G.preds v := Iff.rfl

instance {V : Type*} [DecidableEq V] (G : OrderedDAG V) : DecidableRel G.toDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u ∈ G.preds v))

end OrderedDAG

/-- The complete DAG `K_n^→` on `Fin n` as an `OrderedDAG`, ordering each vertex's predecessors in
strictly increasing order. -/
@[expose] def completeOrderedDAG (n : ℕ) : OrderedDAG (Fin n) where
  preds v := (List.finRange n).filter fun u => decide (u < v)
  preds_nodup v := (List.nodup_finRange n).filter _
  wf := Subrelation.wf (r := InvImage (· < ·) Fin.val)
    (fun {u v} h => by
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at h
      exact h)
    (InvImage.wf _ wellFounded_lt)

/-- The underlying digraph of `completeOrderedDAG n` is `completeDAG n`. -/
@[simp] theorem completeOrderedDAG_toDigraph (n : ℕ) :
    (completeOrderedDAG n).toDigraph = completeDAG n := by
  ext u v
  simp [completeOrderedDAG]

/-- A domain-tagged oracle query for a vertex `v` of `G` and `w`-bit labels for each immediate
predecessor of `v` in `G.preds v`. -/
@[ext]
structure NodeQuery {V : Type*} (G : OrderedDAG V) (w : ℕ) where
  /-- The vertex being evaluated. -/
  vertex : V
  /-- The `w`-bit labels supplied for each predecessor in `G.preds vertex`. -/
  predLabels : Fin (G.preds vertex).length → Cslib.BitString w

instance {V : Type*} [DecidableEq V] (G : OrderedDAG V) (w : ℕ) :
    DecidableEq (NodeQuery G w) :=
  Equiv.decidableEq (β := (v : V) × (Fin (G.preds v).length → Cslib.BitString w))
    { toFun := fun q => ⟨q.vertex, q.predLabels⟩
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

noncomputable instance {V : Type*} [Fintype V] (G : OrderedDAG V) (w : ℕ) :
    Fintype (NodeQuery G w) :=
  Fintype.ofEquiv ((v : V) × (Fin (G.preds v).length → Cslib.BitString w))
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun q => ⟨q.vertex, q.predLabels⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- A `w`-bit random oracle table over the node queries of `G`. -/
abbrev Oracle {V : Type*} (G : OrderedDAG V) (w : ℕ) := NodeQuery G w → Cslib.BitString w

section GraphLabeling

variable {V : Type*} (G : OrderedDAG V)

/-- Recursive DAG labeling `graphLabel G H v = H(v, label(u₁), …, label(uₖ))`, defined by
well-founded recursion on `G.wf`. -/
noncomputable def graphLabel {w : ℕ} (H : Oracle G w) : V → Cslib.BitString w :=
  G.wf.fix fun v rec =>
    H ⟨v, fun i => rec (G.preds v)[i.val] (List.getElem_mem i.isLt)⟩

/-- Unfolding equation for `graphLabel`. -/
theorem graphLabel_eq {w : ℕ} (H : Oracle G w) (v : V) :
    graphLabel G H v = H ⟨v, fun i => graphLabel G H (G.preds v)[i.val]⟩ := by
  conv_lhs => rw [graphLabel, WellFounded.fix_eq]
  rfl

/-- The unique correct oracle query for vertex `v` under oracle `H`. -/
@[expose] noncomputable def correctQuery {w : ℕ} (H : Oracle G w) (v : V) : NodeQuery G w :=
  ⟨v, fun i => graphLabel G H (G.preds v)[i.val]⟩

@[simp] theorem correctQuery_vertex {w : ℕ} (H : Oracle G w) (v : V) :
    (correctQuery G H v).vertex = v := rfl

/-- Evaluating `H` at `correctQuery G H v` returns `graphLabel G H v`. -/
theorem apply_correctQuery {w : ℕ} (H : Oracle G w) (v : V) :
    H (correctQuery G H v) = graphLabel G H v :=
  (graphLabel_eq G H v).symm

/-- Distinct vertices always have distinct correct queries (because queries are vertex-tagged). -/
theorem correctQuery_injective {w : ℕ} (H : Oracle G w) :
    Function.Injective (correctQuery G H) := fun _ _ h => congrArg NodeQuery.vertex h

/-- The data-independent graph function (`iMHF`) outputs the labels of all target vertices `T`. -/
@[expose] noncomputable def graphFunction (T : Finset V) {w : ℕ} (H : Oracle G w) :
    (v : T) → Cslib.BitString w :=
  fun v => graphLabel G H v.val

/-- Evaluating `graphFunction` at a target vertex returns its `graphLabel`. -/
@[simp] theorem graphFunction_apply (T : Finset V) {w : ℕ} (H : Oracle G w) (v : T) :
    graphFunction G T H v = graphLabel G H v.val := rfl

end GraphLabeling

/-! ## Parallel random oracle model (`pROM`) adversaries and honest evaluation -/

/-- A deterministic parallel random oracle adversary for `graphFunction G T` with `w`-bit labels.
In each round `i : Fin rounds`, it maps its incoming state to a batch of parallel oracle queries
`queries i`, receives all oracle answers simultaneously, and produces an outgoing state of
`stateBits i` bits. Its initial state before round `0` has `0` bits, and after the last round
`output` extracts candidate labels for all target vertices `T`. -/
structure ParallelROAdversary {V : Type*} (G : OrderedDAG V) (T : Finset V) (w : ℕ) where
  /-- Number of parallel oracle query rounds. -/
  rounds : ℕ
  /-- Bit-length `σ_i` of the state retained after round `i`. -/
  stateBits : Fin rounds → ℕ
  /-- Parallel query batch submitted in round `i` as a function of the incoming state. -/
  queries : (i : Fin rounds) →
    Cslib.BitString (Fin.cases 0 stateBits i.castSucc) → List (NodeQuery G w)
  /-- State update at round `i` from the incoming state and batch of oracle responses. -/
  next : (i : Fin rounds) →
    Cslib.BitString (Fin.cases 0 stateBits i.castSucc) → List (Cslib.BitString w) →
      Cslib.BitString (stateBits i)
  /-- Final target-label extraction from the state after the last round. -/
  output : Cslib.BitString (Fin.cases 0 stateBits (Fin.last rounds)) →
    ((v : T) → Cslib.BitString w)

namespace ParallelROAdversary

variable {V : Type*} {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Bit-length of the state entering round `r` (`0` at `r = 0`, `A.stateBits i` at `r = i.succ`). -/
abbrev stateLen (A : ParallelROAdversary G T w) (r : Fin (A.rounds + 1)) : ℕ :=
  Fin.cases 0 A.stateBits r

/-- Cumulative state complexity `st(A) = ∑ i, σ_i` in bits across all rounds. -/
@[expose] def cumulativeState (A : ParallelROAdversary G T w) : ℕ :=
  ∑ i : Fin A.rounds, A.stateBits i

/-- Adversary state after the first `r` rounds when interacting with oracle `H`. -/
@[expose] def stateAt (A : ParallelROAdversary G T w) (H : Oracle G w) :
    (r : Fin (A.rounds + 1)) → Cslib.BitString (A.stateLen r) :=
  Fin.induction Fin.elim0 fun i st =>
    A.next i st ((A.queries i st).map H)

@[simp] theorem stateAt_succ (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds) :
    A.stateAt H i.succ =
      A.next i (A.stateAt H i.castSucc) ((A.queries i (A.stateAt H i.castSucc)).map H) :=
  Fin.induction_succ _ _ i

/-- The parallel query batch submitted by `A` in round `i` when interacting with `H`. -/
@[expose] def queryBatch (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds) :
    List (NodeQuery G w) :=
  A.queries i (A.stateAt H i.castSucc)

/-- Total number of oracle queries submitted by `A` across all rounds on oracle `H`. -/
@[expose] def totalQueries (A : ParallelROAdversary G T w) (H : Oracle G w) : ℕ :=
  ∑ i : Fin A.rounds, (A.queryBatch H i).length

/-- Adversary `A` makes at most `q` total oracle queries on every oracle `H`. -/
@[expose] def IsQueryBounded (A : ParallelROAdversary G T w) (q : ℕ) : Prop :=
  ∀ H : Oracle G w, A.totalQueries H ≤ q

/-- The target labels output by `A` after interacting with oracle `H`. -/
@[expose] def evalOutput (A : ParallelROAdversary G T w) (H : Oracle G w) :
    (v : T) → Cslib.BitString w :=
  A.output (A.stateAt H (Fin.last A.rounds))

/-- Adversary `A` succeeds on oracle `H` when its output equals `graphFunction G T H`. -/
@[expose] def succeeds (A : ParallelROAdversary G T w) (H : Oracle G w) : Prop :=
  A.evalOutput H = graphFunction G T H

end ParallelROAdversary

/-- The `pROM` evaluation game: sample a uniformly random oracle `H` and test whether `A` outputs
the exact target labels `graphFunction G T H`. -/
noncomputable def evalGame {V : Type} [Fintype V] [DecidableEq V] (G : OrderedDAG V)
    (T : Finset V) (w : ℕ) (A : ParallelROAdversary G T w) : Game :=
  open Classical in do
    let H ← PMF.uniformOfFintype (Oracle G w)
    return decide (A.succeeds H)

/-- Real-valued success probability of `evalGame` as the fraction of oracles on which `A`
succeeds. -/
theorem evalGame_prob_eq {V : Type} [Fintype V] [DecidableEq V] (G : OrderedDAG V)
    (T : Finset V) (w : ℕ) (A : ParallelROAdversary G T w) :
    open Classical in
    Pr[evalGame G T w A] =
      ((Finset.univ.filter A.succeeds).card : ℝ) / (Fintype.card (Oracle G w) : ℝ) := by
  classical
  have hmass :
      evalGame G T w A true =
        ((Finset.univ.filter A.succeeds).card : ENNReal) / (Fintype.card (Oracle G w) : ENNReal) :=
    by
      simp only [evalGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_apply, PMF.uniformOfFintype_apply, PMF.pure_apply, tsum_fintype,
        eq_comm (a := true), decide_eq_true_eq]
      rw [div_eq_mul_inv, ← Finset.sum_boole, Finset.sum_mul]
      refine Finset.sum_congr rfl fun H _ => ?_
      by_cases hH : A.succeeds H <;> simp [hH]
  change (evalGame G T w A true).toReal = _
  rw [hmass, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-! ### Honest evaluator from a valid parallel pebbling (upper bound and non-vacuity) -/

section HonestEvaluator

variable {V : Type*} [DecidableEq V]

/-- Pack a label assignment on a finite set `C` of vertices into `C.card * w` bits. -/
private noncomputable def packLabels (C : Finset V) (w : ℕ) (f : C → Cslib.BitString w) :
    Cslib.BitString (C.card * w) :=
  fun idx =>
    let p := finProdFinEquiv.symm idx
    f (C.equivFin.symm p.1) p.2

/-- Unpack `C.card * w` bits back into a label assignment on `C`. -/
private noncomputable def unpackLabels (C : Finset V) (w : ℕ)
    (s : Cslib.BitString (C.card * w)) : C → Cslib.BitString w :=
  fun v bit => s (finProdFinEquiv (C.equivFin v, bit))

omit [DecidableEq V] in
private theorem unpackLabels_packLabels (C : Finset V) (w : ℕ) (f : C → Cslib.BitString w) :
    unpackLabels C w (packLabels C w f) = f := by
  funext v bit
  simp [unpackLabels, packLabels]

/-- Configuration indexed by `Fin (P.length + 1)` matching `Fin.cases 0 (fun i => P[i].card * w)`
definitionally on `0` and `i.succ`. -/
private def configFin (P : ParallelPebbleSeq V) : Fin (P.length + 1) → Finset V :=
  Fin.cases ∅ fun i => P[i]

omit [DecidableEq V] in
private theorem configFin_eq_pebbleConfig (P : ParallelPebbleSeq V) (r : Fin (P.length + 1)) :
    configFin P r = pebbleConfig P r.val := by
  refine Fin.cases rfl (fun i => ?_) r
  simp [configFin]

/-- Unpack a state of bit-length `Fin.cases 0 (fun i => P[i].card * w) r` into a label assignment
on `configFin P r` without dependent casts. -/
private noncomputable def unpackState (P : ParallelPebbleSeq V) (w : ℕ) :
    (r : Fin (P.length + 1)) →
      Cslib.BitString (Fin.cases 0 (fun i : Fin P.length => (P[i]).card * w) r) →
      (configFin P r → Cslib.BitString w) :=
  Fin.cases (fun _ v => absurd v.property (Finset.notMem_empty v.val))
    (fun i st => unpackLabels P[i] w st)

/-- The honest `pROM` evaluator associated with any valid parallel pebbling `P` of `T` on `G`:
at each round `i`, it queries every vertex `v ∈ P[i] \ P_{i-1}` using stored predecessor labels,
stores the `w`-bit labels of all vertices in `P[i]`, and outputs the target labels from
`finalConfig P`. -/
noncomputable def honestEvaluator (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) :
    ParallelROAdversary G T w :=
  let newVerts : Fin P.length → List V := fun i => (P[i] \ pebbleConfig P i.val).toList
  { rounds := P.length
    stateBits := fun i => (P[i]).card * w
    queries := fun i st =>
      let prevMap := unpackState P w i.castSucc st
      (newVerts i).attach.map fun ⟨v, hv⟩ =>
        have hv' : v ∈ P[i] \ pebbleConfig P i.val := Finset.mem_toList.mp hv
        have hstep := hP.1 i.val i.isLt
        ⟨v, fun k =>
          have hadj : G.toDigraph.Adj (G.preds v)[k.val] v := List.getElem_mem k.isLt
          have hmem : (G.preds v)[k.val] ∈ configFin P i.castSucc := by
            rw [configFin_eq_pebbleConfig, Fin.val_castSucc]
            rw [pebbleConfig_succ_eq_getElem P i.isLt] at hstep
            exact hstep.pred_mem_of_notMem (Finset.mem_sdiff.mp hv').1
              (Finset.mem_sdiff.mp hv').2 hadj
          prevMap ⟨(G.preds v)[k.val], hmem⟩⟩
    next := fun i st answers =>
      let prevMap := unpackState P w i.castSucc st
      let table : List (V × Cslib.BitString w) := (newVerts i).zip answers
      packLabels P[i] w fun ⟨v, _⟩ =>
        if hprev : v ∈ configFin P i.castSucc then prevMap ⟨v, hprev⟩
        else (table.lookup v).getD (fun _ => false)
    output := fun st =>
      let finMap := unpackState P w (Fin.last P.length) st
      fun v =>
        have hmem : v.val ∈ configFin P (Fin.last P.length) := by
          rw [configFin_eq_pebbleConfig, Fin.val_last]
          exact hP.2 v.property
        finMap ⟨v.val, hmem⟩ }

/-- The honest evaluator runs for `P.length` parallel rounds. -/
@[simp] theorem honestEvaluator_rounds (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) :
    (honestEvaluator G T w P hP).rounds = P.length := by rfl

/-- The honest evaluator uses exactly `pebblingCMC P * w` cumulative bits of state. -/
theorem honestEvaluator_cumulativeState (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) :
    (honestEvaluator G T w P hP).cumulativeState = pebblingCMC P * w := by
  rw [ParallelROAdversary.cumulativeState, pebblingCMC_eq_sum_fin, Finset.sum_mul]
  rfl

/-- The honest evaluator makes at most `pebblingCMC P` total oracle queries on every oracle. -/
theorem honestEvaluator_isQueryBounded (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) :
    (honestEvaluator G T w P hP).IsQueryBounded (pebblingCMC P) := by
  intro H
  rw [ParallelROAdversary.totalQueries, pebblingCMC_eq_sum_fin]
  refine Finset.sum_le_sum fun i _ => ?_
  change (((P[i] \ pebbleConfig P i.val).toList.attach).map _).length ≤ (P[i]).card
  rw [List.length_map, List.length_attach, Finset.length_toList]
  exact Finset.card_le_card Finset.sdiff_subset

/-- Helper: looking up `a` in `l.zip (l.map f)` returns `some (f a)` for `a ∈ l` when `l` is
duplicate-free. -/
private theorem lookup_zip_map {α β : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup)
    (f : α → β) {a : α} (ha : a ∈ l) : (l.zip (l.map f)).lookup a = some (f a) := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.zip_cons_cons, List.lookup_cons]
    rcases List.mem_cons.mp ha with rfl | hmem
    · simp
    · have hne : (a == x) = false := beq_false_of_ne (fun h => hl.1 (h ▸ hmem))
      rw [hne]
      exact ih hl.2 hmem

/-- The honest evaluator succeeds on every oracle `H`. -/
theorem honestEvaluator_succeeds (G : OrderedDAG V) (T : Finset V) (w : ℕ)
    (P : ParallelPebbleSeq V) (hP : ValidParallelPebbling G.toDigraph T P) (H : Oracle G w) :
    (honestEvaluator G T w P hP).succeeds H := by
  have hinv : ∀ r : Fin (P.length + 1),
      unpackState P w r ((honestEvaluator G T w P hP).stateAt H r) =
        fun v => graphLabel G H v.val := by
    intro r
    refine Fin.induction ?_ ?_ r
    · funext ⟨v, hv⟩
      exact absurd hv (Finset.notMem_empty v)
    · intro i ih
      have hmap_ans :
          ((honestEvaluator G T w P hP).queries i
              ((honestEvaluator G T w P hP).stateAt H i.castSucc)).map H =
            ((P[i] \ pebbleConfig P i.val).toList).map (graphLabel G H) := by
        change ((P[i] \ pebbleConfig P i.val).toList.attach.map _).map H = _
        rw [List.map_map, show ((P[i] \ pebbleConfig P i.val).toList).map (graphLabel G H) =
            (P[i] \ pebbleConfig P i.val).toList.attach.map (fun x => graphLabel G H x.val) by simp]
        refine List.map_congr_left fun ⟨v, hv⟩ _ => ?_
        simp only [Function.comp_apply]
        have harg :
            (⟨v, fun k =>
              unpackState P w i.castSucc ((honestEvaluator G T w P hP).stateAt H i.castSucc)
                ⟨(G.preds v)[k.val], by
                  rw [configFin_eq_pebbleConfig, Fin.val_castSucc]
                  have hv' : v ∈ P[i] \ pebbleConfig P i.val := Finset.mem_toList.mp hv
                  have hstep := hP.1 i.val i.isLt
                  rw [pebbleConfig_succ_eq_getElem P i.isLt] at hstep
                  exact hstep.pred_mem_of_notMem (Finset.mem_sdiff.mp hv').1
                    (Finset.mem_sdiff.mp hv').2 (List.getElem_mem k.isLt)⟩⟩ : NodeQuery G w) =
              correctQuery G H v := by
          ext
          · rfl
          · exact heq_of_eq (funext fun k => congrFun ih ⟨(G.preds v)[k.val], _⟩)
        rw [harg, apply_correctQuery G H v]
      funext ⟨v, hv⟩
      have hst_succ := ParallelROAdversary.stateAt_succ (honestEvaluator G T w P hP) H i
      change unpackLabels P[i] w ((honestEvaluator G T w P hP).stateAt H i.succ) ⟨v, hv⟩ =
        graphLabel G H v
      rw [show (honestEvaluator G T w P hP).stateAt H i.succ =
          (honestEvaluator G T w P hP).next i ((honestEvaluator G T w P hP).stateAt H i.castSucc)
            (((honestEvaluator G T w P hP).queries i
              ((honestEvaluator G T w P hP).stateAt H i.castSucc)).map H) from hst_succ, hmap_ans]
      dsimp only [honestEvaluator]
      rw [unpackLabels_packLabels]
      split_ifs with hprev
      · exact congrFun ih ⟨v, hprev⟩
      · have hv_not : v ∉ pebbleConfig P i.val := by
          rwa [configFin_eq_pebbleConfig, Fin.val_castSucc] at hprev
        have hv_sdiff : v ∈ (P[i] \ pebbleConfig P i.val).toList :=
          Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨hv, hv_not⟩)
        rw [lookup_zip_map (Finset.nodup_toList _) (graphLabel G H) hv_sdiff]
        rfl
  funext v
  exact congrFun (hinv (Fin.last P.length)) ⟨v.val, by
    rw [configFin_eq_pebbleConfig, Fin.val_last]
    exact hP.2 v.property⟩

/-- The honest evaluator wins `evalGame` with probability `1`. -/
theorem honestEvaluator_evalGame_prob {V : Type} [Fintype V] [DecidableEq V] (G : OrderedDAG V)
    (T : Finset V) (w : ℕ) (P : ParallelPebbleSeq V)
    (hP : ValidParallelPebbling G.toDigraph T P) :
    Pr[evalGame G T w (honestEvaluator G T w P hP)] = 1 := by
  classical
  rw [evalGame_prob_eq]
  have hcard :
      (Finset.univ.filter (honestEvaluator G T w P hP).succeeds).card =
        Fintype.card (Oracle G w) := by
    simp [honestEvaluator_succeeds]
  rw [hcard, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end HonestEvaluator

/-! ## Ex-post-facto parallel pebbling extraction -/

section ExPostFacto

variable {V : Type*} {G : OrderedDAG V} {T : Finset V} {w : ℕ}

/-- Vertex `v`'s correct query appears in the adversary's query batch at round `i`. -/
@[expose] def queriedAt (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds)
    (v : V) : Prop :=
  correctQuery G H v ∈ A.queryBatch H i

/-- Vertex `v`'s label is used as a predecessor argument inside some correct successor query in
the adversary's batch at round `i`. -/
@[expose] def usedAt (A : ParallelROAdversary G T w) (H : Oracle G w) (i : Fin A.rounds)
    (v : V) : Prop :=
  ∃ u : V, v ∈ G.preds u ∧ correctQuery G H u ∈ A.queryBatch H i

/-- Vertex `v` is needed after step `r` (`0 ≤ r ≤ A.rounds`) before being requeried: either `v`
is used in some round `j ≥ r` without being queried in `[r, j)`, or `v ∈ T` and `v` is never
queried in `[r, A.rounds)`. -/
@[expose] def neededAfter (A : ParallelROAdversary G T w) (H : Oracle G w) (r : ℕ) (v : V) :
    Prop :=
  (∃ j : Fin A.rounds, r ≤ j.val ∧ usedAt A H j v ∧
      ∀ k : Fin A.rounds, r ≤ k.val → k.val < j.val → ¬ queriedAt A H k v) ∨
    (r ≤ A.rounds ∧ v ∈ T ∧ ∀ k : Fin A.rounds, r ≤ k.val → ¬ queriedAt A H k v)

/-- The ex-post-facto pebble configuration at step `r`: all vertices `v` satisfying
`neededAfter A H r v`. -/
noncomputable def exPostFactoConfig [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (r : ℕ) : Finset V :=
  open Classical in
  Finset.univ.filter fun v => neededAfter A H r v

/-- Membership in `exPostFactoConfig A H r` is equivalent to `neededAfter A H r`. -/
theorem mem_exPostFactoConfig [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (r : ℕ) (v : V) : v ∈ exPostFactoConfig A H r ↔ neededAfter A H r v := by
  classical
  simp [exPostFactoConfig]

/-- The ex-post-facto parallel pebbling sequence `[P₁, …, P_R]` extracted from the execution of `A`
on `H`, where `P_{i+1} = exPostFactoConfig A H (i + 1)`. -/
@[expose] noncomputable def exPostFactoPebbling [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) : ParallelPebbleSeq V :=
  (List.finRange A.rounds).map fun i => exPostFactoConfig A H (i.val + 1)

@[simp] theorem length_exPostFactoPebbling [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) : (exPostFactoPebbling A H).length = A.rounds := by
  simp [exPostFactoPebbling]

/-- At each positive round `k + 1 ≤ A.rounds`, the pebble configuration of `exPostFactoPebbling`
is `exPostFactoConfig A H (k + 1)`. -/
theorem pebbleConfig_exPostFactoPebbling_succ [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) {k : ℕ} (hk : k < A.rounds) :
    pebbleConfig (exPostFactoPebbling A H) (k + 1) = exPostFactoConfig A H (k + 1) := by
  rw [pebbleConfig_succ_eq_getElem _ (by simp [hk])]
  simp [exPostFactoPebbling]

/-- No lucky guess occurred on `H`: every vertex whose label is used in a successor query or the
final target output was queried strictly earlier. -/
@[expose] def noLuckyGuess [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w) : Prop :=
  exPostFactoConfig A H 0 = ∅

/-- At the final step `A.rounds`, `exPostFactoConfig A H A.rounds = T`. -/
private theorem exPostFactoConfig_final [Fintype V] (A : ParallelROAdversary G T w)
    (H : Oracle G w) : exPostFactoConfig A H A.rounds = T := by
  ext v
  rw [mem_exPostFactoConfig, neededAfter]
  constructor
  · rintro (⟨j, hj, -, -⟩ | ⟨-, hvT, -⟩)
    · exact absurd j.isLt (by omega)
    · exact hvT
  · intro hvT
    exact Or.inr ⟨le_rfl, hvT, fun k hk => absurd k.isLt (by omega)⟩

/-- Every consecutive pair `(exPostFactoConfig A H i, exPostFactoConfig A H (i + 1))` is a legal
parallel black pebbling step on `G.toDigraph`. -/
private theorem exPostFactoConfig_step [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (i : Fin A.rounds) :
    ParallelPebbleStep G.toDigraph (exPostFactoConfig A H i.val)
      (exPostFactoConfig A H (i.val + 1)) := by
  intro v hv
  by_cases hvi : v ∈ exPostFactoConfig A H i.val
  · exact Or.inl hvi
  · right
    intro u huv
    have hqvi : queriedAt A H i v := by
      by_contra hnq
      apply hvi
      rw [mem_exPostFactoConfig] at hv ⊢
      rcases hv with ⟨j, hj, huse, hnoq⟩ | ⟨hbound, hvT, hnoq⟩
      · refine Or.inl ⟨j, by omega, huse, fun k hk1 hk2 => ?_⟩
        rcases eq_or_lt_of_le hk1 with heq | hlt
        · exact (Fin.ext heq.symm : k = i) ▸ hnq
        · exact hnoq k (by omega) hk2
      · refine Or.inr ⟨by omega, hvT, fun k hk => ?_⟩
        rcases eq_or_lt_of_le hk with heq | hlt
        · exact (Fin.ext heq.symm : k = i) ▸ hnq
        · exact hnoq k (by omega)
    rw [mem_exPostFactoConfig]
    exact Or.inl ⟨i, le_rfl, ⟨v, huv, hqvi⟩, fun _ hk1 hk2 => by omega⟩

/-- Whenever no lucky guess occurs, `exPostFactoPebbling A H` is a valid parallel pebbling of `T`
on `G.toDigraph`. -/
theorem exPostFactoPebbling_valid [Fintype V] (A : ParallelROAdversary G T w) (H : Oracle G w)
    (hnl : noLuckyGuess A H) :
    ValidParallelPebbling G.toDigraph T (exPostFactoPebbling A H) := by
  refine ⟨?_, ?_⟩
  · intro t ht
    rw [length_exPostFactoPebbling] at ht
    rw [pebbleConfig_exPostFactoPebbling_succ A H ht]
    cases t with
    | zero =>
      rw [pebbleConfig_zero, ← hnl]
      exact exPostFactoConfig_step A H ⟨0, ht⟩
    | succ k =>
      rw [pebbleConfig_exPostFactoPebbling_succ A H (by omega)]
      exact exPostFactoConfig_step A H ⟨k + 1, ht⟩
  · rw [finalConfig, length_exPostFactoPebbling]
    cases hR : A.rounds with
    | zero =>
      rw [pebbleConfig_zero]
      have h0 : exPostFactoConfig A H 0 = T := by simpa [hR] using exPostFactoConfig_final A H
      rw [← h0, hnl]
    | succ m =>
      rw [pebbleConfig_exPostFactoPebbling_succ A H (by omega), ← hR, exPostFactoConfig_final]

end ExPostFacto

end Cslib.Crypto.MemoryHard
