/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.Space

/-!
# Execution time, stepping, locality, and `MultiTapeTM` compilation

Exact per-input query counts (`evalTime`, `RunsInTime`), single-step and iterated transitions
(`stepOf`, `oneStep`, `iterStep`), queried coordinate sets (`queriesAt`) with locality
(`iterStep_eq_of_disjoint_queriesAt`), and time-bounded compilation from ranked graphs
(`Graph.exists_branchingProgram_stepOf`, `Graph.exists_branchingProgram_runsInTime`) and
visited-space multi-tape Turing machines (`Turing.MultiTapeTM.exists_branchingProgram_runsInTime`).

## Main definitions

* `Cslib.BranchingPrograms.BranchingProgram.Nodes.evalTime`,
  `Cslib.BranchingPrograms.BranchingProgram.evalTime`,
  `Cslib.BranchingPrograms.BranchingProgram.RunsInTime`: exact execution time.
* `Cslib.BranchingPrograms.BranchingProgram.Nodes.stepOf`,
  `Cslib.BranchingPrograms.BranchingProgram.stepOf`,
  `Cslib.BranchingPrograms.BranchingProgram.oneStep`,
  `Cslib.BranchingPrograms.BranchingProgram.iterStep`,
  `Cslib.BranchingPrograms.BranchingProgram.queriesAt`: node transitions, iterated stepping, and
  queried coordinate sets.

## Main results

* `Cslib.BranchingPrograms.BranchingProgram.iterStep_eq_of_disjoint_queriesAt`: locality of a
  bounded-length execution segment.
* `Cslib.BranchingPrograms.BranchingProgram.Graph.exists_branchingProgram_stepOf`,
  `Cslib.BranchingPrograms.BranchingProgram.Graph.exists_branchingProgram_runsInTime`,
  `Turing.MultiTapeTM.exists_branchingProgram_runsInTime`: time-bounded compilation from ranked
  graphs and multi-tape Turing machines.
-/

public section

namespace Cslib.BranchingPrograms

namespace BranchingProgram

variable {ι α : Type*}

namespace Nodes

/-- The number of input queries made along the computation path of `P` starting from node `v` on
input `x` before reaching a sink. -/
@[expose]
def evalTime (x : ι → α) : {n : ℕ} → Nodes ι α n → Fin n → ℕ
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink _ => 0
        | .branch i next => P.evalTime x (next (x i)) + 1)
      (P.evalTime x) v

@[simp]
theorem evalTime_node_castSucc {n : ℕ} (P : Nodes ι α n) (step : Step ι α (Fin n))
    (x : ι → α) (v : Fin n) : (P.node step).evalTime x v.castSucc = P.evalTime x v := by
  simp [evalTime]

@[simp]
theorem evalTime_node_last_sink {n : ℕ} (P : Nodes ι α n) (b : Bool) (x : ι → α) :
    (P.node (.sink b)).evalTime x (Fin.last n) = 0 := by
  simp [evalTime]

@[simp]
theorem evalTime_node_last_branch {n : ℕ} (P : Nodes ι α n) (i : ι) (next : α → Fin n)
    (x : ι → α) :
    (P.node (.branch i next)).evalTime x (Fin.last n) = P.evalTime x (next (x i)) + 1 := by
  simp [evalTime]

/-- The action at node `v` of `P`, with branch successors viewed as nodes in `Fin n`. -/
@[expose]
def stepOf : {n : ℕ} → Nodes ι α n → Fin n → Step ι α (Fin n)
  | _, .empty, v => v.elim0
  | _, .node P step, v =>
    Fin.lastCases
      (match step with
        | .sink b => .sink b
        | .branch i next => .branch i fun a => (next a).castSucc)
      (fun u => match P.stepOf u with
        | .sink b => .sink b
        | .branch i next => .branch i fun a => (next a).castSucc)
      v

private theorem eval_and_evalTime_of_stepOf {n : ℕ} (P : Nodes ι α n) (x : ι → α) (v : Fin n) :
    match P.stepOf v with
    | .sink b => P.eval x v = b ∧ P.evalTime x v = 0
    | .branch i next =>
      P.eval x v = P.eval x (next (x i)) ∧ P.evalTime x v = P.evalTime x (next (x i)) + 1 := by
  induction P with
  | empty => exact v.elim0
  | node P step ih =>
    induction v using Fin.lastCases with
    | last => cases step <;> simp [stepOf]
    | cast u =>
      have hu := ih u
      simp only [stepOf, Fin.lastCases_castSucc]
      cases hsu : P.stepOf u <;> simp only [hsu] at hu <;> simpa using hu

theorem eval_eq_of_stepOf_sink {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n} {b : Bool}
    (h : P.stepOf v = .sink b) : P.eval x v = b :=
  (by simpa only [h] using eval_and_evalTime_of_stepOf P x v : _ ∧ _).1

theorem eval_eq_of_stepOf_branch {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n}
    {i : ι} {next : α → Fin n} (h : P.stepOf v = .branch i next) :
    P.eval x v = P.eval x (next (x i)) :=
  (by simpa only [h] using eval_and_evalTime_of_stepOf P x v : _ ∧ _).1

theorem evalTime_eq_of_stepOf_sink {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n}
    {b : Bool} (h : P.stepOf v = .sink b) : P.evalTime x v = 0 :=
  (by simpa only [h] using eval_and_evalTime_of_stepOf P x v : _ ∧ _).2

theorem evalTime_eq_of_stepOf_branch {n : ℕ} (P : Nodes ι α n) (x : ι → α) {v : Fin n}
    {i : ι} {next : α → Fin n} (h : P.stepOf v = .branch i next) :
    P.evalTime x v = P.evalTime x (next (x i)) + 1 :=
  (by simpa only [h] using eval_and_evalTime_of_stepOf P x v : _ ∧ _).2

end Nodes

/-- The number of input queries made by `P` on input `x` from its start node. -/
@[expose]
def evalTime (P : BranchingProgram ι α) (x : ι → α) : ℕ := P.nodes.evalTime x P.start

/-- A deterministic branching program runs in time `T` when it makes at most `T` input queries on
every input. -/
@[expose]
def RunsInTime (P : BranchingProgram ι α) (T : ℕ) : Prop := ∀ x, P.evalTime x ≤ T

/-- The action at node `v` of `P`. -/
@[expose]
def stepOf (P : BranchingProgram ι α) (v : Fin P.size) : Step ι α (Fin P.size) := P.nodes.stepOf v

/-- Advance by one step from node `v` on input `x`, staying fixed at a sink. -/
@[expose]
def oneStep (P : BranchingProgram ι α) (x : ι → α) (v : Fin P.size) : Fin P.size :=
  match P.stepOf v with
  | .sink _ => v
  | .branch i next => next (x i)

/-- The node reached from `v` after `t` steps on input `x`. -/
@[expose]
def iterStep (P : BranchingProgram ι α) (x : ι → α) (t : ℕ) (v : Fin P.size) : Fin P.size :=
  (P.oneStep x)^[t] v

@[simp]
theorem iterStep_zero (P : BranchingProgram ι α) (x : ι → α) (v : Fin P.size) :
    P.iterStep x 0 v = v := rfl

theorem iterStep_succ (P : BranchingProgram ι α) (x : ι → α) (t : ℕ) (v : Fin P.size) :
    P.iterStep x (t + 1) v = P.iterStep x t (P.oneStep x v) := Function.iterate_succ_apply _ t v

theorem iterStep_add (P : BranchingProgram ι α) (x : ι → α) (t₁ t₂ : ℕ) (v : Fin P.size) :
    P.iterStep x (t₁ + t₂) v = P.iterStep x t₂ (P.iterStep x t₁ v) := by
  rw [iterStep, iterStep, iterStep, add_comm, Function.iterate_add_apply]

/-- Stepping from a sink node fixes the node after any number of steps. -/
theorem iterStep_eq_self_of_sink (P : BranchingProgram ι α) (x : ι → α)
    {v : Fin P.size} {b : Bool} (hv : P.stepOf v = .sink b) :
    ∀ t : ℕ, P.iterStep x t v = v
  | 0 => rfl
  | t + 1 => by
    rw [iterStep_succ]
    simp only [oneStep, hv]
    exact iterStep_eq_self_of_sink P x hv t

/-- Evaluating `P` from `iterStep x t v` gives the same Boolean output as evaluating from `v`. -/
theorem nodes_eval_iterStep (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.eval x (P.iterStep x t v) = P.nodes.eval x v
  | 0, _ => rfl
  | t + 1, v => by
    rw [iterStep_succ, nodes_eval_iterStep P x t]
    unfold oneStep
    cases h : P.stepOf v with
    | sink _ => rfl
    | branch i next => exact (Nodes.eval_eq_of_stepOf_branch P.nodes x h).symm

/-- If `iterStep x t v` is a sink returning `b`, then `P.nodes.eval x v = b`. -/
theorem eval_eq_of_stepOf_iterStep_sink (P : BranchingProgram ι α) (x : ι → α) (t : ℕ)
    (v : Fin P.size) {b : Bool} (h : P.stepOf (P.iterStep x t v) = .sink b) :
    P.nodes.eval x v = b := by
  rw [← nodes_eval_iterStep P x t v]
  exact Nodes.eval_eq_of_stepOf_sink P.nodes x h

/-- Once `t ≥ P.nodes.evalTime x v`, `iterStep x t v` reaches a sink with `P.nodes.eval x v`. -/
theorem stepOf_iterStep_eq_sink_of_evalTime_le (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (t : ℕ) (v : Fin P.size), P.nodes.evalTime x v ≤ t →
      P.stepOf (P.iterStep x t v) = .sink (P.nodes.eval x v)
  | 0, v, ht => by
    cases h : P.stepOf v with
    | sink b => rw [iterStep_zero, h, Nodes.eval_eq_of_stepOf_sink P.nodes x h]
    | branch i next =>
      have := Nodes.evalTime_eq_of_stepOf_branch P.nodes x h
      omega
  | t + 1, v, ht => by
    rw [iterStep_succ]
    cases h : P.stepOf v with
    | sink b =>
      simpa only [oneStep, h] using stepOf_iterStep_eq_sink_of_evalTime_le P x t v
        ((Nodes.evalTime_eq_of_stepOf_sink P.nodes x h).le.trans (Nat.zero_le t))
    | branch i next =>
      have htime := Nodes.evalTime_eq_of_stepOf_branch P.nodes x h
      have heval := Nodes.eval_eq_of_stepOf_branch P.nodes x h
      simpa only [oneStep, h, heval] using
        stepOf_iterStep_eq_sink_of_evalTime_le P x t (next (x i)) (by omega)

/-- The finite set of coordinates queried during `len` steps starting from node `v` on input `x`. -/
@[expose]
def queriesAt [DecidableEq ι] (P : BranchingProgram ι α) :
    Fin P.size → ℕ → (ι → α) → Finset ι
  | _, 0, _ => ∅
  | v, len + 1, x =>
    match P.stepOf v with
    | .sink _ => ∅
    | .branch i next => insert i (P.queriesAt (next (x i)) len x)

/-- At most `len` distinct coordinates are queried during `len` steps. -/
theorem card_queriesAt_le [DecidableEq ι] (P : BranchingProgram ι α) (v : Fin P.size) (len : ℕ)
    (x : ι → α) : (P.queriesAt v len x).card ≤ len := by
  induction len generalizing v with
  | zero => exact Nat.zero_le _
  | succ len ih =>
    unfold queriesAt
    cases P.stepOf v with
    | sink _ => exact Nat.zero_le _
    | branch i next => exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (ih _))

/-- If `y` agrees with `x` outside `S` and `P.queriesAt v len x` is disjoint from `S`, then `y`
reaches the same node after `len` steps and queries the same set of coordinates. -/
theorem iterStep_eq_of_disjoint_queriesAt [DecidableEq ι] (P : BranchingProgram ι α)
    {v : Fin P.size} {len : ℕ} {x y : ι → α} {S : Finset ι}
    (hdisj : Disjoint (P.queriesAt v len x) S) (heq : ∀ i, i ∉ S → y i = x i) :
    P.iterStep y len v = P.iterStep x len v ∧ P.queriesAt v len y = P.queriesAt v len x := by
  induction len generalizing v with
  | zero => exact ⟨rfl, rfl⟩
  | succ len ih =>
    unfold queriesAt at hdisj ⊢
    cases h : P.stepOf v with
    | sink b =>
      exact ⟨by rw [iterStep_eq_self_of_sink P y h, iterStep_eq_self_of_sink P x h], rfl⟩
    | branch i next =>
      rw [h] at hdisj
      have hi : y i = x i := heq i (Finset.disjoint_left.mp hdisj (Finset.mem_insert_self i _))
      obtain ⟨hstep, hq⟩ := ih (hdisj.mono_left (Finset.subset_insert i _))
      refine ⟨?_, ?_⟩
      · rw [iterStep_succ, iterStep_succ]
        simpa only [oneStep, h, hi] using hstep
      · dsimp only
        rw [hi, hq]

/-! ### Native ranked-graph and `MultiTapeTM` time-bounded compilation bridge -/

private theorem Nodes.stepOf_ofFn {n : ℕ} (f : ∀ k < n, Step ι α (Fin k))
    (k : ℕ) (hk : k < n) :
    (Nodes.ofFn f).stepOf ⟨k, hk⟩ = match f k hk with
      | .sink b => .sink b
      | .branch i next => .branch i fun a => ⟨(next a).val, (next a).isLt.trans hk⟩ := by
  induction n with
  | zero => exact absurd hk (Nat.not_lt_zero k)
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
    · change ((Nodes.ofFn fun j hj =>
          f j (Nat.lt_succ_of_lt hj)).node (f n (Nat.lt_succ_self n))).stepOf
        (⟨k, hlt⟩ : Fin n).castSucc = _
      simp only [Nodes.stepOf, Fin.lastCases_castSucc,
        ih (fun j hj => f j (Nat.lt_succ_of_lt hj)) hlt]
      cases f k hk <;> rfl
    · change ((Nodes.ofFn fun j hj =>
          f j (Nat.lt_succ_of_lt hj)).node (f k hk)).stepOf (Fin.last k) = _
      simp only [Nodes.stepOf, Fin.lastCases_last]
      cases f k hk <;> rfl

/-- Any ranked graph `G : BranchingProgram.Graph ι α Node` on a finite node type compiles into a
deterministic `BranchingProgram` equipped with a node bijection `idx : Node ≃ Fin P.size`
preserving the start node and every sink/branch transition. -/
theorem Graph.exists_branchingProgram_stepOf {Node : Type*} [Finite Node]
    (G : Graph ι α Node) :
    ∃ (P : BranchingProgram ι α) (idx : Node ≃ Fin P.size),
      P.start = idx G.start ∧
      (∀ {v : Node} {b : Bool}, G.node v = .sink b → P.stepOf (idx v) = .sink b) ∧
      (∀ {v : Node} {i : ι} {next : α → Node}, G.node v = .branch i next →
        P.stepOf (idx v) = .branch i fun a => idx (next a)) := by
  let : Fintype Node := Fintype.ofFinite Node
  let rankOrder : LinearOrder Node :=
    LinearOrder.lift' (fun v => toLex (G.rank v, Fintype.equivFin Node v)) fun _ _ h =>
      (Fintype.equivFin Node).injective (congrArg (fun p => (ofLex p).2) h)
  let idx : Node ≃ Fin (Fintype.card Node) := (monoEquivOfFin Node rfl).symm.toEquiv
  have hidx_lt : ∀ {u v : Node}, G.rank u < G.rank v → idx u < idx v := fun h =>
    (monoEquivOfFin Node rfl).symm.strictMono (Prod.Lex.toLex_lt_toLex.mpr (Or.inl h))
  let stepAt : (k : ℕ) → k < Fintype.card Node → Step ι α (Fin k) := fun k hk =>
    match h : G.node (idx.symm ⟨k, hk⟩) with
    | .sink b => .sink b
    | .branch i next => .branch i fun a =>
      ⟨idx (next a), by
        have hlt := hidx_lt (G.rank_lt _ i next a h)
        rwa [Equiv.apply_symm_apply] at hlt⟩
  let P : BranchingProgram ι α := ⟨Nodes.ofFn stepAt, idx G.start⟩
  refine ⟨P, idx, rfl, fun {v b} hnv => ?_, fun {v i next} hnv => ?_⟩
  · have h0 := Nodes.stepOf_ofFn stepAt (idx v).val (idx v).isLt
    have hv : G.node (idx.symm ⟨(idx v).val, (idx v).isLt⟩) = .sink b := by
      rwa [Fin.eta, Equiv.symm_apply_apply]
    have hs : stepAt (idx v).val (idx v).isLt = .sink b := by
      dsimp only [stepAt]
      split
      · rename_i b' h'
        rw [hv] at h'
        cases h'
        rfl
      · rename_i _ _ h'
        rw [hv] at h'
        cases h'
    change P.stepOf (idx v) = _ at h0
    rw [h0, hs]
  · have h0 := Nodes.stepOf_ofFn stepAt (idx v).val (idx v).isLt
    have hv : G.node (idx.symm ⟨(idx v).val, (idx v).isLt⟩) = .branch i next := by
      rwa [Fin.eta, Equiv.symm_apply_apply]
    have hs : ∃ p : ∀ a, (idx (next a)).val < (idx v).val,
        stepAt (idx v).val (idx v).isLt = .branch i fun a => ⟨(idx (next a)).val, p a⟩ := by
      dsimp only [stepAt]
      split
      · rename_i _ h'
        rw [hv] at h'
        cases h'
      · rename_i i' next' h'
        rw [hv] at h'
        cases h'
        exact ⟨fun a => hidx_lt (G.rank_lt v i next a hnv), rfl⟩
    obtain ⟨_, hs⟩ := hs
    change P.stepOf (idx v) = _ at h0
    rw [h0, hs]

/-- Any ranked graph `G : BranchingProgram.Graph ι α Node` on a finite node type compiles into a
deterministic `BranchingProgram` of size `Fintype.card Node` computing `G.evalNode · G.start` in
time at most `G.rank G.start`. -/
theorem Graph.exists_branchingProgram_runsInTime {Node : Type*} [Fintype Node]
    (G : Graph ι α Node) :
    ∃ P : BranchingProgram ι α,
      P.size = Fintype.card Node ∧
      (∀ x, P.eval x = G.evalNode x G.start) ∧
      P.RunsInTime (G.rank G.start) := by
  obtain ⟨P, idx, hstart, hsink, hbranch⟩ := G.exists_branchingProgram_stepOf
  have hspec : ∀ (r : ℕ) (v : Node), G.rank v = r →
      ∀ x, P.nodes.eval x (idx v) = G.evalNode x v ∧ P.nodes.evalTime x (idx v) ≤ r := fun r => by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hrv x
      cases hnv : G.node v with
      | sink b =>
        refine ⟨(Nodes.eval_eq_of_stepOf_sink P.nodes x (hsink hnv)).trans
            (Graph.evalNode_sink x hnv).symm, ?_⟩
        rw [Nodes.evalTime_eq_of_stepOf_sink P.nodes x (hsink hnv)]
        exact Nat.zero_le _
      | branch i next =>
        have hlt : G.rank (next (x i)) < r := hrv ▸ G.rank_lt v i next (x i) hnv
        obtain ⟨heval_next, htime_next⟩ := ih _ hlt (next (x i)) rfl x
        refine ⟨?_, ?_⟩
        · rw [Graph.evalNode_branch x hnv, ← heval_next]
          exact Nodes.eval_eq_of_stepOf_branch P.nodes x (hbranch hnv)
        · rw [Nodes.evalTime_eq_of_stepOf_branch P.nodes x (hbranch hnv)]
          exact Nat.succ_le_of_lt (lt_of_le_of_lt htime_next hlt)
  refine ⟨P, by simpa using (Fintype.card_congr idx).symm, fun x => ?_, fun x => ?_⟩
  · simpa only [BranchingProgram.eval, hstart] using (hspec (G.rank G.start) G.start rfl x).1
  · simpa only [BranchingProgram.evalTime, hstart] using (hspec (G.rank G.start) G.start rfl x).2

end BranchingProgram

end Cslib.BranchingPrograms

namespace Turing.MultiTapeTM

open Cslib.BranchingPrograms

/-- **Time- and space-bounded branching-program compilation of a `MultiTapeTM`**: every `k`-tape
binary Turing machine running for `T` steps within visited work-tape space `s` on inputs of length
`n` compiles into a deterministic `BranchingProgram (Fin n) Bool` running in time at most `T` with
size `(T + 1) * (n + 2) * Fintype.card (BoundedStorage Bool State (fun _ => s)) * 3`. -/
theorem exists_branchingProgram_runsInTime {k : ℕ} {State : Type*} [Fintype State]
    (tm : MultiTapeTM k Bool State) (n s T : ℕ) :
    ∃ P : BranchingProgram (Fin n) Bool,
      P.size = (T + 1) * (n + 2) *
        Fintype.card (BoundedStorage Bool State (fun _ : Fin k => s)) * 3 ∧
      P.RunsInTime T ∧
      ∀ x : Fin n → Bool, tm.RunsInSpace (List.ofFn x) s →
        P.eval x = ((tm.runFrom (tm.initCfg (List.ofFn x)) T).output.head?).getD false := by
  obtain ⟨P, hsize, heval, htime⟩ :=
    (tm.spaceConfigGraph n s T).exists_branchingProgram_runsInTime
  have hrank : (tm.spaceConfigGraph n s T).rank (tm.spaceConfigGraph n s T).start = T := by
    simp [spaceConfigGraph, SpaceConfigNode.init]
  rw [hrank] at htime
  refine ⟨P, hsize.trans (SpaceConfigNode.card_eq ..), htime, fun x hs => ?_⟩
  rw [heval x, ← BranchingProgram.Graph.eval_toBranchingProgram, ← toBranchingProgram]
  exact tm.eval_toBranchingProgram hs

end Turing.MultiTapeTM
