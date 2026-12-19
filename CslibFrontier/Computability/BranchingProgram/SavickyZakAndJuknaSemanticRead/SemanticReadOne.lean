/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.TimeSpace
import CslibFrontier.Tactic.FinsetCard

/-!
# Semantic read-`k` predicates, ranked-graph query compilation, and the universal read-once bound

Defines `BranchingProgram.queryCount`, `BranchingProgram.IsSemanticReadK`,
`BranchingProgram.IsAcceptSemanticReadK`, and `IsSubfuncMixed`, compiles ranked graphs with exact
query traces (`BranchingProgram.Graph.queryList`, `BranchingProgram.Graph.exists_bp_queryCount`),
and proves the universal `|α| ^ t + 2` semantic read-once lower bound
(`card_pow_add_two_le_size_of_isSemanticReadOne`, Žák 1984; [Wegener][Wegener1987]; Simon and
Szegedy 1992).

## References

* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987]
-/

public section

open scoped BigOperators

namespace Cslib.BranchingPrograms

open Finset

/-! ### Semantic read-`k` predicates and `r`-subfunction-mixedness -/

open scoped Classical in
/-- Number of steps `< P.evalTime x` at which `P` queries coordinate `i` along its evaluation
trajectory on input `x`. -/
@[expose] noncomputable def BranchingProgram.queryCount {ι α : Type*}
    (P : BranchingProgram ι α) (x : ι → α) (i : ι) : ℕ :=
  ((range (P.evalTime x)).filter fun s =>
    match P.stepOf (P.iterStep x s P.start) with
    | .branch j _ => j = i
    | .sink _ => False).card

/-- A deterministic branching program is *semantically read-`k`-times* when no input's evaluation
trajectory queries any coordinate more than `k` times. -/
@[expose] def BranchingProgram.IsSemanticReadK {ι α : Type*}
    (k : ℕ) (P : BranchingProgram ι α) : Prop :=
  ∀ (x : ι → α) (i : ι), P.queryCount x i ≤ k

/-- A deterministic branching program is *semantically read-`k`-times on accepting inputs* when
every input accepted by `P` queries each coordinate at most `k` times along its evaluation
trajectory. -/
@[expose] def BranchingProgram.IsAcceptSemanticReadK {ι α : Type*}
    (k : ℕ) (P : BranchingProgram ι α) : Prop :=
  ∀ (x : ι → α), P.eval x = true → ∀ i : ι, P.queryCount x i ≤ k

/-- A function `f : (Fin m → α) → Bool` is *`r`-subfunction-mixed* when any two assignments
`β₁, β₂` differing on a coordinate set `U` of size at most `r` and agreeing outside `U` can be
separated by some completion `γ` outside `U`. -/
@[expose] def IsSubfuncMixed {m : ℕ} {α : Type*} (r : ℕ) (f : (Fin m → α) → Bool) : Prop :=
  ∀ (U : Finset (Fin m)), U.card ≤ r → ∀ β₁ β₂ : Fin m → α,
    (∃ i ∈ U, β₁ i ≠ β₂ i) → (∀ i ∉ U, β₁ i = β₂ i) →
    ∃ γ : Fin m → α,
      f (fun i => if i ∈ U then β₁ i else γ i) ≠ f (fun i => if i ∈ U then β₂ i else γ i)

/-! ### Stepping, `queryCount`, and ranked-graph compilation -/

private def branchVar? {ι α Node : Type*} : BranchingProgram.Step ι α Node → Option ι
  | .branch j _ => some j
  | .sink _ => none

@[local simp]
private theorem branchVar?_branch {ι α Node : Type*} (j : ι) (next : α → Node) :
    branchVar? (.branch j next) = some j := rfl

@[local simp]
private theorem branchVar?_sink {ι α Node : Type*} (b : Bool) :
    branchVar? (.sink b : BranchingProgram.Step ι α Node) = none := rfl

section SteppingHelpers

@[local simp]
private theorem iterStep_succ_right {ι α : Type*} (P : BranchingProgram ι α) (x : ι → α)
    (s : ℕ) (v : Fin P.size) :
    P.iterStep x (s + 1) v = P.oneStep x (P.iterStep x s v) := by
  simpa only [BranchingProgram.iterStep, Function.iterate_one] using P.iterStep_add x s 1 v

private theorem evalTime_iterStep_add {ι α : Type*} (P : BranchingProgram ι α) (x : ι → α) :
    ∀ s : ℕ, s ≤ P.evalTime x →
      P.nodes.evalTime x (P.iterStep x s P.start) + s = P.evalTime x
  | 0, _ => Nat.add_zero _
  | s + 1, hs => by
    have hih := evalTime_iterStep_add P x s (Nat.le_of_succ_le hs)
    rw [iterStep_succ_right]
    cases hst : P.stepOf (P.iterStep x s P.start) with
    | sink b =>
      have := BranchingProgram.Nodes.evalTime_eq_of_stepOf_sink P.nodes x hst
      omega
    | branch i next =>
      have := BranchingProgram.Nodes.evalTime_eq_of_stepOf_branch P.nodes x hst
      simp only [BranchingProgram.oneStep, hst]
      omega

private theorem stepOf_iterStep_not_sink_of_lt_evalTime {ι α : Type*} (P : BranchingProgram ι α)
    (x : ι → α) {s : ℕ} (hs : s < P.evalTime x) (b : Bool) :
    P.stepOf (P.iterStep x s P.start) ≠ .sink b := fun hsink => by
  have := BranchingProgram.Nodes.evalTime_eq_of_stepOf_sink P.nodes x hsink
  have := evalTime_iterStep_add P x s (le_of_lt hs)
  omega

private theorem mem_queriesAt_iff_exists_step {ι α : Type*} [DecidableEq ι]
    (P : BranchingProgram ι α) (v : Fin P.size) (len : ℕ) (x : ι → α) (i : ι) :
    i ∈ P.queriesAt v len x ↔ ∃ s < len, branchVar? (P.stepOf (P.iterStep x s v)) = some i := by
  induction len generalizing v with
  | zero => simp [BranchingProgram.queriesAt]
  | succ len ih =>
    unfold BranchingProgram.queriesAt
    cases hst : P.stepOf v with
    | sink b => simp [P.iterStep_eq_self_of_sink x hst, hst]
    | branch j next =>
      simp only [mem_insert, ih (next (x j))]
      refine ⟨?_, ?_⟩
      · rintro (rfl | ⟨s, hslt, hs⟩)
        · exact ⟨0, Nat.zero_lt_succ len, by simp [hst]⟩
        · exact ⟨s + 1, Nat.succ_lt_succ hslt, by
            simpa only [P.iterStep_succ, BranchingProgram.oneStep, hst] using hs⟩
      · rintro ⟨_ | s, hslt, hs⟩
        · simp only [BranchingProgram.iterStep_zero, hst, branchVar?_branch,
            Option.some.injEq] at hs
          exact Or.inl hs.symm
        · simp only [P.iterStep_succ, BranchingProgram.oneStep, hst] at hs
          exact Or.inr ⟨s, Nat.lt_of_succ_lt_succ hslt, hs⟩

open scoped Classical in
private theorem queryCount_eq_card_branchVar? {ι α : Type*} (P : BranchingProgram ι α)
    (x : ι → α) (i : ι) :
    P.queryCount x i =
      ((range (P.evalTime x)).filter fun s =>
        branchVar? (P.stepOf (P.iterStep x s P.start)) = some i).card := by
  unfold BranchingProgram.queryCount
  congr 1
  ext s
  simp only [mem_filter]
  cases P.stepOf (P.iterStep x s P.start) <;> simp

private theorem eq_of_isSemanticReadOne_step_eq {ι α : Type*} (P : BranchingProgram ι α)
    (hsem : P.IsSemanticReadK 1) {x : ι → α} {i : ι} {s₁ s₂ : ℕ}
    (hs₁ : s₁ < P.evalTime x) (hs₂ : s₂ < P.evalTime x)
    (hb₁ : branchVar? (P.stepOf (P.iterStep x s₁ P.start)) = some i)
    (hb₂ : branchVar? (P.stepOf (P.iterStep x s₂ P.start)) = some i) :
    s₁ = s₂ := by
  classical
  exact Finset.card_le_one.mp ((queryCount_eq_card_branchVar? P x i) ▸ hsem x i)
    s₁ (mem_filter.mpr ⟨mem_range.mpr hs₁, hb₁⟩) s₂ (mem_filter.mpr ⟨mem_range.mpr hs₂, hb₂⟩)

private def graphQueryRun {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) : ℕ → Node → List ι
  | 0, _ => []
  | r + 1, v =>
    match G.node v with
    | .sink _ => []
    | .branch i next => i :: graphQueryRun G x r (next (x i))

private theorem graphQueryRun_succ_of_rank_le {ι α Node : Type*}
    (G : BranchingProgram.Graph ι α Node) (x : ι → α) :
    ∀ (r : ℕ) (v : Node), G.rank v ≤ r → graphQueryRun G x (r + 1) v = graphQueryRun G x r v
  | 0, v, hr => by
    cases h : G.node v with
    | sink _ => simp [graphQueryRun, h]
    | branch i next => exact absurd (lt_of_lt_of_le (G.rank_lt v i next (x i) h) hr) (by omega)
  | r + 1, v, hr => by
    cases h : G.node v with
    | sink _ => simp [graphQueryRun, h]
    | branch i next =>
      have hlt := G.rank_lt v i next (x i) h
      simp only [graphQueryRun, h]
      exact congrArg (i :: ·) (graphQueryRun_succ_of_rank_le G x r (next (x i)) (by omega))

private theorem graphQueryRun_eq_of_rank_le {ι α Node : Type*}
    (G : BranchingProgram.Graph ι α Node) (x : ι → α) {r : ℕ} {v : Node} (hr : G.rank v ≤ r) :
    graphQueryRun G x r v = graphQueryRun G x (G.rank v) v := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (graphQueryRun_succ_of_rank_le G x k v hk).trans ih

/-- Ordered list of coordinates queried by a ranked graph `G` starting from node `v` on `x`. -/
def BranchingProgram.Graph.queryList {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) (v : Node) : List ι :=
  graphQueryRun G x (G.rank v) v

/-- A sink node in a ranked graph emits an empty query list. -/
@[simp]
theorem BranchingProgram.Graph.queryList_sink {ι α Node : Type*}
    (G : BranchingProgram.Graph ι α Node) (x : ι → α) {v : Node} {b : Bool}
    (h : G.node v = .sink b) :
    G.queryList x v = [] := by
  unfold BranchingProgram.Graph.queryList
  cases G.rank v <;> simp [graphQueryRun, h]

/-- A branch node in a ranked graph prepends its queried coordinate to the successor query list. -/
theorem BranchingProgram.Graph.queryList_branch {ι α Node : Type*}
    (G : BranchingProgram.Graph ι α Node) (x : ι → α) {v : Node} {i : ι} {next : α → Node}
    (h : G.node v = .branch i next) :
    G.queryList x v = i :: G.queryList x (next (x i)) := by
  have hlt : G.rank (next (x i)) < G.rank v := G.rank_lt v i next (x i) h
  rw [BranchingProgram.Graph.queryList, ← graphQueryRun_succ_of_rank_le G x (G.rank v) v le_rfl]
  simp only [graphQueryRun, h]
  exact congrArg (i :: ·) (graphQueryRun_eq_of_rank_le G x (le_of_lt hlt))

scoped grind_pattern BranchingProgram.Graph.queryList_sink =>
  G.queryList x v, BranchingProgram.Step.sink b

scoped grind_pattern BranchingProgram.Graph.queryList_branch =>
  G.queryList x v, BranchingProgram.Step.branch i next

private theorem queryList_length_le {ι α Node : Type*} (G : BranchingProgram.Graph ι α Node)
    (x : ι → α) :
    ∀ (r : ℕ) (v : Node), G.rank v ≤ r → (G.queryList x v).length ≤ r
  | 0, v, hr => by
    cases h : G.node v with
    | sink _ => grind
    | branch i next => exact absurd (lt_of_lt_of_le (G.rank_lt v i next (x i) h) hr) (by omega)
  | r + 1, v, hr => by
    cases h : G.node v with
    | sink _ => grind
    | branch i next =>
      have hlt := G.rank_lt v i next (x i) h
      have hih := queryList_length_le G x r (next (x i)) (by omega)
      grind

private theorem queryCount_succ_split {ι α : Type*} [DecidableEq ι] (Q : BranchingProgram ι α)
    (x : ι → α) {v : Fin Q.size} {j : ι} {next : α → Fin Q.size}
    (hst : Q.stepOf v = .branch j next) (L : ℕ) (i : ι) :
    ((range (L + 1)).filter fun s =>
      branchVar? (Q.stepOf (Q.iterStep x s v)) = some i).card =
      ((range L).filter fun s =>
        branchVar? (Q.stepOf (Q.iterStep x s (next (x j)))) = some i).card +
        if j = i then 1 else 0 := by
  simp only [card_filter, sum_range_succ', Q.iterStep_succ, BranchingProgram.oneStep, hst,
    BranchingProgram.iterStep_zero, branchVar?_branch, Option.some.injEq]

/-- Every finite ranked graph `G` compiles into a deterministic `BranchingProgram` of size
`Fintype.card Node` running in time `G.rank G.start` whose `queryCount` on `x` equals the list
multiplicity in `G.queryList x G.start`. -/
theorem BranchingProgram.Graph.exists_bp_queryCount {ι α Node : Type*} [DecidableEq ι]
    [Fintype Node] (G : BranchingProgram.Graph ι α Node) :
    ∃ Q : BranchingProgram ι α,
      Q.size = Fintype.card Node ∧
      (∀ x, Q.eval x = G.evalNode x G.start) ∧
      Q.RunsInTime (G.rank G.start) ∧
      ∀ x i, Q.queryCount x i = (G.queryList x G.start).count i := by
  classical
  obtain ⟨Q, idx, hstart, hstepOf_sink, hstepOf_branch⟩ := G.exists_branchingProgram_stepOf
  have hspec : ∀ (r : ℕ) (v : Node), G.rank v = r → ∀ (x : ι → α),
      Q.nodes.eval x (idx v) = G.evalNode x v ∧
      Q.nodes.evalTime x (idx v) = (G.queryList x v).length ∧
      ∀ i : ι,
        ((range (Q.nodes.evalTime x (idx v))).filter fun s =>
          branchVar? (Q.stepOf (Q.iterStep x s (idx v))) = some i).card =
          (G.queryList x v).count i := by
    intro r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro v hrv x
      cases hnv : G.node v with
      | sink b =>
        have hst := hstepOf_sink hnv
        have htime := BranchingProgram.Nodes.evalTime_eq_of_stepOf_sink Q.nodes x hst
        refine ⟨(BranchingProgram.Graph.evalNode_sink x hnv).symm ▸
            Q.eval_eq_of_stepOf_iterStep_sink x 0 (idx v) hst,
          by
            rw [htime]
            grind,
          fun i => by simp [htime, hnv]⟩
      | branch j next =>
        have hst := hstepOf_branch hnv
        obtain ⟨heval_n, htime_n, hcnt_n⟩ :=
          ih _ (hrv ▸ G.rank_lt v j next (x j) hnv) (next (x j)) rfl x
        have htime := BranchingProgram.Nodes.evalTime_eq_of_stepOf_branch Q.nodes x hst
        refine ⟨?_, ?_, fun i => ?_⟩
        · rw [BranchingProgram.Graph.evalNode_branch x hnv, ← heval_n,
            ← Q.nodes_eval_iterStep x 1 (idx v)]
          simp [BranchingProgram.iterStep, BranchingProgram.oneStep, hst]
        · rw [htime, htime_n]
          grind
        · rw [htime, G.queryList_branch x hnv, List.count_cons,
            queryCount_succ_split Q x hst _ i, hcnt_n i]
          by_cases hji : j = i <;> simp [hji]
  refine ⟨Q, by simpa using (Fintype.card_congr idx).symm,
    fun x => by simpa only [BranchingProgram.eval, hstart] using (hspec _ G.start rfl x).1,
    fun x => by
      rw [BranchingProgram.evalTime, hstart, (hspec _ G.start rfl x).2.1]
      exact queryList_length_le G x _ G.start le_rfl,
    fun x i => by
      rw [queryCount_eq_card_branchVar?, ← (hspec _ G.start rfl x).2.2 i,
        BranchingProgram.evalTime, hstart]
      congr 1
      ext s
      simp⟩

end SteppingHelpers

/-! ### Theorem 1: Universal `|α| ^ t + 2` lower bound for semantic read-once branching programs -/

section SemanticReadOneLower

private theorem semanticReadOne_evalTime_ge_of_isSubfuncMixed {m t : ℕ} {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) (htm : 2 * t ≤ m) {f : (Fin m → α) → Bool}
    (hmix : IsSubfuncMixed (2 * t) f) (P : BranchingProgram (Fin m) α)
    (hcomp : ∀ x, P.eval x = f x) (x : Fin m → α) :
    2 * t ≤ P.evalTime x := by
  classical
  by_contra hlt
  let I := P.queriesAt P.start (P.evalTime x) x
  have hI_le : I.card ≤ P.evalTime x := P.card_queriesAt_le P.start (P.evalTime x) x
  have hex_j : ∃ j : Fin m, j ∉ I := by finset_card [I]
  obtain ⟨j, hjI⟩ := hex_j
  obtain ⟨a, ha_ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) (x j)
  let U : Finset (Fin m) := insert j I
  let β₂ : Fin m → α := Function.update x j a
  obtain ⟨γ, hγ⟩ := hmix U ((card_insert_le j I).trans (by omega)) x β₂
    ⟨j, mem_insert_self j I, by simp [β₂, ha_ne.symm]⟩
    (fun i hi => by simp [β₂, show i ≠ j from fun h => hi (h ▸ mem_insert_self j I)])
  have heval_eq (z : Fin m → α) (hz : ∀ i ∈ I, z i = x i) : P.eval z = P.eval x := by
    obtain ⟨hiter, _⟩ := P.iterStep_eq_of_disjoint_queriesAt (S := Iᶜ) disjoint_compl_right
      (fun i hi => hz i (by simpa using hi))
    have hsink := hiter ▸ P.stepOf_iterStep_eq_sink_of_evalTime_le x (P.evalTime x) P.start le_rfl
    exact P.eval_eq_of_stepOf_iterStep_sink z (P.evalTime x) P.start hsink
  have hz₁ := heval_eq (fun i => if i ∈ U then x i else γ i)
    fun i hi => by simp [U, mem_insert_of_mem hi]
  have hz₂ := heval_eq (fun i => if i ∈ U then β₂ i else γ i)
    fun i hi => by simp [U, mem_insert_of_mem hi, β₂, show i ≠ j from fun h => hjI (h ▸ hi)]
  exact hγ (by rw [← hcomp, ← hcomp, hz₁, hz₂])

private theorem semanticReadOne_exists_unread_diff {m t : ℕ} {α : Type*}
    (P : BranchingProgram (Fin m) α) (hsem : P.IsSemanticReadK 1)
    {z₁ z₂ : Fin m → α} (ht_lt : t < P.evalTime z₁)
    (hiter_t : P.iterStep z₁ t P.start = P.iterStep z₂ t P.start)
    (hneq : P.eval z₁ ≠ P.eval z₂) :
    ∃ i₀ : Fin m, z₁ i₀ ≠ z₂ i₀ ∧ i₀ ∉ P.queriesAt P.start t z₁ := by
  classical
  have hex_div : ∃ s : ℕ, t + s < P.evalTime z₁ ∧ ∃ i₀ : Fin m, z₁ i₀ ≠ z₂ i₀ ∧
      branchVar? (P.stepOf (P.iterStep z₁ (t + s) P.start)) = some i₀ := by
    by_contra hno
    push Not at hno
    have hsame : ∀ s : ℕ, t + s ≤ P.evalTime z₁ →
        P.iterStep z₂ (t + s) P.start = P.iterStep z₁ (t + s) P.start := by
      intro s
      induction s with
      | zero => exact fun _ => by simpa using hiter_t.symm
      | succ s ih =>
        intro hs
        have hlt_s : t + s < P.evalTime z₁ := by omega
        rw [← Nat.add_assoc, iterStep_succ_right, iterStep_succ_right, ih (le_of_lt hlt_s)]
        cases hst : P.stepOf (P.iterStep z₁ (t + s) P.start) with
        | sink b => exact absurd hst (stepOf_iterStep_not_sink_of_lt_evalTime P z₁ hlt_s b)
        | branch j _ =>
          have hzj : z₁ j = z₂ j := by_contra fun hne => hno s hlt_s j hne (by simp [hst])
          simp [BranchingProgram.oneStep, hst, hzj]
    have hfin := hsame (P.evalTime z₁ - t) (by omega)
    rw [show t + (P.evalTime z₁ - t) = P.evalTime z₁ by omega] at hfin
    have hsink := hfin ▸ P.stepOf_iterStep_eq_sink_of_evalTime_le z₁ (P.evalTime z₁) P.start le_rfl
    exact hneq (P.eval_eq_of_stepOf_iterStep_sink z₂ (P.evalTime z₁) P.start hsink).symm
  obtain ⟨s, hs_lt, i₀, hzi₀, hstep_s⟩ := hex_div
  refine ⟨i₀, hzi₀, fun hi₀_mem => ?_⟩
  obtain ⟨s₀, hs₀_lt, hstep_s₀⟩ := (mem_queriesAt_iff_exists_step P P.start t z₁ i₀).mp hi₀_mem
  have := eq_of_isSemanticReadOne_step_eq P hsem (lt_trans hs₀_lt ht_lt) hs_lt hstep_s₀ hstep_s
  omega

private theorem semanticReadOne_card_queriesAt_eq {m t : ℕ} {α : Type*}
    (ht1 : 1 ≤ t) (htm : 2 * t ≤ m) (P : BranchingProgram (Fin m) α)
    (hsem : P.IsSemanticReadK 1) {x : Fin m → α} (ht_lt : t < P.evalTime x) :
    (P.queriesAt P.start t x).card = t := by
  classical
  let stepVar (s : ℕ) : Fin m := (branchVar? (P.stepOf (P.iterStep x s P.start))).getD ⟨0, by omega⟩
  have hstepVar {s : ℕ} (hs : s < t) :
      branchVar? (P.stepOf (P.iterStep x s P.start)) = some (stepVar s) := by
    cases hst : P.stepOf (P.iterStep x s P.start) with
    | sink b => exact absurd hst (stepOf_iterStep_not_sink_of_lt_evalTime P x (lt_trans hs ht_lt) b)
    | branch j _ => simp [stepVar, hst]
  have himg : (range t).image stepVar = P.queriesAt P.start t x := by
    ext i
    simp only [mem_image, mem_range, mem_queriesAt_iff_exists_step]
    exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, h ▸ hstepVar hs⟩,
      fun ⟨s, hs, hst⟩ => ⟨s, hs, Option.some.inj ((hstepVar hs).symm.trans hst)⟩⟩
  have hinj : Set.InjOn stepVar (range t : Set ℕ) := fun s₁ hs₁ s₂ hs₂ heq => by
    rw [coe_range, Set.mem_Iio] at hs₁ hs₂
    exact eq_of_isSemanticReadOne_step_eq P hsem (lt_trans hs₁ ht_lt) (lt_trans hs₂ ht_lt)
      (hstepVar hs₁) (heq ▸ hstepVar hs₂)
  rw [← himg, card_image_of_injOn hinj, card_range]

private theorem semanticReadOne_subfuncMixed_diff {m t : ℕ} {α : Type*}
    {f : (Fin m → α) → Bool} (hmix : IsSubfuncMixed (2 * t) f)
    (P : BranchingProgram (Fin m) α) (hsem : P.IsSemanticReadK 1) (hcomp : ∀ x, P.eval x = f x)
    (ht_lt : ∀ x, t < P.evalTime x) {x y : Fin m → α}
    (hv : P.iterStep x t P.start = P.iterStep y t P.start)
    (hU_card : (P.queriesAt P.start t x ∪ P.queriesAt P.start t y).card ≤ 2 * t)
    (β₁ β₂ : Fin m → α)
    (hdiff : ∃ i ∈ P.queriesAt P.start t x ∪ P.queriesAt P.start t y, β₁ i ≠ β₂ i)
    (hout : ∀ i ∉ P.queriesAt P.start t x ∪ P.queriesAt P.start t y, β₁ i = β₂ i)
    (hβ₁ : ∀ i ∈ P.queriesAt P.start t x, β₁ i = x i)
    (hβ₂ : ∀ i ∈ P.queriesAt P.start t y, β₂ i = y i) :
    ∃ j : Fin m, j ∈ P.queriesAt P.start t x ∪ P.queriesAt P.start t y ∧
      β₁ j ≠ β₂ j ∧ j ∉ P.queriesAt P.start t x := by
  classical
  let Ix := P.queriesAt P.start t x
  let Iy := P.queriesAt P.start t y
  let U := Ix ∪ Iy
  obtain ⟨γ, hγ⟩ := hmix U hU_card β₁ β₂ hdiff hout
  let z₁ : Fin m → α := fun i => if i ∈ U then β₁ i else γ i
  let z₂ : Fin m → α := fun i => if i ∈ U then β₂ i else γ i
  obtain ⟨hiter₁, hq₁⟩ := P.iterStep_eq_of_disjoint_queriesAt (x := x) (y := z₁) (S := Ixᶜ)
    disjoint_compl_right fun i hi => by
      have hiIx : i ∈ Ix := by simpa using hi
      simp [z₁, U, hiIx, hβ₁ i hiIx]
  obtain ⟨hiter₂, _⟩ := P.iterStep_eq_of_disjoint_queriesAt (x := y) (y := z₂) (S := Iyᶜ)
    disjoint_compl_right fun i hi => by
      have hiIy : i ∈ Iy := by simpa using hi
      simp [z₂, U, hiIy, hβ₂ i hiIy]
  obtain ⟨j, hzj_ne, hj_notMem⟩ := semanticReadOne_exists_unread_diff P hsem (ht_lt z₁)
    (hiter₁.trans (hv.trans hiter₂.symm)) (by rwa [hcomp z₁, hcomp z₂])
  have hjU : j ∈ U := by_contra fun hnotU => hzj_ne (by simp [z₁, z₂, hnotU])
  exact ⟨j, hjU, by simpa [z₁, z₂, hjU] using hzj_ne, hq₁ ▸ hj_notMem⟩

private theorem semanticReadOne_inj_fiber {m t : ℕ} {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) {f : (Fin m → α) → Bool} (hmix : IsSubfuncMixed (2 * t) f)
    (P : BranchingProgram (Fin m) α) (hsem : P.IsSemanticReadK 1) (hcomp : ∀ x, P.eval x = f x)
    (ht_lt : ∀ x, t < P.evalTime x) (hcard_I : ∀ x, (P.queriesAt P.start t x).card = t)
    {x y : Fin m → α} (hv : P.iterStep x t P.start = P.iterStep y t P.start) :
    P.queriesAt P.start t x = P.queriesAt P.start t y ∧
      ∀ i ∈ P.queriesAt P.start t x, x i = y i := by
  classical
  let Ix := P.queriesAt P.start t x
  let Iy := P.queriesAt P.start t y
  have hIx : Ix.card = t := hcard_I x
  have hIy : Iy.card = t := hcard_I y
  have hU_card : (Ix ∪ Iy).card ≤ 2 * t := by finset_card [Ix, Iy]
  let β₁ : Fin m → α := fun i => if i ∈ Ix then x i else y i
  have hβ₁_Ix : ∀ i ∈ Ix, β₁ i = x i := fun i hi => by simp [β₁, hi]
  have hagree_inter : ∀ i ∈ Ix ∩ Iy, x i = y i := fun i₀ hi₀ => by_contra fun hxy_ne => by
    let β₂ : Fin m → α := fun i => if i ∈ Iy then y i else β₁ i
    obtain ⟨hi₀_Ix, hi₀_Iy⟩ := mem_inter.mp hi₀
    obtain ⟨j, _, hj_ne, hj_notIx⟩ := semanticReadOne_subfuncMixed_diff hmix P hsem hcomp ht_lt
      hv hU_card β₁ β₂ ⟨i₀, subset_union_left hi₀_Ix, by simp [β₁, β₂, hi₀_Ix, hi₀_Iy, hxy_ne]⟩
      (fun i hi => by simp [β₂, show i ∉ Iy from fun h => hi (subset_union_right h)])
      hβ₁_Ix (fun i hi => by simp [β₂, Iy, hi])
    exact hj_ne (by simp [β₁, β₂, Ix, hj_notIx])
  have hIx_eq_Iy : Ix = Iy := by_contra fun hne => by
    obtain ⟨i₁, hi₁_Ix, hi₁_notIy⟩ := not_subset.mp fun hsub =>
      hne (eq_of_subset_of_card_le hsub (by omega))
    obtain ⟨a, ha_ne⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) (x i₁)
    let β₂ : Fin m → α := Function.update β₁ i₁ a
    obtain ⟨j, _, hj_ne, hj_notIx⟩ := semanticReadOne_subfuncMixed_diff hmix P hsem hcomp ht_lt
      hv hU_card β₁ β₂ ⟨i₁, subset_union_left hi₁_Ix, by simp [β₁, β₂, hi₁_Ix, ha_ne.symm]⟩
      (fun i hi => by simp [β₂, show i ≠ i₁ from fun h => hi (h ▸ subset_union_left hi₁_Ix)])
      hβ₁_Ix (fun i hi => by
        have hii₁ : i ≠ i₁ := fun h => hi₁_notIy (h ▸ hi)
        simp only [β₂, Function.update_of_ne hii₁, β₁]
        split_ifs with hiIx
        · exact hagree_inter i (mem_inter.mpr ⟨hiIx, hi⟩)
        · rfl)
    have hji₁ : j = i₁ := by_contra fun hne_j => hj_ne (by simp [β₂, hne_j])
    exact hj_notIx (hji₁ ▸ hi₁_Ix)
  exact ⟨hIx_eq_Iy, fun i hi => hagree_inter i (mem_inter.mpr ⟨hi, hIx_eq_Iy ▸ hi⟩)⟩

private theorem card_eq_on_subset_pow_sub {m t : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    (x₀ : Fin m → α) {I₀ : Finset (Fin m)} (hcard : I₀.card = t) :
    (univ.filter fun x : Fin m → α => ∀ i ∈ I₀, x i = x₀ i).card = Fintype.card α ^ (m - t) := by
  classical
  have hbij : (univ.filter fun x : Fin m → α => ∀ i ∈ I₀, x i = x₀ i).card =
      Fintype.card (↥(I₀ᶜ) → α) := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x j => x.val j.val
        invFun := fun g => ⟨fun i => if h : i ∈ I₀ then x₀ i else g ⟨i, mem_compl.mpr h⟩,
          mem_filter.mpr ⟨mem_univ _, fun i hi => by simp [hi]⟩⟩
        left_inv := fun x => Subtype.ext (funext fun i => by
          by_cases hi : i ∈ I₀ <;> simp [hi, (mem_filter.mp x.property).2])
        right_inv := fun g => funext fun j => by simp [mem_compl.mp j.property] }
  rw [hbij, Fintype.card_fun, Fintype.card_coe, card_compl, Fintype.card_fin, hcard]

private theorem exists_eval_true_and_false_of_isSubfuncMixed {m r : ℕ} {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) (hr : 1 ≤ r) (hm : 1 ≤ m) {f : (Fin m → α) → Bool}
    (hmix : IsSubfuncMixed r f) (P : BranchingProgram (Fin m) α) (hcomp : ∀ x, P.eval x = f x) :
    (∃ x : Fin m → α, P.eval x = true) ∧ (∃ x : Fin m → α, P.eval x = false) := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  let a₀ : α := (Fintype.equivFin α).symm ⟨0, by omega⟩
  obtain ⟨a₁, ha₁⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) a₀
  obtain ⟨γ, hγ⟩ := hmix {i₀} (by simp [hr]) (fun _ => a₀) (Function.update (fun _ => a₀) i₀ a₁)
    ⟨i₀, mem_singleton_self i₀, by simp [ha₁.symm]⟩
    (fun i hi => by simp [show i ≠ i₀ from fun h => hi (mem_singleton.mpr h)])
  let z₁ : Fin m → α := fun i => if i ∈ ({i₀} : Finset (Fin m)) then a₀ else γ i
  let z₂ : Fin m → α :=
    fun i => if i ∈ ({i₀} : Finset (Fin m)) then Function.update (fun _ => a₀) i₀ a₁ i else γ i
  have hne : P.eval z₁ ≠ P.eval z₂ := by rwa [hcomp z₁, hcomp z₂]
  cases he₁ : P.eval z₁
  · exact ⟨⟨z₂, Bool.eq_true_of_not_eq_false fun h2 => hne (he₁.trans h2.symm)⟩, ⟨z₁, he₁⟩⟩
  · exact ⟨⟨z₁, he₁⟩, ⟨z₂, Bool.eq_false_iff.mpr fun h2 => hne (he₁.trans h2.symm)⟩⟩

/-- **Universal size lower bound for non-oblivious semantic read-once branching programs**
(Žák 1984; [Wegener][Wegener1987]; Simon and Szegedy 1992): every general
deterministic `BranchingProgram (Fin m) α` (`2 ≤ |α|`, `1 ≤ t`, `2 * t ≤ m`) satisfying
`P.IsSemanticReadK 1` and computing a `(2 * t)`-subfunction-mixed function `f` has at least
`Fintype.card α ^ t + 2` nodes. -/
theorem card_pow_add_two_le_size_of_isSemanticReadOne {m t : ℕ} {α : Type*} [Fintype α]
    (hα : 2 ≤ Fintype.card α) (ht1 : 1 ≤ t) (htm : 2 * t ≤ m) {f : (Fin m → α) → Bool}
    (hmix : IsSubfuncMixed (2 * t) f) (P : BranchingProgram (Fin m) α)
    (hsem : P.IsSemanticReadK 1) (hcomp : ∀ x, P.eval x = f x) :
    Fintype.card α ^ t + 2 ≤ P.size := by
  classical
  have ht_lt (x : Fin m → α) : t < P.evalTime x := by
    have := semanticReadOne_evalTime_ge_of_isSubfuncMixed hα htm hmix P hcomp x
    omega
  have hcard_I (x : Fin m → α) : (P.queriesAt P.start t x).card = t :=
    semanticReadOne_card_queriesAt_eq ht1 htm P hsem (ht_lt x)
  let V : Finset (Fin P.size) := univ.image fun x : Fin m → α => P.iterStep x t P.start
  obtain ⟨⟨xT, hxT⟩, ⟨xF, hxF⟩⟩ :=
    exists_eval_true_and_false_of_isSubfuncMixed hα (by omega) (by omega) hmix P hcomp
  let sT := P.iterStep xT (P.evalTime xT) P.start
  let sF := P.iterStep xF (P.evalTime xF) P.start
  have hsT : P.stepOf sT = .sink true :=
    hxT ▸ P.stepOf_iterStep_eq_sink_of_evalTime_le xT (P.evalTime xT) P.start le_rfl
  have hsF : P.stepOf sF = .sink false :=
    hxF ▸ P.stepOf_iterStep_eq_sink_of_evalTime_le xF (P.evalTime xF) P.start le_rfl
  have hsT_ne_sF : sT ≠ sF := fun h => by cases hsT.symm.trans (h ▸ hsF)
  have hV_add_two : V.card + 2 ≤ P.size := by
    have hsNotV {s : Fin P.size} {b : Bool} (hst : P.stepOf s = .sink b) : s ∉ V := fun hmem => by
      obtain ⟨x, _, hx_eq⟩ := mem_image.mp hmem
      exact stepOf_iterStep_not_sink_of_lt_evalTime P x (ht_lt x) _ (hx_eq ▸ hst)
    have hsT_notV : sT ∉ V := hsNotV hsT
    have hsF_notV : sF ∉ V := hsNotV hsF
    finset_card [V, {sT}, {sF}]
  have hfiber_le : ∀ v ∈ V,
      (univ.filter fun x : Fin m → α => P.iterStep x t P.start = v).card ≤
        Fintype.card α ^ (m - t) := fun v hv => by
    obtain ⟨x₀, _, rfl⟩ := mem_image.mp hv
    rw [← card_eq_on_subset_pow_sub x₀ (hcard_I x₀)]
    refine card_le_card fun x hx => mem_filter.mpr ⟨mem_univ x, fun i hi => ?_⟩
    obtain ⟨hI, hval⟩ :=
      semanticReadOne_inj_fiber hα hmix P hsem hcomp ht_lt hcard_I (mem_filter.mp hx).2
    exact hval i (hI.symm ▸ hi)
  have htotal : Fintype.card α ^ t * Fintype.card α ^ (m - t) ≤ V.card * Fintype.card α ^ (m - t) :=
    calc Fintype.card α ^ t * Fintype.card α ^ (m - t)
        = Fintype.card (Fin m → α) := by
            rw [← pow_add, show t + (m - t) = m by omega, Fintype.card_fun, Fintype.card_fin]
      _ = ∑ v ∈ V, (univ.filter fun x : Fin m → α => P.iterStep x t P.start = v).card := by
            rw [← card_univ]
            exact card_eq_sum_card_image (fun x : Fin m → α => P.iterStep x t P.start) univ
      _ ≤ V.card * Fintype.card α ^ (m - t) := (sum_le_sum hfiber_le).trans_eq (by simp)
  have hV_ge := Nat.le_of_mul_le_mul_right htotal (pow_pos (by omega) _)
  omega

end SemanticReadOneLower

end Cslib.BranchingPrograms

end
