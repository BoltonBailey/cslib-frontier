/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.BranchingProgram.ReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.SemanticReadK
public import CslibFrontier.Computability.BranchingProgram.SemanticVsSyntacticReadKPincer.PermMatrixUpper
import Mathlib.Tactic.Ring

/-!
# Hamiltonian-Path Inner Product (`hamPathIP`) and Semantic Read-Once `NBP` Upper Bound

Defines the Hamiltonian-path inner product `hamPathIP m` on `(2 * m) × (2 * m)` directed edge bits
and `2 * m` vertex payload bits, together with a polynomial-size (`wireCount ≤ 96 * m ^ 4 + 7`)
semantic read-once nondeterministic branching program (`NBP.IsSemanticReadK 1`) computing it.

## Main definitions

* `Cslib.BranchingPrograms.hamPathIP`: Boolean predicate checking that rows `0 .. 2m - 2` trace a
  Hamiltonian path `0 = v₀ → v₁ → ⋯ → v_{2m-1} = 2m - 1`, row `2m - 1` is all-`0`, and
  `⨁_{t < m} (y(v_{2t}) && y(v_{2t+1})) = true`.
* `Cslib.BranchingPrograms.hamRowUnique`: returns the unique outgoing neighbor in row `u`, if any.
* `Cslib.BranchingPrograms.hamStepState`: one-step transition of the fold defining `hamPathIP`.

## Main results

* `Cslib.BranchingPrograms.hamPathIP_eq_stepState`: unfolds `hamPathIP m` in terms of
  `hamStepState` and `pmCell`.
* `Cslib.BranchingPrograms.hamPathIP_upper_bound`: polynomial-size semantic read-once `NBP`
  computing `hamPathIP m`.

## Implementation notes

* The upper-bound machine is constructed as a ranked deterministic `BranchingProgram.Graph` on
  `HamNode m` (tracing the path step-by-step, scanning each visited row once, and finishing with
  vertex `2m - 1` and its all-zero row), then compiled via
  `BranchingProgram.Graph.exists_branchingProgram_stepOf` and converted to an `NBP` via
  `BranchingProgram.toNBP`.
* Because any repeated vertex along the `2m - 1` steps would trap the deterministic successor map
  in a cycle and prevent reaching vertex `2m - 1` on step `2m - 1` (`hamPath_vis_nodup`), every
  accepting execution visits `2m` distinct vertices and therefore queries every coordinate at most
  once (`BranchingProgram.IsAcceptSemanticReadK.toNBP`).
-/

public section

namespace Cslib.BranchingPrograms

open Finset

/-! ### Predicate definition and fold characterization -/

/-- **Hamiltonian-path inner product (`hamPathIP m`)** on `(2 * m) × (2 * m)` directed edge bits
and `2 * m` vertex payload bits: evaluates to `true` iff rows `0 .. 2m - 2` each have a unique `1`
tracing a Hamiltonian path `0 = v₀ → v₁ → ⋯ → v_{2m-1} = 2m - 1`, row `2m - 1` is all-`0`, and
`⨁_{t < m} (y(v_{2t}) && y(v_{2t+1})) = true`. -/
@[expose]
def hamPathIP (m : ℕ) (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) : Bool :=
  if hm : m = 0 then false
  else
    let n := 2 * m
    let cell (u v : Fin n) : Fin (n * n) :=
      ⟨u.val * n + v.val,
        lt_of_lt_of_le (Nat.add_lt_add_left v.isLt (u.val * n))
          ((Nat.succ_mul u.val n).symm ▸ Nat.mul_le_mul_right n (Nat.succ_le_of_lt u.isLt))⟩
    let lastNode : Fin n := ⟨n - 1, by omega⟩
    let rowUnique (u : Fin n) : Option (Fin n) :=
      match (List.finRange n).filter (fun v => w (Sum.inl (cell u v))) with
      | [v] => some v
      | _ => none
    let zeroLast := (List.finRange n).all fun v => !w (Sum.inl (cell lastNode v))
    let init : Option (Fin n × Bool × Bool) := some (⟨0, by omega⟩, false, false)
    let fin := (List.range (n - 1)).foldl (fun st step =>
      match st with
      | none => none
      | some (cur, acc, prev) =>
        let yc := w (Sum.inr cur)
        let acc' := if step % 2 == 1 && prev && yc then !acc else acc
        let prev' := if step % 2 == 0 then yc else prev
        match rowUnique cur with
        | none => none
        | some nxt =>
          if step + 1 < n - 1 then
            if nxt.val == n - 1 then none else some (nxt, acc', prev')
          else
            if nxt.val == n - 1 then some (nxt, acc', prev') else none) init
    match fin with
    | none => false
    | some (last, acc, prev) =>
      zeroLast && (if prev && w (Sum.inr last) then !acc else acc)

/-- Returns `some v` when `v` is the unique column with a `1`-entry in row `u`, else `none`. -/
@[expose]
def hamRowUnique {m : ℕ} (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (u : Fin (2 * m)) : Option (Fin (2 * m)) :=
  match (List.finRange (2 * m)).filter fun v => w (Sum.inl (pmCell (2 * m) u v)) with
  | [v] => some v
  | _ => none

/-- Single-step state transition of the path-tracing fold in `hamPathIP m`. -/
@[expose]
def hamStepState {m : ℕ} (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st : Option (Fin (2 * m) × Bool × Bool)) (step : ℕ) :
    Option (Fin (2 * m) × Bool × Bool) :=
  match st with
  | none => none
  | some (cur, acc, prev) =>
    let yc := w (Sum.inr cur)
    let acc' := if step % 2 == 1 && prev && yc then !acc else acc
    let prev' := if step % 2 == 0 then yc else prev
    match hamRowUnique w cur with
    | none => none
    | some nxt =>
      if step + 1 < 2 * m - 1 then
        if nxt.val == 2 * m - 1 then none else some (nxt, acc', prev')
      else
        if nxt.val == 2 * m - 1 then some (nxt, acc', prev') else none

/-- Unfolds `hamPathIP m` (for `m ≠ 0`) into a `List.foldl` over `hamStepState` using `pmCell`. -/
theorem hamPathIP_eq_stepState {m : ℕ} (hm : m ≠ 0)
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) :
    hamPathIP m w =
      match (List.range (2 * m - 1)).foldl (hamStepState w)
          (some (⟨0, by omega⟩, false, false)) with
      | none => false
      | some (last, acc, prev) =>
        ((List.finRange (2 * m)).all fun v =>
          !w (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v))) &&
          (if prev && w (Sum.inr last) then !acc else acc) := by
  dsimp only [hamPathIP]
  rw [dite_eq_right hm]
  have hfold_eq : ∀ (f : Option (Fin (2 * m) × Bool × Bool) → ℕ →
        Option (Fin (2 * m) × Bool × Bool)) r, (∀ st step, f st step = hamStepState w st step) →
      (List.range (2 * m - 1)).foldl f (some (⟨0, by omega⟩, false, false)) = r →
      (List.range (2 * m - 1)).foldl (hamStepState w)
        (some (⟨0, by omega⟩, false, false)) = r := fun f r hfeq hr => by
    rwa [show f = hamStepState w from funext fun st => funext fun step => hfeq st step] at hr
  split
  all_goals
    rename_i heq
    rw [hfold_eq _ _ (fun st step => by
      cases st with
      | none => rfl
      | some p =>
        rcases p with ⟨cur, acc, prev⟩
        dsimp only [hamStepState, hamRowUnique, pmCell]
        cases (List.finRange (2 * m)).filter fun v =>
          w (Sum.inl ⟨cur.val * (2 * m) + v.val, (pmCell (2 * m) cur v).isLt⟩) with
        | nil => rfl
        | cons _ t => cases t <;> rfl) heq]
  rfl

/-! ### Ranked graph construction and upper bound -/

section HamGraph

private inductive HamNode (m : ℕ) : Type
  | sink (b : Bool)
  | scanLast (v : Fin (2 * m)) (acc : Bool)
  | readYLast (acc prev : Bool)
  | readY (step : Fin (2 * m - 1)) (cur : Fin (2 * m - 1)) (acc prev : Bool)
  | scanRow (step : Fin (2 * m - 1)) (cur : Fin (2 * m - 1))
      (vf : Σ v : Fin (2 * m), Option (Fin v.val)) (acc prev : Bool)

private def hamNodeEquiv (m : ℕ) :
    HamNode m ≃
      Bool ⊕
      (Fin (2 * m) × Bool) ⊕
      (Bool × Bool) ⊕
      (Fin (2 * m - 1) × Fin (2 * m - 1) × Bool × Bool) ⊕
      (Fin (2 * m - 1) × Fin (2 * m - 1) ×
        (Σ v : Fin (2 * m), Option (Fin v.val)) × Bool × Bool) where
  toFun
    | .sink b => .inl b
    | .scanLast v acc => .inr (.inl (v, acc))
    | .readYLast acc prev => .inr (.inr (.inl (acc, prev)))
    | .readY st cur acc prev => .inr (.inr (.inr (.inl (st, cur, acc, prev))))
    | .scanRow st cur vf acc prev => .inr (.inr (.inr (.inr (st, cur, vf, acc, prev))))
  invFun
    | .inl b => .sink b
    | .inr (.inl (v, acc)) => .scanLast v acc
    | .inr (.inr (.inl (acc, prev))) => .readYLast acc prev
    | .inr (.inr (.inr (.inl (st, cur, acc, prev)))) => .readY st cur acc prev
    | .inr (.inr (.inr (.inr (st, cur, vf, acc, prev)))) => .scanRow st cur vf acc prev
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _, _⟩ <;> rfl

private theorem sum_fin_succ (n : ℕ) :
    2 * ∑ v : Fin n, (v.val + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private def hamRank {m : ℕ} : HamNode m → ℕ
  | .sink _ => 0
  | .scanLast v _ => 2 * m - v.val
  | .readYLast _ _ => 2 * m + 1
  | .scanRow st _ vf _ _ =>
    (2 * m + 2) + (2 * m - 2 - st.val) * (2 * m + 1) + (2 * m - 1 - vf.fst.val)
  | .readY st _ _ _ =>
    (2 * m + 2) + (2 * m - 2 - st.val) * (2 * m + 1) + 2 * m

private def hamStepFn {m : ℕ} (hm : 1 ≤ m) :
    HamNode m →
      BranchingProgram.Step (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool (HamNode m)
  | .sink b => .sink b
  | .scanLast v acc =>
    .branch (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v)) fun b =>
      if b then .sink false
      else if hv : v.val + 1 < 2 * m then .scanLast ⟨v.val + 1, hv⟩ acc
      else .sink acc
  | .readYLast acc prev =>
    .branch (Sum.inr ⟨2 * m - 1, by omega⟩) fun yl =>
      .scanLast ⟨0, by omega⟩ (if prev && yl then !acc else acc)
  | .readY st cur acc prev =>
    .branch (Sum.inr ⟨cur.val, by omega⟩) fun yc =>
      let acc' := if st.val % 2 == 1 && prev && yc then !acc else acc
      let prev' := if st.val % 2 == 0 then yc else prev
      .scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc' prev'
  | .scanRow st cur ⟨v, found⟩ acc prev =>
    .branch (Sum.inl (pmCell (2 * m) ⟨cur.val, by omega⟩ v)) fun b =>
      if b && found.isSome then .sink false
      else
        let found' : Option (Fin (v.val + 1)) :=
          if b then some ⟨v.val, Nat.lt_succ_self v.val⟩
          else found.map Fin.castSucc
        if hv : v.val + 1 < 2 * m then
          .scanRow st cur ⟨⟨v.val + 1, hv⟩, found'⟩ acc prev
        else
          match found' with
          | none => .sink false
          | some nxt =>
            if hst : st.val + 1 < 2 * m - 1 then
              if hnxt : nxt.val < 2 * m - 1 then
                .readY ⟨st.val + 1, hst⟩ ⟨nxt.val, hnxt⟩ acc prev
              else .sink false
            else if nxt.val == 2 * m - 1 then .readYLast acc prev
            else .sink false

private def hamGraph {m : ℕ} (hm : 1 ≤ m) :
    BranchingProgram.Graph (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool (HamNode m) where
  start := .readY ⟨0, by omega⟩ ⟨0, by omega⟩ false false
  node := hamStepFn hm
  rank := hamRank
  rank_lt := fun v i next a hv => by
    cases v with
    | sink b => simp [hamStepFn] at hv
    | scanLast v acc =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      have := v.isLt
      split_ifs <;> dsimp only [hamRank] <;> omega
    | readYLast acc prev =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only [hamRank]
      omega
    | readY st cur acc prev =>
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only [hamRank]
      omega
    | scanRow st cur vf acc prev =>
      rcases vf with ⟨v, found⟩
      simp only [hamStepFn, BranchingProgram.Step.branch.injEq] at hv
      rcases hv with ⟨rfl, rfl⟩
      dsimp only
      have := v.isLt
      by_cases h1 : (a && found.isSome) = true
      · rw [ite_eq_left h1]
        dsimp only [hamRank]
        omega
      · rw [ite_eq_right h1]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          dsimp only [hamRank]
          omega
        · rw [dite_eq_right hv']
          cases (if a = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
              else found.map Fin.castSucc) with
          | none =>
            dsimp only [hamRank]
            omega
          | some nxt =>
            dsimp only
            split_ifs with hst hnxt hlast
            · dsimp only [hamRank]
              have hsub : 2 * m - 2 - st.val = (2 * m - 2 - (st.val + 1)) + 1 := by omega
              rw [hsub, Nat.add_mul, one_mul]
              omega
            · dsimp only [hamRank]
              omega
            · dsimp only [hamRank]
              omega
            · dsimp only [hamRank]
              omega

/-! ### Row-scan, last-row-scan, and loop evaluation/trace invariants -/

private def hamRowWires {m : ℕ} (u : Fin (2 * m)) :
    List (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) :=
  (List.finRange (2 * m)).map fun v => Sum.inl (pmCell (2 * m) u v)

private def hamNodeBlock {m : ℕ} (u : Fin (2 * m)) :
    List (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) :=
  Sum.inr u :: hamRowWires u

private def hamZeroLast {m : ℕ} (hm : 1 ≤ m)
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) : Bool :=
  (List.finRange (2 * m)).all fun v => !w (Sum.inl (pmCell (2 * m) ⟨2 * m - 1, by omega⟩ v))

private def hamScanRowTarget {m : ℕ}
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st cur : Fin (2 * m - 1)) (acc prev : Bool) : HamNode m :=
  match hamRowUnique w ⟨cur.val, by omega⟩ with
  | none => .sink false
  | some nxt =>
    if hst : st.val + 1 < 2 * m - 1 then
      if hnxt : nxt.val < 2 * m - 1 then
        .readY ⟨st.val + 1, hst⟩ ⟨nxt.val, hnxt⟩ acc prev
      else .sink false
    else if nxt.val == 2 * m - 1 then .readYLast acc prev
    else .sink false

private theorem hamScanRow_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (st cur : Fin (2 * m - 1)) (acc prev : Bool) :
    B.nodes.eval w (idx (.scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc prev)) =
      B.nodes.eval w (idx (hamScanRowTarget w st cur acc prev)) ∧
    (hamRowUnique w ⟨cur.val, by omega⟩ ≠ none →
      BranchingProgram.Nodes.queryTrace w B.nodes
        (idx (.scanRow st cur ⟨⟨0, by omega⟩, none⟩ acc prev)) =
        hamRowWires ⟨cur.val, by omega⟩ ++
          BranchingProgram.Nodes.queryTrace w B.nodes
            (idx (hamScanRowTarget w st cur acc prev))) := by
  let curF : Fin (2 * m) := ⟨cur.val, by omega⟩
  let rowP (j : Fin (2 * m)) : Bool := w (Sum.inl (pmCell (2 * m) curF j))
  -- Induct on the remaining columns `rem = 2 * m - v.val` in row `curF`.
  have hrec : ∀ (rem : ℕ) (v : Fin (2 * m)), 2 * m - v.val = rem →
      ∀ (found : Option (Fin v.val)),
        (found = none ∧ ((List.finRange (2 * m)).take v.val).filter rowP = []) ∨
        (∃ (j₀ : Fin v.val), found = some j₀ ∧
          ((List.finRange (2 * m)).take v.val).filter rowP = [⟨j₀.val, lt_trans j₀.isLt v.isLt⟩]) →
        B.nodes.eval w (idx (.scanRow st cur ⟨v, found⟩ acc prev)) =
          B.nodes.eval w (idx (hamScanRowTarget w st cur acc prev)) ∧
        (hamRowUnique w curF ≠ none →
          BranchingProgram.Nodes.queryTrace w B.nodes
            (idx (.scanRow st cur ⟨v, found⟩ acc prev)) =
            (((List.finRange (2 * m)).drop v.val).map fun j => Sum.inl (pmCell (2 * m) curF j)) ++
              BranchingProgram.Nodes.queryTrace w B.nodes
                (idx (hamScanRowTarget w st cur acc prev))) := by
    intro rem
    induction rem with
    | zero =>
      intro v _
      have := v.isLt
      omega
    | succ rem ih =>
      intro v hrem found hpref
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanRow st cur ⟨v, found⟩ acc prev) _ _ rfl),
        BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanRow st cur ⟨v, found⟩ acc prev) _ _ rfl)]
      have htake_succ : ((List.finRange (2 * m)).take (v.val + 1)).filter rowP =
          ((List.finRange (2 * m)).take v.val).filter rowP ++ if rowP v then [v] else [] := by
        rw [List.take_succ_eq_append_getElem (by simp [v.isLt]), List.filter_append]
        simp [List.filter_cons, List.filter_nil]
      have hdrop_v : (List.finRange (2 * m)).drop v.val =
          v :: (List.finRange (2 * m)).drop (v.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [v.isLt])]
        simp
      by_cases htwo : (rowP v && found.isSome) = true
      · -- A second `1` in row `curF` immediately aborts to `.sink false`.
        rw [ite_eq_left htwo]
        obtain ⟨hbt, hfs⟩ := Bool.and_eq_true_iff.mp htwo
        rcases hpref with ⟨rfl, _⟩ | ⟨j₀, rfl, hpf⟩
        · simp at hfs
        · have huniq_none : hamRowUnique w curF = none := by
            dsimp only [hamRowUnique]
            rw [← List.take_append_drop (v.val + 1) (List.finRange (2 * m)), List.filter_append]
            change (match ((List.finRange (2 * m)).take (v.val + 1)).filter rowP ++
                ((List.finRange (2 * m)).drop (v.val + 1)).filter rowP with
              | [v] => some v | _ => none) = none
            rw [htake_succ, hpf, hbt]
            simp
          simp [hamScanRowTarget, curF, huniq_none]
      · -- At most one `1` seen so far; update `found'` and either continue or dispatch.
        rw [ite_eq_right htwo]
        let found' : Option (Fin (v.val + 1)) :=
          if rowP v then some ⟨v.val, Nat.lt_succ_self v.val⟩ else found.map Fin.castSucc
        have hpref' :
            (found' = none ∧ ((List.finRange (2 * m)).take (v.val + 1)).filter rowP = []) ∨
            (∃ j₁ : Fin (v.val + 1), found' = some j₁ ∧
              ((List.finRange (2 * m)).take (v.val + 1)).filter rowP = [⟨j₁.val, by omega⟩]) := by
          rw [htake_succ]
          rcases hpref with ⟨rfl, hpf⟩ | ⟨j₀, rfl, hpf⟩
          · cases hb : rowP v
            · exact Or.inl ⟨by simp [found', hb], by simp [hpf]⟩
            · exact Or.inr ⟨⟨v.val, Nat.lt_succ_self _⟩, by simp [found', hb], by simp [hpf]⟩
          · have hbf : rowP v = false := Bool.eq_false_iff.mpr fun h => htwo (by simp [h])
            exact Or.inr ⟨j₀.castSucc, by simp [found', hbf], by simp [hpf, hbf]⟩
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          obtain ⟨hev, htr⟩ := ih ⟨v.val + 1, hv'⟩ (show 2 * m - (v.val + 1) = rem by omega)
            found' hpref'
          refine ⟨hev, fun hne => ?_⟩
          rw [hdrop_v, List.map_cons, List.cons_append, htr hne]
        · rw [dite_eq_right hv']
          have hveq : v.val + 1 = 2 * m := by omega
          rw [List.take_of_length_le (List.length_finRange.trans_le hveq.symm.le)] at hpref'
          have hdrop_nil : (List.finRange (2 * m)).drop (v.val + 1) = [] :=
            List.drop_eq_nil_of_le (List.length_finRange.trans_le hveq.symm.le)
          rcases hpref' with ⟨hfn, hfilt⟩ | ⟨j₁, hfs, hfilt⟩
          · have huniq_none : hamRowUnique w curF = none := by
              dsimp only [hamRowUnique]
              change (match (List.finRange (2 * m)).filter rowP with
                | [v] => some v | _ => none) = none
              rw [hfilt]
            have hfn' : (if rowP v = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
                else found.map Fin.castSucc) = none := hfn
            rw [hfn']
            simp [hamScanRowTarget, curF, huniq_none]
          · have huniq_some : hamRowUnique w curF = some ⟨j₁.val, by omega⟩ := by
              dsimp only [hamRowUnique]
              change (match (List.finRange (2 * m)).filter rowP with
                | [v] => some v | _ => none) = some ⟨j₁.val, by omega⟩
              rw [hfilt]
            have hfs' : (if rowP v = true then some ⟨v.val, Nat.lt_succ_self v.val⟩
                else found.map Fin.castSucc) = some j₁ := hfs
            rw [hfs']
            refine ⟨by simp [hamScanRowTarget, curF, huniq_some], fun _ => ?_⟩
            simp [hamScanRowTarget, curF, huniq_some, hdrop_v, hdrop_nil]
  simpa only [List.drop_zero, hamRowWires] using
    hrec (2 * m) ⟨0, by omega⟩ (by simp) none (Or.inl ⟨rfl, by simp⟩)

private theorem hamScanLast_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBsink : ∀ v b, (hamGraph hm).node v = .sink b → B.stepOf (idx v) = .sink b)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) (acc : Bool) :
    B.nodes.eval w (idx (.scanLast ⟨0, by omega⟩ acc)) = (hamZeroLast hm w && acc) ∧
    (hamZeroLast hm w = true →
      BranchingProgram.Nodes.queryTrace w B.nodes (idx (.scanLast ⟨0, by omega⟩ acc)) =
        hamRowWires ⟨2 * m - 1, by omega⟩) := by
  let lastF : Fin (2 * m) := ⟨2 * m - 1, by omega⟩
  have hrec : ∀ (rem : ℕ) (v : Fin (2 * m)), 2 * m - v.val = rem →
      let tailZero := ((List.finRange (2 * m)).drop v.val).all fun j =>
        !w (Sum.inl (pmCell (2 * m) lastF j))
      B.nodes.eval w (idx (.scanLast v acc)) = (tailZero && acc) ∧
      (tailZero = true →
        BranchingProgram.Nodes.queryTrace w B.nodes (idx (.scanLast v acc)) =
          ((List.finRange (2 * m)).drop v.val).map fun j => Sum.inl (pmCell (2 * m) lastF j)) := by
    intro rem
    induction rem with
    | zero =>
      intro v _
      have := v.isLt
      omega
    | succ rem ih =>
      intro v hrem
      rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanLast v acc) _ _ rfl),
        BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
        (hBbranch (.scanLast v acc) _ _ rfl)]
      have hdrop_v : (List.finRange (2 * m)).drop v.val =
          v :: (List.finRange (2 * m)).drop (v.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [v.isLt])]
        simp
      cases hb : w (Sum.inl (pmCell (2 * m) lastF v))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hv' : v.val + 1 < 2 * m
        · rw [dite_eq_left hv']
          obtain ⟨hev, htr⟩ := ih ⟨v.val + 1, hv'⟩ (show 2 * m - (v.val + 1) = rem by omega)
          refine ⟨by simp [hev, hdrop_v, hb], fun hz => ?_⟩
          simp only [hdrop_v, List.all_cons, hb, Bool.not_false, Bool.true_and] at hz
          rw [hdrop_v, List.map_cons, htr hz]
        · rw [dite_eq_right hv',
            BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w (hBsink (.sink acc) acc rfl),
            BranchingProgram.Nodes.queryTrace_eq_of_stepOf_sink B.nodes w
              (hBsink (.sink acc) acc rfl)]
          have hdrop_nil : (List.finRange (2 * m)).drop (v.val + 1) = [] :=
            List.drop_eq_nil_of_le (by
              simp only [List.length_finRange]
              have := v.isLt
              omega)
          simp [hdrop_v, hdrop_nil, hb, lastF]
      · simp only [↓reduceIte,
          BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w (hBsink (.sink false) false rfl)]
        simp [hdrop_v, hb]
  simpa only [List.drop_zero, hamZeroLast, hamRowWires] using hrec (2 * m) ⟨0, by omega⟩ (by simp)

/-- Step-by-step evaluation and query-trace invariant for the compiled `hamGraph` program. -/
private theorem hamGraph_loop_eval_trace {m : ℕ} (hm : 1 ≤ m)
    (B : BranchingProgram (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool)
    (idx : HamNode m ≃ Fin B.size)
    (hBsink : ∀ v b, (hamGraph hm).node v = .sink b → B.stepOf (idx v) = .sink b)
    (hBbranch : ∀ v i next, (hamGraph hm).node v = .branch i next →
      B.stepOf (idx v) = .branch i fun a => idx (next a))
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (rem : ℕ) (st : Fin (2 * m - 1)) (hrem : 2 * m - 1 - st.val = rem)
    (cur : Fin (2 * m - 1)) (acc prev : Bool) :
    B.nodes.eval w (idx (.readY st cur acc prev)) =
      (match ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
          (some (⟨cur.val, by omega⟩, acc, prev)) with
       | none => false
       | some (last, accf, prevf) =>
         hamZeroLast hm w && (if prevf && w (Sum.inr last) then !accf else accf)) ∧
    (∀ (last : Fin (2 * m)) (accf prevf : Bool),
      ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
          (some (⟨cur.val, by omega⟩, acc, prev)) =
        some (last, accf, prevf) →
      hamZeroLast hm w = true →
      ∃ (vis : List (Fin (2 * m))) (hlen : vis.length = rem + 1),
        vis[0]'(by omega) = ⟨cur.val, by omega⟩ ∧
        (∀ i : Fin rem,
          hamRowUnique w (vis[i.val]'(by omega)) = some (vis[i.val + 1]'(by omega))) ∧
        (∀ i : Fin rem, (vis[i.val]'(by omega)).val < 2 * m - 1) ∧
        vis[rem]'(by omega) = ⟨2 * m - 1, by omega⟩ ∧
        BranchingProgram.Nodes.queryTrace w B.nodes (idx (.readY st cur acc prev)) =
          vis.flatMap hamNodeBlock) := by
  induction rem generalizing st cur acc prev with
  | zero =>
    have := st.isLt
    omega
  | succ rem ih =>
    let curF : Fin (2 * m) := ⟨cur.val, by omega⟩
    have hdrop_st : (List.range (2 * m - 1)).drop st.val =
        st.val :: (List.range (2 * m - 1)).drop (st.val + 1) := by
      rw [List.drop_eq_getElem_cons (by simp [st.isLt])]
      simp
    rw [BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
      (hBbranch (.readY st cur acc prev) _ _ rfl),
      BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
      (hBbranch (.readY st cur acc prev) _ _ rfl)]
    set yc := w (Sum.inr curF)
    set acc' := if st.val % 2 == 1 && prev && yc then !acc else acc
    set prev' := if st.val % 2 == 0 then yc else prev
    obtain ⟨hscan_ev, hscan_tr⟩ := hamScanRow_eval_trace hm B idx hBbranch w st cur acc' prev'
    rw [hscan_ev]
    set fin := ((List.range (2 * m - 1)).drop st.val).foldl (hamStepState w)
      (some (curF, acc, prev))
    have hfold_none : ∀ l : List ℕ, l.foldl (hamStepState w) none = none :=
      fun l => List.rec rfl (fun _ _ ih' => ih') l
    have hnone_end : ∀ {Q : Fin (2 * m) → Bool → Bool → Prop},
        fin = none → hamScanRowTarget w st cur acc' prev' = .sink false →
        B.nodes.eval w (idx (hamScanRowTarget w st cur acc' prev')) =
          (match fin with
           | none => false
           | some (last, accf, prevf) =>
             hamZeroLast hm w && (if prevf && w (Sum.inr last) then !accf else accf)) ∧
        (∀ last accf prevf, fin = some (last, accf, prevf) → Q last accf prevf) := fun hf ht => by
      rw [hf, ht]
      exact ⟨BranchingProgram.Nodes.eval_eq_of_stepOf_sink B.nodes w
        (hBsink (.sink false) false rfl), fun _ _ _ h => by cases h⟩
    cases hru : hamRowUnique w curF with
    | none =>
      refine hnone_end ?_ (by simp [hamScanRowTarget, curF, hru])
      dsimp only [fin]
      rw [hdrop_st, List.foldl_cons]
      simp only [hamStepState, curF, hru]
      exact hfold_none _
    | some nxt =>
      have hru_ne : hamRowUnique w curF ≠ none :=
        fun h => Option.some_ne_none nxt (hru.symm.trans h)
      by_cases hst' : st.val + 1 < 2 * m - 1
      · by_cases hnxt : nxt.val < 2 * m - 1
        · have hfin_eq : fin = ((List.range (2 * m - 1)).drop (st.val + 1)).foldl
              (hamStepState w) (some (nxt, acc', prev')) := by
            dsimp only [fin]
            rw [hdrop_st, List.foldl_cons]
            simp [hamStepState, curF, hru, hst', beq_false_of_ne (by omega : nxt.val ≠ 2 * m - 1),
              yc, acc', prev']
          have htarg_eq : hamScanRowTarget w st cur acc' prev' =
              .readY ⟨st.val + 1, hst'⟩ ⟨nxt.val, hnxt⟩ acc' prev' := by
            simp [hamScanRowTarget, curF, hru, hst', hnxt]
          obtain ⟨hev_ih, htr_ih⟩ := ih ⟨st.val + 1, hst'⟩
            (show 2 * m - 1 - (st.val + 1) = rem by omega) ⟨nxt.val, hnxt⟩ acc' prev'
          refine ⟨?_, fun last accf prevf hfin hzl => ?_⟩
          · rw [hfin_eq, htarg_eq]
            exact hev_ih
          obtain ⟨vis', hlen', hv0', hstep', hlt', hlast', htr'⟩ :=
            htr_ih last accf prevf (hfin_eq ▸ hfin) hzl
          refine ⟨curF :: vis', by simp [hlen'], rfl,
            fun i => i.cases (by simp [hru, hv0']) hstep',
            fun i => i.cases cur.isLt hlt', by simpa using hlast', ?_⟩
          rw [hscan_tr hru_ne, htarg_eq, htr']
          simp [hamNodeBlock, curF]
        · refine hnone_end ?_ (by simp [hamScanRowTarget, curF, hru, hst', hnxt])
          dsimp only [fin]
          rw [hdrop_st, List.foldl_cons]
          have := nxt.isLt
          simp only [hamStepState, curF, hru, hst', ↓reduceIte,
            show nxt.val = 2 * m - 1 by omega, beq_self_eq_true]
          exact hfold_none _
      · have hdrop_nil : (List.range (2 * m - 1)).drop (st.val + 1) = [] :=
          List.drop_eq_nil_of_le (by
            have := st.isLt
            simp only [List.length_range]
            omega)
        by_cases hlast_eq : (nxt.val == 2 * m - 1) = true
        · have hnxt_eq : nxt = ⟨2 * m - 1, by omega⟩ := Fin.ext (beq_iff_eq.mp hlast_eq)
          have hfin_some : fin = some (nxt, acc', prev') := by
            dsimp only [fin]
            rw [hdrop_st, hdrop_nil, List.foldl_cons, List.foldl_nil]
            simp [hamStepState, curF, hru, hst', hlast_eq, yc, acc', prev']
          have htarg_eq : hamScanRowTarget w st cur acc' prev' = .readYLast acc' prev' := by
            simp [hamScanRowTarget, curF, hru, hst', hlast_eq]
          have hrem0 : rem = 0 := by
            have := st.isLt
            omega
          obtain ⟨hsl_ev, hsl_tr⟩ := hamScanLast_eval_trace hm B idx hBsink hBbranch w
            (if prev' && w (Sum.inr ⟨2 * m - 1, by omega⟩) then !acc' else acc')
          refine ⟨by
            rw [hfin_some, htarg_eq,
              BranchingProgram.Nodes.eval_eq_of_stepOf_branch B.nodes w
                (hBbranch (.readYLast acc' prev') _ _ rfl), hsl_ev, hnxt_eq],
            fun last accf prevf hfin hzl => ?_⟩
          have hfin' : some (nxt, acc', prev') = some (last, accf, prevf) :=
            hfin_some.symm.trans hfin
          cases hfin'
          refine ⟨[curF, ⟨2 * m - 1, by omega⟩], by simp [hrem0], rfl,
            fun i => by simp [show i.val = 0 by omega, hru, hnxt_eq],
            fun i => by
              simp only [show i.val = 0 by omega, List.getElem_cons_zero]
              exact cur.isLt, by simp [hrem0], ?_⟩
          rw [hscan_tr hru_ne, htarg_eq,
            BranchingProgram.Nodes.queryTrace_eq_of_stepOf_branch B.nodes w
              (hBbranch (.readYLast acc' prev') _ _ rfl), hsl_tr hzl]
          simp [hamNodeBlock, curF]
        · refine hnone_end ?_ (by simp [hamScanRowTarget, curF, hru, hst', hlast_eq])
          dsimp only [fin]
          rw [hdrop_st, hdrop_nil, List.foldl_cons, List.foldl_nil]
          simp [hamStepState, curF, hru, hst', hlast_eq]

/-- A functional-graph walk that visits only vertices `< 2 * m - 1` before its last step and ends
at `2 * m - 1` must be duplicate-free (any repeat would trap the walk in a cycle). -/
private theorem hamPath_vis_nodup {m : ℕ} (hm : 1 ≤ m)
    (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool)
    (vis : List (Fin (2 * m))) (hlen : vis.length = 2 * m)
    (hstep : ∀ i : Fin (2 * m - 1),
      hamRowUnique w (vis[i.val]'(by omega)) = some (vis[i.val + 1]'(by omega)))
    (hlt : ∀ i : Fin (2 * m - 1), (vis[i.val]'(by omega)).val < 2 * m - 1)
    (hlast : vis[2 * m - 1]'(by omega) = ⟨2 * m - 1, by omega⟩) :
    vis.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro i j hij
  by_contra hne
  wlog hab : i.val < j.val generalizing i j
  · exact this (i := j) (j := i) hij.symm (Ne.symm hne) (by
      have := Fin.val_ne_of_ne hne
      omega)
  have hshift : ∀ (k : ℕ) (hk : j.val + k ≤ 2 * m - 1),
      vis[i.val + k]'(by omega) = vis[j.val + k]'(by omega) := by
    intro k
    induction k with
    | zero => exact fun _ => hij
    | succ k ihk =>
      intro hle
      have h1 := hstep ⟨i.val + k, by omega⟩
      have h2 := hstep ⟨j.val + k, by omega⟩
      rw [ihk (by omega)] at h1
      exact Option.some.inj (h1.symm.trans h2)
  have hfinal := hshift (2 * m - 1 - j.val) (by omega)
  have hval_r : (vis[j.val + (2 * m - 1 - j.val)]'(by omega)).val = 2 * m - 1 := by
    simp only [show j.val + (2 * m - 1 - j.val) = 2 * m - 1 by omega, hlast]
  have hval_l := hlt ⟨i.val + (2 * m - 1 - j.val), by omega⟩
  rw [hfinal, hval_r] at hval_l
  omega

/-- Flattening `hamNodeBlock` over a nodup vertex list yields a nodup wire list. -/
private theorem hamPath_trace_nodup {m : ℕ} {vis : List (Fin (2 * m))} (hvis_nd : vis.Nodup) :
    (vis.flatMap hamNodeBlock).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun u _ => ?_, hvis_nd.imp_of_mem fun {u₁ u₂} _ _ hne c hc₁ hc₂ => ?_⟩
  · simp only [hamNodeBlock, hamRowWires, List.nodup_cons, List.mem_map]
    exact ⟨fun ⟨_, _, h⟩ => (by cases h), (List.nodup_finRange _).map fun v₁ v₂ h =>
      (pmCell_injective (2 * m) u v₁ u v₂ (Sum.inl.inj h)).2⟩
  · simp only [hamNodeBlock, hamRowWires, List.mem_cons, List.mem_map] at hc₁ hc₂
    rcases hc₁ with rfl | ⟨v₁, _, rfl⟩ <;> rcases hc₂ with h' | ⟨v₂, _, h'⟩
    · exact hne (Sum.inr.inj h')
    · cases h'
    · cases h'
    · exact hne (pmCell_injective (2 * m) u₂ v₂ u₁ v₁ (Sum.inl.inj h')).1.symm

/-- Polynomial-size (`wireCount ≤ 96 * m ^ 4 + 7`) semantic read-once `NBP` computing
`hamPathIP m`. -/
theorem hamPathIP_upper_bound (m : ℕ) :
    ∃ (W : ℕ) (Q : NBP (Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m)) Bool W),
      Q.IsSemanticReadK 1 ∧ Q.wireCount ≤ 96 * m ^ 4 + 7 ∧
      ∀ w, Q.Accepts w ↔ hamPathIP m w = true := by
  cases m with
  | zero =>
    refine ⟨2, NBP.node .target [], fun _ _ hl => by simp [NBP.routes] at hl, by decide,
      fun w => by simp [NBP.Accepts, NBP.pathCount, NBP.paths, hamPathIP]⟩
  | succ m' =>
    set m := m' + 1
    have hm : 1 ≤ m := Nat.succ_pos m'
    let : Fintype (HamNode m) := Fintype.ofEquiv _ (hamNodeEquiv m).symm
    obtain ⟨B, idx, hBstart, hBsink, hBbranch⟩ := (hamGraph hm).exists_branchingProgram_stepOf
    -- Step 1: bound the compiled program size.
    have hB_card : B.size ≤ 32 * m ^ 4 + 2 := by
      rw [← Fintype.card_fin B.size, Fintype.card_congr (idx.symm.trans (hamNodeEquiv m))]
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
        Fintype.card_sigma, Fintype.card_option]
      have hsum : ∑ v : Fin (2 * m), (v.val + 1) = m * (2 * m + 1) :=
        Nat.eq_of_mul_eq_mul_left two_pos (by
          rw [sum_fin_succ]
          ring)
      rw [hsum, show 2 * m - 1 = 2 * m' + 1 by omega, show m = m' + 1 from rfl]
      exact (Nat.le_add_right _ (16 * m' ^ 3 + 40 * m' ^ 2 + 40 * m' + 8)).trans_eq (by ring)
    -- Step 2: evaluate and extract the nodup query trace from `hamGraph_loop_eval_trace`.
    have hloop (w : Fin ((2 * m) * (2 * m)) ⊕ Fin (2 * m) → Bool) :=
      hamGraph_loop_eval_trace hm B idx (fun _ _ => hBsink) (fun _ _ _ => hBbranch)
        w (2 * m - 1) ⟨0, by omega⟩ (by simp) ⟨0, by omega⟩ false false
    have hB_eval : ∀ w, B.eval w = hamPathIP m w := fun w => by
      rw [BranchingProgram.eval, hBstart]
      dsimp only [hamGraph]
      rw [(hloop w).1, hamPathIP_eq_stepState (by omega : m ≠ 0)]
      simp only [List.drop_zero, hamZeroLast]
    have hB_acc : B.IsAcceptSemanticReadK 1 := by
      intro w hacc coord
      rw [← B.count_queryTrace w coord]
      obtain ⟨hev, htr⟩ := hloop w
      rw [BranchingProgram.eval, hBstart] at hacc
      dsimp only [hamGraph] at hacc
      rw [hev] at hacc
      cases hfin : ((List.range (2 * m - 1)).drop 0).foldl (hamStepState w)
          (some (⟨0, by omega⟩, false, false)) with
      | none =>
        rw [hfin] at hacc
        cases hacc
      | some triple =>
        rcases triple with ⟨last, accf, prevf⟩
        rw [hfin] at hacc
        obtain ⟨vis, hlen, _, hstep, hlt, hlast, htrace⟩ :=
          htr last accf prevf hfin ((Bool.and_eq_true _ _).mp hacc).1
        have htr_nd := hamPath_trace_nodup (hamPath_vis_nodup hm w vis (by omega) hstep hlt hlast)
        have htr_eq : B.queryTrace w = vis.flatMap hamNodeBlock := by
          rw [BranchingProgram.queryTrace, hBstart]
          exact htrace
        rw [htr_eq]
        convert List.nodup_iff_count_le_one.mp htr_nd coord
    refine ⟨_, B.toNBP, hB_acc.toNBP, ?_,
      fun w => by rw [BranchingProgram.accepts_toNBP_iff, hB_eval]⟩
    have hw := BranchingProgram.wireCount_toNBP_le_card_add_one B
    simp only [Fintype.card_bool] at hw
    omega

end HamGraph

end Cslib.BranchingPrograms
