/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.Majority
public import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
public import CslibFrontier.Computability.Circuit.FanIn
public import CslibFrontier.Computability.Circuit.SatCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic

import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
import CslibFrontier.Computability.Circuit.Encoding.Evaluation
import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ListSum
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time `TC⁰ → De Morgan` Circuit Compiler

This module provides a deterministic polynomial-time (`ComputableInPolyTime`) code- and
circuit-level compiler from majority-extended unbounded-fan-in (`Unbounded.extSignature`,
interpreted via `Unbounded.extInterpretation majority`) circuits to standard fan-in-2 De Morgan
circuits (`Boolean.signature`).

Each `Unbounded.ExtOp` gate of fan-in `k` is expanded in closed form without recursion or
state-carrying folds:
* `.ac .not` emits 1 De Morgan negation gate;
* `.ac (.and k)` and `.ac (.or k)` emit `k + 1` chained binary gates;
* `.gate k` (`majority` of `k ≥ 1` inputs, threshold `θ = (k + 1) / 2`) emits a `k × θ` dynamic-
  programming grid of `2 + 2 * k * θ` gates (`≤ k² + k + 2`).

## Main definitions

* `Cslib.Circuits.Boolean.compileMajorityToDeMorganCircuit`,
  `Cslib.Circuits.Boolean.compileMajorityToDeMorgan`: total arity-preserving circuit-level
  compilers translating single-output `Unbounded.extSignature` circuits to fan-in-2 De Morgan
  circuits (`Boolean.signature`).

## Main results

* `Cslib.Circuits.Boolean.compileMajorityToDeMorganCircuit_spec`: circuit-level preservation of
  size bound (`≤ c.size * (K ^ 2 + K + 2)` under `c.FanInAtMost K`), pointwise evaluation, and
  `satCount`.
* `Cslib.Circuits.Boolean.computableInPolyTime_compileMajorityToDeMorgan`:
  `compileMajorityToDeMorgan` is computable in polynomial time
  (`Unbounded.encExtCircuit 1 → Boolean.encCircuit 1`).
-/

public section

namespace Cslib.Circuits.Boolean

open Finset Cslib Cslib.BitString Cslib.Circuits
open Turing Turing.MultiTapeTM

/-! ### 1. Per-gate De Morgan expansions and closed-form wire mapping -/

/-- Number of De Morgan gates emitted for one `Unbounded.ExtOp` gate (always `≥ 1`). -/
private def extGateDMSize (g : Unbounded.ExtOp × List ℕ) : ℕ :=
  let tag := g.1.toNat
  if tag = 0 then 1
  else if tag % 3 = 1 then g.2.length + 1
  else if tag % 3 = 2 then g.2.length + 1
  else if g.2.length = 0 then 1
  else 2 + 2 * g.2.length * ((g.2.length + 1) / 2)

private theorem extGateDMSize_pos (g : Unbounded.ExtOp × List ℕ) : 1 ≤ extGateDMSize g := by
  grind [extGateDMSize]

private theorem extGateDMSize_le (g : Unbounded.ExtOp × List ℕ) :
    extGateDMSize g ≤ g.2.length ^ 2 + g.2.length + 2 := by
  have hmul : 2 * ((g.2.length + 1) / 2) * g.2.length ≤ (g.2.length + 1) * g.2.length :=
    Nat.mul_le_mul_right _ (by omega)
  unfold extGateDMSize
  dsimp only
  split_ifs <;> nlinarith

/-- Emit `k + 1` chained De Morgan gates computing the conjunction (`isAnd = true`) or disjunction
(`isAnd = false`) of wires `ws` starting at wire `base` (final output at `base + ws.length`). -/
private def dmBinChain (isAnd : Bool) (base : ℕ) (ws : List ℕ) : List (Boolean.Op × List ℕ) :=
  (.const isAnd, []) ::
    (List.range ws.length).map fun i => (if isAnd then .and else .or, [base + i, ws.getD i 0])

/-- Previous-row wire carrying `count(ws.take i) ≥ j` for cell `(i, j)` of `dmMajGrid`. -/
private def dmMajGridPrevJ (base θ i j : ℕ) : ℕ :=
  if j = 0 then base
  else if i = 0 then base + 1
  else base + 2 + 2 * ((i - 1) * θ + (j - 1)) + 1

/-- Previous-row wire carrying `count(ws.take i) ≥ j + 1` for cell `(i, j)` of `dmMajGrid`. -/
private def dmMajGridPrevJ1 (base θ i j : ℕ) : ℕ :=
  if i = 0 then base + 1
  else base + 2 + 2 * ((i - 1) * θ + j) + 1

/-- Two-gate DP cell `(i, j)` of `dmMajGrid`: `AND(ws[i], prevJ)` followed by `OR(prevJ1, curAnd)`.
-/
private def dmMajGridCell (base θ : ℕ) (ws : List ℕ) (i j : ℕ) : List (Boolean.Op × List ℕ) :=
  [(.and, [ws.getD i 0, dmMajGridPrevJ base θ i j]),
   (.or, [dmMajGridPrevJ1 base θ i j, base + 2 + 2 * (i * θ + j)])]

/-- One row `i` (all `θ` columns) of the DP majority grid. -/
private def dmMajGridRow (base θ : ℕ) (ws : List ℕ) (i : ℕ) : List (Boolean.Op × List ℕ) :=
  (List.range θ).flatMap (dmMajGridCell base θ ws i)

/-- Closed-form DP De Morgan grid computing `majority` on `ws` (`ws.length ≥ 1`), emitting
`2 + 2 * k * θ` gates starting at `base` with final output at `base + 1 + 2 * k * θ`. -/
private def dmMajGrid (base : ℕ) (ws : List ℕ) : List (Boolean.Op × List ℕ) :=
  (.const true, []) :: (.const false, []) ::
    (List.range ws.length).flatMap (dmMajGridRow base ((ws.length + 1) / 2) ws)

/-- Emit the De Morgan block for one `Unbounded.ExtOp` gate starting at wire `base`, using mapped
input wires `ws`. Its length is always `extGateDMSize g` and its result sits at its last wire. -/
private def compileOneExtGate (base : ℕ) (wmap : List ℕ) (g : Unbounded.ExtOp × List ℕ) :
    List (Boolean.Op × List ℕ) :=
  let ws := g.2.map fun w => wmap.getD w 0
  let tag := g.1.toNat
  if tag = 0 then
    [(.not, [ws.headD 0])]
  else if tag % 3 = 1 then
    dmBinChain true base ws
  else if tag % 3 = 2 then
    dmBinChain false base ws
  else if ws.length = 0 then
    [(.const true, [])]
  else
    dmMajGrid base ws

/-- Closed-form wire-index table mapping every `Unbounded.extSignature` wire to its De Morgan
wire index. -/
private def extWireMap (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ)) : List ℕ :=
  let sizes := gs.map extGateDMSize
  List.range m ++ (List.range gs.length).map fun t => m + (sizes.take (t + 1)).sum - 1

/-- Closed-form polynomial-time compiler translating an `Unbounded.extSignature` (`majority`)
circuit code on `m` inputs into an equivalent De Morgan (`Boolean.signature`) circuit code. -/
private def compileExtCodeToDM (m : ℕ) (code : List (Unbounded.ExtOp × List ℕ) × List ℕ) :
    List (Boolean.Op × List ℕ) × List ℕ :=
  let gs := code.1
  let sizes := gs.map extGateDMSize
  let wmap := extWireMap m gs
  let dm := (List.range gs.length).flatMap fun t =>
    compileOneExtGate (m + (sizes.take t).sum) wmap (gs.getD t (.ac .not, []))
  (dm, code.2.map fun w => wmap.getD w 0)

/-! ### 2. Binary chain well-formedness and evaluation -/

private theorem isCodeFrom_dmBinChain (isAnd : Bool) {m k : ℕ} (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < m + k) :
    Program.IsCodeFrom Boolean.signature m k (dmBinChain isAnd (m + k) ws) := by
  refine ⟨by simp, Program.isCodeFrom_of_getElem fun j hj => ?_⟩
  have hj' : j < ws.length := by simpa using hj
  have hlt := hws ws[j] (List.getElem_mem hj')
  cases isAnd <;> simp only [List.getElem_map, List.getElem_range, List.mem_cons, List.not_mem_nil,
    or_false, List.getD_eq_getElem ws 0 hj'] <;> refine ⟨rfl, fun w hw => by omega⟩

private theorem evalCode_dmBinChain (isAnd : Bool) {vals : List Bool} (ws : List ℕ)
    (hws : ∀ w ∈ ws, w < vals.length) :
    (evalCode Boolean.interpretation false vals (dmBinChain isAnd vals.length ws)).getD
        (vals.length + ws.length) false =
      if isAnd then ws.all fun w => vals.getD w false
      else ws.any fun w => vals.getD w false := by
  suffices ∀ t ≤ ws.length,
      (evalCode Boolean.interpretation false (vals ++ [isAnd])
        ((List.range t).map fun i =>
          (if isAnd then .and else .or, [vals.length + i, ws.getD i 0]))).getD
          (vals.length + t) false =
        if isAnd then (ws.take t).all fun w => vals.getD w false
        else (ws.take t).any fun w => vals.getD w false by
    simpa only [dmBinChain, evalCode, List.foldl_cons, evalCodeStep, Boolean.interpretation,
      List.take_length] using this ws.length le_rfl
  intro t ht
  induction t with
  | zero =>
    rw [List.range_zero, List.map_nil, evalCode_nil, add_zero,
      List.getD_append_right _ _ _ _ le_rfl]
    cases isAnd <;> simp
  | succ t ih =>
    have ht' : t < ws.length := by omega
    have hwt : ws.getD t 0 < vals.length :=
      (List.getD_eq_getElem ws 0 ht') ▸ hws ws[t] (List.getElem_mem ht')
    have hprev := ih (by omega)
    cases isAnd <;>
    · simp only [↓reduceIte, Bool.false_eq_true] at hprev ⊢
      rw [List.range_succ, List.map_append, List.map_singleton, evalCode_append_singleton,
        List.getD_append_right _ _ _ _ (by simp; omega),
        show vals.length + (t + 1) - (evalCode Boolean.interpretation false _ _).length = 0 by
          simp; omega,
        List.getD_cons_zero]
      simp only [Boolean.interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.elim_some]
      rw [hprev, getD_evalCode_of_lt _ _ _ _
          (by simp only [List.length_append, List.length_singleton]; omega),
        List.getD_append _ _ _ _ hwt, List.getD_eq_getElem ws 0 ht',
        List.take_succ_eq_append_getElem ht']
      first
      | simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false]
      | simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true]

/-! ### 3. DP majority grid well-formedness and evaluation -/

private theorem length_dmMajGrid (base : ℕ) (ws : List ℕ) :
    (dmMajGrid base ws).length = 2 + 2 * ws.length * ((ws.length + 1) / 2) := by
  simp only [dmMajGrid, dmMajGridRow, dmMajGridCell, List.length_cons, List.length_flatMap,
    List.length_nil, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
  ring

private theorem dmMajGridPrevJ_lt {base θ r j : ℕ} (hj : j < θ) :
    dmMajGridPrevJ base θ r j < base + 2 + 2 * r * θ := by
  unfold dmMajGridPrevJ
  split_ifs
  · omega
  · omega
  · have : j - 1 < θ := by omega
    nlinarith [show (r - 1) * θ + θ = r * θ by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]]

private theorem dmMajGridPrevJ1_lt {base θ r j : ℕ} (hj : j < θ) :
    dmMajGridPrevJ1 base θ r j < base + 2 + 2 * r * θ := by
  unfold dmMajGridPrevJ1
  split_ifs
  · omega
  · have : j - 1 < θ := by omega
    nlinarith [show (r - 1) * θ + θ = r * θ by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]]

private theorem isCodeFrom_dmMajGrid {m k : ℕ} (ws : List ℕ) (hws : ∀ w ∈ ws, w < m + k) :
    Program.IsCodeFrom Boolean.signature m k (dmMajGrid (m + k) ws) := by
  set θ := (ws.length + 1) / 2
  refine ⟨by simp, ⟨by simp, ?_⟩⟩
  suffices ∀ r ≤ ws.length, Program.IsCodeFrom Boolean.signature m (k + 2)
      ((List.range r).flatMap (dmMajGridRow (m + k) θ ws)) from this ws.length le_rfl
  intro r hr
  induction r with
  | zero => exact Program.isCodeFrom_nil _
  | succ r ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
    refine ⟨ih (by omega), ?_⟩
    rw [show ((List.range r).flatMap (dmMajGridRow (m + k) θ ws)).length = 2 * r * θ by
        simp [dmMajGridRow, dmMajGridCell, List.length_flatMap]; ring, dmMajGridRow]
    suffices ∀ t ≤ θ, Program.IsCodeFrom Boolean.signature m (k + 2 + 2 * r * θ)
        ((List.range t).flatMap (dmMajGridCell (m + k) θ ws r)) from this θ le_rfl
    intro t ht
    induction t with
    | zero => exact Program.isCodeFrom_nil _
    | succ t iht =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, Program.isCodeFrom_append]
      refine ⟨iht (by omega), ?_⟩
      rw [show ((List.range t).flatMap (dmMajGridCell (m + k) θ ws r)).length = 2 * t by
          simp [dmMajGridCell, List.length_flatMap, Nat.mul_comm],
        dmMajGridCell, Program.isCodeFrom_cons, Program.isCodeFrom_cons]
      have hwr := hws ws[r] (List.getElem_mem (by omega))
      have hpJ := dmMajGridPrevJ_lt (base := m + k) (r := r) (by omega : t < θ)
      have hpJ1 := dmMajGridPrevJ1_lt (base := m + k) (r := r) (by omega : t < θ)
      refine ⟨⟨rfl, fun u hu => ?_⟩, ⟨rfl, fun u hu => ?_⟩, trivial⟩ <;>
      · rcases (by simpa using hu : _ ∨ _) with rfl | rfl <;>
          grind [List.getD_eq_getElem ws 0 (by omega : r < ws.length)]

private theorem evalCode_dmMajGridRow {vals : List Bool} {ws : List ℕ} {θ r : ℕ}
    (hws : ∀ w ∈ ws, w < vals.length) (hr : r < ws.length)
    (hprev_len : (evalCode Boolean.interpretation false (vals ++ [true, false])
      ((List.range r).flatMap (dmMajGridRow vals.length θ ws))).length =
      vals.length + 2 + 2 * r * θ)
    (hprev_val : ∀ i < r, ∀ j < θ,
      (evalCode Boolean.interpretation false (vals ++ [true, false])
        ((List.range r).flatMap (dmMajGridRow vals.length θ ws))).getD
          (vals.length + 2 + 2 * (i * θ + j) + 1) false =
        decide (j + 1 ≤ (ws.take (i + 1)).countP fun w => vals.getD w false)) :
    let prev := evalCode Boolean.interpretation false (vals ++ [true, false])
      ((List.range r).flatMap (dmMajGridRow vals.length θ ws))
    ∀ t ≤ θ,
      let cur := evalCode Boolean.interpretation false prev
        ((List.range t).flatMap (dmMajGridCell vals.length θ ws r))
      cur.length = vals.length + 2 + 2 * (r * θ + t) ∧
      ∀ j < t, cur.getD (vals.length + 2 + 2 * (r * θ + j) + 1) false =
        decide (j + 1 ≤ (ws.take (r + 1)).countP fun w => vals.getD w false) := by
  intro prev t ht
  induction t with
  | zero =>
    exact ⟨by dsimp only [prev]; rw [List.range_zero, List.flatMap_nil, evalCode_nil, add_zero,
      hprev_len, Nat.mul_assoc], fun _ hj => by omega⟩
  | succ t iht =>
    obtain ⟨hcur_len, hcur_val⟩ := iht (by omega)
    set cur := evalCode Boolean.interpretation false prev
      ((List.range t).flatMap (dmMajGridCell vals.length θ ws r))
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalCode_append]
    have hstep : evalCode Boolean.interpretation false cur (dmMajGridCell vals.length θ ws r t) =
        (cur ++ [cur.getD (ws.getD r 0) false &&
            cur.getD (dmMajGridPrevJ vals.length θ r t) false]) ++
          [cur.getD (dmMajGridPrevJ1 vals.length θ r t) false ||
            (cur.getD (ws.getD r 0) false &&
              cur.getD (dmMajGridPrevJ vals.length θ r t) false)] := by
      have hlt1 : dmMajGridPrevJ1 vals.length θ r t < cur.length := by
        linarith [dmMajGridPrevJ1_lt (base := vals.length) (r := r) (by omega : t < θ)]
      simp only [dmMajGridCell, evalCode, List.foldl_cons, List.foldl_nil, evalCodeStep,
        Boolean.interpretation, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.elim_some, List.getD_append _ _ _ _ hlt1,
        List.getD_append_right _ _ _ _ hcur_len.le, hcur_len, Nat.sub_self, List.getD_cons_zero]
    refine ⟨by
        rw [hstep]
        simp only [List.length_append, List.length_singleton, hcur_len]
        ring,
      fun j hj => ?_⟩
    by_cases hjt : j < t
    · rw [getD_evalCode_of_lt _ _ _ _ (by rw [hcur_len]; omega)]
      exact hcur_val j hjt
    · obtain rfl : j = t := by omega
      have hcur_w : cur.getD (ws.getD r 0) false = vals.getD (ws.getD r 0) false := by
        have hw_lt : ws.getD r 0 < vals.length :=
          (List.getD_eq_getElem ws 0 hr) ▸ hws ws[r] (List.getElem_mem hr)
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [hprev_len]; omega),
          getD_evalCode_of_lt _ _ _ _
            (by simp only [List.length_append, List.length_cons, List.length_nil]; omega),
          List.getD_append _ _ _ _ hw_lt]
      have hbase_get (c : ℕ) (hc : c < 2) :
          prev.getD (vals.length + c) false = [true, false].getD c false := by
        rw [getD_evalCode_of_lt _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega)]
        simp
      have hval_prevJ : cur.getD (dmMajGridPrevJ vals.length θ r j) false =
          decide (j ≤ (ws.take r).countP fun u => vals.getD u false) := by
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [hprev_len]; exact dmMajGridPrevJ_lt (by omega))]
        unfold dmMajGridPrevJ
        split_ifs with hj0 hr0
        · simpa [hj0] using hbase_get 0 (by decide)
        · simpa [hj0, hr0] using hbase_get 1 (by decide)
        · simpa [Nat.sub_add_cancel (by omega : 1 ≤ r), Nat.sub_add_cancel (by omega : 1 ≤ j)]
            using hprev_val (r - 1) (by omega) (j - 1) (by omega)
      have hval_prevJ1 : cur.getD (dmMajGridPrevJ1 vals.length θ r j) false =
          decide (j + 1 ≤ (ws.take r).countP fun u => vals.getD u false) := by
        rw [getD_evalCode_of_lt _ _ _ _ (by rw [hprev_len]; exact dmMajGridPrevJ1_lt (by omega))]
        unfold dmMajGridPrevJ1
        split_ifs with hr0
        · simpa [hr0] using hbase_get 1 (by decide)
        · simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)]
            using hprev_val (r - 1) (by omega) j (by omega)
      rw [hstep, List.getD_append_right _ _ _ _ (by simp [hcur_len]),
        show (cur ++ [cur.getD (ws.getD r 0) false &&
            cur.getD (dmMajGridPrevJ vals.length θ r j) false]).length =
          vals.length + 2 + 2 * (r * θ + j) + 1 by simp [hcur_len],
        Nat.sub_self, List.getD_cons_zero, hcur_w, hval_prevJ, hval_prevJ1,
        List.take_succ_eq_append_getElem hr, List.countP_append, List.countP_cons, List.countP_nil,
        ← List.getD_eq_getElem ws 0 hr, Bool.eq_iff_iff]
      cases vals.getD (ws.getD r 0) false
      · simp
      · simp only [Bool.true_and, Bool.or_eq_true, decide_eq_true_eq, ↓reduceIte]
        omega

private theorem evalCode_dmMajGrid {vals : List Bool} (ws : List ℕ) (hws_pos : 1 ≤ ws.length)
    (hws : ∀ w ∈ ws, w < vals.length) :
    let θ := (ws.length + 1) / 2
    (evalCode Boolean.interpretation false vals (dmMajGrid vals.length ws)).getD
        (vals.length + 1 + 2 * ws.length * θ) false =
      decide (θ ≤ ws.countP fun w => vals.getD w false) := by
  intro θ
  have hinv : ∀ r ≤ ws.length,
      let tr := evalCode Boolean.interpretation false (vals ++ [true, false])
        ((List.range r).flatMap (dmMajGridRow vals.length θ ws))
      tr.length = vals.length + 2 + 2 * r * θ ∧
      ∀ i < r, ∀ j < θ,
        tr.getD (vals.length + 2 + 2 * (i * θ + j) + 1) false =
          decide (j + 1 ≤ (ws.take (i + 1)).countP fun w => vals.getD w false) := by
    intro r hr
    induction r with
    | zero => exact ⟨by simp, fun _ hi => by omega⟩
    | succ r ih =>
      obtain ⟨hprev_len, hprev_val⟩ := ih (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, evalCode_append,
        dmMajGridRow]
      obtain ⟨hfin_len, hfin_val⟩ :=
        evalCode_dmMajGridRow hws (by omega) hprev_len hprev_val θ le_rfl
      refine ⟨by rw [hfin_len]; ring, fun i hi j hj => ?_⟩
      by_cases hir : i < r
      · rw [getD_evalCode_of_lt _ _ _ _ (by rw [hprev_len]; nlinarith [Nat.mul_le_mul_right θ hir])]
        exact hprev_val i hir j hj
      · exact (by omega : i = r) ▸ hfin_val j hj
  have hθ1 : 1 ≤ θ := by omega
  rw [show evalCode Boolean.interpretation false vals (dmMajGrid vals.length ws) =
        evalCode Boolean.interpretation false (vals ++ [true, false])
          ((List.range ws.length).flatMap (dmMajGridRow vals.length θ ws)) by
      simp only [dmMajGrid, evalCode, List.foldl_cons, evalCodeStep, Boolean.interpretation,
        List.append_assoc, List.cons_append, List.nil_append]; rfl,
    show vals.length + 1 + 2 * ws.length * θ =
      vals.length + 2 + 2 * ((ws.length - 1) * θ + (θ - 1)) + 1 by
      have := Nat.sub_add_cancel hws_pos
      have := Nat.sub_add_cancel hθ1
      nlinarith,
    (hinv ws.length le_rfl).2 (ws.length - 1) (by omega) (θ - 1) (by omega),
    Nat.sub_add_cancel hθ1, Nat.sub_add_cancel hws_pos, List.take_length]

/-! ### 4. Wire-map and per-gate compiler invariants -/

private theorem length_compileOneExtGate (base : ℕ) (wmap : List ℕ)
    (g : Unbounded.ExtOp × List ℕ) :
    (compileOneExtGate base wmap g).length = extGateDMSize g := by
  unfold compileOneExtGate extGateDMSize
  simp only [List.length_map]
  split_ifs <;> simp [dmBinChain, length_dmMajGrid]

private theorem extWireMap_sum_succ {gs : List (Unbounded.ExtOp × List ℕ)} {t : ℕ}
    (ht : t < gs.length) :
    ((gs.map extGateDMSize).take (t + 1)).sum =
      ((gs.map extGateDMSize).take t).sum + extGateDMSize gs[t] := by
  simp [List.take_succ_eq_append_getElem (by simp [ht] : t < (gs.map extGateDMSize).length)]

private theorem getD_extWireMap_input (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {i : ℕ} (hi : i < m) : (extWireMap m gs).getD i 0 = i := by
  rw [extWireMap, List.getD_append _ _ _ _ (by simp [hi])]
  simp [hi]

private theorem getD_extWireMap_gate (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {t : ℕ} (ht : t < gs.length) :
    (extWireMap m gs).getD (m + t) 0 = m + ((gs.map extGateDMSize).take (t + 1)).sum - 1 := by
  rw [extWireMap, List.getD_append_right _ _ _ _ (by simp)]
  simp [ht]

private theorem getD_extWireMap_lt_pref (m : ℕ) (gs : List (Unbounded.ExtOp × List ℕ))
    {r idx : ℕ} (hr : r ≤ gs.length) (hidx : idx < m + r) :
    (extWireMap m gs).getD idx 0 < m + ((gs.map extGateDMSize).take r).sum := by
  by_cases him : idx < m
  · rw [getD_extWireMap_input m gs him]
    omega
  · have ht_g : idx - m < gs.length := by omega
    rw [show idx = m + (idx - m) by omega, getD_extWireMap_gate m gs ht_g]
    have hsplit := congrArg List.sum
      (List.take_append_drop (idx - m + 1) ((gs.map extGateDMSize).take r))
    simp only [List.sum_append, List.take_take,
      Nat.min_eq_left (by omega : idx - m + 1 ≤ r)] at hsplit
    have := extGateDMSize_pos gs[idx - m]
    have := extWireMap_sum_succ ht_g
    omega

private theorem isCodeFrom_compileOneExtGate {m k : ℕ} {wmap : List ℕ}
    {g : Unbounded.ExtOp × List ℕ} (hg_ar : g.2.length = Unbounded.extSignature.Arity g.1)
    (hws_lt : ∀ u ∈ g.2.map fun w => wmap.getD w 0, u < m + k) :
    Program.IsCodeFrom Boolean.signature m k (compileOneExtGate (m + k) wmap g) := by
  rcases g with ⟨(_ | n | n) | n, gws⟩
  · rcases gws with _ | ⟨w0, _ | _⟩
    · simp at hg_ar
    · simp only [compileOneExtGate, Unbounded.ExtOp.toNat, ↓reduceIte, List.map_cons,
        List.headD_cons]
      exact ⟨⟨rfl, fun u hu => by
        simpa [List.mem_singleton.1 hu] using hws_lt (wmap.getD w0 0) (by simp)⟩, trivial⟩
    · simp at hg_ar
  · simpa [compileOneExtGate, Unbounded.ExtOp.toNat, Nat.mul_add_mod] using
      isCodeFrom_dmBinChain true (gws.map fun w => wmap.getD w 0) hws_lt
  · simpa [compileOneExtGate, Unbounded.ExtOp.toNat, Nat.mul_add_mod] using
      isCodeFrom_dmBinChain false (gws.map fun w => wmap.getD w 0) hws_lt
  · simp only [compileOneExtGate, Unbounded.ExtOp.toNat, Nat.mul_add_mod,
      show 3 * n + 3 ≠ 0 by omega, show (3 : ℕ) % 3 = 0 by decide,
      Nat.zero_ne_one, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, List.length_map]
    split_ifs
    · exact ⟨⟨rfl, by simp⟩, trivial⟩
    · exact isCodeFrom_dmMajGrid _ hws_lt

private theorem map_vals_eq_ofFn {vals extVals : List Bool} {wmap : List ℕ} {gws : List ℕ} {k : ℕ}
    (hk : gws.length = k)
    (hws_val : ∀ i < gws.length,
      vals.getD ((gws.map fun w => wmap.getD w 0).getD i 0) false =
        extVals.getD (gws.getD i 0) false) :
    (gws.map fun w => wmap.getD w 0).map (fun u => vals.getD u false) =
      List.ofFn fun a : Fin k => gws[a.val]?.elim false fun w => extVals.getD w false := by
  refine List.ext_getElem (by simp [hk]) fun i hi _ => ?_
  simp only [List.length_map] at hi
  simpa [List.getD_eq_getElem, hi] using hws_val i hi

private theorem evalCode_compileOneExtGate {vals extVals : List Bool} {wmap : List ℕ}
    {g : Unbounded.ExtOp × List ℕ} (hg_ar : g.2.length = Unbounded.extSignature.Arity g.1)
    (hws_lt : ∀ u ∈ g.2.map fun w => wmap.getD w 0, u < vals.length)
    (hws_val : ∀ i < g.2.length,
      vals.getD ((g.2.map fun w => wmap.getD w 0).getD i 0) false =
        extVals.getD (g.2.getD i 0) false) :
    (evalCode Boolean.interpretation false vals (compileOneExtGate vals.length wmap g)).getD
        (vals.length + extGateDMSize g - 1) false =
      Unbounded.extInterpretation majority g.1
        (fun a => g.2[a.val]?.elim false fun w => extVals.getD w false) := by
  rcases g with ⟨(_ | k | k) | k, gws⟩
  · rcases gws with _ | ⟨w0, _ | _⟩
    · simp at hg_ar
    · simpa [compileOneExtGate, extGateDMSize, Unbounded.ExtOp.toNat, evalCode, evalCodeStep,
        Boolean.interpretation] using hws_val 0 (by simp)
    · simp at hg_ar
  · let ws' := gws.map fun w => wmap.getD w 0
    simp only [extGateDMSize, compileOneExtGate, Unbounded.ExtOp.toNat, Nat.mul_add_mod,
      show 3 * k + 1 ≠ 0 by omega, ↓reduceIte]
    rw [show vals.length + (gws.length + 1) - 1 = vals.length + ws'.length by simp [ws'],
      evalCode_dmBinChain true ws' hws_lt, ite_eq_left rfl,
      show (ws'.all fun u => vals.getD u false) = (ws'.map fun u => vals.getD u false).all id from
        (List.all_map (p := id) (f := fun u => vals.getD u false)).symm,
      map_vals_eq_ofFn hg_ar hws_val, Bool.eq_iff_iff]
    simp [Unbounded.extInterpretation_ac, Unbounded.interpretation_and]
  · let ws' := gws.map fun w => wmap.getD w 0
    simp only [extGateDMSize, compileOneExtGate, Unbounded.ExtOp.toNat, Nat.mul_add_mod,
      show 3 * k + 2 ≠ 0 by omega, show (2 : ℕ) ≠ 1 by decide, ↓reduceIte]
    rw [show vals.length + (gws.length + 1) - 1 = vals.length + ws'.length by simp [ws'],
      evalCode_dmBinChain false ws' hws_lt, ite_eq_right Bool.false_ne_true,
      show (ws'.any fun u => vals.getD u false) = (ws'.map fun u => vals.getD u false).any id from
        (List.any_map (p := id) (f := fun u => vals.getD u false)).symm,
      map_vals_eq_ofFn hg_ar hws_val, Bool.eq_iff_iff]
    simp [Unbounded.extInterpretation_ac, Unbounded.interpretation_or]
  · let ws' := gws.map fun w => wmap.getD w 0
    have hk : gws.length = k := hg_ar
    simp only [extGateDMSize, compileOneExtGate, Unbounded.ExtOp.toNat, Nat.mul_add_mod,
      show 3 * k + 3 ≠ 0 by omega, show (3 : ℕ) % 3 = 0 by decide,
      Nat.zero_ne_one, show (0 : ℕ) ≠ 2 by decide, ↓reduceIte, List.length_map]
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · simp [hk, evalCode, evalCodeStep, Boolean.interpretation, majority, threshold_apply]
    · simp only [show gws.length ≠ 0 by omega, ↓reduceIte]
      rw [show vals.length + (2 + 2 * gws.length * ((gws.length + 1) / 2)) - 1 =
          vals.length + 1 + 2 * ws'.length * ((ws'.length + 1) / 2) by simp [ws']; omega,
        evalCode_dmMajGrid ws' (by simp [ws']; omega) hws_lt,
        show (ws'.countP fun u => vals.getD u false) =
          BitString.weight
            (fun a : Fin k => gws[a.val]?.elim false fun w => extVals.getD w false) by
          rw [show (ws'.countP fun u => vals.getD u false) =
                (ws'.map fun u => vals.getD u false).countP id from
              (List.countP_map (p := id) (f := fun u => vals.getD u false)).symm,
            map_vals_eq_ofFn hg_ar hws_val, List.ofFn_eq_map, List.countP_map,
            List.countP_eq_length_filter,
            ← List.toFinset_card_of_nodup ((List.nodup_finRange k).filter _), BitString.weight]
          exact congrArg Finset.card (by ext a; simp)]
      simp [ws', majority, threshold_apply, hk]

private theorem compileExtCodeToDM_prefix_spec {m : ℕ} {gs : List (Unbounded.ExtOp × List ℕ)}
    (hisCode : Program.IsCodeFrom Unbounded.extSignature m 0 gs) :
    let sizes := gs.map extGateDMSize
    let wmap := extWireMap m gs
    let blk := fun t => compileOneExtGate (m + (sizes.take t).sum) wmap (gs.getD t (.ac .not, []))
    ∀ r ≤ gs.length,
      ((List.range r).flatMap blk).length = (sizes.take r).sum ∧
      Program.IsCodeFrom Boolean.signature m 0 ((List.range r).flatMap blk) ∧
      ∀ (x : BitString m) (idx : ℕ), idx < m + r →
        (evalCode Boolean.interpretation false (List.ofFn x) ((List.range r).flatMap blk)).getD
            (wmap.getD idx 0) false =
          (evalCode (Unbounded.extInterpretation majority) false (List.ofFn x) (gs.take r)).getD
            idx false := by
  intro sizes wmap blk r hr
  induction r with
  | zero =>
    exact ⟨by simp, Program.isCodeFrom_nil _, fun x idx hidx => by
      simp only [List.range_zero, List.flatMap_nil, List.take_zero, add_zero] at hidx ⊢
      rw [getD_extWireMap_input m gs hidx]
      rfl⟩
  | succ r ih =>
    obtain ⟨hlen_r, hwf_r, hagr_r⟩ := ih (by omega)
    have hr_lt : r < gs.length := by omega
    obtain ⟨hg_ar, hg_lt⟩ := hisCode.getElem r hr_lt
    have hblk_eq : blk r = compileOneExtGate (m + (sizes.take r).sum) wmap gs[r] := by
      simp only [blk, List.getD_eq_getElem gs _ hr_lt]
    have hws_lt : ∀ u ∈ gs[r].2.map fun w => wmap.getD w 0, u < m + (sizes.take r).sum :=
      fun u hu => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hu
      exact getD_extWireMap_lt_pref m gs (by omega) (hg_lt w hw)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by
        rw [List.length_append, hlen_r, hblk_eq, length_compileOneExtGate,
          extWireMap_sum_succ hr_lt],
      (Program.isCodeFrom_append _ _ _).2 ⟨hwf_r, by
        rw [zero_add, hlen_r, hblk_eq]; exact isCodeFrom_compileOneExtGate hg_ar hws_lt⟩,
      fun x idx hidx => ?_⟩
    rw [List.take_succ_eq_append_getElem hr_lt, evalCode_append, evalCode_append]
    have hvals_len :
        (evalCode Boolean.interpretation false (List.ofFn x) ((List.range r).flatMap blk)).length =
        m + (sizes.take r).sum := by rw [length_evalCode, List.length_ofFn, hlen_r]
    have hext_len :
        (evalCode (Unbounded.extInterpretation majority) false (List.ofFn x) (gs.take r)).length =
        m + r := by
      rw [length_evalCode, List.length_ofFn, List.length_take, Nat.min_eq_left (by omega)]
    by_cases hlt : idx < m + r
    · rw [getD_evalCode_of_lt Boolean.interpretation false _ (blk r)
          (hvals_len ▸ getD_extWireMap_lt_pref m gs (by omega) hlt),
        hagr_r x idx hlt,
        getD_evalCode_of_lt (Unbounded.extInterpretation majority) false _ [gs[r]] (by omega)]
    · obtain rfl : idx = m + r := by omega
      rw [getD_extWireMap_gate m gs hr_lt, extWireMap_sum_succ hr_lt, hblk_eq,
        show evalCode (Unbounded.extInterpretation majority) false _ [gs[r]] = _ ++ [_] from rfl,
        List.getD_append_right _ _ _ _ hext_len.le, hext_len, Nat.sub_self, List.getD_cons_zero,
        show m + ((sizes.take r).sum + extGateDMSize gs[r]) - 1 =
          (m + (sizes.take r).sum) + extGateDMSize gs[r] - 1 by omega,
        ← hvals_len]
      refine evalCode_compileOneExtGate hg_ar (by simpa only [hvals_len] using hws_lt)
        fun i hi => ?_
      rw [List.getD_eq_getElem (gs[r].2.map fun w => wmap.getD w 0) 0 (by simp [hi]),
        List.getD_eq_getElem gs[r].2 0 hi, List.getElem_map]
      exact hagr_r x gs[r].2[i] (hg_lt gs[r].2[i] (List.getElem_mem hi))

private theorem compileExtCodeToDM_spec {m K : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hfan : c.FanInAtMost K) :
    ∃ c' : Circuit Boolean.signature m 1,
      c'.code = compileExtCodeToDM m c.code ∧
      c'.size ≤ c.size * (K ^ 2 + K + 2) ∧
      ∀ x : BitString m, c'.eval Boolean.interpretation x 0 =
        c.eval (Unbounded.extInterpretation majority) x 0 := by
  obtain ⟨hisCode, hout_len, hout_lt⟩ :=
    (Circuit.isSome_ofCode_iff (σ := Unbounded.extSignature) (n := m) (m := 1) (code := c.code)).mp
      (by simp only [Circuit.ofCode_code, Option.isSome_some])
  obtain ⟨hlen_dm, hwf_dm, hagr_dm⟩ := compileExtCodeToDM_prefix_spec hisCode c.code.1.length le_rfl
  have htake : (c.code.1.map extGateDMSize).take c.code.1.length = c.code.1.map extGateDMSize :=
    List.take_of_length_le (by simp)
  have hlen_dm' : (compileExtCodeToDM m c.code).1.length = (c.code.1.map extGateDMSize).sum :=
    hlen_dm.trans (congrArg List.sum htake)
  obtain ⟨c', hc'⟩ := Option.isSome_iff_exists.1 <|
    (Circuit.isSome_ofCode_iff (σ := Boolean.signature) (n := m) (m := 1)
      (code := compileExtCodeToDM m c.code)).2
      ⟨hwf_dm, by simp [compileExtCodeToDM, hout_len], fun i hi => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hi
      rw [hlen_dm', ← htake]
      exact getD_extWireMap_lt_pref m c.code.1 le_rfl (hout_lt w hw)⟩
  have hc'_code : c'.code = compileExtCodeToDM m c.code := Circuit.code_of_ofCode_eq_some hc'
  refine ⟨c', hc'_code, ?_, fun x => ?_⟩
  · rw [← Circuit.length_code_fst c', hc'_code, hlen_dm']
    exact (List.sum_le_sum (g := fun _ => K ^ 2 + K + 2) fun g hg => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      have h2 : c.code.1[j].2.length ≤ K := by
        rw [(hisCode.getElem j hj).1]
        simpa [Circuit.code, Program.code_eq_ofFn_lines] using
          Program.fanInAtMost_iff.1 hfan ⟨j, (Circuit.length_code_fst c) ▸ hj⟩
      have := extGateDMSize_le c.code.1[j]
      have := Nat.pow_le_pow_left h2 2
      omega).trans_eq (by simp [Circuit.length_code_fst c])
  · have h0 : 0 < c.code.2.length := by omega
    rw [Circuit.eval_eq_getD c' Boolean.interpretation false x 0,
      Circuit.eval_eq_getD c (Unbounded.extInterpretation majority) false x 0,
      show (c'.outputs 0).toNat = c'.code.2.getD 0 0 by simp [Circuit.code],
      show (c.outputs 0).toNat = c.code.2.getD 0 0 by simp [Circuit.code], hc'_code,
      show (compileExtCodeToDM m c.code).2.getD 0 0 =
        (extWireMap m c.code.1).getD (c.code.2.getD 0 0) 0 by simp [compileExtCodeToDM, h0]]
    simpa only [compileExtCodeToDM, List.take_length] using hagr_dm x (c.code.2.getD 0 0)
      (List.getD_eq_getElem c.code.2 0 h0 ▸ hout_lt c.code.2[0] (List.getElem_mem h0))

/-! ### 5. Polynomial-time computability and circuit-level wrapper -/

/-- Total arity-preserving compiler sending an `m`-input `Unbounded.extSignature` circuit to an
equivalent `m`-input fan-in-2 De Morgan circuit. -/
noncomputable def compileMajorityToDeMorganCircuit {m : ℕ}
    (c : Circuit Unbounded.extSignature m 1) : Circuit Boolean.signature m 1 :=
  (Circuit.ofCode (σ := Boolean.signature) m 1 (compileExtCodeToDM m c.code)).getD
    (Circuit.oneGate (σ := Boolean.signature) (.const false) Fin.elim0)

/-- Total polynomial-time compiler sending every single-output `Unbounded.extSignature` circuit to
an equivalent fan-in-2 De Morgan circuit. -/
noncomputable def compileMajorityToDeMorgan
    (c : Σ n, Circuit Unbounded.extSignature n 1) : Σ n, Circuit Boolean.signature n 1 :=
  ⟨c.1, compileMajorityToDeMorganCircuit c.2⟩

/-- `compileMajorityToDeMorgan` packages `compileMajorityToDeMorganCircuit` at the same arity. -/
theorem compileMajorityToDeMorgan_eq {m : ℕ} (c : Circuit Unbounded.extSignature m 1) :
    compileMajorityToDeMorgan ⟨m, c⟩ = ⟨m, compileMajorityToDeMorganCircuit c⟩ := by rfl

/-- Specification of `compileMajorityToDeMorganCircuit`: bounds gate size by
`c.size * (K ^ 2 + K + 2)` under `c.FanInAtMost K`, and preserves pointwise evaluation and
`satCount`. -/
theorem compileMajorityToDeMorganCircuit_spec {m K : ℕ} (c : Circuit Unbounded.extSignature m 1)
    (hfan : c.FanInAtMost K) :
    let c' := compileMajorityToDeMorganCircuit c
    c'.size ≤ c.size * (K ^ 2 + K + 2) ∧
    (∀ x : BitString m, c'.eval Boolean.interpretation x 0 =
      c.eval (Unbounded.extInterpretation majority) x 0) ∧
    c'.satCount Boolean.interpretation = c.satCount (Unbounded.extInterpretation majority) := by
  obtain ⟨c0, hc0_code, hc0_sz, hc0_eval⟩ := compileExtCodeToDM_spec c hfan
  have heq : compileMajorityToDeMorganCircuit c = c0 := by
    simp [compileMajorityToDeMorganCircuit, ← hc0_code]
  exact ⟨heq ▸ hc0_sz, heq ▸ hc0_eval, heq ▸ by simp [Circuit.satCount, hc0_eval]⟩

/-- `compileMajorityToDeMorgan` is computable in deterministic polynomial time
(`Unbounded.encExtCircuit 1 → Boolean.encCircuit 1`). -/
theorem computableInPolyTime_compileMajorityToDeMorgan :
    ComputableInPolyTime compileMajorityToDeMorgan
      (Unbounded.encExtCircuit 1) (Boolean.encCircuit 1) := by
  have _ := Unbounded.computableInPolyTime_extOp_toNat
  have _ := ComputableInPolyTime.unary_mod
  have _ := ComputableInPolyTime.unary_div_const 2
  have _ := ComputableInPolyTime.unary_to_binary
  have _ : ComputableInPolyTime extGateDMSize (Circuit.encGate Unbounded.encExtOp) encUnary := by
    polytime [extGateDMSize]
  have _ : ComputableInPolyTime (fun p : ℕ × List (Unbounded.ExtOp × List ℕ) => extWireMap p.1 p.2)
      (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))) (encList encNat) := by
    have _ : ComputableInPolyTime (fun q : (ℕ × List (Unbounded.ExtOp × List ℕ)) × ℕ =>
        (q.1.2.map extGateDMSize).take (q.2 + 1))
        (encProd (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))) encUnary)
        (encList encUnary) :=
      ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime)
    have _ : ComputableInPolyTime (fun p : ℕ × List (Unbounded.ExtOp × List ℕ) => List.range p.1)
        (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp))) (encList encNat) :=
      (ComputableInPolyTime.unary_to_binary.map.comp
        (by polytime :
          ComputableInPolyTime (fun p : ℕ × List (Unbounded.ExtOp × List ℕ) => List.range p.1)
            (encProd encUnary (encList (Circuit.encGate Unbounded.encExtOp)))
            (encList encUnary))).of_enc_eq fun _ => by simp
    polytime [extWireMap]
  have hbin (isAnd : Bool) : ComputableInPolyTime (fun p : ℕ × List ℕ => dmBinChain isAnd p.1 p.2)
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) := by
    have _ : ComputableInPolyTime (fun s : (ℕ × List ℕ) × ℕ => s.1.2.getD s.2 0)
        (encProd (encProd encUnary (encList encNat)) encUnary) encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime)
    polytime [dmBinChain]
  have _ := hbin true
  have _ := hbin false
  have _ : ComputableInPolyTime (fun p : ℕ × List ℕ => dmMajGrid p.1 p.2)
      (encProd encUnary (encList encNat)) (encList Boolean.encGate) := by
    have _ : ComputableInPolyTime (fun s : ((ℕ × List ℕ) × ℕ) × ℕ => s.1.1.2.getD s.1.2 0)
        (encProd (encProd (encProd encUnary (encList encNat)) encUnary) encUnary) encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime)
    polytime [dmMajGrid, dmMajGridRow, dmMajGridCell, dmMajGridPrevJ, dmMajGridPrevJ1]
  have _ : ComputableInPolyTime
      (fun q : (ℕ × List ℕ) × (Unbounded.ExtOp × List ℕ) => compileOneExtGate q.1.1 q.1.2 q.2)
      (encProd (encProd encUnary (encList encNat)) (Circuit.encGate Unbounded.encExtOp))
      (encList Boolean.encGate) := by
    have hws : ComputableInPolyTime (fun q : (ℕ × List ℕ) × (Unbounded.ExtOp × List ℕ) =>
        q.2.2.map fun w => q.1.2.getD w 0)
        (encProd (encProd encUnary (encList encNat)) (Circuit.encGate Unbounded.encExtOp))
        (encList encNat) :=
      ComputableInPolyTime.mapWithInput (by polytime)
        (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime))
    have _ := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) 0).comp hws
    polytime [compileOneExtGate]
  have _ : ComputableInPolyTime
      (fun p : ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ) => compileExtCodeToDM p.1 p.2)
      (encProd encUnary (Circuit.encCode Unbounded.encExtOp)) Boolean.encCode := by
    let P := ℕ × (List (Unbounded.ExtOp × List ℕ) × List ℕ)
    let encP := encProd encUnary (Circuit.encCode Unbounded.encExtOp)
    have _ : ComputableInPolyTime (fun q : P × ℕ => (q.1.2.1.map extGateDMSize).take q.2)
        (encProd encP encUnary) (encList encUnary) :=
      ComputableInPolyTime.listTakeWithInput (by polytime) (by polytime)
    have _ : ComputableInPolyTime (fun q : P × ℕ => q.1.2.1.getD q.2 (.ac .not, []))
        (encProd encP encUnary) (Circuit.encGate Unbounded.encExtOp) :=
      ComputableInPolyTime.listGetD_binary (encA := Circuit.encGate Unbounded.encExtOp)
        (.ac .not, []) (by polytime) (by polytime)
    have _ : ComputableInPolyTime
        (fun p : P => p.2.2.map fun w => (extWireMap p.1 p.2.1).getD w 0) encP (encList encNat) :=
      ComputableInPolyTime.mapWithInput (by polytime)
        (ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (by polytime) (by polytime))
    polytime [compileExtCodeToDM]
  have har :=
    Circuit.computableInPolyTime_arity_code (σ := Unbounded.extSignature) Unbounded.encExtOp 1
  have _ := har.fst'
  have _ := har.snd'
  exact (by polytime : ComputableInPolyTime
      (fun c : Σ n, Circuit Unbounded.extSignature n 1 => (c.1, compileExtCodeToDM c.1 c.2.code))
      (Unbounded.encExtCircuit 1) (encProd encUnary Boolean.encCode)).of_enc_eq fun c => by
    obtain ⟨c0, hc0, _, _⟩ := compileExtCodeToDM_spec c.2 c.2.fanInAtMost_totalFanIn
    simp [compileMajorityToDeMorgan, compileMajorityToDeMorganCircuit, Boolean.encCircuit_apply,
      ← hc0]

end Cslib.Circuits.Boolean
