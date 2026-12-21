/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Tseitin
public import CslibFrontier.Logics.Propositional.CNF.ModelCount.Declared
import Mathlib.Data.List.GetD

/-!
# Sequential exact-one De Morgan circuits and width-3 Tseitin compilation

For a list of input wires `ws`, `seqExactlyOneClause n base ws` builds a De Morgan gate list of
only `3 * ws.length + 3` gates (`O(ws.length)` gates rather than quadratic pairwise clauses) whose
output wire evaluates to `true` exactly when precisely one wire in `ws` is `true`. Repeating across
a family `wss` of wire lists (`seqExactlyOneAll n wss`) yields a gate list of
`1 + 4 * wss.length + 3 * (wss.map List.length).sum` gates, and `tseitinSatCNF [] n gates out`
compiles it to a width-`3` CNF formula preserving the exact number of satisfying input bitstrings
in `O(n + ∑ |ws|)` variables.

## Main definitions

* `Cslib.Circuits.Boolean.tseitinSatAssignmentEquiv`: explicit bijection between satisfying input
  bitstrings and `tseitinSatCNF` models on `Finset.range (n + gates.length)`.
* `Cslib.Circuits.Boolean.SeqExactlyOneStepResult`,
  `Cslib.Circuits.Boolean.ExactOneCircuitResult`: named result records for the sequential exact-one
  transition and circuit gadgets.
* `Cslib.Circuits.Boolean.seqExactlyOneClause`: `O(d)`-gate sequential exact-one De Morgan gadget.
* `Cslib.Circuits.Boolean.seqExactlyOneAll`: `O(|wss| + ∑ |ws|)`-gate conjunction of exact-one
  constraints.

## Main results

* `Cslib.Circuits.Boolean.vars_tseitinSatCNF_subset`: occurring-variable bound for `tseitinSatCNF`.
* `Cslib.Circuits.Boolean.isCodeFrom_seqExactlyOneClause`,
  `Cslib.Circuits.Boolean.isCodeFrom_seqExactlyOneAll`: well-formedness (`IsCodeFrom`).
* `Cslib.Circuits.Boolean.evalOutput_seqExactlyOneAll`: exact evaluation correctness.
* `Cslib.Circuits.Boolean.card_evalOutput_eq_modelCountOn_tseitinSatCNF`: exact model-count
  preservation of any well-formed De Morgan gate list compiled via `tseitinSatCNF [] n gates o`.
-/

public section

namespace Cslib.Circuits.Boolean

open Cslib.Logic.PL

/-! ### Prefix model-count preservation for `tseitinSatCNF` -/

private theorem eq_evalCode_of_eval_tseitinSatCNF {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) {σ : ℕ → Bool}
    (hσ : (tseitinSatCNF [] n gates o).eval σ = true) :
    ∀ w < n + gates.length, σ w =
      (evalCode interpretation false (List.ofFn fun i : Fin n => σ i) gates).getD w false := by
  have h := (eval_tseitinSatCNF_eq_true_iff [] n gates o σ).mp hσ
  exact (eval_tseitinCNF_eq_true_iff_evalCode hcode σ).mp h.2.2

private theorem tseitinSat_list_ofFn_eq {n m : ℕ} (σ : Finset.range (n + m) → Bool) :
    (List.ofFn fun i : Fin n =>
        σ ⟨i.val, Finset.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))⟩) =
      List.ofFn fun i : Fin n =>
        if hw : (i : ℕ) ∈ Finset.range (n + m) then σ ⟨i, hw⟩ else false := by
  congr 1
  funext i
  rw [dite_eq_left (Finset.mem_range.mpr (by omega))]

private theorem tseitinSatAssignmentEquiv_toFun_prop {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates)
    (x : {x : Fin n → Bool // evalOutput (List.ofFn x) gates o = true}) :
    (tseitinSatCNF [] n gates o).eval
      (fun w => if _ : w ∈ Finset.range (n + gates.length) then
        (evalCode interpretation false (List.ofFn x.val) gates).getD w false else false) =
      true := by
  rw [show (fun w => if _ : w ∈ Finset.range (n + gates.length) then
        (evalCode interpretation false (List.ofFn x.val) gates).getD w false else false) =
      fun w => (evalCode interpretation false (List.ofFn x.val) gates).getD w false by
    funext w
    split_ifs with hw
    · rfl
    · exact (getD_evalCode_of_le interpretation false (List.ofFn x.val) gates
        (by simp [List.length_ofFn] at hw ⊢; omega)).symm]
  simpa only [List.length_ofFn] using eval_tseitinSatCNF_evalCode
    (x := []) (y := List.ofFn x.val) (by simpa only [List.length_ofFn] using hcode)
    List.nil_prefix x.property

private theorem tseitinSatAssignmentEquiv_invFun_prop {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho : o < n + gates.length)
    (σ : {σ : Finset.range (n + gates.length) → Bool //
      (tseitinSatCNF [] n gates o).eval
        (fun w => if hw : w ∈ Finset.range (n + gates.length) then σ ⟨w, hw⟩ else false) =
          true}) :
    evalOutput (List.ofFn fun i : Fin n =>
      σ.val ⟨i.val, Finset.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))⟩)
      gates o = true := by
  rw [tseitinSat_list_ofFn_eq σ.val, evalOutput,
    ← eq_evalCode_of_eval_tseitinSatCNF hcode σ.property o ho]
  exact ((eval_tseitinSatCNF_eq_true_iff [] n gates o _).mp σ.property).1

private theorem tseitinSatAssignmentEquiv_left_inv {n : ℕ} {gates : List (Op × List ℕ)}
    (x : Fin n → Bool) :
    (fun i : Fin n => (evalCode interpretation false (List.ofFn x) gates).getD i.val false) =
      x := by
  funext i
  rw [getD_evalCode_of_lt _ _ _ _ (by simp [i.isLt]), List.getD_eq_getElem _ _ (by simp [i.isLt]),
    List.getElem_ofFn]

private theorem tseitinSatAssignmentEquiv_right_inv {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates)
    (σ : {σ : Finset.range (n + gates.length) → Bool //
      (tseitinSatCNF [] n gates o).eval
        (fun w => if hw : w ∈ Finset.range (n + gates.length) then σ ⟨w, hw⟩ else false) =
          true}) :
    (fun w : Finset.range (n + gates.length) =>
      (evalCode interpretation false (List.ofFn fun i : Fin n =>
        σ.val ⟨i.val, Finset.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))⟩)
        gates).getD w.val false) = σ.val := by
  funext w
  rw [tseitinSat_list_ofFn_eq σ.val,
    ← eq_evalCode_of_eval_tseitinSatCNF hcode σ.property w.val (Finset.mem_range.mp w.property),
    dite_eq_left w.property]

/-- Explicit assignment bijection between bit strings accepted by a single-output well-formed
gate list and satisfying assignments of `tseitinSatCNF [] n gates o` on
`Finset.range (n + gates.length)`. -/
def tseitinSatAssignmentEquiv {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho : o < n + gates.length) :
    {x : Fin n → Bool // evalOutput (List.ofFn x) gates o = true} ≃
      {σ : Finset.range (n + gates.length) → Bool //
        (tseitinSatCNF [] n gates o).eval
          (fun w => if hw : w ∈ Finset.range (n + gates.length) then σ ⟨w, hw⟩ else false) =
            true} where
  toFun x :=
    ⟨fun w => (evalCode interpretation false (List.ofFn x.val) gates).getD w.val false,
      tseitinSatAssignmentEquiv_toFun_prop hcode x⟩
  invFun σ :=
    ⟨fun i => σ.val
        ⟨i.val, Finset.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))⟩,
      tseitinSatAssignmentEquiv_invFun_prop hcode ho σ⟩
  left_inv x := Subtype.ext (tseitinSatAssignmentEquiv_left_inv x.val)
  right_inv σ := Subtype.ext (tseitinSatAssignmentEquiv_right_inv hcode σ)

/-- Every wire value of `tseitinSatAssignmentEquiv hcode ho x` is given by `evalCode`. -/
theorem tseitinSatAssignmentEquiv_apply {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho : o < n + gates.length)
    (x : {x : Fin n → Bool // evalOutput (List.ofFn x) gates o = true})
    (w : Finset.range (n + gates.length)) :
    (tseitinSatAssignmentEquiv hcode ho x).val w =
      (evalCode interpretation false (List.ofFn x.val) gates).getD w.val false := by
  rfl

/-- On input wires `i < n`, `tseitinSatAssignmentEquiv hcode ho x` agrees with `x`. -/
@[simp]
theorem tseitinSatAssignmentEquiv_apply_input {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho : o < n + gates.length)
    (x : {x : Fin n → Bool // evalOutput (List.ofFn x) gates o = true}) (i : Fin n) :
    (tseitinSatAssignmentEquiv hcode ho x).val
        ⟨i.val, Finset.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))⟩ =
      x.val i :=
  congrArg (fun f => f i) (tseitinSatAssignmentEquiv_left_inv x.val)

/-- The inverse map of `tseitinSatAssignmentEquiv` restricts `σ` to the `n` input wires. -/
@[simp]
theorem tseitinSatAssignmentEquiv_symm_apply {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho : o < n + gates.length)
    (σ : {σ : Finset.range (n + gates.length) → Bool //
      (tseitinSatCNF [] n gates o).eval
        (fun w => if hw : w ∈ Finset.range (n + gates.length) then σ ⟨w, hw⟩ else false) =
          true})
    (i : Fin n) :
    ((tseitinSatAssignmentEquiv hcode ho).symm σ).val i =
      σ.val ⟨i.val, Finset.mem_range.mpr (Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _))⟩ := by
  rfl

/-- **`tseitinSatCNF` preserves the exact number of accepting input bitstrings.** -/
theorem card_evalOutput_eq_modelCountOn_tseitinSatCNF {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho : o < n + gates.length) :
    (Finset.univ.filter fun x : Fin n → Bool => evalOutput (List.ofFn x) gates o = true).card =
      (tseitinSatCNF [] n gates o).modelCountOn (Finset.range (n + gates.length)) := by
  classical
  rw [CNF.modelCountOn, ← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight (by simp)).trans
    ((tseitinSatAssignmentEquiv hcode ho).trans (Equiv.subtypeEquivRight (by simp))))

/-- Every occurring variable of `tseitinSatCNF [] n gates o` is strictly below `n + gates.length`
when `gates` is well-formed (`IsCodeFrom signature n 0 gates`) and `o < n + gates.length`. -/
theorem vars_tseitinSatCNF_subset {n : ℕ} {gates : List (Op × List ℕ)} {o : ℕ}
    (hcode : Program.IsCodeFrom signature n 0 gates) (ho : o < n + gates.length)
    (hpos : 0 < n + gates.length) :
    (tseitinSatCNF [] n gates o).vars.toFinset ⊆ Finset.range (n + gates.length) := by
  intro v hv
  simp only [List.mem_toFinset, CNF.vars, List.mem_map, List.mem_flatten, tseitinSatCNF,
    List.mapIdx_nil, List.mem_append, tseitinCNF, List.mem_flatMap, List.mem_finRange, true_and,
    gateClauses, List.mem_ofFn, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with ⟨⟨_, _⟩, ⟨_, rfl | ⟨g, j, rfl⟩, hl⟩, rfl⟩
  · simp only [unitClause, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hl
    rcases hl with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact Finset.mem_range.mpr ho
  · have harg (idx : ℕ) : gates[g].2.getD idx 0 ∈ Finset.range (n + gates.length) := by
      rw [List.getD_eq_getElem?_getD]
      cases h : gates[g].2[idx]? with
      | none => exact Finset.mem_range.mpr hpos
      | some u =>
        exact Finset.mem_range.mpr
          (((hcode.getElem g g.isLt).2 u (List.mem_of_getElem? h)).trans (by omega))
    rcases mem_tseitinClause hl with rfl | rfl | rfl
    · exact Finset.mem_range.mpr (by omega)
    · exact harg 0
    · exact harg 1

/-! ### Sequential exact-one De Morgan gate list -/

/-- Intermediate state of `seqExactlyOneStep`, pairing the emitted De Morgan gates with the wires
recording whether at least one and at least two `true` inputs have been seen so far. -/
structure SeqExactlyOneStepResult where
  /-- Emitted De Morgan gates `(op, args)`. -/
  gates : List (Op × List ℕ)
  /-- Wire index holding `true` iff at least one `true` wire has been seen. -/
  seen1Wire : ℕ
  /-- Wire index holding `true` iff at least two `true` wires have been seen. -/
  seen2Wire : ℕ
  deriving Inhabited

/-- Single-output De Morgan circuit fragment pairing its gate list with its designated output
wire index. -/
structure ExactOneCircuitResult where
  /-- Emitted De Morgan gates `(op, args)`. -/
  gates : List (Op × List ℕ)
  /-- Designated output wire index. -/
  outWire : ℕ
  deriving Inhabited

/-- Recursive linear-size state transition tracking `seen1` and `seen2` across wire list `ws`.
Returns the emitted gates together with the updated `seen1Wire` and `seen2Wire`. -/
@[expose] def seqExactlyOneStep (nextWire seen1 seen2 : ℕ) : List ℕ → SeqExactlyOneStepResult
  | [] => ⟨[], seen1, seen2⟩
  | w :: ws =>
    let both := nextWire
    let nextSeen2 := nextWire + 1
    let nextSeen1 := nextWire + 2
    let rest := seqExactlyOneStep (nextWire + 3) nextSeen1 nextSeen2 ws
    ⟨[(.and, [seen1, w]), (.or, [seen2, both]), (.or, [seen1, w])] ++ rest.gates,
      rest.seen1Wire, rest.seen2Wire⟩

/-- Sequential exact-one circuit on input wires `ws`, starting at gate offset `base` on `n` total
input wires. Returns the gate list and its output wire. Uses `3 * ws.length + 3` gates. -/
@[expose] def seqExactlyOneClause (n base : ℕ) (ws : List ℕ) : ExactOneCircuitResult :=
  let zeroWire := n + base
  let step := seqExactlyOneStep (n + base + 1) zeroWire zeroWire ws
  let notWire := n + base + 1 + step.gates.length
  let outWire := notWire + 1
  { gates := [(.const false, [])] ++ step.gates ++
      [(.not, [step.seen2Wire]), (.and, [step.seen1Wire, notWire])],
    outWire := outWire }

@[simp]
theorem length_seqExactlyOneStep (nextWire seen1 seen2 : ℕ) (ws : List ℕ) :
    (seqExactlyOneStep nextWire seen1 seen2 ws).gates.length = 3 * ws.length := by
  induction ws generalizing nextWire seen1 seen2 with
  | nil => rfl
  | cons w ws ih => simp [seqExactlyOneStep, ih]; omega

@[simp]
theorem length_seqExactlyOneClause (n base : ℕ) (ws : List ℕ) :
    (seqExactlyOneClause n base ws).gates.length = 3 * ws.length + 3 := by
  simp [seqExactlyOneClause]

theorem outWire_seqExactlyOneClause (n base : ℕ) (ws : List ℕ) :
    (seqExactlyOneClause n base ws).outWire = n + base + 3 * ws.length + 2 := by
  simp [seqExactlyOneClause]; omega

private theorem isCodeFrom_seqExactlyOneStep (n : ℕ) :
    ∀ (ws : List ℕ) (k seen1 seen2 : ℕ),
      (∀ w ∈ ws, w < n + k) → seen1 < n + k → seen2 < n + k →
        Program.IsCodeFrom signature n k (seqExactlyOneStep (n + k) seen1 seen2 ws).gates ∧
        (seqExactlyOneStep (n + k) seen1 seen2 ws).seen1Wire <
          n + (k + (seqExactlyOneStep (n + k) seen1 seen2 ws).gates.length) ∧
        (seqExactlyOneStep (n + k) seen1 seen2 ws).seen2Wire <
          n + (k + (seqExactlyOneStep (n + k) seen1 seen2 ws).gates.length)
  | [], _, _, _, _, hs1, hs2 => ⟨trivial, hs1, hs2⟩
  | w :: ws, k, seen1, seen2, hws, hs1, hs2 => by
    have hrest := isCodeFrom_seqExactlyOneStep n ws (k + 3) (n + k + 2) (n + k + 1)
      (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); omega) (by omega) (by omega)
    have hw := hws w List.mem_cons_self
    dsimp only [seqExactlyOneStep]
    rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
      show n + k + 3 = n + (k + 3) by omega,
      Program.isCodeFrom_cons, Program.isCodeFrom_cons, Program.isCodeFrom_cons,
      show k + 1 + 1 + 1 = k + 3 by omega]
    refine ⟨⟨⟨rfl, fun _ hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          omega⟩,
      ⟨rfl, fun _ hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          omega⟩,
      ⟨rfl, fun _ hu => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          omega⟩,
      hrest.1⟩, ?_, ?_⟩ <;>
      · simp only [List.length_cons] at hrest ⊢
        omega

/-- `seqExactlyOneClause n base ws` is well-formed starting at gate `base` whenever all wires in
`ws` are `< n + base`. -/
theorem isCodeFrom_seqExactlyOneClause (n base : ℕ) {ws : List ℕ} (hws : ∀ w ∈ ws, w < n + base) :
    Program.IsCodeFrom signature n base (seqExactlyOneClause n base ws).gates := by
  have hstep := isCodeFrom_seqExactlyOneStep n ws (base + 1) (n + base) (n + base)
    (fun u hu => (hws u hu).trans (by omega)) (by omega) (by omega)
  dsimp only [seqExactlyOneClause]
  rw [List.append_assoc, List.singleton_append, Program.isCodeFrom_cons,
    show n + base + 1 = n + (base + 1) by omega, Program.isCodeFrom_append]
  refine ⟨⟨rfl, fun _ h => by simp at h⟩, hstep.1,
    ⟨rfl, fun i hi => by simp only [List.mem_singleton] at hi; have := hstep.2.2; omega⟩,
    ⟨rfl, fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      have := hstep.2.1
      omega⟩, trivial⟩

private theorem evalCode_seqExactlyOneStep (vals : List Bool) (ws : List ℕ)
    (seen1 seen2 count : ℕ)
    (hws : ∀ w ∈ ws, w < vals.length) (hs1_lt : seen1 < vals.length) (hs2_lt : seen2 < vals.length)
    (hs1 : vals.getD seen1 false = decide (0 < count))
    (hs2 : vals.getD seen2 false = decide (1 < count)) :
    let res := seqExactlyOneStep vals.length seen1 seen2 ws
    let full := evalCode interpretation false vals res.gates
    full.getD res.seen1Wire false = decide (0 < count + ws.countP fun w => vals.getD w false) ∧
      full.getD res.seen2Wire false =
        decide (1 < count + ws.countP fun w => vals.getD w false) ∧
      res.seen1Wire < full.length := by
  induction ws generalizing vals seen1 seen2 count with
  | nil => exact ⟨hs1, hs2, hs1_lt⟩
  | cons w ws ih =>
    have hw : w < vals.length := hws w List.mem_cons_self
    set b := vals.getD w false
    let vals' := vals ++ [decide (0 < count) && b,
      decide (1 < count) || (decide (0 < count) && b), decide (0 < count) || b]
    have hstep : evalCode interpretation false vals
        [(.and, [seen1, w]), (.or, [seen2, vals.length]), (.or, [seen1, w])] = vals' := by
      dsimp only [evalCode, evalCodeStep, List.foldl_cons, List.foldl_nil, interpretation,
        Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.elim_some]
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.getD_append _ _ _ _ hs1_lt, List.getD_append _ _ _ _ hs2_lt,
        List.getD_append _ _ _ _ hw, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self,
        List.getD_cons_zero, hs1, hs2, b, vals']
    have hv : (decide (1 < count) || (decide (0 < count) && b)) =
          decide (1 < count + if b then 1 else 0) ∧
        (decide (0 < count) || b) = decide (0 < count + if b then 1 else 0) := by
      cases b <;> rcases count with _ | _ | c <;> simp [Nat.add_assoc]
    have hih := ih vals' (vals.length + 2) (vals.length + 1) (count + if b then 1 else 0)
      (fun u hu => by have := hws u (List.mem_cons_of_mem _ hu); simp [vals']; omega)
      (by simp [vals']) (by simp [vals'])
      (by simp [vals', hv.2]) (by simp [vals', hv.1])
    have hadd : count + (w :: ws).countP (fun u => vals.getD u false) =
        count + (if b then 1 else 0) + ws.countP (fun u => vals'.getD u false) := by
      have hcnt : ws.countP (fun u => vals'.getD u false) =
          ws.countP (fun u => vals.getD u false) :=
        List.countP_congr fun u hu => by
          rw [List.getD_append _ _ _ _ (hws u (List.mem_cons_of_mem _ hu))]
      rw [hcnt, List.countP_cons]
      split_ifs <;> omega
    dsimp only [seqExactlyOneStep]
    rw [evalCode_append, hstep, show vals.length + 3 = vals'.length by simp [vals']]
    simpa only [hadd] using hih

/-- **Evaluation correctness of `seqExactlyOneClause`**: after appending `seqExactlyOneClause`, its
output wire holds `true` iff precisely one wire in `ws` holds `true`. -/
theorem evalCode_seqExactlyOneClause (x : List Bool) (prefixGates : List (Op × List ℕ))
    (ws : List ℕ) (hws : ∀ w ∈ ws, w < x.length + prefixGates.length) :
    let clause := seqExactlyOneClause x.length prefixGates.length ws
    let vals := evalCode interpretation false x (prefixGates ++ clause.gates)
    vals.getD clause.outWire false =
      decide (ws.countP (fun w => (evalCode interpretation false x prefixGates).getD w false) =
        1) := by
  set vals0 := evalCode interpretation false x prefixGates
  have hlen0 : vals0.length = x.length + prefixGates.length := length_evalCode ..
  let vals1 := vals0 ++ [false]
  have hlen1 : vals1.length = vals0.length + 1 := by simp [vals1]
  set step := seqExactlyOneStep vals1.length vals0.length vals0.length ws
  set vals2 := evalCode interpretation false vals1 step.gates
  have hlen2 : vals2.length = vals1.length + step.gates.length := length_evalCode ..
  have hstep :
      vals2.getD step.seen1Wire false = decide (0 < 0 + ws.countP fun w => vals1.getD w false) ∧
      vals2.getD step.seen2Wire false = decide (1 < 0 + ws.countP fun w => vals1.getD w false) ∧
      step.seen1Wire < vals2.length :=
    evalCode_seqExactlyOneStep vals1 ws vals0.length vals0.length 0
      (fun w hw => by have := hws w hw; omega) (by omega) (by omega)
      (by simp [vals1]) (by simp [vals1])
  dsimp only [seqExactlyOneClause]
  rw [evalCode_append, evalCode_append, evalCode_append, ← hlen0, ← hlen1]
  change (evalCode interpretation false vals2
    [(.not, [step.seen2Wire]), (.and, [step.seen1Wire, vals1.length + step.gates.length])]).getD
    (vals1.length + step.gates.length + 1) false = _
  dsimp only [evalCode, evalCodeStep, List.foldl_cons, List.foldl_nil, interpretation,
    Fin.isValue, Fin.val_zero, Fin.val_one, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.elim_some]
  simp only [← hlen2, List.getD_append _ _ _ _ hstep.2.2,
    List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
    List.append_assoc, List.singleton_append,
    List.getD_append_right _ _ _ _ (by omega : vals2.length ≤ vals2.length + 1),
    Nat.add_sub_cancel_left, List.getD_cons_succ, hstep.1, hstep.2.1, Nat.zero_add]
  have hcnt : ws.countP (fun w => vals1.getD w false) = ws.countP (fun w => vals0.getD w false) :=
    List.countP_congr fun w hw => by rw [List.getD_append _ _ _ _ (by have := hws w hw; omega)]
  rw [hcnt]
  rcases ws.countP (fun w => vals0.getD w false) with _ | _ | _ <;> rfl

/-- Fold a list of wire lists into a conjunction of sequential exact-one De Morgan gadgets.
Returns the gate list and its output wire. Uses `4 * wss.length + 3 * (wss.map List.length).sum`
extra gates. -/
@[expose] def seqExactlyOneFold (n base acc : ℕ) : List (List ℕ) → ExactOneCircuitResult
  | [] => ⟨[], acc⟩
  | ws :: wss =>
    let cl := seqExactlyOneClause n base ws
    let nextAcc := n + base + cl.gates.length
    let rest := seqExactlyOneFold n (base + cl.gates.length + 1) nextAcc wss
    ⟨cl.gates ++ [(.and, [acc, cl.outWire])] ++ rest.gates, rest.outWire⟩

/-- **Linear-size sequential exact-one De Morgan circuit** checking that every list `ws ∈ wss`
has precisely one `true` input wire among `0, …, n - 1`. Uses at most
`1 + 4 * wss.length + 3 * (wss.map List.length).sum` gates. -/
@[expose] def seqExactlyOneAll (n : ℕ) (wss : List (List ℕ)) : ExactOneCircuitResult :=
  let fold := seqExactlyOneFold n 1 n wss
  ⟨(.const true, []) :: fold.gates, fold.outWire⟩

@[simp]
theorem length_seqExactlyOneFold (n base acc : ℕ) (wss : List (List ℕ)) :
    (seqExactlyOneFold n base acc wss).gates.length =
      4 * wss.length + 3 * (wss.map List.length).sum := by
  induction wss generalizing base acc with
  | nil => simp [seqExactlyOneFold]
  | cons ws wss ih => simp [seqExactlyOneFold, ih]; omega

@[simp]
theorem length_seqExactlyOneAll (n : ℕ) (wss : List (List ℕ)) :
    (seqExactlyOneAll n wss).gates.length =
      1 + 4 * wss.length + 3 * (wss.map List.length).sum := by
  simp [seqExactlyOneAll]; omega

private theorem isCodeFrom_seqExactlyOneFold (n : ℕ) :
    ∀ (wss : List (List ℕ)) (base acc : ℕ),
      (∀ ws ∈ wss, ∀ w ∈ ws, w < n + base) → acc < n + base →
        Program.IsCodeFrom signature n base (seqExactlyOneFold n base acc wss).gates ∧
        (seqExactlyOneFold n base acc wss).outWire <
          n + (base + (seqExactlyOneFold n base acc wss).gates.length)
  | [], _, acc, _, hacc => ⟨trivial, hacc⟩
  | ws :: wss, base, acc, hwss, hacc => by
    have hcl := isCodeFrom_seqExactlyOneClause n base (hwss ws List.mem_cons_self)
    have hout := outWire_seqExactlyOneClause n base ws
    have hrest := isCodeFrom_seqExactlyOneFold n wss
      (base + (seqExactlyOneClause n base ws).gates.length + 1)
      (n + base + (seqExactlyOneClause n base ws).gates.length)
      (fun ws' hws' w hw => (hwss ws' (List.mem_cons_of_mem _ hws') w hw).trans (by omega))
      (by omega)
    dsimp only [seqExactlyOneFold]
    rw [List.append_assoc, List.singleton_append, Program.isCodeFrom_append,
      Program.isCodeFrom_cons]
    refine ⟨⟨hcl, ⟨rfl, fun i hi => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, length_seqExactlyOneClause] at hi hout ⊢
      omega⟩, hrest.1⟩, ?_⟩
    have := hrest.2
    simp only [List.length_append, List.length_cons]
    omega

/-- `seqExactlyOneAll n wss` is a well-formed De Morgan gate list on `n` inputs whenever every
wire in every list of `wss` is `< n`. -/
theorem isCodeFrom_seqExactlyOneAll (n : ℕ) {wss : List (List ℕ)}
    (hwss : ∀ ws ∈ wss, ∀ w ∈ ws, w < n) :
    Program.IsCodeFrom signature n 0 (seqExactlyOneAll n wss).gates :=
  ⟨⟨rfl, fun _ h => by simp at h⟩,
    (isCodeFrom_seqExactlyOneFold n wss 1 n
      (fun ws hws w hw => (hwss ws hws w hw).trans (by omega)) (by omega)).1⟩

/-- The output wire of `seqExactlyOneAll n wss` lies strictly below `n + gates.length`. -/
theorem outWire_seqExactlyOneAll_lt (n : ℕ) {wss : List (List ℕ)}
    (hwss : ∀ ws ∈ wss, ∀ w ∈ ws, w < n) :
    (seqExactlyOneAll n wss).outWire < n + (seqExactlyOneAll n wss).gates.length := by
  have := (isCodeFrom_seqExactlyOneFold n wss 1 n
    (fun ws hws w hw => (hwss ws hws w hw).trans (by omega)) (by omega)).2
  simp only [seqExactlyOneAll, List.length_cons]
  omega

private theorem evalCode_seqExactlyOneFold (vals : List Bool) (n base acc : ℕ)
    (wss : List (List ℕ)) (hlen : vals.length = n + base)
    (hwss : ∀ ws ∈ wss, ∀ w ∈ ws, w < vals.length) (hacc : acc < vals.length) :
    let fold := seqExactlyOneFold n base acc wss
    let full := evalCode interpretation false vals fold.gates
    full.getD fold.outWire false =
      (vals.getD acc false &&
        wss.all fun ws => decide (ws.countP (fun w => vals.getD w false) = 1)) := by
  induction wss generalizing vals base acc with
  | nil => exact (Bool.and_true _).symm
  | cons ws wss ih =>
    let cl := seqExactlyOneClause n base ws
    let vals1 := evalCode interpretation false vals cl.gates
    let vals2 := vals1 ++ [vals1.getD acc false && vals1.getD cl.outWire false]
    have hcl : vals1.getD cl.outWire false =
        decide (ws.countP (fun w => vals.getD w false) = 1) := by
      have h := evalCode_seqExactlyOneClause vals [] ws (by simpa using hwss ws List.mem_cons_self)
      dsimp only at h
      rw [List.nil_append, List.length_nil, show seqExactlyOneClause vals.length 0 ws = cl by
        simp [cl, seqExactlyOneClause, hlen]] at h
      exact h
    have hlen1 : vals1.length = n + base + cl.gates.length := by simp [vals1, hlen, Nat.add_assoc]
    have hih := ih vals2 (base + cl.gates.length + 1) (n + base + cl.gates.length)
      (by simp [vals2, hlen1]; omega)
      (fun ws' hws' w hw => by
        have := hwss ws' (List.mem_cons_of_mem _ hws') w hw
        simp [vals2, vals1]; omega)
      (by simp [vals2, hlen1])
    dsimp only [seqExactlyOneFold]
    rw [evalCode_append, evalCode_append,
      show evalCode interpretation false vals1 [(.and, [acc, cl.outWire])] = vals2 from rfl, hih,
      ← hlen1, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
      getD_evalCode_of_lt _ _ _ _ hacc, hcl, List.all_cons, Bool.and_assoc]
    congr 2
    rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
    exact forall₂_congr fun ws' hws' => by
      rw [List.countP_congr fun w hw => by
        have hu := hwss ws' (List.mem_cons_of_mem _ hws') w hw
        rw [List.getD_append _ _ _ _ (by simp [vals1]; omega), getD_evalCode_of_lt _ _ _ _ hu]]

/-- **Evaluation correctness of `seqExactlyOneAll`**: `evalOutput x gates out` holds iff every
list `ws ∈ wss` contains precisely one wire where `x` evaluates to `true`. -/
theorem evalOutput_seqExactlyOneAll (x : List Bool) {wss : List (List ℕ)}
    (hwss : ∀ ws ∈ wss, ∀ w ∈ ws, w < x.length) :
    let res := seqExactlyOneAll x.length wss
    evalOutput x res.gates res.outWire =
      wss.all fun ws => decide (ws.countP (fun w => x.getD w false) = 1) := by
  have hfold := evalCode_seqExactlyOneFold (x ++ [true]) x.length 1 x.length wss (by simp)
    (fun ws hws w hw => by have := hwss ws hws w hw; simp; omega) (by simp)
  dsimp only [evalOutput, seqExactlyOneAll]
  change (evalCode interpretation false (x ++ [true])
    (seqExactlyOneFold x.length 1 x.length wss).gates).getD
      (seqExactlyOneFold x.length 1 x.length wss).outWire false = _
  rw [hfold, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero,
    Bool.true_and, Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact forall₂_congr fun ws hws => by
    rw [List.countP_congr fun w hw => by rw [List.getD_append _ _ _ _ (hwss ws hws w hw)]]

end Cslib.Circuits.Boolean
