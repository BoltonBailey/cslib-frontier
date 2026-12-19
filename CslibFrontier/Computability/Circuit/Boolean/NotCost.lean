/-
Copyright (c) 2026 Michael Amir, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.BinaryCost
public import CslibFrontier.Computability.Circuit.Boolean.NonconstantCost

/-!
# Counting and indexing the negation gates of De Morgan circuits

`Boolean.notCost` charges one for each unary `NOT` gate and zero for binary `AND`/`OR` gates and
constants, complementing `Boolean.binaryCost` and `Boolean.nonconstantCost`.

In addition to scalar negation counts (`Program.notCount`, `Circuit.notCount`), this module
exposes the strictly increasing topological enumeration of negation gates in a De Morgan program
(`Program.notList`, `Program.notGate`) and line-evaluation normal forms (`Program.eval_of_lines_*`).

## Main definitions

* `Cslib.Circuits.Boolean.notCost`: one for `NOT`, zero for `AND`, `OR`, and constants.
* `Cslib.Circuits.Program.notCount`: number of `.not` gates in a De Morgan Boolean program.
* `Cslib.Circuits.Program.notList`, `Cslib.Circuits.Program.notGate`: strictly increasing
  topological enumeration of the `.not` gate indices of a De Morgan program.
* `Cslib.Circuits.Circuit.notCount`: number of `.not` gates in a De Morgan Boolean circuit.

## Main results

* `Cslib.Circuits.Boolean.binaryCost_add_notCost`: `binaryCost op + notCost op =
  nonconstantCost op`.
* `Cslib.Circuits.Program.cost_notCost_le`: the negation count is at most the gate count.
* `Cslib.Circuits.Program.cost_binaryCost_add_notCost`: binary gates plus negation gates equal
  nonconstant gates.
* `Cslib.Circuits.Program.cost_notCost_le_cost_nonconstantCost`,
  `Cslib.Circuits.Program.cost_notCost_eq_zero_of_cost_binaryCost_eq`,
  `Cslib.Circuits.Circuit.notCount_le_size`,
  `Cslib.Circuits.Circuit.notCount_le_cost_nonconstantCost`: size, nonconstant-cost, and
  pure-binary bounds for negation counts.
* `Cslib.Circuits.Program.length_notList`, `Cslib.Circuits.Program.mem_notList_iff`,
  `Cslib.Circuits.Program.notList_pairwise_lt`, `Cslib.Circuits.Program.notGate_strictMono`,
  `Cslib.Circuits.Program.op_lines_notGate`, `Cslib.Circuits.Program.exists_notGate_of_op_eq_not`:
  specification of the topological negation-gate enumeration.
* `Cslib.Circuits.Program.eval_of_lines_const`, `Cslib.Circuits.Program.eval_of_lines_not`,
  `Cslib.Circuits.Program.eval_of_lines_and`, `Cslib.Circuits.Program.eval_of_lines_or`:
  gate evaluation equations from widened `Program.lines` entries.
-/

public section

namespace Cslib.Circuits

namespace Boolean

/-- Charge one for `NOT` and zero for `AND`, `OR`, and constants. -/
@[expose] def notCost : Op → ℕ
  | .not => 1
  | .const _ | .and | .or => 0

/-- Negation gates have `notCost` equal to `1`. -/
@[simp, scoped grind =] theorem notCost_not : notCost .not = 1 := rfl

/-- Conjunction gates have `notCost` equal to `0`. -/
@[simp, scoped grind =] theorem notCost_and : notCost .and = 0 := rfl

/-- Disjunction gates have `notCost` equal to `0`. -/
@[simp, scoped grind =] theorem notCost_or : notCost .or = 0 := rfl

/-- Constant gates have `notCost` equal to `0`. -/
@[simp, scoped grind =] theorem notCost_const (b : Bool) : notCost (.const b) = 0 := rfl

/-- Every De Morgan operation has `notCost` at most `1`. -/
theorem notCost_le_one (op : Op) : notCost op ≤ 1 := by
  cases op <;> simp

scoped grind_pattern notCost_le_one => notCost op

/-- Binary gates and negation gates partition the nonconstant De Morgan operations. -/
theorem binaryCost_add_notCost (op : Op) : binaryCost op + notCost op = nonconstantCost op := by
  cases op <;> rfl

end Boolean

/-- The negation count of a De Morgan program is at most its gate count. -/
theorem Program.cost_notCost_le {n g : ℕ} (p : Program Boolean.signature n g) :
    p.cost Boolean.notCost ≤ g := by
  simpa only [Program.cost_const, one_mul] using p.cost_mono Boolean.notCost_le_one

/-- Binary gates plus negation gates equal the nonconstant gates of a De Morgan program. -/
theorem Program.cost_binaryCost_add_notCost {n g : ℕ} (p : Program Boolean.signature n g) :
    p.cost Boolean.binaryCost + p.cost Boolean.notCost = p.cost Boolean.nonconstantCost := by
  induction p with
  | empty => simp only [Program.cost_empty, Nat.add_zero]
  | gate p line ih =>
    simp only [Program.cost_gate]
    have h := Boolean.binaryCost_add_notCost line.op
    omega

/-- The negation count of a De Morgan program is at most its nonconstant gate count. -/
theorem Program.cost_notCost_le_cost_nonconstantCost {n g : ℕ}
    (p : Program Boolean.signature n g) :
    p.cost Boolean.notCost ≤ p.cost Boolean.nonconstantCost := by
  have h := p.cost_binaryCost_add_notCost
  omega

/-- Every pure-binary De Morgan program (`p.cost Boolean.binaryCost = g`) has zero negation
gates. -/
theorem Program.cost_notCost_eq_zero_of_cost_binaryCost_eq {n g : ℕ}
    {p : Program Boolean.signature n g} (hp : p.cost Boolean.binaryCost = g) :
    p.cost Boolean.notCost = 0 := by
  have h1 := p.cost_binaryCost_add_notCost
  have h2 := Program.cost_nonconstantCost_le p
  omega

/-- Number of `.not` gates in a De Morgan Boolean program. -/
@[expose] def Program.notCount {n g : ℕ} (p : Program Boolean.signature n g) : ℕ :=
  p.cost Boolean.notCost

/-- The empty De Morgan program has zero negation gates. -/
@[simp, scoped grind =] theorem Program.notCount_empty {n : ℕ} :
    (Program.empty : Program Boolean.signature n 0).notCount = 0 := rfl

/-- Appending a gate adds `Boolean.notCost line.op` to `Program.notCount`. -/
@[simp, scoped grind =] theorem Program.notCount_gate {n g : ℕ}
    (p : Program Boolean.signature n g) (line : Line Boolean.signature n g) :
    (p.gate line).notCount = p.notCount + Boolean.notCost line.op := rfl

/-- The negation count of a De Morgan program is at most its gate count. -/
theorem Program.notCount_le {n g : ℕ} (p : Program Boolean.signature n g) : p.notCount ≤ g :=
  p.cost_notCost_le

scoped grind_pattern Program.notCount_le => p.notCount

/-- Number of `.not` gates in a De Morgan Boolean circuit. -/
@[expose] def Circuit.notCount {n m : ℕ} (c : Circuit Boolean.signature n m) : ℕ :=
  c.program.notCount

/-- The negation count of `Circuit.mk p outputs` is `p.notCount`. -/
@[simp, scoped grind =] theorem Circuit.notCount_mk {n g m : ℕ}
    (p : Program Boolean.signature n g) (outputs : Fin m → Wire n g) :
    (Circuit.mk p outputs).notCount = p.notCount := rfl

/-- The number of `.not` gates in a De Morgan circuit is at most its gate size. -/
theorem Circuit.notCount_le_size {n m : ℕ} (c : Circuit Boolean.signature n m) :
    c.notCount ≤ c.size :=
  c.program.notCount_le

scoped grind_pattern Circuit.notCount_le_size => c.notCount

/-- The number of `.not` gates in a De Morgan circuit is at most its nonconstant gate count. -/
theorem Circuit.notCount_le_cost_nonconstantCost {n m : ℕ} (c : Circuit Boolean.signature n m) :
    c.notCount ≤ c.program.cost Boolean.nonconstantCost :=
  Program.cost_notCost_le_cost_nonconstantCost c.program

/-! ### De Morgan line evaluation -/

/-- Evaluating a constant gate in a De Morgan program returns its constant value. -/
theorem Program.eval_of_lines_const {n g : ℕ} (p : Program Boolean.signature n g)
    {u : Fin g} {c : Bool} (h : (p.lines u).op = .const c) (x : Fin n → Bool) :
    p.eval Boolean.interpretation x u = c := by
  rw [← p.lines_eval, Line.eval]
  rcases hl : p.lines u with ⟨op, ws⟩
  rw [hl] at h
  cases h
  rfl

/-- Evaluating a `.not` gate in a De Morgan program negates its argument wire's trace value. -/
theorem Program.eval_of_lines_not {n g : ℕ} (p : Program Boolean.signature n g)
    {u : Fin g} {ws : Fin 1 → Wire n g} (h : p.lines u = ⟨.not, ws⟩) (x : Fin n → Bool) :
    p.eval Boolean.interpretation x u = !p.trace Boolean.interpretation x (ws 0) := by
  rw [← p.lines_eval, h]
  rfl

/-- Evaluating an `.and` gate in a De Morgan program conjoins its two argument wires' traces. -/
theorem Program.eval_of_lines_and {n g : ℕ} (p : Program Boolean.signature n g)
    {u : Fin g} {ws : Fin 2 → Wire n g} (h : p.lines u = ⟨.and, ws⟩) (x : Fin n → Bool) :
    p.eval Boolean.interpretation x u =
      (p.trace Boolean.interpretation x (ws 0) && p.trace Boolean.interpretation x (ws 1)) := by
  rw [← p.lines_eval, h]
  rfl

/-- Evaluating an `.or` gate in a De Morgan program disjoins its two argument wires' traces. -/
theorem Program.eval_of_lines_or {n g : ℕ} (p : Program Boolean.signature n g)
    {u : Fin g} {ws : Fin 2 → Wire n g} (h : p.lines u = ⟨.or, ws⟩) (x : Fin n → Bool) :
    p.eval Boolean.interpretation x u =
      (p.trace Boolean.interpretation x (ws 0) || p.trace Boolean.interpretation x (ws 1)) := by
  rw [← p.lines_eval, h]
  rfl

/-! ### Topological enumeration of negation gates -/

/-- Strictly increasing topological list of `.not`-gate indices in a De Morgan program. -/
@[expose] def Program.notList {n : ℕ} : {g : ℕ} → Program Boolean.signature n g → List (Fin g)
  | _, .empty => []
  | _, .gate p line =>
    let prev := p.notList.map Fin.castSucc
    match line.op with
    | .not => prev ++ [Fin.last _]
    | _ => prev

/-- The empty De Morgan program has an empty list of negation gates. -/
@[simp, scoped grind =] theorem Program.notList_empty {n : ℕ} :
    (Program.empty : Program Boolean.signature n 0).notList = [] := rfl

/-- The number of listed negation gates equals `Program.notCount`. -/
@[simp, scoped grind =] theorem Program.length_notList {n g : ℕ}
    (p : Program Boolean.signature n g) : p.notList.length = p.notCount := by
  induction p with
  | empty => rfl
  | gate p line ih =>
    cases h : line.op <;> simp [Program.notList, h, ih]

/-- `Program.notList` is strictly increasing by gate index. -/
theorem Program.notList_pairwise_lt {n g : ℕ} (p : Program Boolean.signature n g) :
    p.notList.Pairwise (fun a b => a.val < b.val) := by
  induction p with
  | empty => exact List.Pairwise.nil
  | @gate g p line ih =>
    have hprev : (p.notList.map Fin.castSucc).Pairwise (fun a b => a.val < b.val) :=
      List.pairwise_map.mpr ih
    cases h : line.op
    · simpa [Program.notList, h] using hprev
    · simp only [Program.notList, h, List.pairwise_append, List.pairwise_singleton, List.mem_map,
        List.mem_singleton, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        forall_eq, Fin.val_castSucc, Fin.val_last]
      exact ⟨hprev, trivial, fun a _ => a.isLt⟩
    · simpa [Program.notList, h] using hprev
    · simpa [Program.notList, h] using hprev

/-- Gate `k` appears in `p.notList` if and only if line `k` is a `.not` gate. -/
@[simp, scoped grind =] theorem Program.mem_notList_iff {n g : ℕ}
    (p : Program Boolean.signature n g) (k : Fin g) :
    k ∈ p.notList ↔ (p.lines k).op = .not := by
  induction p with
  | empty => exact Fin.elim0 k
  | @gate g p line ih =>
    refine Fin.lastCases ?_ (fun k' => ?_) k
    · cases h : line.op <;>
        simp [Program.notList, h, Fin.castSucc_ne_last]
    · cases h : line.op <;>
        simp [Program.notList, h, ih k', Fin.castSucc_ne_last]

/-- Gate index of the `i`-th negation gate of `p` in topological order. -/
@[expose] def Program.notGate {n g : ℕ} (p : Program Boolean.signature n g)
    (i : Fin p.notCount) : Fin g :=
  p.notList[i.val]'(by rw [p.length_notList]; exact i.isLt)

/-- `Program.notGate` is strictly increasing in its index. -/
theorem Program.notGate_strictMono {n g : ℕ} (p : Program Boolean.signature n g)
    {i j : Fin p.notCount} (hij : i.val < j.val) :
    (p.notGate i).val < (p.notGate j).val :=
  (List.pairwise_iff_getElem.mp p.notList_pairwise_lt) i.val j.val
    (by rw [p.length_notList]; exact i.isLt) (by rw [p.length_notList]; exact j.isLt) hij

/-- Every gate returned by `Program.notGate` has operation `.not`. -/
@[simp, scoped grind =] theorem Program.op_lines_notGate {n g : ℕ}
    (p : Program Boolean.signature n g) (i : Fin p.notCount) :
    (p.lines (p.notGate i)).op = .not :=
  (p.mem_notList_iff (p.notGate i)).mp (List.getElem_mem _)

/-- Every `.not` gate index in `p` occurs in the `Program.notGate` enumeration. -/
theorem Program.exists_notGate_of_op_eq_not {n g : ℕ} (p : Program Boolean.signature n g)
    {k : Fin g} (hk : (p.lines k).op = .not) : ∃ i : Fin p.notCount, p.notGate i = k := by
  obtain ⟨idx, hlt, hget⟩ := List.mem_iff_getElem.mp ((p.mem_notList_iff k).mpr hk)
  exact ⟨⟨idx, p.length_notList ▸ hlt⟩, hget⟩

end Cslib.Circuits
