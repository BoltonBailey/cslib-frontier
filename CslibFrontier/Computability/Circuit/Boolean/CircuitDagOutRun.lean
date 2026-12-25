/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevConsumer
import CslibFrontier.Foundations.Data.List.FoldMax
import CslibFrontier.Foundations.Logic.Function.Iterate

/-!
# A step-by-step machine for output descent in a circuit DAG

`Dag.outDesc` finds the wire of an output of a `Dag` node by recursion on the nodes. Each
level renames the wire returned by a child into its parent's numbering. `outRunStep` performs
the same descent one step at a time. The renamings still to be applied are kept on an explicit
stack of `OutCont` frames. A state is a call `.call fuel i o ks` (find output `o` of node `i`
with node fuel `fuel`, then pass the answer to the frames `ks`), a return `.ret val ks`, or
`.fail`. Every wire that enters a call or a return is checked against a cap, so the size of
each state stays bounded.

The step budget `dagOutSteps D i` follows the structure of node `i`. At a balanced node with
`k` members the budget pays for the interval descent: at most `dagBalFuel k` operator lookups,
each followed by its frame. The cap `dagWireCap D K` lies above every wire of every node of a
`Dag` with a valid cache `K` and bounded wires.

## Main definitions

* `OutCont`, `OutState`: the frames and states of the machine.
* `outRunStep`, `outRun`: one step and a run of a given length.
* `outDescBounded`: output descent by the machine, with a step budget.
* `dagBalOutBounded`: an output of the balanced code of an interval of members of a balanced
  node, by the machine, with a step budget.
* `dagOutSteps`: the step budget of a node.
* `dagWireCap`: a cap above every wire, from the node input counts and the cache.

## Main results

The results assume a `Dag` whose children precede their parents, with bounded wires and a valid
cache `K`, and a cap `wireCap` at least `dagWireCap D K`.

* `outRun_eval`: a call on output `o ≤ wireCap` of a node `i` below the fuel returns the answer of
  `Dag.outDesc` within `dagOutSteps D i` steps.
* `outRun_bal_eval`: on an interval of at least two members of a balanced node whose operator is
  below the fuel, the frame that renames an operator wire returns the renamed wire, within a
  budget per halving.
* `outDescBounded_eq`: for a node `i` below the fuel and a budget of at least `dagOutSteps D i`
  steps, `outDescBounded` returns `Dag.outDesc`.
* `dagBalOutBounded_eq`: for a balanced node whose operator is below the fuel, an interval within
  its `k` members, an interval fuel at most `dagBalFuel k` that covers the interval, and a budget
  of at least the node's `dagOutSteps`, `dagBalOutBounded` returns `dagBalOut`.

Without any of these assumptions, `outDescBounded_le` bounds every wire that `outDescBounded`
returns by the cap of its run.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit

section Budget

variable {W S F : Type*}

/-- One more than the sum of the largest node input count, the largest cached gate count and the
largest cached output count. With a valid cache it exceeds every wire of every node of a `Dag`
with bounded wires. -/
def dagWireCap (D : Dag W S F) (K : DagCache) : ℕ :=
  (D.nodes.map DagNode.inputs).foldl max 0 + K.sizes.foldl max 0 + K.outputs.foldl max 0 + 1

/-- The input count plus the cached gate count of any node is below the wire cap. -/
theorem dagWireCap_inputs_add_size_lt {D : Dag W S F} {K : DagCache} {j : ℕ} :
    D.inputs j + K.size j < dagWireCap D K := by
  have hin : D.inputs j ≤ (D.nodes.map DagNode.inputs).foldl max 0 := by
    rw [Dag.inputs, ← List.getElem?_map, ← List.getD_eq_getElem?_getD]
    exact ForMathlib.List.getD_le_foldl_max _ _ _
  have hsize := ForMathlib.List.getD_le_foldl_max K.sizes j 0
  unfold dagWireCap DagCache.size
  omega

/-- The cached output count of any node is at most the largest cached output count. -/
theorem outputCount_le_foldl_max (K : DagCache) (j : ℕ) :
    K.outputCount j ≤ K.outputs.foldl max 0 :=
  ForMathlib.List.getD_le_foldl_max K.outputs j 0

/-- The cached output count of any node is below the wire cap. -/
theorem dagWireCap_outputCount_lt {D : Dag W S F} {K : DagCache} {j : ℕ} :
    K.outputCount j < dagWireCap D K := by
  have := outputCount_le_foldl_max K j
  unfold dagWireCap
  omega

/-- The step budget of a node, from the budgets `get j` of its children. -/
def dagOutStepsStep (x : DagNode W S F) (get : ℕ → ℕ) : ℕ :=
  match x with
  | .leaf .. | .gen .. | .wire .. | .subst .. | .pi .. | .propagate .. => 1
  | .append _ c d => max (get c) (get d) + 2
  | .parallel _ _ a b => max (get a) (get b) + 2
  | .replicate _ _ c => get c + 2
  | .comp _ d c => get d + get c + 2
  | .balanced _ op unit k _ =>
    if k = 0 then get unit + 1
    else if k ≤ 1 then 1
    else dagBalFuel k * (get op + 3) + 2

/-- The step budget of a call on node `i`. `outRun_eval` shows that it suffices when the children
of each node precede it, the wires are bounded and the cache is valid. -/
def dagOutSteps (D : Dag W S F) : ℕ → ℕ :=
  D.fold dagOutStepsStep 1

/-- In a `Dag` whose children precede their parents, the budget of a node is computed from the
budgets of its children. -/
theorem dagOutSteps_of_getElem? {D : Dag W S F} (hD : D.ChildrenEarlier) {i : ℕ}
    {x : DagNode W S F} (hx : D.nodes[i]? = some x) :
    dagOutSteps D i = dagOutStepsStep x (dagOutSteps D) :=
  D.fold_of_getElem? _ _ hx (fun _ => hD.lt hx) fun _ _ h => by
    cases x <;> simp_all [dagOutStepsStep, DagNode.children]

end Budget

/-! ### The machine -/

/-- Frames of the output-descent machine. Each renames a wire returned by a child into the
numbering of its parent. -/
inductive OutCont
  /-- Shift a wire of the second part of an append on `n` inputs past the first part's `off`
  gates. -/
  | shift (n off : ℕ)
  /-- Rename a wire of copy `q` of `k` copies of a node with `sc` gates on `n` inputs. -/
  | rep (n sc k q : ℕ)
  /-- Rename a wire of the first node of a parallel pair on `n` and `p` inputs. -/
  | parL (n p : ℕ)
  /-- Rename a wire of the second node of a parallel pair on `n` and `p` inputs, after a first
  node with `sa` gates. -/
  | parR (n p sa : ℕ)
  /-- Rename a wire of the later part of a composition on `n` inputs whose earlier part is node
  `c`, with `sc` gates and `mc` outputs. An input of the later part is an output of `c`, which is
  looked up with node fuel `fuel`. -/
  | compC (fuel c n sc mc : ℕ)
  /-- Rename an operator wire at the join of members `[lo, lo + len)` of balanced node
  `balNode`, with node fuel `fuel` and interval fuel `bf`. -/
  | bal (fuel balNode bf lo len : ℕ)

/-- States of the output-descent machine. -/
inductive OutState
  /-- Find output `o` of node `i` with node fuel `fuel`, then pass it to the frames `ks`. -/
  | call (fuel i o : ℕ) (ks : List OutCont)
  /-- Pass the answer `val` to the frames `ks`. A missing output is `none`. -/
  | ret (val : Option ℕ) (ks : List OutCont)
  /-- A wire exceeded the cap, or a balanced frame does not name a balanced node. -/
  | fail

/-- Pass wire `w` to the frames `ks`, or fail if `w` exceeds the cap. -/
def outRetWire (wireCap w : ℕ) (ks : List OutCont) : OutState :=
  if w ≤ wireCap then .ret (some w) ks else .fail

/-- Pass an optional wire to the frames `ks`. A missing wire clears the frames, and a wire is
checked against the cap. -/
def outRetOpt (wireCap : ℕ) (val : Option ℕ) (ks : List OutCont) : OutState :=
  match val with
  | none => .ret none []
  | some w => outRetWire wireCap w ks

variable {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F] [DagCodeFamilySums F]

/-- One step of the output-descent machine on `D` with cached counts `K`. A call on a node either
reads the answer at the node or calls a child after pushing the frames that rename the child's
wire. A returned wire is passed to the top frame. A missing output clears the stack, and a wire
above `wireCap` fails. -/
def outRunStep (D : Dag W S F) (K : DagCache) (wireCap : ℕ) : OutState → OutState
  | .fail => .fail
  | .ret none _ => .ret none []
  | .ret (some w) [] => .ret (some w) []
  | .ret (some w) (k :: ks) =>
    match k with
    | .shift n off => outRetWire wireCap (shiftCodeWire n off w) ks
    | .rep n sc k' q => outRetWire wireCap (replicateWire n sc k' q w) ks
    | .parL n p => outRetWire wireCap (shiftCodeWire n p w) ks
    | .parR n p sa => outRetWire wireCap (shiftCodeWire (n + p) sa (shiftCodeWire 0 n w)) ks
    | .compC f c n sc mc =>
      if w < mc then
        if w ≤ wireCap then .call f c w ks else .fail
      else outRetWire wireCap (n + sc + (w - mc)) ks
    | .bal f balNode bf lo len =>
      match D.nodes[balNode]? with
      | some (.balanced n op _ _ fam) =>
        let sop := K.size op
        let oop := K.outputCount op
        let h := len / 2
        let sL := dagBalSize sop fam lo h
        let sR := dagBalSize sop fam (lo + h) (len - h)
        let oL := dagBalOutputs oop fam lo h
        let oR := dagBalOutputs oop fam (lo + h) (len - h)
        if w < oL + oR then
          if w < oL then
            match bf with
            | 0 => .ret (some 0) ks
            | bf' + 1 =>
              if h ≤ 1 then outRetWire wireCap ((DagCodeFamily.member fam lo).2[w]?.getD 0) ks
              else if w ≤ wireCap then .call f op w (.bal f balNode bf' lo h :: ks) else .fail
          else
            match bf with
            | 0 => .ret (some 0) ks
            | bf' + 1 =>
              if len - h ≤ 1 then
                outRetWire wireCap
                  (((DagCodeFamily.member fam (lo + h)).2[w - oL]?.map
                    (shiftCodeWire n sL)).getD 0) ks
              else if sL ≤ wireCap ∧ w - oL ≤ wireCap then
                .call f op (w - oL) (.bal f balNode bf' (lo + h) (len - h) :: .shift n sL :: ks)
              else .fail
        else outRetWire wireCap (n + (sL + sR) + (w - (oL + oR))) ks
      | _ => .fail
  | .call fuel i o ks =>
    if o ≤ wireCap then
      match fuel with
      | 0 => .ret none []
      | f + 1 =>
        match D.nodes[i]? with
        | none => .ret none []
        | some (.leaf _ cd) => outRetOpt wireCap cd.2[o]? ks
        | some (.gen _ fam t) => outRetOpt wireCap (DagCodeFamily.member fam t).2[o]? ks
        | some (.comp n d c) =>
          .call f d o (.compC f c n (K.size c) (K.outputCount c) :: ks)
        | some (.append n c d) =>
          if o < K.outputCount c then .call f c o ks
          else .call f d (o - K.outputCount c) (.shift n (K.size c) :: ks)
        | some (.replicate n k c) =>
          if 0 < K.outputCount c ∧ o / K.outputCount c < k then
            .call f c (o % K.outputCount c) (.rep n (K.size c) k (o / K.outputCount c) :: ks)
          else .ret none []
        | some (.parallel n p a b) =>
          if o < K.outputCount a then .call f a o (.parL n p :: ks)
          else .call f b (o - K.outputCount a) (.parR n p (K.size a) :: ks)
        | some (.wire _ m e) =>
          outRetOpt wireCap (if o < m then some (DagWireMap.wire e o) else none) ks
        | some (.subst n m ρ) =>
          outRetOpt wireCap
            (if o < m then some (dagSubstWire n (DagSubstMap.subst ρ o)) else none) ks
        | some (.pi n k fam) => outRetOpt wireCap (DagCodeFamily.outAt fam n k o) ks
        | some (.balanced _ op unit k fam) =>
          if k = 0 then .call f unit o ks
          else if k ≤ 1 then outRetOpt wireCap (DagCodeFamily.member fam 0).2[o]? ks
          else .call f op o (.bal f i (dagBalFuel k - 1) 0 k :: ks)
        | some (.propagate count) =>
          outRetOpt wireCap (if o < count then some (2 * count + 2 * (o + 1)) else none) ks
    else .fail

/-- Run the output-descent machine for `steps` steps. -/
def outRun (D : Dag W S F) (K : DagCache) (wireCap steps : ℕ) (st : OutState) : OutState :=
  (outRunStep D K wireCap)^[steps] st

/-- Output descent by the machine with a budget of `steps` steps and node fuel `fuel`, from a
call on output `o` of node `i`. It gives `none` if the run has not returned to an empty stack.
`outDescBounded_eq` identifies it with `Dag.outDesc` when the budget covers `dagOutSteps`. -/
def outDescBounded (D : Dag W S F) (K : DagCache) (steps fuel i o : ℕ) : Option (Option ℕ) :=
  match outRun D K (dagWireCap D K + o) steps (.call fuel i o []) with
  | .ret val [] => some val
  | _ => none

/-- Output `o` of the balanced code of members `[lo, lo + len)` of node `balNode`, with interval
fuel `bf`, found by the machine: an interval of at most one member reads the family, and a longer
one calls the operator under the balanced frame and runs for `steps` steps with node fuel `fuel`.
It gives `none` if the interval fuel is `0`, `balNode` is not a balanced node or the run has not
returned to an empty stack. `dagBalOutBounded_eq` identifies it with `dagBalOut` when the budget
covers `dagOutSteps`. -/
def dagBalOutBounded (D : Dag W S F) (K : DagCache) (steps fuel balNode bf lo len o : ℕ) :
    Option ℕ :=
  match bf, D.nodes[balNode]? with
  | bf + 1, some (.balanced _ op _ _ fam) =>
    if len ≤ 1 then (DagCodeFamily.member fam lo).2[o]?
    else
      match outRun D K (dagWireCap D K + o) steps
          (.call fuel op o [.bal fuel balNode bf lo len]) with
      | .ret val [] => val
      | _ => none
  | _, _ => none

/-- Within `budget` steps, the run from `start` returns `answer`: a found wire is passed to the
frames `ks`, and a missing output clears the stack. -/
abbrev OutReturns (D : Dag W S F) (K : DagCache) (wireCap budget : ℕ) (start : OutState)
    (ks : List OutCont) (answer : Option ℕ) : Prop :=
  match answer with
  | some w => ∃ s ≤ budget, (outRunStep D K wireCap)^[s] start = .ret (some w) ks
  | none => ∃ s ≤ budget, (outRunStep D K wireCap)^[s] start = .ret none []

/-! ### Correctness -/

variable {D : Dag W S F} {K : DagCache} {wireCap : ℕ}

/-- A wire within the cap is passed on. -/
private theorem outRetWire_of_le {w : ℕ} (ks : List OutCont) (h : w ≤ wireCap) :
    outRetWire wireCap w ks = .ret (some w) ks :=
  ite_eq_left h

/-- In a `Dag` whose children precede their parents, with a valid cache `K` and a cap `wireCap` at
least `dagWireCap D K`, the inputs of a balanced node plus the gates of any interval of members
within its family are at most the cap. -/
theorem dagBalSize_le_cap (hD : D.ChildrenEarlier) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) {i n op unit k lo len : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (.balanced n op unit k fam)) (hlo : lo + len ≤ k) :
    n + dagBalSize (K.size op) fam lo len ≤ wireCap := by
  have hb := dagWireCap_inputs_add_size_lt (D := D) (K := K) (j := i)
  rw [D.inputs_of_getElem? hx, DagNode.inputs] at hb
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨rfl, rfl⟩ : lo = 0 ∧ len = 0 := by omega
    simp only [dagBalSize, Nat.add_zero, Nat.sub_self, Nat.zero_sub, Nat.zero_mul]
    omega
  have hwhole : dagBalSize (K.size op) fam 0 k = K.size i := by
    rw [(hK op).1, dagBalSize_eq n fam (D.code op) (D.code unit) hk, dagBalancedRange, (hK i).1,
      hD.code_eq hx, DagNode.eval, List.range_eq_range']
  have hs := dagPrefix_mono (q := (·.1.length)) (B := DagCodeFamily.member fam) hlo
  have hm : (len - 1) * K.size op ≤ (k - 1) * K.size op := Nat.mul_le_mul_right _ (by omega)
  simp only [dagBalSize, DagCodeFamilySums.memberSizeSum_eq, dagPrefix, List.range_zero,
    List.map_nil, List.sum_nil, Nat.zero_add, Nat.sub_zero] at hwhole hs ⊢
  omega

/-- Within `budget` steps, a run whose first step reads the answer returns it. -/
private theorem OutReturns.done {budget : ℕ} {start : OutState} {ks : List OutCont}
    {answer : Option ℕ} (bound : ∀ w, answer = some w → w ≤ wireCap) (room : 1 ≤ budget)
    (step : outRunStep D K wireCap start = outRetOpt wireCap answer ks) :
    OutReturns D K wireCap budget start ks answer := by
  cases answer with
  | none => exact ⟨1, room, step⟩
  | some w => exact ⟨1, room, by rw [Function.iterate_one, step, outRetOpt,
      outRetWire_of_le ks (bound w rfl)]⟩

/-- A run whose first step calls a child returns the child's answer renamed by `f`, if the
frames left by the call rename a found wire within `extra` steps. -/
private theorem OutReturns.map {budget cost extra : ℕ} {start child : OutState}
    {ks stk : List OutCont} {answer value : Option ℕ}
    (bound : ∀ w, answer = some w → w ≤ wireCap)
    (run : OutReturns D K wireCap cost child stk value) (f : ℕ → ℕ)
    (eq : answer = value.map f) (room : cost + 1 + extra ≤ budget)
    (step : outRunStep D K wireCap start = child)
    (resume : ∀ w, value = some w → f w ≤ wireCap → ∃ t ≤ extra,
      (outRunStep D K wireCap)^[t] (.ret (some w) stk) = .ret (some (f w)) ks) :
    OutReturns D K wireCap budget start ks answer := by
  subst answer
  cases value with obtain ⟨s, hs, result⟩ := run
  | none =>
    refine ⟨s + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply, step, result]
  | some w =>
    obtain ⟨t, ht, finish⟩ := resume w rfl (bound (f w) rfl)
    refine ⟨t + (s + 1), by omega, ?_⟩
    rw [Function.iterate_add_apply, Function.iterate_succ_apply, step, result, finish]

/-- A run whose first step calls a child with the same frames returns the child's answer. -/
private theorem OutReturns.tail {budget cost : ℕ} {start child : OutState}
    {ks : List OutCont} {answer value : Option ℕ} (bound : ∀ w, answer = some w → w ≤ wireCap)
    (run : OutReturns D K wireCap cost child ks value) (eq : answer = value)
    (room : cost + 1 ≤ budget) (step : outRunStep D K wireCap start = child) :
    OutReturns D K wireCap budget start ks answer :=
  OutReturns.map bound run id (eq.trans Option.map_id'.symm) (extra := 0) room step
    fun _ _ _ => ⟨0, le_rfl, rfl⟩

/-- A run whose first step calls a child under one frame `k` returns the child's answer
renamed by `f`, if `k` renames a found wire in one step. -/
private theorem OutReturns.map1 {budget cost : ℕ} {start child : OutState}
    {ks : List OutCont} {k : OutCont} {answer value : Option ℕ}
    (bound : ∀ w, answer = some w → w ≤ wireCap)
    (run : OutReturns D K wireCap cost child (k :: ks) value) (f : ℕ → ℕ)
    (eq : answer = value.map f) (room : cost + 2 ≤ budget)
    (step : outRunStep D K wireCap start = child)
    (frame : ∀ w, outRunStep D K wireCap (.ret (some w) (k :: ks)) =
      outRetWire wireCap (f w) ks := by exact fun _ => rfl) :
    OutReturns D K wireCap budget start ks answer :=
  OutReturns.map bound run f eq (extra := 1) room step fun w _ hw =>
    ⟨1, le_rfl, by rw [Function.iterate_one, frame, outRetWire_of_le ks hw]⟩

/-- The composition frame either calls the earlier part `c` on an output of `c` or shifts a gate
wire, and returns the wire renamed by `dagCompWire` within `dagOutSteps D c + 1` steps, given the
runs of calls on `c` (`run`). -/
private theorem outRun_compC_eval_of_run (hD : D.ChildrenEarlier) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) {fuel c n w : ℕ} {ks : List OutCont} (hc : c < fuel)
    (run : ∀ v, v ≤ wireCap → OutReturns D K wireCap (dagOutSteps D c)
      (.call fuel c v ks) ks (D.outDesc K fuel c v))
    (hw : dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c) w ≤ wireCap) :
    ∃ s ≤ dagOutSteps D c + 1,
      (outRunStep D K wireCap)^[s]
        (.ret (some w) (.compC fuel c n (K.size c) (K.outputCount c) :: ks)) =
      .ret (some (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c) w)) ks := by
  by_cases hwm : w < K.outputCount c
  · have hwCap : w ≤ wireCap := (hwm.trans dagWireCap_outputCount_lt).le.trans hcap
    have hcwLt : w < (D.code c).2.length := by rwa [← (hK c).2.1]
    have hcv : D.outDesc K fuel c w = some ((D.code c).2[w]'hcwLt) := by
      rw [Dag.outDesc_eq hD hK fuel c hc w, List.getElem?_eq_getElem hcwLt]
    have child := run w hwCap
    rw [hcv] at child
    obtain ⟨steps, time, result⟩ := child
    refine ⟨steps + 1, Nat.succ_le_succ time, ?_⟩
    simp [outRunStep, hwm, hwCap, result, dagCompWire, hcv]
  · refine ⟨1, by omega, ?_⟩
    simp only [dagCompWire, hwm, ↓reduceIte] at hw ⊢
    simp [outRunStep, outRetWire, hwm, hw]

section Balanced

variable (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
  (hcap : dagWireCap D K ≤ wireCap) {f balNode n op unit k : ℕ} {fam : F}
  (hbal : D.nodes[balNode]? = some (.balanced n op unit k fam)) (hopLt : op < f)
  (hOpEval : ∀ o ks, o ≤ wireCap →
    OutReturns D K wireCap (dagOutSteps D op) (.call f op o ks) ks (D.outDesc K f op o))
include hD hB hK hcap hbal hopLt hOpEval

/-- Descending into a nonempty interval of members with interval fuel `bf + 1` gives a wire below
the interval's inputs and gates. A one-member interval reads it from the family. A longer one
runs the operator and then its frame, if the frame returns with interval fuel `bf` (`ih`). -/
private theorem outRun_bal_half {bf : ℕ}
    (ih : ∀ lo len, 2 ≤ len → lo + len ≤ k → 2 * len ≤ 2 ^ (bf + 1) →
      ∀ w ks, w < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length →
        ∃ s ≤ bf * (dagOutSteps D op + 3) + 1,
          (outRunStep D K wireCap)^[s] (.ret (some w) (.bal f balNode bf lo len :: ks)) =
            .ret (some (dagBalWire n fam (K.size op) (K.outputCount op)
              (D.outDesc K f op) bf lo len w)) ks ∧
          dagBalWire n fam (K.size op) (K.outputCount op) (D.outDesc K f op) bf lo len w <
            n + dagBalSize (K.size op) fam lo len)
    (start count u : ℕ) (stack : List OutCont) (nonempty : 1 ≤ count) (fits : start + count ≤ k)
    (depth : 2 * count ≤ 2 ^ (bf + 1)) (hu : u < (D.code op).2.length) :
    ∃ v, dagBalOut n fam (K.size op) (K.outputCount op) (D.outDesc K f op) (bf + 1) start count u
        = some v ∧ v < n + dagBalSize (K.size op) fam start count ∧
      (¬ count ≤ 1 → ∃ s ≤ dagOutSteps D op + bf * (dagOutSteps D op + 3) + 1,
        (outRunStep D K wireCap)^[s] (.call f op u (.bal f balNode bf start count :: stack)) =
          .ret (some v) stack) := by
  have hWB := hB.balanced_pos hbal (by omega)
  rw [dagBalOut]
  split
  · obtain rfl : count = 1 := by omega
    obtain ⟨bounded, length⟩ := hWB.2 start (by omega)
    have hindex : u < (DagCodeFamily.member fam start).2.length := by rwa [length]
    rw [List.getElem?_eq_getElem hindex, dagBalSize_one]
    exact ⟨_, rfl, bounded.2 _ (List.getElem_mem hindex), fun h => (h le_rfl).elim⟩
  · have hop : D.outDesc K f op u = some ((D.code op).2[u]'hu) := by
      rw [Dag.outDesc_eq hD hK f op hopLt u, List.getElem?_eq_getElem hu]
    have hopCap : (D.code op).2.length ≤ wireCap :=
      (hK op).2.1 ▸ dagWireCap_outputCount_lt.le.trans hcap
    have eval := hOpEval u (.bal f balNode bf start count :: stack) (hu.le.trans hopCap)
    rw [hop] at eval
    obtain ⟨s, hs, run⟩ := eval
    have bound := (hB.code op).2 _ (List.getElem_mem hu)
    rw [hWB.1] at bound
    obtain ⟨t, ht, finish, hv⟩ := ih start count (by omega) fits depth _ stack bound
    rw [hop, Option.map_some]
    refine ⟨_, rfl, hv, fun _ => ⟨t + s, by omega, ?_⟩⟩
    rw [Function.iterate_add_apply, run, finish]
    rfl

/-- The balanced frame returns the operator wire renamed by `dagBalWire`, below the interval's
inputs and gates, given the operator's runs (`hOpEval`) from the induction in `outRun_eval`. -/
private theorem outRun_bal_eval_of_runs :
    ∀ bf lo len, 2 ≤ len → lo + len ≤ k → 2 * len ≤ 2 ^ (bf + 1) →
      ∀ w ks, w < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length →
        ∃ s ≤ bf * (dagOutSteps D op + 3) + 1,
          (outRunStep D K wireCap)^[s] (.ret (some w) (.bal f balNode bf lo len :: ks)) =
            .ret (some (dagBalWire n fam (K.size op) (K.outputCount op)
              (D.outDesc K f op) bf lo len w)) ks ∧
          dagBalWire n fam (K.size op) (K.outputCount op) (D.outDesc K f op) bf lo len w <
            n + dagBalSize (K.size op) fam lo len := by
  intro bf
  induction bf with
  | zero =>
    intro lo len hlen _ hpow _ _ _
    omega
  | succ bf ih =>
    intro lo len hlen hlo hpow w ks hw
    have descend := outRun_bal_half hD hB hK hcap hbal hopLt hOpEval ih
    have hhalves := two_mul_halves_le_two_pow hlen hpow
    have hoL := hB.dagBalOutputs_eq_outputCount hK hbal (lo := lo) (len := len / 2) (by omega)
    have hoR := hB.dagBalOutputs_eq_outputCount hK hbal (lo := lo + len / 2)
      (len := len - len / 2) (by omega)
    have hsEq := dagBalSize_halves (K.size op) fam lo hlen
    have hroom := dagBalSize_le_cap hD hK hcap hbal hlo
    have hcost : (bf + 1) * (dagOutSteps D op + 3) =
        bf * (dagOutSteps D op + 3) + (dagOutSteps D op + 3) := Nat.succ_mul _ _
    have hO : K.outputCount op ≤ wireCap := dagWireCap_outputCount_lt.le.trans hcap
    have hcode := hK op
    generalize hnext : outRunStep D K wireCap
      (.ret (some w) (.bal f balNode (bf + 1) lo len :: ks)) = next
    have step := hnext.symm
    simp only [outRunStep, hbal, hoL, hoR] at step
    simp only [dagBalWire, dagCompWire, dagAppendOut, hoL, hoR]
    by_cases htot : w < K.outputCount op + K.outputCount op <;>
      simp only [htot, ↓reduceIte] at step ⊢
    · by_cases hL : w < K.outputCount op <;> simp only [hL, ↓reduceIte] at step ⊢
      · obtain ⟨v, lookup, hv, run⟩ := descend lo (len / 2) w ks (by omega) (by omega)
          hhalves.1 (by omega)
        rw [lookup, Option.getD_some]
        by_cases hh : len / 2 ≤ 1 <;> simp only [hh, ↓reduceIte] at step
        · rw [dagBalOut, ite_eq_left hh] at lookup
          refine ⟨1, by omega, ?_, by omega⟩
          rw [Function.iterate_one, hnext, step, lookup, Option.getD_some,
            outRetWire_of_le ks (by omega)]
        · obtain ⟨s, hs, finish⟩ := run hh
          refine ⟨s + 1, by omega, ?_, by omega⟩
          rw [Function.iterate_succ_apply, hnext, step, ite_eq_left (by omega), finish]
      · obtain ⟨v, lookup, hv, run⟩ := descend (lo + len / 2) (len - len / 2)
          (w - K.outputCount op) (.shift n (dagBalSize (K.size op) fam lo (len / 2)) :: ks)
          (by omega) (by omega) hhalves.2 (by omega)
        rw [lookup, Option.map_some, Option.getD_some]
        have hvLt : shiftCodeWire n (dagBalSize (K.size op) fam lo (len / 2)) v <
            n + dagBalSize (K.size op) fam lo len := by
          unfold shiftCodeWire
          split_ifs <;> omega
        by_cases hh : len - len / 2 ≤ 1 <;> simp only [hh, ↓reduceIte] at step
        · rw [dagBalOut, ite_eq_left hh] at lookup
          refine ⟨1, by omega, ?_, hvLt⟩
          rw [Function.iterate_one, hnext, step, lookup, Option.map_some, Option.getD_some,
            outRetWire_of_le ks (hvLt.le.trans hroom)]
        · obtain ⟨s, hs, finish⟩ := run hh
          refine ⟨s + 2, by omega, ?_, hvLt⟩
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply, hnext, step,
            ite_eq_left (by omega), finish]
          simp only [outRunStep, outRetWire_of_le ks (hvLt.le.trans hroom)]
    · refine ⟨1, by omega, ?_, by omega⟩
      rw [Function.iterate_one, hnext, step, outRetWire_of_le ks (by omega)]

end Balanced

/-- A found output of a node below the fuel is a wire of the node's code, so it is within the
cap. -/
private theorem outDesc_le_cap (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) {fuel i o w : ℕ} (hi : i < fuel)
    (hw : D.outDesc K fuel i o = some w) : w ≤ wireCap := by
  rw [Dag.outDesc_eq hD hK fuel i hi o] at hw
  have hb := (hB.code i).2 w (List.mem_of_getElem? hw)
  have hcapi := dagWireCap_inputs_add_size_lt (D := D) (K := K) (j := i)
  rw [(hK i).1] at hcapi
  omega

/-- A call on a balanced node reads a one-member family directly. With no members it calls the
unit, and with two or more it calls the operator and then runs the balanced frame. -/
private theorem outRun_call_balanced (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hcap : dagWireCap D K ≤ wireCap) {fuel i n op unit k o : ℕ} {fam : F}
    {ks : List OutCont} (hx : D.nodes[i]? = some (.balanced n op unit k fam)) (hi : i < fuel + 1)
    (ho : o ≤ wireCap)
    (ih : ∀ j ∈ (DagNode.balanced n op unit k fam : DagNode W S F).children, ∀ o' ks',
      o' ≤ wireCap → OutReturns D K wireCap (dagOutSteps D j) (.call fuel j o' ks') ks'
        (D.outDesc K fuel j o')) :
    OutReturns D K wireCap
      (dagOutStepsStep (.balanced n op unit k fam : DagNode W S F) (dagOutSteps D))
      (.call (fuel + 1) i o ks) ks (D.outDesc K (fuel + 1) i o) := by
  have hOutLt := fun w => outDesc_le_cap hD hB hK hcap (o := o) (w := w) hi
  have hopMem : op ∈ (DagNode.balanced n op unit k fam : DagNode W S F).children := by
    simp [DagNode.children]
  simp only [dagOutStepsStep]
  by_cases hk0 : k = 0
  · exact OutReturns.tail hOutLt (ih unit (by simp [DagNode.children]) o ks ho)
      (by simp [Dag.outDesc, hx, hk0]) (by simp [hk0]) (by simp [outRunStep, ho, hx, hk0])
  have hbf : dagBalFuel k = (dagBalFuel k - 1) + 1 := rfl
  by_cases hk1 : k ≤ 1
  · refine OutReturns.done hOutLt (by simp [hk0, hk1]) ?_
    simp only [Dag.outDesc, outRunStep, hx, ho, hk0, hk1, ↓reduceIte]
    rw [hbf, dagBalOut, ite_eq_left hk1]
  have hopLt : op < fuel := (hD.lt hx hopMem).trans_le (Nat.le_of_lt_succ hi)
  have hcost : dagBalFuel k * (dagOutSteps D op + 3) =
      (dagBalFuel k - 1) * (dagOutSteps D op + 3) + (dagOutSteps D op + 3) := Nat.succ_mul _ _
  simp only [hk0, hk1, ↓reduceIte]
  refine OutReturns.map hOutLt (ih op hopMem o (.bal fuel i (dagBalFuel k - 1) 0 k :: ks) ho)
    (dagBalWire n fam (K.size op) (K.outputCount op) (D.outDesc K fuel op)
      (dagBalFuel k - 1) 0 k) ?_ (extra := (dagBalFuel k - 1) * (dagOutSteps D op + 3) + 1)
    (by omega) (by simp [outRunStep, ho, hx, hk0, hk1]) fun w hopv _ => ?_
  · simp only [Dag.outDesc, hx, hk0, ↓reduceIte]
    rw [hbf, dagBalOut, ite_eq_right hk1]
    rfl
  · rw [Dag.outDesc_eq hD hK fuel op hopLt o] at hopv
    have hwLt := (hB.code op).2 w (List.mem_of_getElem? hopv)
    rw [(hB.balanced_pos hx (by omega)).1] at hwLt
    obtain ⟨s, hs, result, _⟩ := outRun_bal_eval_of_runs hD hB hK hcap hx hopLt (ih op hopMem)
      (dagBalFuel k - 1) 0 k (by omega) (by omega) (hbf ▸ two_mul_le_two_pow_dagBalFuel k)
      w ks hwLt
    exact ⟨s, hs, result⟩

/-- In a `Dag` whose children precede their parents, with bounded wires, a valid cache `K` and a
cap `wireCap` at least `dagWireCap D K`, a call on output `o ≤ wireCap` of a node `i < fuel`
returns the answer of `Dag.outDesc` within `dagOutSteps D i` steps: a found wire to the frames
`ks`, and a missing output with an empty stack. -/
theorem outRun_eval (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) :
    ∀ fuel i, i < fuel → ∀ o ks, o ≤ wireCap →
      OutReturns D K wireCap (dagOutSteps D i) (.call fuel i o ks) ks (D.outDesc K fuel i o)
  | 0, i, hi, _, _, _ => absurd hi (Nat.not_lt_zero i)
  | fuel + 1, i, hi, o, ks, ho => by
    have hOutLt := fun w => outDesc_le_cap hD hB hK hcap (o := o) (w := w) hi
    rcases hx : D.nodes[i]? with _ | x
    · refine OutReturns.done hOutLt (by rw [dagOutSteps, D.fold_of_getElem?_eq_none _ _ hx]) ?_
      simp [outRunStep, Dag.outDesc, hx, ho, outRetOpt]
    have ih : ∀ j ∈ x.children, ∀ o' ks', o' ≤ wireCap → OutReturns D K wireCap
        (dagOutSteps D j) (.call fuel j o' ks') ks' (D.outDesc K fuel j o') :=
      fun j hj => outRun_eval hD hB hK hcap fuel j ((hD.lt hx hj).trans_le (Nat.le_of_lt_succ hi))
    rw [dagOutSteps_of_getElem? hD hx]
    cases x with
    | balanced => exact outRun_call_balanced hD hB hK hcap hx hi ho ih
    | leaf | gen | wire | subst | pi | propagate =>
      refine OutReturns.done hOutLt (by simp [dagOutStepsStep]) ?_
      simp [outRunStep, Dag.outDesc, hx, ho]
    | append n c d =>
      simp only [dagOutStepsStep]
      by_cases hoc : o < K.outputCount c
      · exact OutReturns.tail hOutLt (ih c (by simp [DagNode.children]) o ks ho)
          (by simp [Dag.outDesc, hx, dagAppendOut, hoc]) (by omega)
          (by simp [outRunStep, ho, hx, hoc])
      · exact OutReturns.map1 hOutLt
          (ih d (by simp [DagNode.children]) (o - K.outputCount c) (.shift n (K.size c) :: ks)
            (by omega)) (shiftCodeWire n (K.size c))
          (by simp only [Dag.outDesc, hx, dagAppendOut, hoc, ↓reduceIte]) (by omega)
          (by simp [outRunStep, ho, hx, hoc])
    | parallel n p a b =>
      simp only [dagOutStepsStep]
      by_cases hoa : o < K.outputCount a
      · exact OutReturns.map1 hOutLt
          (ih a (by simp [DagNode.children]) o (.parL n p :: ks) ho) (shiftCodeWire n p)
          (by simp only [Dag.outDesc, hx, dagAppendOut, hoa, ↓reduceIte]) (by omega)
          (by simp [outRunStep, ho, hx, hoa])
      · exact OutReturns.map1 hOutLt
          (ih b (by simp [DagNode.children]) (o - K.outputCount a) (.parR n p (K.size a) :: ks)
            (by omega)) (fun w => shiftCodeWire (n + p) (K.size a) (shiftCodeWire 0 n w))
          (by simp only [Dag.outDesc, hx, dagAppendOut, hoa, ↓reduceIte, Option.map_map,
            Function.comp_def])
          (by omega) (by simp [outRunStep, ho, hx, hoa])
    | replicate n k c =>
      simp only [dagOutStepsStep]
      by_cases hrep : 0 < K.outputCount c ∧ o / K.outputCount c < k
      · exact OutReturns.map1 hOutLt
          (ih c (by simp [DagNode.children]) (o % K.outputCount c)
            (.rep n (K.size c) k (o / K.outputCount c) :: ks) ((Nat.mod_le _ _).trans ho))
          (replicateWire n (K.size c) k (o / K.outputCount c))
          (by simp only [Dag.outDesc, hx, ite_eq_left hrep]) (by omega)
          (by simp [outRunStep, ho, hx, ite_eq_left hrep])
      · refine OutReturns.done hOutLt (by omega) ?_
        simp [outRunStep, ho, hx, hrep, Dag.outDesc, outRetOpt]
    | comp n d c =>
      simp only [dagOutStepsStep]
      have hc : c ∈ (DagNode.comp n d c : DagNode W S F).children := by simp [DagNode.children]
      refine OutReturns.map hOutLt (ih d (by simp [DagNode.children]) o
        (.compC fuel c n (K.size c) (K.outputCount c) :: ks) ho)
        (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c))
        (by simp only [Dag.outDesc, hx]) (extra := dagOutSteps D c + 1) (by omega)
        (by simp [outRunStep, ho, hx])
        fun w _ hw => outRun_compC_eval_of_run hD hK hcap
          ((hD.lt hx hc).trans_le (Nat.le_of_lt_succ hi)) (fun v => ih c hc v ks) hw

/-- In a `Dag` whose children precede their parents, with bounded wires and a valid cache `K`,
the composition frame returns the wire renamed by `dagCompWire` within `dagOutSteps D c + 1` steps,
if the earlier part `c` is below the fuel and the renamed wire is at most a cap `wireCap` that is
at least `dagWireCap D K`. -/
theorem outRun_compC_eval (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) {fuel c n w : ℕ} {ks : List OutCont} (hc : c < fuel)
    (hw : dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c) w ≤ wireCap) :
    ∃ s ≤ dagOutSteps D c + 1,
      (outRunStep D K wireCap)^[s]
        (.ret (some w) (.compC fuel c n (K.size c) (K.outputCount c) :: ks)) =
      .ret (some (dagCompWire n (K.size c) (K.outputCount c) (D.outDesc K fuel c) w)) ks :=
  outRun_compC_eval_of_run hD hK hcap hc (fun v => outRun_eval hD hB hK hcap fuel c hc v ks) hw

/-- In a `Dag` whose children precede their parents, with bounded wires, a valid cache `K` and a
cap `wireCap` at least `dagWireCap D K`, take a balanced node whose operator `op` is below the
fuel `f`, an interval `[lo, lo + len)` of `len ≥ 2` members within its family with
`2 * len ≤ 2 ^ (bf + 1)`, and a wire `w` of the operator: below its inputs, twice its outputs by
`Dag.WiresBounded.balanced_pos`, plus its gates. The balanced frame with interval fuel `bf`
returns `w` renamed by `dagBalWire` within `bf * (dagOutSteps D op + 3) + 1` steps, below the
node's inputs plus the interval's gates. -/
theorem outRun_bal_eval (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hcap : dagWireCap D K ≤ wireCap) {f balNode n op unit k : ℕ} {fam : F}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit k fam)) (hopLt : op < f) :
    ∀ bf lo len, 2 ≤ len → lo + len ≤ k → 2 * len ≤ 2 ^ (bf + 1) →
      ∀ w ks, w < (D.code op).2.length + (D.code op).2.length + (D.code op).1.length →
        ∃ s ≤ bf * (dagOutSteps D op + 3) + 1,
          (outRunStep D K wireCap)^[s] (.ret (some w) (.bal f balNode bf lo len :: ks)) =
            .ret (some (dagBalWire n fam (K.size op) (K.outputCount op)
              (D.outDesc K f op) bf lo len w)) ks ∧
          dagBalWire n fam (K.size op) (K.outputCount op) (D.outDesc K f op) bf lo len w <
            n + dagBalSize (K.size op) fam lo len :=
  outRun_bal_eval_of_runs hD hB hK hcap hbal hopLt (outRun_eval hD hB hK hcap f op hopLt)

/-- A run that has returned to an empty stack within `steps` steps stays there. -/
private theorem outRun_of_iterate {st : OutState} {s steps : ℕ} {v : Option ℕ} (hs : s ≤ steps)
    (hrun : (outRunStep D K wireCap)^[s] st = .ret v []) :
    outRun D K wireCap steps st = .ret v [] := by
  have fixed : outRunStep D K wireCap (.ret v []) = .ret v [] := by
    cases v <;> rfl
  rw [outRun, ← Nat.sub_add_cancel hs,
    Function.iterate_trans hrun (Function.iterate_fixed fixed _)]

/-- In a `Dag` whose children precede their parents, with bounded wires and a valid cache `K`,
for a node `i < fuel` and a budget of at least `dagOutSteps D i` steps, `outDescBounded` returns
the output descent `Dag.outDesc`. -/
theorem outDescBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {steps fuel i o : ℕ} (hi : i < fuel) (hsteps : dagOutSteps D i ≤ steps) :
    outDescBounded D K steps fuel i o = some (D.outDesc K fuel i o) := by
  unfold outDescBounded
  have h := outRun_eval hD hB hK (Nat.le_add_right (dagWireCap D K) o) fuel i hi o []
    (Nat.le_add_left o (dagWireCap D K))
  cases hv : D.outDesc K fuel i o with
  | none =>
    rw [hv] at h
    obtain ⟨s, hs, hrun⟩ := h
    rw [outRun_of_iterate (hs.trans hsteps) hrun]
  | some w =>
    rw [hv] at h
    obtain ⟨s, hs, hrun⟩ := h
    rw [outRun_of_iterate (hs.trans hsteps) hrun]

/-- In a `Dag` whose children precede their parents, with bounded wires and a valid cache `K`,
take a balanced node whose operator `op` is below the fuel, an interval `[lo, lo + len)` within
its `k` members with `2 * len ≤ 2 ^ bf` for an interval fuel `bf ≤ dagBalFuel k`, and a budget
of at least `dagOutSteps D balNode` steps. Then `dagBalOutBounded` returns the output
`dagBalOut` of the balanced code of the interval. -/
theorem dagBalOutBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    {steps fuel balNode n op unit k bf lo len o : ℕ} {fam : F}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit k fam)) (hop : op < fuel)
    (hlo : lo + len ≤ k) (hpow : 2 * len ≤ 2 ^ bf) (hbf : bf ≤ dagBalFuel k)
    (hsteps : dagOutSteps D balNode ≤ steps) :
    dagBalOutBounded D K steps fuel balNode bf lo len o =
      dagBalOut n fam (K.size op) (K.outputCount op) (D.outDesc K fuel op) bf lo len o := by
  cases bf with
  | zero => simp [dagBalOutBounded, dagBalOut]
  | succ bf =>
    simp only [dagBalOutBounded, hbal, dagBalOut]
    split_ifs with hlen
    · rfl
    have budget : dagOutSteps D op + (bf * (dagOutSteps D op + 3) + 1) ≤ steps := by
      have hcost := Nat.mul_le_mul_right (dagOutSteps D op + 3) hbf
      rw [Nat.succ_mul] at hcost
      rw [dagOutSteps_of_getElem? hD hbal] at hsteps
      simp only [dagOutStepsStep, show k ≠ 0 by omega, show ¬k ≤ 1 by omega,
        ↓reduceIte] at hsteps
      omega
    have hcap := Nat.le_add_right (dagWireCap D K) o
    have run := outRun_eval hD hB hK hcap fuel op hop o [.bal fuel balNode bf lo len]
      (Nat.le_add_left o _)
    rcases hv : D.outDesc K fuel op o with _ | w <;> rw [hv] at run
    · obtain ⟨s, hs, hrun⟩ := run
      rw [outRun_of_iterate (by omega) hrun]
      rfl
    · obtain ⟨s, hs, hrun⟩ := run
      rw [Dag.outDesc_eq hD hK fuel op hop o] at hv
      have hw := (hB.code op).2 w (List.mem_of_getElem? hv)
      rw [(hB.balanced_pos hbal (by omega)).1] at hw
      obtain ⟨t, ht, finish, _⟩ :=
        outRun_bal_eval hD hB hK hcap hbal hop bf lo len (by omega) hlo hpow w [] hw
      rw [outRun_of_iterate (by omega) (Function.iterate_trans hrun finish)]
      rfl

/-! ### The cap on returned wires -/

/-- A returned wire, if any, is at most `wireCap`. -/
private def RetLe (wireCap : ℕ) : OutState → Prop
  | .ret (some w) _ => w ≤ wireCap
  | _ => True

/-- Every step keeps a returned wire at most the cap: a new returned wire either passes the check
of `outRetWire` or is `0`. -/
private theorem retLe_outRunStep {st : OutState} (h : RetLe wireCap st) :
    RetLe wireCap (outRunStep D K wireCap st) := by
  have hw (w : ℕ) (ks : List OutCont) : RetLe wireCap (outRetWire wireCap w ks) := by
    by_cases hle : w ≤ wireCap <;> simp [outRetWire, RetLe, hle]
  have ho (v : Option ℕ) (ks : List OutCont) : RetLe wireCap (outRetOpt wireCap v ks) := by
    cases v <;> first | trivial | exact hw _ _
  unfold outRunStep
  dsimp only
  repeat' split
  all_goals first | trivial | exact Nat.zero_le _ | exact hw _ _ | exact ho _ _

/-- A wire returned by `outDescBounded` is at most the cap of its run, for every `Dag`, cache and
budget: the machine checks every wire it returns against the cap. -/
theorem outDescBounded_le {steps fuel i o w : ℕ}
    (h : outDescBounded D K steps fuel i o = some (some w)) : w ≤ dagWireCap D K + o := by
  have run (s : ℕ) :
      RetLe (dagWireCap D K + o) (outRun D K (dagWireCap D K + o) s (.call fuel i o [])) := by
    induction s with
    | zero => trivial
    | succ s ih =>
      rw [outRun, Function.iterate_succ_apply']
      exact retLe_outRunStep ih
  have hs := run steps
  unfold outDescBounded at h
  split at h
  next val hr =>
    obtain rfl := Option.some.inj h
    rw [hr] at hs
    exact hs
  next => cases h

end Cslib.Circuits.Boolean
