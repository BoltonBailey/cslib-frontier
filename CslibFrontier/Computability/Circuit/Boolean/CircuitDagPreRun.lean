/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutPreBound
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagOutRun
public import CslibFrontier.Computability.Circuit.Boolean.SubstExprRangePolyTime
public import CslibFrontier.Computability.Circuit.Boolean.WireExprCandsPolyTime
import CslibFrontier.Foundations.Logic.Function.Iterate

/-!
# A step-by-step machine for output preimages in a circuit DAG

`Dag.outPreimagesDesc` lists the outputs of a `Dag` node that carry a given wire, by recursion on
the nodes. `preRunStep` performs the same search one step at a time, with the work still to be
done kept on an explicit stack of `PreCont` frames. A state is a call `.call fuel i w ks` (list
the outputs of node `i` carrying wire `w` with node fuel `fuel`, then pass the list to the frames
`ks`), a return `.ret val ks`, or `.fail`. A call reads the answer at a leaf-like node, or calls
a child after pushing the frames that shift, join or collect the child's answer. The lists that
a step builds are checked against a length cap `cap` (a composition accumulator against
`cap * cap`), and every wire that enters a call against a wire cap. Some steps pass on a returned
list unchecked: a return with an empty stack keeps it, `PreCont.appSecond` stores it in
`PreCont.appJoin`, and `PreCont.compCollect` stores its tail in `PreCont.compNext`. So the caps
bound the states of a run from a call with an empty stack, as in `outPreimagesBounded`: from a
state whose lists and wires are within the caps, a step gives another such state with at most one
more frame.

The machine differs from `Dag.outPreimagesDesc` in three places, each of which keeps a step cheap.
Wire and substitution nodes use the capped preimage searches `wirePreimagesBounded` and
`substPreimagesBounded`. At a balanced node the machine scans the outputs with the output-descent
machine `outDescBounded`. At an appended family it lists the members that read an input wire with
a query `members` passed to the machine, in place of `DagCodeFamilyPrev.inputMembers`. A node
from which no substitution node can be reached, as recorded in `Dag.noSubst`, answers `some []` at
once for a wire past its inputs and gates.

`PreExecBound members D K outSteps cap i steps` says that every call on node `i` returns the
answer of `Dag.outPreimagesDesc`, a list of at most `cap` outputs, within `steps` steps. The
`preExecBound_*` lemmas derive it at a node from its kind and from bounds at its children.

## Main definitions

* `PreCont`, `PreState`, `PrePar`: the frames, states and parameters of the machine.
* `preRetStep`, `preCallStep`, `preRunStep`: a return step, a call step, and one step of the
  machine.
* `outPreimagesBounded`: output preimages by the machine, with a step budget.
* `PreReturns`: a run returns a given answer within a step budget.
* `PreExecBound`: every call on a node returns the answer of `Dag.outPreimagesDesc` within a step
  budget.

## Main results

The rules assume a `Dag` whose children precede their parents, with bounded wires and a valid
cache `K`.

* `outPreimagesBounded_eq`: under `PreExecBound` at node `i`, for `i < fuel ≤ D.nodes.length`,
  `outPreimagesBounded` with the `Dag.allGates` table returns `Dag.outPreimagesDesc`.
* `preExecBound_leaf`: one step suffices at a leaf when `Dag.OutPreBound` holds at `cap`.
* `preExecBound_propagate`: one step suffices at a propagation layer when `cap` is at least one.
* `preExecBound_wire`, `preExecBound_subst`: one step suffices for a non-degenerate map whose
  fanout (`WireExpr.fanout`, `SubstExpr.candFanout`) is at most `cap`.
* `preExecBound_pi`: one step suffices when `Dag.OutPreBound` holds at `cap` and `members`
  agrees with `DagCodeFamilyPrev.inputMembers` on the input wires.
* `preExecBound_balanced_pos`: one step suffices at a balanced node of at least one member with
  at most `cap` outputs, when `outSteps` is at least `dagOutSteps D i`.
* `preExecBound_parallel`, `preExecBound_replicate`: two more steps than the children suffice.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Circuit Cslib.Algorithms.Lean

/-! ### The machine -/

/-- Frames of the output-preimage machine. Each turns the outputs of a child that carry a wire
into outputs of its parent. -/
inductive PreCont
  /-- Add `off` to every output. -/
  | mapAdd (off : ℕ)
  /-- After the first part of an append, list the outputs of the second part `d` that carry wire
  `wR`, with node fuel `fuel`, and join both lists. The first part has `oc` outputs. -/
  | appSecond (fuel d wR oc : ℕ)
  /-- Append the outputs of the second part of an append, shifted by `oc`, to the outputs `osL`
  of its first part. -/
  | appJoin (osL : List ℕ) (oc : ℕ)
  /-- At a composition, list the outputs of the later part `d` that carry each output of the
  earlier part, with node fuel `fuel`. -/
  | compCollect (fuel d : ℕ)
  /-- Continue a composition: `acc` holds the outputs found so far, and `rem` the outputs of the
  earlier part still to be looked up in the later part `d`, with node fuel `fuel`. -/
  | compNext (fuel d : ℕ) (acc rem : List ℕ)

/-- States of the output-preimage machine. -/
inductive PreState
  /-- List the outputs of node `i` carrying wire `w` with node fuel `fuel`, then pass the list to
  the frames `ks`. -/
  | call (fuel i w : ℕ) (ks : List PreCont)
  /-- Pass the answer `val` to the frames `ks`. A failed search is `none`. -/
  | ret (val : Option (List ℕ)) (ks : List PreCont)
  /-- A list or a wire exceeded its cap. -/
  | fail

/-- Parameters of the output-preimage machine. -/
structure PrePar (F : Type*) where
  /-- The circuit DAG. -/
  dag : Dag WireExpr SubstExpr F
  /-- The cache of `dag`. -/
  cache : DagCache
  /-- The `Dag.allGates` table of `dag`. -/
  allGates : List Bool
  /-- The `Dag.noSubst` table of `dag`. -/
  noSubst : List Bool
  /-- The step budget of each output descent at a balanced node. -/
  outSteps : ℕ
  /-- The cap on the length of each list. -/
  cap : ℕ
  /-- The cap on each wire. -/
  wireCap : ℕ

/-- Pass the list `xs` to the frames `ks` if it has at most `cap` entries, each at most
`wireCap`, and fail otherwise. -/
def preRetList (cap wireCap : ℕ) (xs : List ℕ) (ks : List PreCont) : PreState :=
  if xs.length ≤ cap ∧ xs.all (fun v => decide (v ≤ wireCap)) then .ret (some xs) ks
  else .fail

/-- The wire cap of a search for wire `w0` with node fuel `fuel`: `dagWireCap D K` plus `w0` plus
`fuel` times the largest output count. -/
def preWireCap {W S F : Type*} (D : Dag W S F) (K : DagCache) (fuel w0 : ℕ) : ℕ :=
  dagWireCap D K + w0 + fuel * K.outputs.foldl max 0

section Step

variable {F : Type*}

/-- One return step: pass the list `xs` to the frame `k`, then to the frames `ks`. -/
def preRetStep (par : PrePar F) (xs : List ℕ) (k : PreCont) (ks : List PreCont) : PreState :=
  match k with
  | .mapAdd off => preRetList par.cap par.wireCap (xs.map (off + ·)) ks
  | .appSecond f d wR oc =>
    if wR ≤ par.wireCap then .call f d wR (.appJoin xs oc :: ks) else .fail
  | .appJoin osL oc => preRetList par.cap par.wireCap (osL ++ xs.map (oc + ·)) ks
  | .compCollect f d =>
    match xs with
    | [] => .ret (some []) ks
    | o :: rest => if o ≤ par.wireCap then .call f d o (.compNext f d [] rest :: ks) else .fail
  | .compNext f d acc rem =>
    match rem with
    | [] => preRetList par.cap par.wireCap (acc ++ xs).dedup ks
    | o :: rest =>
      if o ≤ par.wireCap ∧ (acc ++ xs).length ≤ par.cap * par.cap then
        .call f d o (.compNext f d (acc ++ xs) rest :: ks)
      else .fail

variable [DagCodeFamily F] [DagCodeFamilySums F]

/-- One call step on node `i`, wire `w` and node fuel `fuel`. The members of an appended family
`fam` on `n` inputs with `k` members that may read an input wire `w` are `members fam n k w`. Main's
`DagCodeFamilyPrev.inputMembers` may list every member, so the machine takes a query that
`preExecBound_pi` requires to agree with it on the input wires. A node marked in `par.noSubst`
answers `[]` for a wire past its inputs and gates. -/
def preCallStep (members : F → ℕ → ℕ → ℕ → List ℕ) (par : PrePar F) (fuel i w : ℕ)
    (ks : List PreCont) : PreState :=
  if w ≤ par.wireCap then
    match fuel with
    | 0 => .ret none []
    | f + 1 =>
      if par.noSubst.getD i false && decide (par.dag.inputs i + par.cache.size i ≤ w) then
        .ret (some []) ks
      else
        match par.dag.nodes[i]? with
        | none => .ret (some []) ks
        | some (.leaf _ cd) =>
          preRetList par.cap par.wireCap
            ((List.range cd.2.length).filter fun o => cd.2[o]? == some w) ks
        | some (.gen _ fam t) =>
          let outs := (DagCodeFamily.member fam t).2
          preRetList par.cap par.wireCap
            ((List.range outs.length).filter fun o => outs[o]? == some w) ks
        | some (.wire _ m e) =>
          preRetList par.cap par.wireCap (wirePreimagesBounded e par.cap w m) ks
        | some (.subst n m ρ) =>
          if w < n then preRetList par.cap par.wireCap (substPreimagesBounded ρ par.cap w m) ks
          else if w < n + 2 then .ret none [] else .ret (some []) ks
        | some (.propagate count) =>
          if 2 * count + 2 ≤ w ∧ (w - 2 * count) % 2 = 0 ∧ (w - 2 * count) / 2 - 1 < count then
            preRetList par.cap par.wireCap [(w - 2 * count) / 2 - 1] ks
          else .ret (some []) ks
        | some (.append n c d) =>
          let sc := par.cache.size c
          let oc := par.cache.outputCount c
          if w < n then .call f c w (.appSecond f d w oc :: ks)
          else if w < n + sc then .call f c w ks
          else .call f d (w - sc) (.mapAdd oc :: ks)
        | some (.parallel n p a b) =>
          let sa := par.cache.size a
          let oa := par.cache.outputCount a
          if w < n then .call f a w ks
          else if w < n + p then .call f b (w - n) (.mapAdd oa :: ks)
          else if w < n + p + sa then .call f a (w - p) ks
          else .call f b (w - (n + sa)) (.mapAdd oa :: ks)
        | some (.replicate n k c) =>
          let sc := par.cache.size c
          let oc := par.cache.outputCount c
          if w < k * n then .call f c (w % n) (.mapAdd (w / n * oc) :: ks)
          else if 0 < sc ∧ (w - k * n) / sc < k then
            if n + (w - k * n) % sc ≤ par.wireCap then
              .call f c (n + (w - k * n) % sc) (.mapAdd ((w - k * n) / sc * oc) :: ks)
            else .fail
          else .ret (some []) ks
        | some (.comp n d c) =>
          let sc := par.cache.size c
          let mc := par.cache.outputCount c
          if n + sc ≤ w then
            if mc + (w - (n + sc)) ≤ par.wireCap then .call f d (mc + (w - (n + sc))) ks
            else .fail
          else if par.allGates.getD d false then .ret (some []) ks
          else .call f c w (.compCollect f d :: ks)
        | some (.pi n k fam) =>
          if n ≤ w then
            if w - n < memberSizeSum fam k then
              let t := locateBlock (memberSizeSum fam) k (w - n)
              let outs := (DagCodeFamily.member fam t).2
              preRetList par.cap par.wireCap
                (((List.range outs.length).filter fun r =>
                  outs[r]?.map (shiftCodeWire n (memberSizeSum fam t)) == some w).map
                    (memberOutputSum fam t + ·)) ks
            else .ret (some []) ks
          else
            preRetList par.cap par.wireCap
              ((((members fam n k w).filter (· < k)).flatMap fun t =>
                let outs := (DagCodeFamily.member fam t).2
                ((List.range outs.length).filter fun r => outs[r]? == some w).map
                  (memberOutputSum fam t + ·)).dedup) ks
        | some (.balanced _ _ unit k _) =>
          if k = 0 then .call f unit w ks
          else if par.cache.outputCount i ≤ par.cap then
            preRetList par.cap par.wireCap
              ((List.range par.cap).filter fun o =>
                decide (o < par.cache.outputCount i) &&
                  (outDescBounded par.dag par.cache par.outSteps (f + 1) i o == some (some w))) ks
          else .fail
  else .fail

/-- One step of the output-preimage machine. A failed search clears the stack, and a list is
passed to the top frame. Some steps pass a list on without checking it, so the caps of `par` bound
the next state only when they bound this one. -/
def preRunStep (members : F → ℕ → ℕ → ℕ → List ℕ) (par : PrePar F) : PreState → PreState
  | .fail => .fail
  | .ret none _ => .ret none []
  | .ret (some xs) [] => .ret (some xs) []
  | .ret (some xs) (k :: ks) => preRetStep par xs k ks
  | .call fuel i w ks => preCallStep members par fuel i w ks

/-- Output preimages by the machine with a budget of `steps` steps and node fuel `fuel`, from a
call on wire `w` of node `i`, with the gate table `AG` (the `Dag.allGates` table in
`outPreimagesBounded_eq`), list cap `cap` and wire cap `preWireCap D K fuel w`. It gives
`none` if the run has not returned to an empty stack. `outPreimagesBounded_eq` identifies it with
`Dag.outPreimagesDesc` under `PreExecBound`. -/
def outPreimagesBounded (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (AG : List Bool) (outSteps cap steps fuel i w : ℕ) : Option (Option (List ℕ)) :=
  match (preRunStep members ⟨D, K, AG, D.noSubst, outSteps, cap, preWireCap D K fuel w⟩)^[steps]
      (.call fuel i w []) with
  | .ret val [] => some val
  | _ => none

/-- Within `budget` steps, the run from `start` returns `answer`: a list of at most `par.cap`
outputs is passed to the frames `ks`, and a failed search clears the stack. -/
abbrev PreReturns (members : F → ℕ → ℕ → ℕ → List ℕ) (par : PrePar F) (budget : ℕ)
    (start : PreState) (ks : List PreCont) (answer : Option (List ℕ)) : Prop :=
  match answer with
  | some os =>
    os.length ≤ par.cap ∧ ∃ s ≤ budget, (preRunStep members par)^[s] start = .ret (some os) ks
  | none => ∃ s ≤ budget, (preRunStep members par)^[s] start = .ret none []

end Step

/-! ### Execution bounds -/

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F] [DagCodeFamilyPrev F]
  {members : F → ℕ → ℕ → ℕ → List ℕ} {D : Dag WireExpr SubstExpr F} {K : DagCache}

/-- Every call on node `i` returns the answer of `Dag.outPreimagesDesc` with the `Dag.allGates`
table, a list of at most `cap` outputs, within `steps` steps. This holds for every node fuel
`fuel` with `i < fuel ≤ D.nodes.length`, every wire `w`, every frame stack `ks`, and every wire
cap `wireCap` with `dagWireCap D K ≤ wireCap` and `w + fuel * K.outputs.foldl max 0 ≤ wireCap`. -/
def PreExecBound (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (outSteps cap i steps : ℕ) : Prop :=
  ∀ fuel w wireCap ks, i < fuel → fuel ≤ D.nodes.length →
    dagWireCap D K ≤ wireCap → w + fuel * K.outputs.foldl max 0 ≤ wireCap →
    PreReturns members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩ steps
      (.call fuel i w ks) ks (D.outPreimagesDesc K D.allGates fuel i w)

omit [DagCodeFamilyPrev F] in
private theorem PreReturns.mono {par : PrePar F} {budget budget' : ℕ} {start : PreState}
    {ks : List PreCont} {answer : Option (List ℕ)}
    (h : PreReturns members par budget start ks answer) (hle : budget ≤ budget') :
    PreReturns members par budget' start ks answer := by
  cases answer with
  | none => obtain ⟨s, hs, hr⟩ := h; exact ⟨s, hs.trans hle, hr⟩
  | some os => obtain ⟨hlen, s, hs, hr⟩ := h; exact ⟨hlen, s, hs.trans hle, hr⟩

/-- An execution bound remains one for a larger budget. -/
theorem PreExecBound.mono {outSteps cap i s₁ s₂ : ℕ}
    (h : PreExecBound members D K outSteps cap i s₁) (hle : s₁ ≤ s₂) :
    PreExecBound members D K outSteps cap i s₂ := fun fuel w wireCap ks hf hfn hwc hw =>
  (h fuel w wireCap ks hf hfn hwc hw).mono hle

/-- Under `PreExecBound` at node `i < fuel ≤ D.nodes.length`, `outPreimagesBounded` with the
`Dag.allGates` table returns `Dag.outPreimagesDesc`. -/
theorem outPreimagesBounded_eq {outSteps cap steps fuel i w : ℕ}
    (hExec : PreExecBound members D K outSteps cap i steps)
    (hi : i < fuel) (hfn : fuel ≤ D.nodes.length) :
    outPreimagesBounded members D K D.allGates outSteps cap steps fuel i w =
      some (D.outPreimagesDesc K D.allGates fuel i w) := by
  have h := hExec fuel w (preWireCap D K fuel w) [] hi hfn
    (by unfold preWireCap; omega) (by unfold preWireCap; omega)
  unfold outPreimagesBounded
  rcases hv : D.outPreimagesDesc K D.allGates fuel i w with _ | os <;> rw [hv] at h <;>
    [obtain ⟨s, hs, hrun⟩ := h; obtain ⟨-, s, hs, hrun⟩ := h] <;>
    rw [← Nat.sub_add_cancel hs, Function.iterate_trans hrun (Function.iterate_fixed rfl _)]

section Rules

variable (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
include hD hB hK

private theorem all_le_wireCap_of_outPre {fuel i w wireCap : ℕ} {os : List ℕ}
    (hi : i < fuel) (hwc : dagWireCap D K ≤ wireCap)
    (hres : D.outPreimagesDesc K D.allGates fuel i w = some os) :
    (os.all fun v => decide (v ≤ wireCap)) = true := by
  rw [List.all_eq_true]
  intro o ho
  have hlt := ((D.outPreimagesDesc_spec hD hB hK fuel i hi w os hres o).1 ho).1
  have hko := dagWireCap_outputCount_lt (D := D) (K := K) (j := i)
  rw [(hK i).2.1] at hko
  exact decide_eq_true (by omega)

private theorem preRetList_of_outPre {fuel i w cap wireCap : ℕ} {os : List ℕ}
    {ks : List PreCont} (hi : i < fuel) (hwc : dagWireCap D K ≤ wireCap)
    (hres : D.outPreimagesDesc K D.allGates fuel i w = some os) (hlen : os.length ≤ cap) :
    preRetList cap wireCap os ks = .ret (some os) ks := by
  simp only [preRetList, hlen, all_le_wireCap_of_outPre hD hB hK hi hwc hres, and_self,
    ↓reduceIte]

private theorem preRunStep_noSubst_short {outSteps cap wireCap fuel i w : ℕ}
    {ks : List PreCont} (hi : i < fuel) (hwCap : w ≤ wireCap)
    (hsh : (D.noSubst.getD i false && decide (D.inputs i + K.size i ≤ w)) = true) :
    D.outPreimagesDesc K D.allGates fuel i w = some [] ∧
      (preRunStep members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩)^[1]
        (.call fuel i w ks) = .ret (some []) ks := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
  refine ⟨Dag.outPreimagesDesc_eq_some_nil_of_noSubst hD hB hK hi hsh.1 hsh.2, ?_⟩
  cases fuel with
  | zero => omega
  | succ f =>
    simp only [Function.iterate_one, preRunStep, preCallStep, hwCap, hsh.1, hsh.2, decide_true,
      Bool.and_self, ↓reduceIte]

omit hD hB hK in
private theorem PreExecBound.tailCall {outSteps cap steps budget c f u wireCap : ℕ}
    {ks : List PreCont} {start : PreState}
    (hC : PreExecBound members D K outSteps cap c steps)
    (hStep : preRunStep members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩ start =
      .call f c u ks)
    (hc : c < f) (hf : f ≤ D.nodes.length) (hwc : dagWireCap D K ≤ wireCap)
    (hu : u + f * K.outputs.foldl max 0 ≤ wireCap) (hs : steps + 1 ≤ budget) :
    PreReturns members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩ budget start ks
      (D.outPreimagesDesc K D.allGates f c u) := by
  have run := hC f u wireCap ks hc hf hwc hu
  rcases hv : D.outPreimagesDesc K D.allGates f c u with _ | os <;> rw [hv] at run
  · obtain ⟨s, ht, hr⟩ := run
    exact ⟨s + 1, by omega, by rw [Function.iterate_succ_apply, hStep, hr]⟩
  · obtain ⟨hlen, s, ht, hr⟩ := run
    exact ⟨hlen, s + 1, by omega, by rw [Function.iterate_succ_apply, hStep, hr]⟩

private theorem PreExecBound.mapAdd {outSteps cap steps budget i w c f u wireCap off : ℕ}
    {ks : List PreCont} (hC : PreExecBound members D K outSteps cap c steps)
    (hStep : preRunStep members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩
      (.call (f + 1) i w ks) = .call f c u (.mapAdd off :: ks))
    (hEq : D.outPreimagesDesc K D.allGates (f + 1) i w =
      (D.outPreimagesDesc K D.allGates f c u).map (·.map (off + ·)))
    (hi : i < f + 1) (hc : c < f) (hf : f ≤ D.nodes.length) (hwc : dagWireCap D K ≤ wireCap)
    (hu : u + f * K.outputs.foldl max 0 ≤ wireCap) (hs : steps + 2 ≤ budget) :
    PreReturns members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩ budget
      (.call (f + 1) i w ks) ks (D.outPreimagesDesc K D.allGates (f + 1) i w) := by
  have run := hC.tailCall hStep hc hf hwc hu le_rfl
  rw [hEq]
  rcases hv : D.outPreimagesDesc K D.allGates f c u with _ | os <;> rw [hv] at run
  · obtain ⟨s, ht, hr⟩ := run
    exact ⟨s, by omega, hr⟩
  · obtain ⟨hlen, s, ht, hr⟩ := run
    have hlen' : (os.map (off + ·)).length ≤ cap := by simpa only [List.length_map] using hlen
    refine ⟨hlen', s + 1, by omega, ?_⟩
    rw [Function.iterate_succ_apply', hr]
    exact preRetList_of_outPre hD hB hK hi hwc (by rw [hEq, hv]; rfl) hlen'

-- All rules use positive fuel and return at once on a wire past the inputs and gates of a
-- substitution-free node. Only the remaining case depends on the node.
private theorem PreExecBound.of_not_short {outSteps cap i steps : ℕ} (hs : 1 ≤ steps)
    (h : ∀ (f w wireCap : ℕ) (ks : List PreCont), i < f + 1 → f + 1 ≤ D.nodes.length →
      dagWireCap D K ≤ wireCap → w + (f + 1) * K.outputs.foldl max 0 ≤ wireCap →
      i < D.nodes.length → w ≤ wireCap →
      ¬ (D.noSubst.getD i false && decide (D.inputs i + K.size i ≤ w)) = true →
      PreReturns members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩ steps
        (.call (f + 1) i w ks) ks (D.outPreimagesDesc K D.allGates (f + 1) i w)) :
    PreExecBound members D K outSteps cap i steps := by
  intro fuel w wireCap ks hi hfn hwc hw
  have hwCap : w ≤ wireCap := by omega
  by_cases hsh : (D.noSubst.getD i false && decide (D.inputs i + K.size i ≤ w)) = true
  · obtain ⟨hnil, hstep⟩ := preRunStep_noSubst_short (members := members) (outSteps := outSteps)
      (cap := cap) (ks := ks) hD hB hK hi hwCap hsh
    rw [hnil]
    exact ⟨Nat.zero_le _, 1, hs, hstep⟩
  · cases fuel with
    | zero => omega
    | succ f => exact h f w wireCap ks hi hfn hwc hw (hi.trans_le hfn) hwCap hsh

private theorem PreReturns.of_ret {outSteps cap wireCap fuel i w steps : ℕ} {os : List ℕ}
    {ks : List PreCont} (hi : i < fuel) (hwc : dagWireCap D K ≤ wireCap) (hs : 1 ≤ steps)
    (hres : D.outPreimagesDesc K D.allGates fuel i w = some os) (hlen : os.length ≤ cap)
    (hStep : preRunStep members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩
      (.call fuel i w ks) = preRetList cap wireCap os ks) :
    PreReturns members ⟨D, K, D.allGates, D.noSubst, outSteps, cap, wireCap⟩ steps
      (.call fuel i w ks) ks (D.outPreimagesDesc K D.allGates fuel i w) := by
  rw [hres]
  exact ⟨hlen, 1, hs, by
    rw [Function.iterate_one, hStep]; exact preRetList_of_outPre hD hB hK hi hwc hres hlen⟩

omit hD hB hK [DagCodeFamilyPrev F] in
private theorem PreReturns.of_nil {par : PrePar F} {steps : ℕ} {start : PreState}
    {ks : List PreCont} {res : Option (List ℕ)} (hs : 1 ≤ steps) (hres : res = some [])
    (hStep : preRunStep members par start = .ret (some []) ks) :
    PreReturns members par steps start ks res := by
  rw [hres]; exact ⟨Nat.zero_le _, 1, hs, by rw [Function.iterate_one, hStep]⟩

/-- At a leaf whose answers have at most `cap` outputs, one step suffices. -/
theorem preExecBound_leaf {outSteps cap i n : ℕ} {cd : List (Op × List ℕ) × List ℕ}
    (hx : D.nodes[i]? = some (.leaf n cd)) (hOut : D.OutPreBound K i cap) :
    PreExecBound members D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc _ _ hwCap hsh => by
    obtain ⟨os, hres, hlen⟩ := hOut (f + 1) w hi hfn
    refine PreReturns.of_ret hD hB hK hi hwc le_rfl hres hlen ?_
    simp only [Dag.outPreimagesDesc, hx, Option.some.injEq] at hres
    simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx, hres]

/-- At a wiring with a non-degenerate wire map `e` with `e.fanout ≤ cap`, one step suffices. -/
theorem preExecBound_wire {outSteps cap i n m : ℕ} {e : WireExpr}
    (hx : D.nodes[i]? = some (.wire n m e)) (hnd : e.Nondeg) (hfan : e.fanout ≤ cap) :
    PreExecBound members D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi _ hwc _ _ hwCap hsh =>
    PreReturns.of_ret hD hB hK hi hwc le_rfl (by simp only [Dag.outPreimagesDesc, hx])
      ((WireExpr.length_preimages_le hnd w m).trans hfan)
      (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx,
        wirePreimagesBounded_eq hnd hfan])

/-- At a substitution with a non-degenerate map `ρ` with `ρ.candFanout ≤ cap`, one step
suffices. -/
theorem preExecBound_subst {outSteps cap i n m : ℕ} {ρ : SubstExpr}
    (hx : D.nodes[i]? = some (.subst n m ρ)) (hnd : ρ.Nondeg) (hfan : ρ.candFanout ≤ cap) :
    PreExecBound members D K outSteps cap i 1 := fun fuel w wireCap ks hi _ hwc hw => by
  have hwCap : w ≤ wireCap := by omega
  have hnsF : D.noSubst.getD i false = false := by
    rw [hD.noSubst_eq hx]; rfl
  cases fuel with
  | zero => omega
  | succ f =>
    by_cases hwn : w < n
    · exact PreReturns.of_ret hD hB hK hi hwc le_rfl
        (by simp only [Dag.outPreimagesDesc, hx, hwn, ↓reduceIte])
        (((SubstExpr.length_preimages_le hnd w m).trans ρ.fanout_le_candFanout).trans hfan)
        (by simp only [preRunStep, preCallStep, hwCap, hnsF, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, hx, hwn, substPreimagesBounded_eq hnd hfan])
    · by_cases hconst : w < n + 2
      · simp only [Dag.outPreimagesDesc, hx, hwn, hconst, ↓reduceIte]
        exact ⟨1, le_rfl, by simp only [Function.iterate_one, preRunStep, preCallStep, hwCap,
          hnsF, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hx, hwn, hconst]⟩
      · exact PreReturns.of_nil le_rfl
          (by simp only [Dag.outPreimagesDesc, hx, hwn, hconst, ↓reduceIte])
          (by simp only [preRunStep, preCallStep, hwCap, hnsF, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, hx, hwn, hconst])

/-- At a propagation layer, one step suffices when `1 ≤ cap`. -/
theorem preExecBound_propagate {outSteps cap i count : ℕ}
    (hx : D.nodes[i]? = some (.propagate count)) (hcap : 1 ≤ cap) :
    PreExecBound members D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi _ hwc _ _ hwCap hsh => by
    by_cases hp :
        2 * count + 2 ≤ w ∧ (w - 2 * count) % 2 = 0 ∧ (w - 2 * count) / 2 - 1 < count
    · exact PreReturns.of_ret hD hB hK hi hwc le_rfl
        (by simp only [Dag.outPreimagesDesc, hx, hp.1, hp.2.1, hp.2.2, and_self, ↓reduceIte]; rfl)
        (by simp [hcap])
        (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx,
          hp.1, hp.2.1, hp.2.2, and_self])
    · exact PreReturns.of_nil le_rfl
        (by simp only [Dag.outPreimagesDesc, hx, hp, ↓reduceIte])
        (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx,
          hp])

/-- At an appended family whose answers have at most `cap` outputs, one step suffices when the
query `members` agrees with `DagCodeFamilyPrev.inputMembers` on the family's input wires. -/
theorem preExecBound_pi {outSteps cap i n k : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (.pi n k fam))
    (hmem : ∀ w < n, members fam n k w = DagCodeFamilyPrev.inputMembers fam n k w)
    (hOut : D.OutPreBound K i cap) :
    PreExecBound members D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi hfn hwc _ _ hwCap hsh => by
    obtain ⟨os, hres, hlen⟩ := hOut (f + 1) w hi hfn
    have hres0 := hres
    rw [hres]
    refine ⟨hlen, 1, le_rfl, ?_⟩
    simp only [Function.iterate_one, preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true,
      ↓reduceIte, hx]
    simp only [Dag.outPreimagesDesc, hx] at hres
    split_ifs at hres ⊢ with hnw
    · cases hres; exact preRetList_of_outPre hD hB hK hi hwc hres0 hlen
    · cases hres; rfl
    · cases hres; rw [hmem w (by omega)]
      exact preRetList_of_outPre hD hB hK hi hwc hres0 hlen

/-- At a balanced node of at least one member with at most `cap` outputs, one step suffices when
each output descent at the node has a budget of at least `dagOutSteps D i` steps. -/
theorem preExecBound_balanced_pos {outSteps cap i n op unit k : ℕ} {fam : F}
    (hx : D.nodes[i]? = some (.balanced n op unit k fam)) (hk : 1 ≤ k)
    (houts : K.outputCount i ≤ cap) (hOS : dagOutSteps D i ≤ outSteps) :
    PreExecBound members D K outSteps cap i 1 :=
  PreExecBound.of_not_short hD hB hK le_rfl fun f w wireCap ks hi _ hwc _ _ hwCap hsh => by
    have hk0 : k ≠ 0 := Nat.one_le_iff_ne_zero.mp hk
    refine PreReturns.of_ret hD hB hK hi hwc le_rfl
      (by simp only [Dag.outPreimagesDesc, hx, hk0, ↓reduceIte]; rfl)
      ((List.length_filter_le _ _).trans (by rw [List.length_range]; exact houts)) ?_
    have hhigh : ((List.range (cap - K.outputCount i)).map (K.outputCount i + ·)).filter
        (fun o => decide (o < K.outputCount i) &&
          (outDescBounded D K outSteps (f + 1) i o == some (some w))) = [] :=
      List.filter_eq_nil_iff.mpr fun o ho => by
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp ho
        simp
    have hfilt : (List.range cap).filter (fun o => decide (o < K.outputCount i) &&
        (outDescBounded D K outSteps (f + 1) i o == some (some w))) =
        (List.range (K.outputCount i)).filter fun o => D.outDesc K (f + 1) i o == some w := by
      rw [show cap = K.outputCount i + (cap - K.outputCount i) by omega, List.range_add,
        List.filter_append, hhigh, List.append_nil]
      refine List.filter_congr fun o ho => ?_
      rw [outDescBounded_eq hD hB hK hi hOS, decide_eq_true (List.mem_range.mp ho), Bool.true_and]
      cases D.outDesc K (f + 1) i o <;> simp
    simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx, hk0]
    rw [ite_eq_left houts, hfilt]

/-- At a parallel pair whose children have execution bounds `sa` and `sb`, `max sa sb + 2` steps
suffice. -/
theorem preExecBound_parallel {outSteps cap i n p a b sa sb : ℕ}
    (hx : D.nodes[i]? = some (.parallel n p a b))
    (hA : PreExecBound members D K outSteps cap a sa)
    (hB' : PreExecBound members D K outSteps cap b sb) :
    PreExecBound members D K outSteps cap i (max sa sb + 2) :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw _ hwCap hsh => by
    have haLt : a < i := hD.lt hx (by simp [DagNode.children])
    have hbLt : b < i := hD.lt hx (by simp [DagNode.children])
    have hfMul : f * K.outputs.foldl max 0 ≤ (f + 1) * K.outputs.foldl max 0 :=
      Nat.mul_le_mul_right _ (Nat.le_succ f)
    by_cases h1 : w < n
    · simp only [Dag.outPreimagesDesc, hx, h1, ↓reduceIte]
      exact hA.tailCall (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true,
        ↓reduceIte, hx, h1]) (by omega) (by omega) hwc (by omega) (by omega)
    · by_cases h2 : w < n + p
      · exact PreExecBound.mapAdd hD hB hK hB'
          (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte,
            hx, h1, h2]; rfl)
          (by simp only [Dag.outPreimagesDesc, hx, h1, h2, ↓reduceIte])
          hi (by omega) (by omega) hwc (by omega) (by omega)
      · by_cases h3 : w < n + p + K.size a
        · simp only [Dag.outPreimagesDesc, hx, h1, h2, h3, ↓reduceIte]
          exact hA.tailCall (by simp only [preRunStep, preCallStep, hwCap, hsh,
            Bool.false_eq_true, ↓reduceIte, hx, h1, h2, h3]) (by omega) (by omega) hwc
            (by omega) (by omega)
        · exact PreExecBound.mapAdd hD hB hK hB'
            (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte,
              hx, h1, h2, h3]; rfl)
            (by simp only [Dag.outPreimagesDesc, hx, h1, h2, h3, ↓reduceIte])
            hi (by omega) (by omega) hwc (by omega) (by omega)

/-- At copies of a node with execution bound `sc`, `sc + 2` steps suffice. -/
theorem preExecBound_replicate {outSteps cap i n k c sc : ℕ}
    (hx : D.nodes[i]? = some (.replicate n k c))
    (hC : PreExecBound members D K outSteps cap c sc) :
    PreExecBound members D K outSteps cap i (sc + 2) :=
  PreExecBound.of_not_short hD hB hK (by omega) fun f w wireCap ks hi hfn hwc hw _ hwCap hsh => by
    have hcLt : c < i := hD.lt hx (by simp [DagNode.children])
    have hfMul : f * K.outputs.foldl max 0 ≤ (f + 1) * K.outputs.foldl max 0 :=
      Nat.mul_le_mul_right _ (Nat.le_succ f)
    by_cases h1 : w < k * n
    · exact PreExecBound.mapAdd hD hB hK hC
        (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx,
          h1]; rfl)
        (by simp only [Dag.outPreimagesDesc, hx, h1, ↓reduceIte])
        hi (by omega) (by omega) hwc (by have := Nat.mod_le w n; omega) le_rfl
    · by_cases h2 : 0 < K.size c ∧ (w - k * n) / K.size c < k
      · have hkn : n ≤ k * n := Nat.le_mul_of_pos_left n
          (Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at h2)
        have hmod := Nat.mod_le (w - k * n) (K.size c)
        exact PreExecBound.mapAdd hD hB hK hC
          (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte, hx,
            h1, h2.1, h2.2, and_self, show n + (w - k * n) % K.size c ≤ wireCap by omega]; rfl)
          (by simp only [Dag.outPreimagesDesc, hx, h1, h2.1, h2.2, and_self, ↓reduceIte])
          hi (by omega) (by omega) hwc (by omega) le_rfl
      · exact PreReturns.of_nil (by omega)
          (by simp only [Dag.outPreimagesDesc, hx, h1, h2, ↓reduceIte])
          (by simp only [preRunStep, preCallStep, hwCap, hsh, Bool.false_eq_true, ↓reduceIte,
            hx, h1, h2])

end Rules

end Cslib.Circuits.Boolean
