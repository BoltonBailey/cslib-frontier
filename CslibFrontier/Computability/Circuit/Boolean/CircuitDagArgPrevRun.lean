/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPreRun
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPredRun
public import CslibFrontier.Computability.Circuit.Boolean.CircuitDagPrevSearch
import CslibFrontier.Foundations.Logic.Function.Iterate

/-!
# A frame-stack machine for the previous argument slot reading a wire

`Dag.argPrevDesc` finds the last argument slot before a cutoff `k` of a `Dag` node that reads a
wire `w`, with a step budget. It recurses into the children of the node, and at a balanced node
into the halves of an interval of members through `dagBalArgPrev`, which in turn calls the search
on the operator node. `argPrevStep` runs both searches as one machine whose state carries an
explicit stack of `ArgPrevCont` frames, so that the search becomes an iterated step function. A
state is a call on a node (`ArgPrevState.call`), a call on an interval of a balanced node
(`ArgPrevState.balCall`), or a return of an answer and the remaining budget (`ArgPrevState.ret`).

The machine takes the sub-searches that the recursion leaves to other definitions from their
step-bounded machines: the output preimages and the predicate search (at fallback budget `4`) at a
composition from `outPreimagesBounded` and `argPrevPredBounded`, and the outputs of a balanced
node from `dagBalOutBounded`. At an appended family it lists the members that may read an input
wire with a query `members`, in place of `DagCodeFamilyPrev.inputMembers`, as `preCallStep` does.
A list of at most `2 * cap` operator outputs costs at most `4 * cap + 5` steps, so
`argPrevBounded` runs the machine for `4 * cap + 5` steps per unit of budget.

## Main definitions

* `ArgPrevCont`, `ArgPrevState`, `ArgPrevPar`: the frames, states and parameters of the machine.
* `argPrevRetStep`, `argPrevCallStep`, `argPrevBalStep`, `argPrevStep`: a return step, a call
  step on a node, a call step on an interval of a balanced node, and one step of the machine.
* `ArgPrevReturns`: a run returns a given answer within a step budget.
* `argPrevBounded`: the search by the machine, with a step budget linear in the search budget.
* `ArgPrevRunOk`: the conditions on the `Dag`, its cache and the parameters under which the machine
  agrees with `Dag.argPrevDesc`.

## Main results

* `argPrevStep_balCall_exact`: on a `Dag` whose children precede their parents, with bounded
  wires and a valid cache, at a balanced node whose output descents fit in `outSteps` steps and
  whose operator has at most `cap` outputs, a call on an interval of members returns the answer
  of `dagBalArgPrev`, if every call on the operator returns the answer of a search `opPrev`.
* `argPrevStep_call_exact`: under `ArgPrevRunOk`, a call on a node returns the answer of
  `Dag.argPrevDesc` at fallback budget `4`, within `S ≥ 4 * cap + 5` steps per unit of budget spent.
* `argPrevBounded_eq`: under `ArgPrevRunOk`, `argPrevBounded` gives the answer of
  `Dag.argPrevDesc` at fallback budget `4`.
-/

@[expose] public section

namespace Cslib.Circuits.Boolean

open Cslib.Algorithms.Lean

/-! ### The machine -/

/-- Frames of the argument-slot machine. Each turns the answer of a child search into an answer
of its parent. -/
inductive ArgPrevCont
  /-- Shift a hit by `off` argument slots. -/
  | shift (off : ℕ)
  /-- At an append whose first part `c` has `Ac` argument slots, after the search of the second
  part: shift a hit by `Ac`, and after a miss search `c` for wire `w` below `Ac`, with node fuel
  `fuel`. -/
  | appFallback (fuel c w Ac : ℕ)
  /-- At a composition of `d` after `c`, where `c` has `Ac` argument slots: keep the largest
  answer `acc` of the searches of `d` below `lim` so far, and search `d` at the outputs `os` of
  `c` still to be visited. Then shift a hit by `Ac`, and after a miss search `c` for wire `w`
  below `Ac`, with node fuel `fuel`. -/
  | compList (fuel c d w Ac lim : ℕ) (acc : PrevResult) (os : List ℕ)
  /-- At the interval `[lo, lo + len)` of balanced node `balNode` with operator `op`, interval
  fuel `balFuel` and cutoff `k`: keep the largest answer `acc` of the searches of `op` so far, and
  search `op` at the outputs `os` still to be visited. Then shift a hit by `aL + aR`, the argument
  slots of the two halves, and after a miss search the halves. `mode` is `0` if `w` is a gate of
  the right half, which has `sL` gates before it, `1` if `w` is a gate of the left half, and `2`
  if `w` is an input wire, which the members `ts` may read. -/
  | balOpList (balNode fuel balFuel lo len w k : ℕ) (ts : List ℕ)
      (mode aL aR sL op : ℕ) (acc : PrevResult) (os : List ℕ)
  /-- After the search of the right half of an interval of balanced node `balNode`: shift a hit
  by `aL`, and after a miss search the left half `[lo, lo + mid)` for wire `w` below its `aL`
  argument slots. -/
  | balLeftFallback (balNode fuel balFuel lo mid w aL : ℕ) (ts : List ℕ)

/-- States of the argument-slot machine. -/
inductive ArgPrevState
  /-- Search node `i` for the last argument slot below `k` reading wire `w`, with node fuel
  `fuel` and budget `rem`, then pass the answer to the frames `ks`. -/
  | call (fuel rem i w k : ℕ) (ks : List ArgPrevCont)
  /-- Search the interval `[lo, lo + len)` of balanced node `balNode` for the last argument slot
  below `k` reading wire `w`, with interval fuel `balFuel`, node fuel `fuel` for the operator and
  budget `rem`, then pass the answer to the frames `ks`. The members `ts` may read an input
  wire. -/
  | balCall (balNode fuel balFuel rem lo len w k : ℕ) (ts : List ℕ) (ks : List ArgPrevCont)
  /-- Pass the answer `val` and the remaining budget `rem` to the frames `ks`. -/
  | ret (val : PrevResult) (rem : ℕ) (ks : List ArgPrevCont)

/-- Parameters of the argument-slot machine. -/
structure ArgPrevPar (F : Type*) where
  /-- The circuit DAG. -/
  dag : Dag WireExpr SubstExpr F
  /-- The cache of `dag`. -/
  cache : DagCache
  /-- The `Dag.allGates` table of `dag`. -/
  allGates : List Bool
  /-- The step budget of each output descent. -/
  outSteps : ℕ
  /-- The cap on the number of outputs searched at a composition or a balanced operator. -/
  cap : ℕ
  /-- The step budget of each output-preimage search. -/
  preSteps : ℕ

/-- Return a hit shifted by `off`, return `unknown`, and continue with `retry` after a miss. -/
def ArgPrevState.resume (val : PrevResult) (off rem : ℕ) (ks : List ArgPrevCont)
    (retry : ArgPrevState) : ArgPrevState :=
  match val with
  | .hit j => .ret (.hit (off + j)) rem ks
  | .unknown => .ret .unknown rem ks
  | .miss => retry

/-- The outputs `o < min cap oLen` of the balanced code of the members `[lo, lo + len)` of node
`balNode` that carry wire `target`, found by `dagBalOutBounded` with `outSteps` steps, node fuel
`f` and interval fuel `bf`. -/
def balOutPreList {W S F : Type*} [DagWireMap W] [DagSubstMap S] [DagCodeFamily F]
    [DagCodeFamilySums F] (D : Dag W S F) (K : DagCache) (outSteps cap f balNode bf lo len
    target oLen : ℕ) : List ℕ :=
  (List.range (min cap oLen)).filter fun o =>
    dagBalOutBounded D K outSteps f balNode bf lo len o == some target

/-- One return step: pass the answer `val` and the remaining budget `rem` to the frame `k0`,
then to the frames `ks`. -/
def argPrevRetStep (val : PrevResult) (rem : ℕ) (k0 : ArgPrevCont) (ks : List ArgPrevCont) :
    ArgPrevState :=
  match k0 with
  | .shift off => .ret (val.shift off) rem ks
  | .appFallback fuel c w Ac => .resume val Ac rem ks (.call fuel rem c w Ac ks)
  | .compList fuel c d w Ac lim acc os =>
    let acc' := acc.max val
    match os with
    | o' :: os' => .call fuel rem d o' lim (.compList fuel c d w Ac lim acc' os' :: ks)
    | [] => .resume acc' Ac rem ks (.call fuel rem c w Ac ks)
  | .balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc os =>
    let acc' := acc.max val
    match os with
    | o' :: os' =>
      .call fuel rem op o' (k - (aL + aR))
        (.balOpList balNode fuel balFuel lo len w k ts mode aL aR sL op acc' os' :: ks)
    | [] =>
      .resume acc' (aL + aR) rem ks <|
        let mid := len / 2
        let lenR := len - mid
        if mode = 0 then
          if k ≤ aL then .ret .miss rem ks
          else .balCall balNode fuel balFuel rem (lo + mid) lenR (w - sL) (min aR (k - aL)) ts
            (.shift aL :: ks)
        else if mode = 1 then
          .balCall balNode fuel balFuel rem lo mid w (min k aL) ts ks
        else
          if k ≤ aL then .balCall balNode fuel balFuel rem lo mid w k ts ks
          else .balCall balNode fuel balFuel rem (lo + mid) lenR w (min aR (k - aL))
            ts (.balLeftFallback balNode fuel balFuel lo mid w aL ts :: ks)
  | .balLeftFallback balNode fuel balFuel lo mid w aL ts =>
    .resume val aL rem ks (.balCall balNode fuel balFuel rem lo mid w aL ts ks)

variable {F : Type*} [DagCodeFamily F] [DagCodeFamilySums F]

/-- One call step on node `i`, wire `w` and cutoff `k`, with node fuel `f + 1` and budget
`r + 1`. The members of an appended family `fam` on `n` inputs with `m` members that may read an
input wire `w` are `members fam n m w`, as in `preCallStep`. A composition lists the outputs of
its earlier part that carry `w` with `outPreimagesBounded`, and searches its later part at each
of at most `par.cap` of them. If the list is not available, it runs the predicate search
`argPrevPredBounded` with fallback budget `4`. -/
def argPrevCallStep (members : F → ℕ → ℕ → ℕ → List ℕ) (par : ArgPrevPar F) (f r i w k : ℕ)
    (ks : List ArgPrevCont) : ArgPrevState :=
  if k = 0 then .ret .miss r ks
  else match par.dag.nodes[i]? with
  | none | some (.wire ..) | some (.subst ..) => .ret .miss r ks
  | some (.leaf _ cd) =>
    .ret (PrevResult.ofOption (listPrevIdx? (argWires cd) (· == w) k)) r ks
  | some (.gen _ fam t) =>
    .ret (PrevResult.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam t)) (· == w) k))
      r ks
  | some (.propagate count) => .ret (PrevResult.ofOption (dagPropagatePrev count w k)) r ks
  | some (.append n c d) =>
    let Ac := par.cache.arity c
    let sc := par.cache.size c
    if n ≤ w ∧ w < n + sc then .call f r c w (min k Ac) ks
    else if n + sc ≤ w then
      if k ≤ Ac then .ret .miss r ks
      else .call f r d (w - sc) (k - Ac) (.shift Ac :: ks)
    else
      if k ≤ Ac then .call f r c w k ks
      else .call f r d w (k - Ac) (.appFallback f c w Ac :: ks)
  | some (.parallel n p a b) =>
    let Aa := par.cache.arity a
    let sa := par.cache.size a
    if w < n then .call f r a w (min k Aa) ks
    else if w < n + p then
      if k ≤ Aa then .ret .miss r ks
      else .call f r b (w - n) (k - Aa) (.shift Aa :: ks)
    else if w < n + p + sa then .call f r a (w - p) (min k Aa) ks
    else
      if k ≤ Aa then .ret .miss r ks
      else .call f r b (w - n - sa) (k - Aa) (.shift Aa :: ks)
  | some (.replicate n m c) =>
    let Ac := par.cache.arity c
    let sc := par.cache.size c
    if Ac = 0 ∨ m = 0 then .ret .miss r ks
    else if w < m * n then
      if n = 0 then .ret .miss r ks
      else
        let q := w / n
        if k ≤ q * Ac then .ret .miss r ks
        else .call f r c (w % n) (min Ac (k - q * Ac)) (.shift (q * Ac) :: ks)
    else
      if sc = 0 then .ret .miss r ks
      else
        let q := (w - m * n) / sc
        if m ≤ q ∨ k ≤ q * Ac then .ret .miss r ks
        else .call f r c (n + (w - m * n) % sc) (min Ac (k - q * Ac)) (.shift (q * Ac) :: ks)
  | some (.pi n m fam) =>
    if n ≤ w then
      let g := w - n
      if g < memberSizeSum fam m then
        let t := locateBlock (memberSizeSum fam) m g
        let aOff := memberAritySum fam t
        if k ≤ aOff then .ret .miss r ks
        else
          let mem := DagCodeFamily.member fam t
          let lim := min (dagArity mem.1) (k - aOff)
          .ret (PrevResult.ofOption ((listPrevIdx? (argWires mem)
            (· == w - memberSizeSum fam t) lim).map (aOff + ·))) r ks
      else .ret .miss r ks
    else
      let ts := (members fam n m w).filter (· < m)
      let res := (ts.map fun t =>
        let aOff := memberAritySum fam t
        if k ≤ aOff then none
        else
          let mem := DagCodeFamily.member fam t
          (listPrevIdx? (argWires mem) (· == w) (min (dagArity mem.1) (k - aOff))).map
            (aOff + ·)).foldr max none
      .ret (PrevResult.ofOption res) r ks
  | some (.comp n d c) =>
    let Ac := par.cache.arity c
    let sc := par.cache.size c
    if n + sc ≤ w then
      if k ≤ Ac then .ret .miss r ks
      else .call f r d (par.cache.outputCount c + (w - (n + sc))) (k - Ac) (.shift Ac :: ks)
    else if k ≤ Ac then .call f r c w k ks
    else
      match outPreimagesBounded members par.dag par.cache par.allGates par.outSteps par.cap
          par.preSteps f c w with
      | some (some []) => .call f r c w Ac ks
      | some (some (o0 :: os')) =>
        if (o0 :: os').length ≤ par.cap ∧
            (o0 :: os').all (fun o => decide (o ≤ preWireCap par.dag par.cache f w)) then
          .call f r d o0 (k - Ac) (.compList f c d w Ac (k - Ac) .miss os' :: ks)
        else .ret .unknown r ks
      | some none =>
        let sup := par.dag.outSupportDesc par.cache f c w
        let pred := argPrevPredBounded 4 par.dag par.cache par.allGates par.outSteps
          par.dag.nodes.length f d [.out c none] w sup.1 sup.2 (k - Ac)
        .resume pred Ac r ks (.call f r c w Ac ks)
      | none => .ret .unknown r ks
  | some (.balanced n _ unit m fam) =>
    if m = 0 then .call f r unit w k ks
    else
      let ts := if w < n then (members fam n m w).filter (· < m) else []
      .balCall i f (dagBalFuel m) r 0 m w k ts ks

/-- One call step on the interval `[lo, lo + len)` of balanced node `balNode`, wire `w` and
cutoff `k`, with interval fuel `bf + 1` and budget `r + 1`. An interval of one member reads the
family. Otherwise the step searches the operator at the outputs of the halves that carry `w`,
found by `balOutPreList` with the cap `par.cap`, and pushes a `ArgPrevCont.balOpList` frame that
searches the halves after a miss. -/
def argPrevBalStep (par : ArgPrevPar F) (balNode fuel bf r lo len w k : ℕ) (ts : List ℕ)
    (ks : List ArgPrevCont) : ArgPrevState :=
  if k = 0 then .ret .miss r ks
  else match par.dag.nodes[balNode]? with
  | some (.balanced n op _ _ fam) =>
    if len ≤ 1 then
      .ret (PrevResult.ofOption (listPrevIdx? (argWires (DagCodeFamily.member fam lo)) (· == w) k))
        r ks
    else
      let mid := len / 2
      let lenR := len - mid
      let sL := dagBalSize (par.cache.size op) fam lo mid
      let sR := dagBalSize (par.cache.size op) fam (lo + mid) lenR
      let oL := dagBalOutputs (par.cache.outputCount op) fam lo mid
      let oR := dagBalOutputs (par.cache.outputCount op) fam (lo + mid) lenR
      let aL := dagBalArity (par.cache.arity op) fam lo mid
      let aR := dagBalArity (par.cache.arity op) fam (lo + mid) lenR
      let outs (lo' len' target oLen : ℕ) := balOutPreList par.dag par.cache par.outSteps
        par.cap par.dag.nodes.length balNode bf lo' len' target oLen
      let search (mode : ℕ) (os : List ℕ) : ArgPrevState :=
        match if k ≤ aL + aR then [] else os with
        | [] =>
          .ret .miss r (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss [] :: ks)
        | o0 :: os' =>
          .call fuel r op o0 (k - (aL + aR))
            (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss os' :: ks)
      if n + sL + sR ≤ w then
        if k ≤ aL + aR then .ret .miss r ks
        else .call fuel r op (oL + oR + (w - (n + sL + sR))) (k - (aL + aR))
          (.shift (aL + aR) :: ks)
      else if n + sL ≤ w then
        if oR ≤ par.cap then search 0 ((outs (lo + mid) lenR (w - sL) oR).map (oL + ·))
        else .ret .unknown r ks
      else if n ≤ w then
        if oL ≤ par.cap then search 1 (outs lo mid w oL) else .ret .unknown r ks
      else if !(ts.any fun t => decide (lo ≤ t ∧ t < lo + len)) then .ret .miss r ks
      else if oL ≤ par.cap ∧ oR ≤ par.cap then
        search 2 (outs lo mid w oL ++ (outs (lo + mid) lenR w oR).map (oL + ·))
      else .ret .unknown r ks
  | _ => .ret .unknown r ks

/-- One step of the argument-slot machine. A return with an empty stack is stationary, and a
call without node fuel, interval fuel or budget answers `unknown`. -/
def argPrevStep (members : F → ℕ → ℕ → ℕ → List ℕ) (par : ArgPrevPar F) :
    ArgPrevState → ArgPrevState
  | .ret val rem [] => .ret val rem []
  | .ret val rem (k0 :: ks) => argPrevRetStep val rem k0 ks
  | .call 0 rem _ _ _ ks => .ret .unknown rem ks
  | .call (_ + 1) 0 _ _ _ ks => .ret .unknown 0 ks
  | .call (f + 1) (r + 1) i w k ks => argPrevCallStep members par f r i w k ks
  | .balCall _ _ 0 rem _ _ _ _ _ ks => .ret .unknown rem ks
  | .balCall _ _ (_ + 1) 0 _ _ _ _ _ ks => .ret .unknown 0 ks
  | .balCall balNode fuel (bf + 1) (r + 1) lo len w k ts ks =>
    argPrevBalStep par balNode fuel bf r lo len w k ts ks

/-- Within `S` steps for each unit of budget spent, plus `extra`, the run from `start` returns
the answer `answer.1` and the remaining budget `answer.2 ≤ rem` to the frames `ks`. -/
abbrev ArgPrevReturns (members : F → ℕ → ℕ → ℕ → List ℕ) (par : ArgPrevPar F) (S rem : ℕ)
    (ks : List ArgPrevCont) (start : ArgPrevState) (answer : PrevResult × ℕ) (extra : ℕ := 1) :
    Prop :=
  answer.2 ≤ rem ∧ ∃ s ≤ S * (rem - answer.2) + extra,
    (argPrevStep members par)^[s] start = .ret answer.1 answer.2 ks

/-! ### Runs that return -/

section Returns

variable {members : F → ℕ → ℕ → ℕ → List ℕ} {par : ArgPrevPar F} {S r : ℕ}
  {ks : List ArgPrevCont} {start child : ArgPrevState} {answer : PrevResult × ℕ}

private theorem ArgPrevReturns.done {v : PrevResult}
    (step : argPrevStep members par start = .ret v r ks) :
    ArgPrevReturns members par S (r + 1) ks start (v, r) :=
  ⟨Nat.le_succ _, 1, Nat.le_add_left _ _, step⟩

private theorem ArgPrevReturns.weaken {e₁ e₂ : ℕ}
    (h : ArgPrevReturns members par S r ks start answer e₁) (he : e₁ ≤ e₂) :
    ArgPrevReturns members par S r ks start answer e₂ :=
  ⟨h.1, h.2.imp fun _ ⟨time, eq⟩ => ⟨time.trans (Nat.add_le_add_left he _), eq⟩⟩

/-- A run of a child that a step from `start` reaches, within `S` steps once the child's allowance
`cost` is at most `S`, returns the same answer with one more unit of budget. -/
private theorem ArgPrevReturns.call {cost : ℕ}
    (run : ArgPrevReturns members par S r ks child answer cost) (room : cost ≤ S)
    (step : argPrevStep members par start = child) :
    ArgPrevReturns members par S (r + 1) ks start answer := by
  obtain ⟨le, s, time, eq⟩ := run
  refine ⟨le.trans (Nat.le_succ _), s + 1, ?_, ?_⟩
  · rw [Nat.succ_sub le, Nat.mul_succ]
    omega
  · rw [Function.iterate_succ_apply, step, eq]

/-- Popping a `ArgPrevCont.shift` frame costs one more step. -/
private theorem ArgPrevReturns.pop_shift {off e : ℕ}
    (run : ArgPrevReturns members par S r (.shift off :: ks) start answer e) :
    ArgPrevReturns members par S r ks start (answer.1.shift off, answer.2) (e + 1) := by
  obtain ⟨le, s, time, eq⟩ := run
  exact ⟨le, s + 1, by dsimp only; omega, by rw [Function.iterate_succ_apply', eq]; rfl⟩

/-- Both kinds of fallback first run the right child. Only a miss visits the left child. -/
private theorem ArgPrevReturns.fallback {off : ℕ} {frame : ArgPrevCont}
    {next : ℕ → ArgPrevState} {left : ℕ → PrevResult × ℕ}
    (right : ArgPrevReturns members par S r (frame :: ks) start answer)
    (onMiss : ∀ rem, ArgPrevReturns members par S rem ks (next rem) (left rem))
    (pop : ∀ v rem, argPrevStep members par (.ret v rem (frame :: ks)) =
      .resume v off rem ks (next rem)) :
    ArgPrevReturns members par S r ks start
      (match (generalizing := false) answer with
      | (.hit j, rem) => (.hit (off + j), rem)
      | (.unknown, rem) => (.unknown, rem)
      | (.miss, rem) => left rem) 4 := by
  obtain ⟨v, rem⟩ := answer
  obtain ⟨le, s, time, run⟩ := right
  dsimp only at le time run
  cases v with
  | hit j | unknown =>
    refine ⟨le, s + 1, ?_, ?_⟩
    · dsimp only
      omega
    · rw [Function.iterate_succ_apply', run, pop]; rfl
  | miss =>
    obtain ⟨le', t, time', run'⟩ := onMiss rem
    refine ⟨le'.trans le, t + (s + 1), ?_, ?_⟩
    · dsimp only
      have eq : S * (r - rem) + S * (rem - (left rem).2) = S * (r - (left rem).2) := by
        rw [← Nat.mul_add, show r - rem + (rem - (left rem).2) = r - (left rem).2 by omega]
      omega
    · rw [Function.iterate_add_apply, Function.iterate_succ_apply', run, pop]
      exact run'

end Returns

/-- A list frame accumulates the largest answer across its output candidates.
A hit shifts by the caller's offset, and only a miss runs the fallback. -/
private def finishCandidates (off : ℕ) (fallback : ℕ → PrevResult × ℕ)
    (val : PrevResult) (rem : ℕ) : PrevResult × ℕ :=
  match val with
  | .hit j => (.hit (off + j), rem)
  | .unknown => (.unknown, rem)
  | .miss => fallback rem

/-- The composition and balanced-node frames have the same traversal. A frame costs two
steps per candidate, with at most five additional steps for the last return and fallback. -/
private theorem ArgPrevReturns.candidates {members : F → ℕ → ℕ → ℕ → List ℕ}
    {par : ArgPrevPar F} {S fuel node lim off : ℕ} {query : ℕ → ℕ → PrevResult × ℕ}
    {fallback : ℕ → PrevResult × ℕ} (frame : PrevResult → List ℕ → ArgPrevCont)
    (advance : ∀ val acc rem o os ks,
      argPrevStep members par (.ret val rem (frame acc (o :: os) :: ks)) =
        .call fuel rem node o lim (frame (acc.max val) os :: ks))
    (finish : ∀ val acc rem ks, argPrevStep members par (.ret val rem (frame acc [] :: ks)) =
      .resume (acc.max val) off rem ks
        (argPrevStep members par (.ret .miss rem (frame .miss [] :: ks))))
    (call : ∀ rem o ks,
      ArgPrevReturns members par S rem ks (.call fuel rem node o lim ks) (query rem o))
    (miss : ∀ rem ks, ArgPrevReturns members par S rem ks
      (argPrevStep members par (.ret .miss rem (frame .miss [] :: ks))) (fallback rem) 4) :
    ∀ (os : List ℕ) (acc val : PrevResult) (rem : ℕ) (ks : List ArgPrevCont),
      let res := PrevResult.maxList query rem os
      ArgPrevReturns members par S rem ks (.ret val rem (frame acc os :: ks))
        (finishCandidates off fallback ((acc.max val).max res.1) res.2) (2 * os.length + 5) := by
  intro os
  induction os with intro acc val rem ks
  | nil =>
    dsimp only [PrevResult.maxList, List.length_nil]
    cases h : acc.max val with
    | hit j | unknown =>
      refine ⟨le_rfl, 1, by omega, ?_⟩
      rw [Function.iterate_one, finish, h]
      rfl
    | miss =>
      obtain ⟨le, s, time, run⟩ := miss rem ks
      change ArgPrevReturns _ _ _ _ _ _ (fallback rem) _
      refine ⟨le, s + 1, by omega, ?_⟩
      rwa [Function.iterate_succ_apply, finish, h]
  | cons o os ih =>
    obtain ⟨le, s, time, run⟩ := call rem o (frame (acc.max val) os :: ks)
    have rest := ih (acc.max val) (query rem o).1 (query rem o).2 ks
    dsimp only at rest
    rw [PrevResult.max_assoc] at rest
    obtain ⟨le', t, time', run'⟩ := rest
    dsimp only [PrevResult.maxList, List.length_cons]
    refine ⟨le'.trans le, t + s + 1, ?_, ?_⟩
    · have add (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
          S * (c - b) + S * (b - a) = S * (c - a) := by
        rw [← Nat.mul_add, show c - b + (b - a) = c - a by omega]
      have := add _ _ _ le' le
      omega
    · rw [Function.iterate_succ_apply, advance, Function.iterate_add_apply, run, run']

/-- Start a list traversal with an empty accumulator. -/
private theorem ArgPrevReturns.search {members : F → ℕ → ℕ → ℕ → List ℕ}
    {par : ArgPrevPar F} {S r off : ℕ} {ks : List ArgPrevCont}
    {start : ArgPrevState} {frame : PrevResult → List ℕ → ArgPrevCont}
    {fallback : ℕ → PrevResult × ℕ} {query : ℕ → ℕ → PrevResult × ℕ} {os : List ℕ}
    (run : let res := PrevResult.maxList query r os
           ArgPrevReturns members par S r ks (.ret .miss r (frame .miss os :: ks))
             (finishCandidates off fallback ((PrevResult.miss.max .miss).max res.1) res.2)
             (2 * os.length + 5))
    (room : 2 * os.length + 5 ≤ S)
    (first : argPrevStep members par start = .ret .miss r (frame .miss os :: ks) ∨
      argPrevStep members par start =
        argPrevStep members par (.ret .miss r (frame .miss os :: ks))) :
    ArgPrevReturns members par S (r + 1) ks start
      (match PrevResult.maxList query r os with
      | (.hit j, rem) => (.hit (off + j), rem)
      | (.unknown, rem) => (.unknown, rem)
      | (.miss, rem) => fallback rem) := by
  set res := finishCandidates off fallback ((PrevResult.miss.max .miss).max
    (PrevResult.maxList query r os).1) (PrevResult.maxList query r os).2
  have h : ArgPrevReturns members par S (r + 1) ks start res := by
    obtain ⟨le, s, bound, hrun⟩ := run
    change s ≤ S * (r - res.2) + (2 * os.length + 5) at bound
    have budget : S * (r + 1 - res.2) = S * (r - res.2) + S := by
      rw [Nat.succ_sub le, Nat.mul_succ]
    refine ⟨le.trans (Nat.le_succ _), ?_⟩
    rcases first with step | step
    · exact ⟨s + 1, by omega, by rw [Function.iterate_succ_apply, step, hrun]⟩
    · cases s with
      | zero => simp at hrun
      | succ s =>
        refine ⟨s + 1, by omega, ?_⟩
        rw [Function.iterate_succ_apply] at hrun ⊢
        rw [step, hrun]
  simp only [res, PrevResult.miss_max] at h
  generalize PrevResult.maxList query r os = ans at h ⊢
  rcases ans with ⟨_ | _ | _, _⟩ <;> exact h

/-! ### Calls on an interval of a balanced node -/

/-- `balOutPreList` lists at most `cap` outputs. -/
theorem balOutPreList_length_le {W S F : Type*} [DagWireMap W] [DagSubstMap S]
    [DagCodeFamily F] [DagCodeFamilySums F] (D : Dag W S F) (K : DagCache)
    (outSteps cap f balNode bf lo len target oLen : ℕ) :
    (balOutPreList D K outSteps cap f balNode bf lo len target oLen).length ≤ cap :=
  (List.length_filter_le _ _).trans (by simp)

section Balanced

variable {members : F → ℕ → ℕ → ℕ → List ℕ} {D : Dag WireExpr SubstExpr F} {K : DagCache}
  {AG : List Bool} {outSteps cap preSteps S : ℕ}

/-- The operator search at an interval of a balanced node: unless `k ≤ aL + aR`, the step from
`start` pushes a `ArgPrevCont.balOpList` frame over the at most `2 * cap` outputs `os` and
searches the operator at each of them. The run shifts a hit by `aL + aR`, and runs `fallback`
after a miss. -/
private theorem ArgPrevReturns.balOps {r : ℕ} {ks : List ArgPrevCont} {start : ArgPrevState}
    {balNode fuel bf lo len w k mode aL aR sL op : ℕ} {ts os : List ℕ}
    {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ} {fallback : ℕ → PrevResult × ℕ} (hS : 4 * cap + 5 ≤ S)
    (hOp : ∀ rem u lim ks, ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S rem ks
      (.call fuel rem op u lim ks) (opPrev rem u lim))
    (hFall : ∀ rem ks, ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S rem ks
      (argPrevStep members ⟨D, K, AG, outSteps, cap, preSteps⟩ (.ret .miss rem
        (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss [] :: ks)))
      (fallback rem) 4)
    (first : argPrevStep members ⟨D, K, AG, outSteps, cap, preSteps⟩ start =
      match if k ≤ aL + aR then [] else os with
      | [] =>
        .ret .miss r (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss [] :: ks)
      | o :: tail => .call fuel r op o (k - (aL + aR))
          (.balOpList balNode fuel bf lo len w k ts mode aL aR sL op .miss tail :: ks))
    (hos : os.length ≤ 2 * cap) :
    ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S (r + 1) ks start
      (match if k ≤ aL + aR then (.miss, r)
          else PrevResult.maxList (fun r1 u => opPrev r1 u (k - (aL + aR))) r os with
      | (.hit j, rem) => (.hit (aL + aR + j), rem)
      | (.unknown, rem) => (.unknown, rem)
      | (.miss, rem) => fallback rem) := by
  generalize hl : (if k ≤ aL + aR then [] else os) = l at first
  have hll : l.length ≤ 2 * cap := by
    split_ifs at hl <;> subst hl
    · exact Nat.zero_le _
    · exact hos
  rw [show (if k ≤ aL + aR then (.miss, r) else PrevResult.maxList _ r os) =
    PrevResult.maxList (fun r1 u => opPrev r1 u (k - (aL + aR))) r l by
      rw [← hl]; split <;> rfl]
  have run := ArgPrevReturns.candidates (members := members)
    (par := ⟨D, K, AG, outSteps, cap, preSteps⟩) (S := S)
    (query := fun r1 u => opPrev r1 u (k - (aL + aR))) (fallback := fallback) (off := aL + aR)
    (lim := k - (aL + aR)) (fuel := fuel) (node := op)
    (ArgPrevCont.balOpList balNode fuel bf lo len w k ts mode aL aR sL op) (by intros; rfl)
    (by intros; rfl) (fun r1 o ks1 => hOp r1 o (k - (aL + aR)) ks1) hFall l .miss .miss r ks
  refine ArgPrevReturns.search run (by omega) ?_
  rw [first]
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

/-- Under the conditions of `dagBalOutBounded_eq`, with at most `cap` operator outputs, an
interval of at least two members has at most `cap` outputs, and `balOutPreList` lists the outputs
that carry the target by `dagBalOut`. -/
private theorem balOutPreList_spec (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {balNode n op unit m bf lo len : ℕ} {fam : F}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit m fam))
    (hOS : dagOutSteps D balNode ≤ outSteps) (hcap : 2 ≤ m → K.outputCount op ≤ cap)
    (hm : 2 ≤ m) (hlo : lo + len ≤ m) (hpow : 2 * len ≤ 2 ^ bf) (hbf : bf ≤ dagBalFuel m) :
    dagBalOutputs (K.outputCount op) fam lo len ≤ cap ∧ ∀ target,
      balOutPreList D K outSteps cap D.nodes.length balNode bf lo len target
          (dagBalOutputs (K.outputCount op) fam lo len) =
        (List.range (dagBalOutputs (K.outputCount op) fam lo len)).filter fun o =>
          dagBalOut n fam (K.size op) (K.outputCount op) (D.outDesc K D.nodes.length op)
            bf lo len o == some target := by
  have hcount := (hB.dagBalOutputs_eq_outputCount hK hbal hlo).trans_le (hcap hm)
  have hop : op < D.nodes.length :=
    (hD.lt hbal (by simp [DagNode.children])).trans (List.getElem?_eq_some_iff.1 hbal).1
  refine ⟨hcount, fun target => ?_⟩
  unfold balOutPreList
  rw [Nat.min_eq_right hcount]
  refine List.filter_congr fun o _ => ?_
  rw [dagBalOutBounded_eq hD hB hK hbal hop hlo hpow hbf hOS]

/-- After a miss of the operator search at a gate of the right half (mode `0`), the frame
searches the right half below `min aR (k - aL)` and shifts a hit by `aL`. -/
private theorem ArgPrevReturns.balRightGate {par : ArgPrevPar F} {rem : ℕ}
    {stk : List ArgPrevCont} {balNode fuel bf lo len w k aL aR sL op : ℕ} {ts : List ℕ}
    {answer : PrevResult × ℕ}
    (right : ArgPrevReturns members par S rem (.shift aL :: stk) (.balCall balNode fuel bf rem
      (lo + len / 2) (len - len / 2) (w - sL) (min aR (k - aL)) ts (.shift aL :: stk)) answer) :
    ArgPrevReturns members par S rem stk (argPrevStep members par (.ret .miss rem
        (.balOpList balNode fuel bf lo len w k ts 0 aL aR sL op .miss [] :: stk)))
      (if k ≤ aL then (.miss, rem) else (answer.1.shift aL, answer.2)) 4 := by
  split_ifs with hkL
  · exact ⟨le_rfl, 0, Nat.zero_le _, by
      simp [argPrevStep, argPrevRetStep, ArgPrevState.resume, PrevResult.max, hkL]⟩
  · simpa [argPrevStep, argPrevRetStep, ArgPrevState.resume, PrevResult.miss_max, hkL]
      using right.pop_shift.weaken (by decide : 1 + 1 ≤ 4)

/-- After a miss of the operator search at an input wire (mode `2`), the frame searches the left
half if the cutoff lies in it, and otherwise the right half and, after a miss, the left half. -/
private theorem ArgPrevReturns.balInput {par : ArgPrevPar F} {rem : ℕ} {stk : List ArgPrevCont}
    {balNode fuel bf lo len w k aL aR sL op : ℕ} {ts : List ℕ}
    {leftAns : ℕ → ℕ → PrevResult × ℕ} {rightAns : PrevResult × ℕ}
    (left : ∀ rem lim stk, ArgPrevReturns members par S rem stk
      (.balCall balNode fuel bf rem lo (len / 2) w lim ts stk) (leftAns rem lim))
    (right : ArgPrevReturns members par S rem (.balLeftFallback balNode fuel bf lo (len / 2) w aL
        ts :: stk) (.balCall balNode fuel bf rem (lo + len / 2) (len - len / 2) w
        (min aR (k - aL)) ts (.balLeftFallback balNode fuel bf lo (len / 2) w aL ts :: stk))
      rightAns) :
    ArgPrevReturns members par S rem stk (argPrevStep members par (.ret .miss rem
        (.balOpList balNode fuel bf lo len w k ts 2 aL aR sL op .miss [] :: stk)))
      (if k ≤ aL then leftAns rem k else
        match (generalizing := false) rightAns with
        | (.hit j, rem2) => (.hit (aL + j), rem2)
        | (.unknown, rem2) => (.unknown, rem2)
        | (.miss, rem2) => leftAns rem2 aL) 4 := by
  split_ifs with hkL
  · simpa [argPrevStep, argPrevRetStep, ArgPrevState.resume, PrevResult.miss_max, hkL]
      using (left rem k stk).weaken (by decide)
  · simpa only [argPrevStep, argPrevRetStep, ArgPrevState.resume, Nat.reduceEqDiff,
      PrevResult.miss_max, ↓reduceIte, hkL] using ArgPrevReturns.fallback (off := aL) right
      (fun rem => left rem aL stk) (by intros; rfl)

/-- The step of `argPrevStep_balCall_exact` at an interval of at least two members. -/
private theorem argPrevStep_balCall_succ (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {fuel balNode n op unit m : ℕ} {fam : F}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit m fam))
    (hOS : dagOutSteps D balNode ≤ outSteps) (hcap : 2 ≤ m → K.outputCount op ≤ cap)
    (hS : 4 * cap + 5 ≤ S) {ts : List ℕ} {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ}
    (hOp : ∀ rem u lim ks, ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S rem ks
      (.call fuel rem op u lim ks) (opPrev rem u lim)) {bf r lo len w k : ℕ}
    {ks : List ArgPrevCont} (hk0 : k ≠ 0) (hlen1 : ¬len ≤ 1) (hlo : lo + len ≤ m)
    (hpow : 2 * len ≤ 2 ^ (bf + 1)) (hbf : bf + 1 ≤ dagBalFuel m)
    (ih : ∀ rem lo len w k ks, lo + len ≤ m → 2 * len ≤ 2 ^ bf → bf ≤ dagBalFuel m →
      ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S rem ks
        (.balCall balNode fuel bf rem lo len w k ts ks)
        (dagBalArgPrev n fam (K.size op) (K.outputCount op) (K.arity op)
          (D.outDesc K D.nodes.length op) opPrev ts bf rem lo len w k)) :
    ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S (r + 1) ks
      (.balCall balNode fuel (bf + 1) (r + 1) lo len w k ts ks)
      (dagBalArgPrev n fam (K.size op) (K.outputCount op) (K.arity op)
        (D.outDesc K D.nodes.length op) opPrev ts (bf + 1) (r + 1) lo len w k) := by
  set mid := len / 2
  set lenR := len - mid
  set sL := dagBalSize (K.size op) fam lo mid
  set sR := dagBalSize (K.size op) fam (lo + mid) lenR
  set aL := dagBalArity (K.arity op) fam lo mid
  set aR := dagBalArity (K.arity op) fam (lo + mid) lenR
  obtain ⟨hpowL, hpowR⟩ := two_mul_halves_le_two_pow (by omega : 2 ≤ len) hpow
  obtain ⟨hoLCap, hPreL⟩ := balOutPreList_spec hD hB hK hbal hOS hcap (lo := lo) (len := mid)
    (by omega) (by omega) hpowL (by omega)
  obtain ⟨hoRCap, hPreR⟩ := balOutPreList_spec hD hB hK hbal hOS hcap (lo := lo + mid)
    (len := lenR) (by omega) (by omega) hpowR (by omega)
  have left := fun rem lim stk => ih rem lo mid w lim stk (by omega) hpowL (by omega)
  have right := fun rem u stk =>
    ih rem (lo + mid) lenR u (min aR (k - aL)) stk (by omega) hpowR (by omega)
  generalize hnext : argPrevStep members ⟨D, K, AG, outSteps, cap, preSteps⟩
    (.balCall balNode fuel (bf + 1) (r + 1) lo len w k ts ks) = next
  have step := hnext.symm
  simp only [argPrevStep, argPrevBalStep, hbal, dagBalArgPrev, ite_eq_right hk0,
    ite_eq_right hlen1] at step ⊢
  simp only [show dagBalOutputs (K.outputCount op) fam lo (len / 2) ≤ cap from hoLCap,
    show dagBalOutputs (K.outputCount op) fam (lo + len / 2) (len - len / 2) ≤ cap from
      hoRCap, and_self, ↓reduceIte] at step
  by_cases h1 : n + sL + sR ≤ w <;>
    (first | rw [ite_eq_left h1] at step ⊢ | rw [ite_eq_right h1] at step ⊢)
  · by_cases hkA : k ≤ aL + aR <;>
      (first | rw [ite_eq_left hkA] at step ⊢ | rw [ite_eq_right hkA] at step ⊢)
    · exact ArgPrevReturns.done (hnext.trans step)
    · exact (hOp r _ _ _).pop_shift.call (by omega) (hnext.trans step)
  by_cases h2 : n + sL ≤ w <;>
    (first | rw [ite_eq_left h2] at step ⊢ | rw [ite_eq_right h2] at step ⊢)
  · rw [← hPreR (w - sL)]
    exact ArgPrevReturns.balOps (mode := 0) (aL := aL) (aR := aR) (sL := sL) hS hOp
      (fun rem stk => (right rem (w - sL) (.shift aL :: stk)).balRightGate) (hnext.trans step)
      ((List.length_map ..).trans_le ((balOutPreList_length_le ..).trans (by omega)))
  by_cases h3 : n ≤ w <;>
    (first | rw [ite_eq_left h3] at step ⊢ | rw [ite_eq_right h3] at step ⊢)
  · rw [← hPreL w]
    exact ArgPrevReturns.balOps (mode := 1) (aL := aL) (aR := aR) (sL := sL) hS hOp
      (fun rem stk => (left rem (min k aL) stk).weaken (by decide))
      (hnext.trans step) ((balOutPreList_length_le ..).trans (by omega))
  by_cases hts : (!(ts.any fun t => decide (lo ≤ t ∧ t < lo + len))) = true <;>
    (first | rw [ite_eq_left hts] at step ⊢ | rw [ite_eq_right hts] at step ⊢)
  · exact ArgPrevReturns.done (hnext.trans step)
  rw [← hPreL w, ← hPreR w]
  refine ArgPrevReturns.balOps (mode := 2) (aL := aL) (aR := aR) (sL := sL) hS hOp
    (fun rem stk => ArgPrevReturns.balInput (fun rem lim stk => left rem lim stk)
      (right rem w (.balLeftFallback balNode fuel bf lo mid w aL ts :: stk))) (hnext.trans step) ?_
  rw [List.length_append, List.length_map, two_mul]
  exact Nat.add_le_add (balOutPreList_length_le ..) (balOutPreList_length_le ..)

/-- On a `Dag` whose children precede their parents, with bounded wires and a valid cache `K`,
take a balanced node `balNode` whose output descents fit in `outSteps` steps, and whose operator
`op` has at most `cap` outputs if the node has at least two members. Let `S ≥ 4 * cap + 5`, and
suppose every call on `op` with node fuel `fuel` returns the answer of the search `opPrev` within
`S` steps per unit of budget spent, plus one. Then a call on an interval `[lo, lo + len)` of its
`m` members with interval fuel `bf`, where `2 * len ≤ 2 ^ bf` and `bf ≤ dagBalFuel m`, returns the
answer of `dagBalArgPrev` within the same allowance. -/
theorem argPrevStep_balCall_exact (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) {fuel balNode n op unit m : ℕ} {fam : F}
    (hbal : D.nodes[balNode]? = some (.balanced n op unit m fam))
    (hOS : dagOutSteps D balNode ≤ outSteps) (hcap : 2 ≤ m → K.outputCount op ≤ cap)
    (hS : 4 * cap + 5 ≤ S) {ts : List ℕ} {opPrev : ℕ → ℕ → ℕ → PrevResult × ℕ}
    (hOp : ∀ rem u lim ks, ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S rem ks
      (.call fuel rem op u lim ks) (opPrev rem u lim)) :
    ∀ bf rem lo len w k ks, lo + len ≤ m → 2 * len ≤ 2 ^ bf → bf ≤ dagBalFuel m →
      ArgPrevReturns members ⟨D, K, AG, outSteps, cap, preSteps⟩ S rem ks
        (.balCall balNode fuel bf rem lo len w k ts ks)
        (dagBalArgPrev n fam (K.size op) (K.outputCount op) (K.arity op)
          (D.outDesc K D.nodes.length op) opPrev ts bf rem lo len w k) := by
  intro bf
  induction bf with
  | zero =>
    intro rem lo len w k ks _ _ _
    exact ⟨le_rfl, 1, by omega, rfl⟩
  | succ bf ih =>
    intro rem lo len w k ks hlo hpow hbf
    cases rem with
    | zero => exact ⟨le_rfl, 1, by omega, rfl⟩
    | succ r =>
      by_cases hk0 : k = 0
      · simp only [dagBalArgPrev, ite_eq_left hk0]
        exact ⟨by omega, 1, by omega, by simp [argPrevStep, argPrevBalStep, hk0]⟩
      by_cases hlen1 : len ≤ 1
      · simp only [dagBalArgPrev, ite_eq_right hk0, ite_eq_left hlen1]
        exact ⟨by omega, 1, by omega, by simp [argPrevStep, argPrevBalStep, hk0, hbal, hlen1]⟩
      exact argPrevStep_balCall_succ hD hB hK hbal hOS hcap hS hOp hk0 hlen1 hlo hpow hbf ih

end Balanced

/-- The search for the last argument slot below `k` of node `i` that reads wire `w`, run by the
machine with node fuel `fuel` and budget `rem` for `(4 * cap + 5) * rem + 1` steps. It answers
`unknown` if the run has not returned to an empty stack. -/
def argPrevBounded (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (AG : List Bool) (outSteps cap preSteps fuel rem i w k : ℕ) : PrevResult :=
  match (argPrevStep members ⟨D, K, AG, outSteps, cap, preSteps⟩)^[(4 * cap + 5) * rem + 1]
      (.call fuel rem i w k []) with
  | .ret val _ [] => val
  | _ => .unknown

/-! ### Calls on a node -/

section Calls

variable [DagCodeFamilyPrev F]

/-- The conditions under which a call of the machine returns the answer of `Dag.argPrevDesc`:
every output descent fits in `outSteps` steps, `PreExecBound` holds with `preSteps` steps at the
earlier part of every composition, at an appended family and at a balanced node with `m` members
the query `members` lists the same members below `m` as `DagCodeFamilyPrev.inputMembers` for every
input wire, and the operator of a balanced node with at least two members has at most `cap`
outputs. Unlike `Dag.ArgPrevOk`, which bounds the budget the search needs, it concerns the machine.
-/
structure ArgPrevRunOk (members : F → ℕ → ℕ → ℕ → List ℕ) (D : Dag WireExpr SubstExpr F)
    (K : DagCache) (outSteps cap preSteps : ℕ) : Prop where
  /-- Every output descent fits in `outSteps` steps. -/
  outSteps_le : ∀ j < D.nodes.length, dagOutSteps D j ≤ outSteps
  /-- `PreExecBound` holds at the earlier part of a composition. -/
  comp : ∀ {i n d c : ℕ}, D.nodes[i]? = some (.comp n d c) →
    PreExecBound members D K outSteps cap c preSteps
  /-- `members` lists the members of an appended family that may read an input wire. -/
  pi : ∀ {i n m : ℕ} {fam : F}, D.nodes[i]? = some (.pi n m fam) → ∀ w < n,
    (members fam n m w).filter (· < m) = (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m)
  /-- `members` lists the members of a balanced node that may read an input wire. -/
  balanced : ∀ {i n op unit m : ℕ} {fam : F}, D.nodes[i]? = some (.balanced n op unit m fam) →
    ∀ w < n, (members fam n m w).filter (· < m) =
      (DagCodeFamilyPrev.inputMembers fam n m w).filter (· < m)
  /-- The operator of a balanced node with at least two members has at most `cap` outputs. -/
  opCap : ∀ {i n op unit m : ℕ} {fam : F}, D.nodes[i]? = some (.balanced n op unit m fam) →
    2 ≤ m → K.outputCount op ≤ cap

variable {members : F → ℕ → ℕ → ℕ → List ℕ} {D : Dag WireExpr SubstExpr F} {K : DagCache}
  {outSteps cap preSteps S : ℕ}

/-- The step of `argPrevStep_call_exact` at a composition, from the runs of the calls on its two
parts with node fuel `f`. -/
private theorem argPrevStep_call_comp (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hok : ArgPrevRunOk members D K outSteps cap preSteps)
    (hS : 4 * cap + 5 ≤ S) {f r i w k n d c : ℕ} {ks : List ArgPrevCont} (hk0 : k ≠ 0)
    (hx : D.nodes[i]? = some (.comp n d c)) (hf : f < D.nodes.length) (hc : c < f) (hd : d < f)
    (ih : ∀ j < f, ∀ rem u lim ks,
      ArgPrevReturns members ⟨D, K, D.allGates, outSteps, cap, preSteps⟩ S rem ks
        (.call f rem j u lim ks) (D.argPrevDesc K D.allGates D.nodes.length 4 f rem j u lim)) :
    ArgPrevReturns members ⟨D, K, D.allGates, outSteps, cap, preSteps⟩ S (r + 1) ks
      (.call (f + 1) (r + 1) i w k ks)
      (D.argPrevDesc K D.allGates D.nodes.length 4 (f + 1) (r + 1) i w k) := by
  set par : ArgPrevPar F := ⟨D, K, D.allGates, outSteps, cap, preSteps⟩
  generalize hnext : argPrevStep members par (.call (f + 1) (r + 1) i w k ks) = next
  have step := hnext.symm
  simp only [Dag.argPrevDesc, dagCompPrev, argPrevStep, argPrevCallStep, par, ite_eq_right hk0,
    hx] at step ⊢
  split_ifs at step ⊢
  · exact ArgPrevReturns.done (hnext.trans step)
  · exact (ih d hd r _ _ _).pop_shift.call (by omega) (hnext.trans step)
  · exact (ih c hc r _ _ ks).call (by omega) (hnext.trans step)
  rw [outPreimagesBounded_eq (hok.comp hx) hc (by omega)] at step
  cases hpre : D.outPreimagesDesc K D.allGates f c w with
  | none =>
    simp only [hpre, argPrevPredBounded_eq (fuel := f) (i := d) (steps := [.out c none]) hD hB
      hK hok.outSteps_le (by omega) (by simp; omega)] at step
    cases hpd : D.argPrevPredDesc K D.allGates D.nodes.length f 4 d [.out c none] w
        (D.outSupportDesc K f c w).1 (D.outSupportDesc K f c w).2 (k - K.arity c) <;>
      rw [hpd] at step <;> first
      | exact ArgPrevReturns.done (hnext.trans step)
      | exact (ih c hc r _ _ ks).call (by omega) (hnext.trans step)
  | some os =>
    have hguard : os.length ≤ cap ∧ os.all (fun o => decide (o ≤ preWireCap D K f w)) := by
      have h := hok.comp hx f w (preWireCap D K f w) [] hc (by omega)
        (by unfold preWireCap; omega) (by unfold preWireCap; omega)
      rw [hpre] at h
      exact ⟨h.1, all_le_wireCap_of_outPre hD hB hK hc (by unfold preWireCap; omega) hpre⟩
    let frame := ArgPrevCont.compList f c d w (K.arity c) (k - K.arity c)
    have run := ArgPrevReturns.candidates (off := K.arity c) frame (by intros; rfl)
      (by intros; rfl) (fun r1 o stk => ih d hd r1 o (k - K.arity c) stk)
      (fun rem stk => (ih c hc rem w (K.arity c) stk).weaken (by decide)) os .miss .miss r ks
    have hfirst : argPrevStep members par (.call (f + 1) (r + 1) i w k ks) =
        argPrevStep members par (.ret .miss r (frame .miss os :: ks)) := by
      refine hnext.trans (step.trans ?_)
      simp only [hpre, argPrevStep, argPrevRetStep]
      cases os <;> simp only [frame, ArgPrevState.resume, PrevResult.miss_max,
        ite_eq_left hguard]
    have search := ArgPrevReturns.search (frame := frame) run (by omega) (Or.inr hfirst)
    cases os <;> exact search

/-- The step of `argPrevStep_call_exact` at a node `i` with node fuel `f + 1`, from the runs of
the calls on its children with node fuel `f`. -/
private theorem argPrevStep_call_node (hD : D.ChildrenEarlier) (hB : D.WiresBounded)
    (hK : K.Valid D) (hok : ArgPrevRunOk members D K outSteps cap preSteps)
    (hS : 4 * cap + 5 ≤ S) {f r i w k : ℕ} {ks : List ArgPrevCont}
    {node : DagNode WireExpr SubstExpr F} (hk0 : k ≠ 0) (hx : D.nodes[i]? = some node)
    (hf : f < D.nodes.length) (hch : ∀ j ∈ node.children, j < f)
    (ih : ∀ j < f, ∀ rem u lim ks,
      ArgPrevReturns members ⟨D, K, D.allGates, outSteps, cap, preSteps⟩ S rem ks
        (.call f rem j u lim ks) (D.argPrevDesc K D.allGates D.nodes.length 4 f rem j u lim)) :
    ArgPrevReturns members ⟨D, K, D.allGates, outSteps, cap, preSteps⟩ S (r + 1) ks
      (.call (f + 1) (r + 1) i w k ks)
      (D.argPrevDesc K D.allGates D.nodes.length 4 (f + 1) (r + 1) i w k) := by
  set par : ArgPrevPar F := ⟨D, K, D.allGates, outSteps, cap, preSteps⟩
  generalize hnext : argPrevStep members par (.call (f + 1) (r + 1) i w k ks) = next
  have step := hnext.symm
  cases node
  case comp n d c =>
    exact argPrevStep_call_comp hD hB hK hok hS hk0 hx hf (hch c (by simp [DagNode.children]))
      (hch d (by simp [DagNode.children])) ih
  all_goals simp only [Dag.argPrevDesc, dagParallelPrev, dagReplicatePrev, dagPiPrev,
    argPrevStep, argPrevCallStep, par, ite_eq_right hk0, hx] at step ⊢
  case wire | subst | leaf | gen | propagate => exact ArgPrevReturns.done (hnext.trans step)
  case pi n m fam =>
    split_ifs at step ⊢ <;> first
      | exact ArgPrevReturns.done (hnext.trans step)
      | (rw [hok.pi hx w (by omega)] at step; exact ArgPrevReturns.done (hnext.trans step))
  case parallel | replicate =>
    split_ifs at step ⊢ <;> first
      | exact ArgPrevReturns.done (hnext.trans step)
      | exact (ih _ (hch _ (by simp [DagNode.children])) r _ _ ks).call (by omega)
          (hnext.trans step)
      | exact (ih _ (hch _ (by simp [DagNode.children])) r _ _ _).pop_shift.call (by omega)
          (hnext.trans step)
  case append n c d =>
    have hc := hch c (by simp [DagNode.children])
    have hd := hch d (by simp [DagNode.children])
    split_ifs at step ⊢
    · exact (ih c hc r _ _ ks).call (by omega) (hnext.trans step)
    · exact ArgPrevReturns.done (hnext.trans step)
    · exact (ih d hd r _ _ _).pop_shift.call (by omega) (hnext.trans step)
    · exact (ih c hc r _ _ ks).call (by omega) (hnext.trans step)
    · exact ArgPrevReturns.call (ArgPrevReturns.fallback (off := K.arity c) (ih d hd r w _ _)
        (fun rem => ih c hc rem w _ ks) (by intros; rfl)) (by omega) (hnext.trans step)
  case balanced n op unit m fam =>
    by_cases hm0 : m = 0 <;> simp only [hm0, ↓reduceIte] at step ⊢
    · exact (ih _ (hch _ (by simp [DagNode.children])) r _ _ ks).call (by omega)
        (hnext.trans step)
    split_ifs at step ⊢ with hw <;> [rw [hok.balanced hx w hw] at step; skip] <;>
    exact ArgPrevReturns.call
      (argPrevStep_balCall_exact hD hB hK hx (hok.outSteps_le i (List.getElem?_eq_some_iff.1 hx).1)
        (hok.opCap hx) hS (fun r1 u lim ks1 => ih op (hch op (by simp [DagNode.children])) r1 u lim
          ks1) (dagBalFuel m) r 0 m w k ks (Nat.zero_add m).le (two_mul_le_two_pow_dagBalFuel m)
        le_rfl)
      (by omega) (hnext.trans step)

/-- Under `ArgPrevRunOk`, on a `Dag` whose children precede their parents, with bounded wires and
a valid cache `K`, let `S ≥ 4 * cap + 5`. A call on node `i` with node fuel `fuel ≤ D.nodes.length`,
where `i < fuel` if `fuel ≠ 0` and `i < D.nodes.length`, returns the answer and the remaining budget
of `Dag.argPrevDesc` with the `Dag.allGates` table, output fuel `D.nodes.length` and fallback budget
`4`, within `S` steps per unit of budget spent, plus one. -/
theorem argPrevStep_call_exact (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hok : ArgPrevRunOk members D K outSteps cap preSteps) (hS : 4 * cap + 5 ≤ S) :
    ∀ fuel rem i w k ks, fuel ≤ D.nodes.length → (fuel ≠ 0 → i < D.nodes.length → i < fuel) →
      ArgPrevReturns members ⟨D, K, D.allGates, outSteps, cap, preSteps⟩ S rem ks
        (.call fuel rem i w k ks) (D.argPrevDesc K D.allGates D.nodes.length 4 fuel rem i w k) := by
  intro fuel
  induction fuel with
  | zero => exact fun rem i w k ks _ _ => ⟨le_rfl, 1, by omega, rfl⟩
  | succ f ih =>
    intro rem i w k ks hfLen hif
    cases rem with
    | zero => exact ⟨le_rfl, 1, by omega, rfl⟩
    | succ r =>
      by_cases hk0 : k = 0
      · simp only [Dag.argPrevDesc, ite_eq_left hk0]
        exact ArgPrevReturns.done (by simp [argPrevStep, argPrevCallStep, hk0])
      cases hx : D.nodes[i]? with
      | none =>
        simp only [Dag.argPrevDesc, ite_eq_right hk0, hx]
        exact ArgPrevReturns.done (by simp [argPrevStep, argPrevCallStep, hk0, hx])
      | some node =>
        have hi := hif f.succ_ne_zero (List.getElem?_eq_some_iff.1 hx).1
        exact argPrevStep_call_node hD hB hK hok hS hk0 hx (by omega)
          (fun j hj => (hD.lt hx hj).trans_le (by omega))
          (fun j hj rem u lim ks => ih rem j u lim ks (by omega) fun _ _ => hj)

/-- Under `ArgPrevRunOk`, on a `Dag` whose children precede their parents, with bounded wires and
a valid cache, `argPrevBounded` with the `Dag.allGates` table and node fuel
`fuel ≤ D.nodes.length`, where `i < fuel` if `fuel ≠ 0` and `i < D.nodes.length`, gives the answer
of `Dag.argPrevDesc` with output fuel `D.nodes.length` and fallback budget `4`. -/
theorem argPrevBounded_eq (hD : D.ChildrenEarlier) (hB : D.WiresBounded) (hK : K.Valid D)
    (hok : ArgPrevRunOk members D K outSteps cap preSteps) {fuel rem i w k : ℕ}
    (hfLen : fuel ≤ D.nodes.length) (hif : fuel ≠ 0 → i < D.nodes.length → i < fuel) :
    argPrevBounded members D K D.allGates outSteps cap preSteps fuel rem i w k =
      (D.argPrevDesc K D.allGates D.nodes.length 4 fuel rem i w k).1 := by
  obtain ⟨-, s, hs, hrun⟩ := argPrevStep_call_exact hD hB hK hok le_rfl fuel rem i w k [] hfLen hif
  have hsteps : s ≤ (4 * cap + 5) * rem + 1 :=
    hs.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _)
  unfold argPrevBounded
  rw [← Nat.sub_add_cancel hsteps, Function.iterate_trans hrun (Function.iterate_fixed rfl _)]

end Calls

end Cslib.Circuits.Boolean
