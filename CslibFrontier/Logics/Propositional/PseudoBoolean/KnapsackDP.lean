/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.DPEmitter
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
import Mathlib.Algebra.BigOperators.Fin

/-!
# The knapsack dynamic program and its proof log

The state-graph emitter shared by the certified knapsack
(`CslibFrontier.Logics.Propositional.PseudoBoolean.Knapsack`) and the knapsack propagator
(`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackPropagator`), after §3 of
[Demirović, McCreesh, McIlree, Nordström, Oertel and
Sidorov][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024].
For `n` items of weights `w` and profits `p`, a capacity `C` and the domains of the items
(`Cslib.Logic.PL.VeriPB.Knapsack.Inst`), layer `i` holds states `(w, q)`: the weight taken and the
profit left out by the first `i` items. Two options (`Cslib.Logic.PL.VeriPB.Knapsack.Mode`) choose
the layers: merging the dominated states, those that weigh no less and leave out no less than
another, and pruning the transitions that overflow the capacity. The optimization uses both; the
propagator neither, its states being exact.

**The proof** (`Cslib.Logic.PL.VeriPB.Knapsack.Inst.forward`). Each node of layer `i` gets three
extension variables, by `Cslib.Logic.PL.VeriPB.reify`: `W ⇔ ∑_{j<i} wⱼ xⱼ ≥ w`,
`P ⇔ ∑_{j<i} pⱼ ¬xⱼ ≥ q` and `S ⇔ W + P ≥ 2` (equations (8)–(10) of the paper). For each node and
value `b` of its item, a kept transition goes to the node of the successor, or, with merging, to
one dominating it; it adds the forward halves of `W` and `P` to the backward halves of those of
the target and closes `S ∧ (xᵢ = b) ⇒ S'` by RUP (equations (11)–(13) and (17)–(19)). A pruned one
adds the forward half of `W` to the capacity constraint and derives `S ⇒ xᵢ ≠ b` (equations
(14)–(15)). Then `S ∧ D ⇒ ⋁ S'` follows by RUP (equations (16) and (20)), and the at-least-one
constraint `D ⇒ ⋁ S` of each layer from that of the layer before (equations (22)–(23)), `D` being
the literals that the domains fix.

**Acceptance is proved.** From a start state that numbers the capacity constraint `1` and some
constraint `2` (`Cslib.Logic.PL.VeriPB.Knapsack.Ctx`), the checker accepts the proof of the
forward pass on every instance, in both modes (`Cslib.Logic.PL.VeriPB.Knapsack.Inst.forward_spec`),
with the facts about every node, transition and layer that its clients use: each `rup` step is
accepted by the completeness of unit propagation on normalized constraints
(`CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete`), and each addition by the slacks
of the reification halves (`Cslib.Logic.PL.VeriPB.Knapsack.Inst.trans_dim`,
`Cslib.Logic.PL.VeriPB.Knapsack.Inst.prune_dim`).

## Main definitions

* `Cslib.Logic.PL.VeriPB.Knapsack.Inst`, `Cslib.Logic.PL.VeriPB.Knapsack.Mode`: the instance and
  the options.
* `Cslib.Logic.PL.VeriPB.Knapsack.Inst.layM`: the layers.
* `Cslib.Logic.PL.VeriPB.Knapsack.Inst.forward`: the forward pass and its proof.

## Main results

* `Cslib.Logic.PL.VeriPB.Knapsack.Inst.forward_spec`: the forward pass runs, with the facts about
  its layers.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
-/

public section

namespace Cslib.Logic.PL.VeriPB.Knapsack

open PBConstr

/-! ### The instance, ℕ-indexed -/

/-- A knapsack constraint with current domains, indexed by `ℕ`: `n` items of weights `w` and
profits `p`, the capacity `C`, the profit bound `P`, and the domain of each item, `none` when
free and `some b` when fixed to `b`. It is the instance on which the propagator
`Cslib.Logic.PL.VeriPB.Knapsack.propagate` runs. -/
structure Inst where
  /-- The number of items. -/
  n : ℕ
  /-- The weights. -/
  w : ℕ → ℕ
  /-- The profits. -/
  p : ℕ → ℕ
  /-- The capacity. -/
  C : ℕ
  /-- The profit bound. -/
  P : ℕ
  /-- The domains. -/
  dom : ℕ → Option Bool

/-- **The options of the dynamic program**: merge the dominated states (`dom`), and drop the
transitions that overflow the capacity (`prune`). The optimization of
`Cslib.Logic.PL.VeriPB.Knapsack.certify` uses both; the propagator
`Cslib.Logic.PL.VeriPB.Knapsack.propagate` uses neither, its states being exact. -/
structure Mode where
  /-- Merge the dominated states. -/
  dom : Bool
  /-- Drop the transitions that overflow the capacity. -/
  prune : Bool

/-- **Where the dynamic program starts**: the formula and objective of the run, the state reached
before the dynamic program's first step, and the constraint numbered `2` (the profit constraint of
the propagator, the objective-improving constraint of the optimization). -/
structure Ctx where
  /-- The formula. -/
  F : List PBConstr
  /-- The objective. -/
  obj : Option Objective
  /-- The start state. -/
  s₀ : State
  /-- The constraint numbered `2`. -/
  c₂ : PBConstr

/-- The ℕ-indexed instance of a knapsack constraint on `Fin n`, items outside `Fin n` absent. -/
@[expose] def Inst.ofFin {n : ℕ} (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) : Inst :=
  ⟨n, fun j => if h : j < n then w ⟨j, h⟩ else 0, fun j => if h : j < n then p ⟨j, h⟩ else 0, C,
    P, fun j => if h : j < n then dom ⟨j, h⟩ else none⟩

namespace Inst

variable (I : Inst)

/-- The values of a domain. -/
@[expose] def vals : Option Bool → List Bool
  | none => [false, true]
  | some b => [b]

/-- The capacity constraint `∑ wⱼ ¬xⱼ ≥ ∑ wⱼ - C`. -/
@[expose] def capC : PBConstr :=
  ⟨(List.range I.n).map fun j => (I.w j, (j, false)), tot I.w I.n - I.C⟩

/-- The successor of a state by the value `b` of item `i`. -/
@[expose] def succSt (i : ℕ) (st : St) (b : Bool) : St :=
  (st.1 + bit b true (I.w i), st.2 + bit b false (I.p i))

/-- `t` dominates `s`: it weighs no more and leaves out no more profit. -/
@[expose] def dominates (t s : St) : Bool := decide (t.1 ≤ s.1) && decide (t.2 ≤ s.2)

/-- Add the state `s` to a list of states none of which dominates another: drop `s` if a state
dominates it, and otherwise drop the states that `s` dominates. -/
@[expose] def insertSt (K : List St) (s : St) : List St :=
  if K.any (dominates · s) then K else s :: K.filter fun t => !dominates s t

/-- The transition by the value `b` out of the state `st` of layer `i` is kept: always without
pruning, and otherwise when it fits the capacity. -/
@[expose] def keep (m : Mode) (i : ℕ) (st : St) (b : Bool) : Bool :=
  !m.prune || decide (st.1 + bit b true (I.w i) ≤ I.C)

/-- The successors kept out of the states `L` of layer `i`. -/
@[expose] def cands (m : Mode) (i : ℕ) (L : List St) : List St :=
  L.flatMap fun st => ((vals (I.dom i)).filter (I.keep m i st)).map (I.succSt i st)

/-- The states of the next layer: the kept successors, without the dominated ones when `m.dom`,
and without repetitions otherwise. -/
@[expose] def nextL (m : Mode) (i : ℕ) (L : List St) : List St :=
  if m.dom then (I.cands m i L).foldl insertSt [] else (I.cands m i L).dedup

/-- The states of layer `i`. -/
@[expose] def layM (m : Mode) : ℕ → List St
  | 0 => [(0, 0)]
  | i + 1 => I.nextL m i (layM m i)

/-- The literals fixed by the domains. -/
@[expose] def fixedLits : List (Literal ℕ) :=
  (List.range I.n).filterMap fun j => (I.dom j).map fun b => (j, b)

/-- Their negations, the antecedent of every derived implication. -/
@[expose] def negD : List (Literal ℕ) := I.fixedLits.map Std.Internal.Sat.Literal.negate

end Inst

/-! ### The proof being written -/

/-- A node of the decision diagram: its state, its extension variables `W`, `P`, `S`, and the
numbers of the two halves of their reifications. -/
structure Node where
  /-- The state. -/
  st : ℕ × ℕ
  /-- The weight variable. -/
  W : ℕ
  /-- The profit variable. -/
  P : ℕ
  /-- The state variable. -/
  S : ℕ
  /-- The number of `W ⇒ …`. -/
  wf : ℕ
  /-- The number of `… ⇒ W`. -/
  wb : ℕ
  /-- The number of `P ⇒ …`. -/
  pf : ℕ
  /-- The number of `… ⇒ P`. -/
  pb : ℕ
  /-- The number of `S ⇒ W ∧ P`. -/
  sf : ℕ
  /-- The number of `W ∧ P ⇒ S`. -/
  sb : ℕ

/-- A placeholder node, never reached on the layers of the dynamic program. -/
@[expose] def noNode : Node := ⟨(0, 0), 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- A kept transition out of a node: the value of its item, the target node and the number of the
implication `S ∧ (x = b) ⇒ S'`. -/
structure Tr where
  /-- The value of the item. -/
  val : Bool
  /-- The target node. -/
  tgt : Node
  /-- The number of the implication. -/
  id : ℕ

/-- The transitions out of a node: for each kept value `b` of its item, the target node and the
number of the implication `S ∧ (x = b) ⇒ S'`; for every value, in order, the number of that
implication or, for a pruned value, of `S ⇒ x ≠ b`; and the number of `S ⇒ ⋁ S'`. -/
structure Out where
  /-- The node. -/
  u : Node
  /-- The kept transitions: value, target and implication. -/
  tr : List Tr
  /-- The implications for all values, in order. -/
  cls : List ℕ
  /-- The number of `S ⇒ ⋁ S'`. -/
  succ : ℕ

/-- A layer of the diagram: its index, nodes, transitions out (none for the last layer) and the
number of its at-least-one constraint. -/
structure LayerRec where
  /-- The index. -/
  i : ℕ
  /-- The nodes. -/
  nodes : List Node
  /-- The transitions out. -/
  outs : List Out
  /-- The number of the at-least-one constraint. -/
  alo : ℕ

/-- What the transitions out of a node leave: the proof, the kept transitions, and the numbers of
the implications for all values. -/
structure T1 where
  /-- The proof. -/
  acc : ProofLog
  /-- The kept transitions. -/
  tr : List Tr
  /-- The numbers of the implications for all values. -/
  cls : List ℕ

/-- The node of a layer that a transition to the state `st` goes to: one with the state `st`, or,
when `m.dom`, one dominating it. -/
@[expose] def tgt (m : Mode) (L : List Node) (st : ℕ × ℕ) : Node :=
  (L.find? fun t => if m.dom then Inst.dominates t.st st else t.st == st).getD noNode

/-- The target and the implication of a transition by the value `b`. -/
@[expose] def Out.tgt (o : Out) (b : Bool) : Node :=
  ((o.tr.find? (·.val == b)).map (·.tgt)).getD noNode

/-- The number of the implication of the transition by the value `b`. -/
@[expose] def Out.tau (o : Out) (b : Bool) : ℕ :=
  ((o.tr.find? (·.val == b)).map (·.id)).getD 0

namespace Inst

variable (I : Inst)

/-- The reified weight constraint `W ⇔ ∑_{j<i} wⱼ xⱼ ≥ w`. -/
@[expose] def cW (i : ℕ) (st : St) : PBConstr := dimC I.w true i st.1

/-- The reified profit constraint `P ⇔ ∑_{j<i} pⱼ ¬xⱼ ≥ q`: the profit left out is at least `q`. -/
@[expose] def cP (i : ℕ) (st : St) : PBConstr := dimC I.p false i st.2

/-- The state constraint `S ⇔ W + P ≥ 2`. -/
@[expose] def cS (W P : ℕ) : PBConstr := ⟨[(1, (W, true)), (1, (P, true))], 2⟩

/-- The node of the state `st` created at `e`: variables from `e.var`, constraints from
`e.next`. -/
@[expose] def mkNode (e : ProofLog) (st : St) : Node :=
  ⟨st, e.var, e.var + 1, e.var + 2, e.next + 1, e.next + 3, e.next + 5, e.next + 7, e.next + 9,
    e.next + 11⟩

/-- The reifications of a node. -/
@[expose] def nodeSteps (i : ℕ) (u : Node) : List TopStep :=
  reify u.W (I.cW i u.st) ++ reify u.P (I.cP i u.st) ++ reify u.S (cS u.W u.P)

/-- Create the nodes of a layer. -/
@[expose] def mkLayer (i : ℕ) : ProofLog → List St → ProofLog × List Node
  | e, [] => (e, [])
  | e, st :: sts =>
    let u := mkNode e st
    let r := mkLayer i (e.push (I.nodeSteps i u) 12 3) sts
    (r.1, u :: r.2)

/-- The implication `S_u ∧ (xᵢ = b) ⇒ S_t`. -/
@[expose] def trClause (i : ℕ) (u : Node) (b : Bool) (t : Node) : PBConstr :=
  clause [(u.S, false), (i, !b), (t.S, true)]

/-- The transition steps (equations (11)–(13) and (17)–(19) of the paper): add the forward
halves of `W_u` and `P_u` to the backward halves of `W_t` and `P_t`, then RUP. -/
@[expose] def trSteps (i : ℕ) (u : Node) (b : Bool) (t : Node) (e : ProofLog) : List TopStep :=
  [.step (.pol [.id u.wf, .id t.wb, .add]), .step (.pol [.id u.pf, .id t.pb, .add]),
    .step (.rup (trClause i u b t) [.neg, .id u.sf, .id e.next, .id (e.next + 1), .id t.sb])]

/-- The pruning steps (equations (14)–(15) of the paper): add the forward half of `W_u` to the
capacity constraint, then derive `S_u ⇒ xᵢ ≠ b` by RUP. -/
@[expose] def prSteps (i : ℕ) (u : Node) (b : Bool) (e : ProofLog) : List TopStep :=
  [.step (.pol [.id u.wf, .id 1, .add]),
    .step (.rup (clause [(u.S, false), (i, !b)]) [.neg, .id u.sf, .id e.next])]

/-- The transitions out of `u` into the layer `L'`, for the values `bs`: the kept transitions
with their targets, and the numbers of the implications for all values. -/
@[expose] def trans1 (m : Mode) (i : ℕ) (L' : List Node) (u : Node) : ProofLog → List Bool → T1
  | e, [] => ⟨e, [], []⟩
  | e, b :: bs =>
    if I.keep m i u.st b then
      let t := tgt m L' (I.succSt i u.st b)
      let r := trans1 m i L' u (e.push (trSteps i u b t e) 3 0) bs
      ⟨r.acc, ⟨b, t, e.next + 2⟩ :: r.tr, (e.next + 2) :: r.cls⟩
    else
      let r := trans1 m i L' u (e.push (prSteps i u b e) 2 0) bs
      ⟨r.acc, r.tr, (e.next + 1) :: r.cls⟩

/-- The negation of the domain literal of item `i`, if it is fixed. -/
@[expose] def fixNeg (i : ℕ) : List (Literal ℕ) := ((I.dom i).map fun b => (i, !b)).toList

/-- `S_u ∧ D ⇒ ⋁ S_t` over the targets of the transitions `tr`. -/
@[expose] def succClause (i : ℕ) (u : Node) (tr : List Tr) : PBConstr :=
  clause ((u.S, false) :: I.fixNeg i ++ tr.map fun x => (x.tgt.S, true))

/-- The transitions out of `u`, then `S_u ⇒ ⋁ S_t` by RUP (equations (16) and (20)). -/
@[expose] def transOut (m : Mode) (i : ℕ) (L' : List Node) (e : ProofLog) (u : Node) :
    ProofLog × Out :=
  let r := I.trans1 m i L' u e (vals (I.dom i))
  (r.acc.push [.step (.rup (I.succClause i u r.tr) (.neg :: r.cls.map .id))] 1 0,
    ⟨u, r.tr, r.cls, r.acc.next⟩)

/-- The transitions out of a layer. -/
@[expose] def trans (m : Mode) (i : ℕ) (L' : List Node) : ProofLog → List Node → ProofLog × List Out
  | e, [] => (e, [])
  | e, u :: us =>
    let r := I.transOut m i L' e u
    let q := trans m i L' r.1 us
    (q.1, r.2 :: q.2)

/-- The at-least-one constraint of a layer, under the domains: `D ⇒ ⋁ S_u`. -/
@[expose] def aloClause (L : List Node) : PBConstr := clause (I.negD ++ L.map fun u => (u.S, true))

/-- The forward pass: from layer `i`, create `k` more layers with their transitions and
at-least-one constraints. The records are returned latest first. -/
@[expose] def fwd (m : Mode) : ℕ → ℕ → ProofLog → List Node → ℕ → List LayerRec →
    ProofLog × List LayerRec
  | 0, i, e, L, alo, recs => (e, ⟨i, L, [], alo⟩ :: recs)
  | k + 1, i, e, L, alo, recs =>
    let r₁ := I.mkLayer (i + 1) e (I.nextL m i (L.map (·.st)))
    let r₂ := I.trans m i r₁.2 r₁.1 L
    let e' := r₂.1.push [.step (.rup (I.aloClause r₁.2)
      (.neg :: r₂.2.map (fun o => .id o.succ) ++ [.id alo]))] 1 0
    fwd m k (i + 1) e' r₁.2 r₂.1.next (⟨i, L, r₂.2, alo⟩ :: recs)

/-- **The forward pass from the start**: from the constraint number `3` and the variable `n`,
the node of layer `0`, its at-least-one constraint `D ⇒ S₀` by RUP, and the layers `1, …, n`.
The records are returned latest first. -/
@[expose] def forward (m : Mode) : ProofLog × List LayerRec :=
  let r₀ := I.mkLayer 0 ⟨[], 3, I.n⟩ (I.layM m 0)
  let u₀ := r₀.2.headD noNode
  let e₁ := r₀.1.push [.step (.rup (I.aloClause r₀.2) [.neg, .id u₀.wb, .id u₀.pb, .id u₀.sb])]
    1 0
  I.fwd m I.n 0 e₁ r₀.2 r₀.1.next []

end Inst

/-! ### Semantics of the constraints -/

namespace Inst

variable (I : Inst)

theorem holds_cS (σ : ℕ → Bool) (W P : ℕ) :
    (cS W P).Holds σ ↔ σ W = true ∧ σ P = true := by
  simp only [cS, Holds, lhs_cons, lhs_nil, termVal, Literal.eval_mk]
  cases σ W <;> cases σ P <;> simp

theorem mem_fixedLits {j : ℕ} {b : Bool} :
    (j, b) ∈ I.fixedLits ↔ j < I.n ∧ I.dom j = some b := by
  simp [fixedLits]

/-- Under the fixed literals, the negated domain literals are all false. -/
theorem eval_negD {σ : ℕ → Bool} (h : Consistent σ I.fixedLits) :
    ∀ l ∈ I.negD, Literal.eval σ l = false := by
  rintro _ hl
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hl
  simp [Literal.eval_negate, h m hm]

theorem negate_negD : I.negD.map Std.Internal.Sat.Literal.negate = I.fixedLits := by
  simp [negD, List.map_map, Function.comp_def, negate_negate]

theorem vars_fixedLits {l : Literal ℕ} (h : l ∈ I.fixedLits) : l.1 < I.n :=
  (I.mem_fixedLits.1 h).1

theorem vars_negD {l : Literal ℕ} (h : l ∈ I.negD) : l.1 < I.n := by
  obtain ⟨⟨_, _⟩, hm, rfl⟩ := List.mem_map.1 h
  simpa [Std.Internal.Sat.Literal.negate] using I.vars_fixedLits hm

/-- **The transition by addition** (equations (11)–(12) of the paper): the forward half of
`Z ⇔ ∑_{j<i} aⱼ ℓⱼ ≥ d` plus the backward half of `Z' ⇔ ∑_{j≤i} aⱼ ℓⱼ ≥ d'`, for the successor
`d'` of `d` by the value `b` of item `i`, gives `Z ∧ (xᵢ = b) ⇒ Z'`. -/
private theorem trans_dim {a : ℕ → ℕ} {pol b : Bool} {i d dt zu zt : ℕ} (hzu : i ≤ zu)
    (hzt : i + 1 ≤ zt) (hdt : dt ≤ d + bit b pol (a i)) (hd' : dt ≤ tot a (i + 1))
    {σ : ℕ → Bool}
    (hA : ((impl [(zu, true)] (dimC a pol i d)).normalize.add
      (impl [(zt, false)] (dimC a pol (i + 1) dt).negate).normalize).Holds σ)
    (hu : σ zu = true) (hx : σ i = b) : σ zt = true :=
  trans_gen hzu hzt (by rw [part_succ, hx]) hdt hd' hA hu

end Inst

namespace Inst

variable (I : Inst) {X : Ctx}

/-! ### Running the proof -/

/-- The checker state with the database `db` and the next number `m`, all else as in the state
`X.s₀` where the dynamic program starts. -/
def state (X : Ctx) (db : List (ℕ × PBConstr)) (m : ℕ) : State :=
  { X.s₀ with db := db, next := m }

theorem state_def (X : Ctx) (db : List (ℕ × PBConstr)) (m : ℕ) :
    state X db m = { X.s₀ with db := db, next := m } := by rfl

/-- The start state suits the dynamic program: no strengthening-to-core mode and no loaded order,
the core set over item variables, and every non-item variable free in the objective and the
preserved set. -/
structure CtxOk (X : Ctx) : Prop where
  /-- No strengthening-to-core mode. -/
  tcb : X.s₀.tcb = false
  /-- No loaded order. -/
  order : X.s₀.order = none
  /-- The core set is over item variables. -/
  core : ∀ x ∈ X.s₀.core, ∀ v ∈ x.2.vars, v < I.n
  /-- Every other variable is free in the objective, the preserved set and the order. -/
  avoid : ∀ v, I.n ≤ v → X.s₀.avoidsVar v = true

/-- **The proof so far runs** from the start state to the database `db`: the numbers of `db` are
below the next one, its variables below the next free one, which is not an item variable, the
capacity constraint is `1` and the constraint `X.c₂` is `2`. -/
def Run (X : Ctx) (e : ProofLog) (db : List (ℕ × PBConstr)) : Prop :=
  RunBase X.F X.obj X.s₀ I.n e db ∧
    lookup db 1 = some I.capC.normalize ∧ lookup db 2 = some X.c₂.normalize

theorem run_iff {X : Ctx} {e : ProofLog} {db : List (ℕ × PBConstr)} :
    I.Run X e db ↔
      RunBase X.F X.obj X.s₀ I.n e db ∧
        lookup db 1 = some I.capC.normalize ∧ lookup db 2 = some X.c₂.normalize :=
  Iff.rfl

theorem Run.base {X : Ctx} {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) :
    RunBase X.F X.obj X.s₀ I.n e db := h.1

theorem Run.c1 {X : Ctx} {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) :
    lookup db 1 = some I.capC.normalize := h.2.1

theorem Run.c2 {X : Ctx} {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) :
    lookup db 2 = some X.c₂.normalize := h.2.2

/-- The proof starts at `X.s₀`. -/
theorem run_start {X : Ctx} (h3 : X.s₀.next = 3) (hid : ∀ x ∈ X.s₀.db, x.1 < 3)
    (hv : ∀ x ∈ X.s₀.db, ∀ v ∈ x.2.vars, v < I.n)
    (h1 : lookup X.s₀.db 1 = some I.capC.normalize) (h2 : lookup X.s₀.db 2 = some X.c₂.normalize) :
    I.Run X ⟨[], 3, I.n⟩ X.s₀.db :=
  ⟨⟨by simp only [List.reverse_nil, runTop_nil, ← h3], hid, hv, le_rfl⟩, h1, h2⟩

private theorem Run.lift {e e' : ProofLog} {db db' : List (ℕ × PBConstr)}
    (h : I.Run X e db) (h' : RunBase X.F X.obj X.s₀ I.n e' db' ∧ Sub db db') :
    I.Run X e' db' ∧ Sub db db' :=
  ⟨⟨h'.1, h'.2.apply h.2.1, h'.2.apply h.2.2⟩, h'.2⟩

/-- **A step that is not a deletion runs** when it adds the constraint `c` at the next number. -/
theorem Run.step {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) {st : Step}
    (hst : ∀ ids, st ≠ .del ids) {c : PBConstr}
    (hr : runStep db e.next st = some ((e.next, c) :: db, e.next + 1))
    (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run X (e.push [.step st] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db) :=
  h.lift I (h.1.step hst hr hv)

/-- **A `pol` step runs.** -/
theorem Run.pol {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) {ops : List PolOp}
    {c : PBConstr} (hp : polEval db ops [] = some [c]) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run X (e.push [.step (.pol ops)] 1 0) ((e.next, c) :: db) ∧ Sub db ((e.next, c) :: db) :=
  h.lift I (h.1.pol hp hv)

/-- **A `rup` step runs** when the checker accepts it. -/
theorem Run.rup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) {c : PBConstr}
    {hs : List Hint} (hr : rup db c hs = true) (hv : ∀ v ∈ c.vars, v < e.var) :
    I.Run X (e.push [.step (.rup c hs)] 1 0) ((e.next, c.normalize) :: db) ∧
      Sub db ((e.next, c.normalize) :: db) :=
  h.lift I (h.1.rup hr hv)

/-- **A reification by the next free variable runs**, for a satisfiable constraint over older
variables. -/
theorem Run.reify {e : ProofLog} {db : List (ℕ × PBConstr)} (hX : I.CtxOk X)
    (h : I.Run X e db) {c : PBConstr} (hv : ∀ v ∈ c.vars, v < e.var) (hsat : ∃ σ, c.Holds σ) :
    I.Run X (e.push (reify e.var c) 4 1)
        ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) ∧
      Sub db ((e.next + 3, (impl [(e.var, false)] c.negate).normalize) ::
          (e.next + 1, (impl [(e.var, true)] c).normalize) :: db) :=
  h.lift I (h.1.reify hX.tcb hX.core hX.avoid hv hsat)

theorem vars_of_lookup {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) {k : ℕ}
    {c : PBConstr} (hk : lookup db k = some c) : ∀ v ∈ c.vars, v < e.var :=
  h.1.vars_of_lookup hk

/-- A `pol` step adding two constraints of the database runs. -/
theorem Run.add {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run X e db) {a b : ℕ}
    {c d : PBConstr} (ha : lookup db a = some c) (hb : lookup db b = some d) :
    I.Run X (e.push [.step (.pol [.id a, .id b, .add])] 1 0) ((e.next, c.add d) :: db) ∧
      Sub db ((e.next, c.add d) :: db) :=
  h.lift I (h.1.add ha hb)

/-! ### Nodes -/

private theorem mem_insertSt {K : List St} {s t : St} (h : t ∈ insertSt K s) : t ∈ K ∨ t = s := by
  unfold insertSt at h
  split_ifs at h <;> grind

private theorem mem_foldl_insertSt :
    ∀ {L K : List St} {t : St}, t ∈ L.foldl insertSt K → t ∈ K ∨ t ∈ L
  | [], _, _, h => .inl h
  | _ :: L, _, _, h => by
    rcases mem_foldl_insertSt (L := L) h with h | h
    · rcases mem_insertSt h with h | rfl <;> simp [h]
    · exact .inr (List.mem_cons_of_mem _ h)

/-- A state of the next layer is a kept successor of a state of the layer. -/
theorem mem_nextL {m : Mode} {i : ℕ} {L : List St} {t : St} (h : t ∈ I.nextL m i L) :
    ∃ st ∈ L, ∃ b ∈ vals (I.dom i), I.keep m i st b = true ∧ t = I.succSt i st b := by
  have hc : t ∈ I.cands m i L := by
    unfold nextL at h
    split_ifs at h
    · simpa using mem_foldl_insertSt h
    · exact List.mem_dedup.1 h
  simp only [cands, List.mem_flatMap, List.mem_map, List.mem_filter] at hc
  grind

/-- The states of layer `i` weigh at most `∑_{j<i} wⱼ` and leave out at most `∑_{j<i} pⱼ`. -/
private theorem le_tot_of_mem_layM {m : Mode} : ∀ {i : ℕ} {st : St}, st ∈ I.layM m i →
    st.1 ≤ tot I.w i ∧ st.2 ≤ tot I.p i
  | 0, _, h => by
    simp only [layM, List.mem_singleton] at h
    simp [h, tot]
  | i + 1, _, h => by
    obtain ⟨_, h₀, _, -, -, rfl⟩ := I.mem_nextL h
    have := le_tot_of_mem_layM h₀
    simp only [succSt, tot_succ, bit]
    split_ifs <;> omega

/-- **The facts about a node** of layer `i` in the database `db`, its variables below `V`. -/
structure NodeOk (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (u : Node) : Prop where
  /-- The state is within the totals. -/
  bnd : u.st.1 ≤ tot I.w i ∧ u.st.2 ≤ tot I.p i
  /-- `W` is not an item variable. -/
  nW : I.n ≤ u.W
  /-- `P` is not an item variable. -/
  nP : I.n ≤ u.P
  /-- `W` is below `V`. -/
  W : u.W < V
  /-- `P` is below `V`. -/
  P : u.P < V
  /-- `S` is below `V`. -/
  S : u.S < V
  /-- `W ⇒ …`. -/
  wf : lookup db u.wf = some (impl [(u.W, true)] (I.cW i u.st)).normalize
  /-- `… ⇒ W`. -/
  wb : lookup db u.wb = some (impl [(u.W, false)] (I.cW i u.st).negate).normalize
  /-- `P ⇒ …`. -/
  pf : lookup db u.pf = some (impl [(u.P, true)] (I.cP i u.st)).normalize
  /-- `… ⇒ P`. -/
  pb : lookup db u.pb = some (impl [(u.P, false)] (I.cP i u.st).negate).normalize
  /-- `S ⇒ W ∧ P`. -/
  sf : lookup db u.sf = some (impl [(u.S, true)] (cS u.W u.P)).normalize
  /-- `W ∧ P ⇒ S`. -/
  sb : lookup db u.sb = some (impl [(u.S, false)] (cS u.W u.P).negate).normalize

theorem NodeOk.mono {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {u : Node}
    (h : I.NodeOk i db V u) (hs : Sub db db') (hV : V ≤ V') : I.NodeOk i db' V' u :=
  ⟨h.bnd, h.nW, h.nP, Nat.lt_of_lt_of_le h.W hV, Nat.lt_of_lt_of_le h.P hV,
    Nat.lt_of_lt_of_le h.S hV,
    hs.apply h.wf, hs.apply h.wb, hs.apply h.pf, hs.apply h.pb, hs.apply h.sf, hs.apply h.sb⟩

/-- **Creating a layer runs**, and gives nodes with their facts. -/
private theorem mkLayer_spec {i : ℕ} (hi : i ≤ I.n) : ∀ (sts : List St) (e : ProofLog)
    (db : List (ℕ × PBConstr)), I.CtxOk X → I.Run X e db →
    (∀ st ∈ sts, st.1 ≤ tot I.w i ∧ st.2 ≤ tot I.p i) →
    ∃ db', I.Run X (I.mkLayer i e sts).1 db' ∧ Sub db db' ∧
      (I.mkLayer i e sts).2.map (·.st) = sts ∧
      (∀ u ∈ (I.mkLayer i e sts).2, I.NodeOk i db' (I.mkLayer i e sts).1.var u) ∧
      e.var ≤ (I.mkLayer i e sts).1.var
  | [], e, db, _, h, _ => ⟨db, h, Sub.refl _, rfl, by simp [mkLayer], by simp [mkLayer]⟩
  | st :: sts, e, db, hX, h, hst => by
    have hb := hst st List.mem_cons_self
    have hn := h.1.base_le
    obtain ⟨h₁, s₁⟩ := Run.reify I hX h (c := I.cW i st)
      (fun v hv => Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (vars_dimC hv) hi) hn)
      ⟨fun _ => true, by simpa [cW, holds_dimC, part_const] using hb.1⟩
    obtain ⟨h₂, s₂⟩ := Run.reify I hX h₁ (c := I.cP i st)
      (fun v hv => Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (vars_dimC hv) hi) hn))
      ⟨fun _ => false, by simpa [cP, holds_dimC, part_const] using hb.2⟩
    obtain ⟨h₃, s₃⟩ := Run.reify I hX h₂ (c := cS e.var (e.var + 1))
      (fun v hv => by
        simp only [cS, PBConstr.vars, List.map_cons, List.map_nil, termVar_mk, List.mem_cons,
          List.not_mem_nil, or_false, ProofLog.push_var] at hv ⊢
        omega)
      ⟨fun _ => true, by simp [holds_cS]⟩
    simp only [ProofLog.push_var, ProofLog.push_next, push_push] at h₂ s₂ h₃ s₃
    have he : e.push (reify e.var (I.cW i st) ++ reify (e.var + 1) (I.cP i st) ++
        reify (e.var + (1 + 1)) (cS e.var (e.var + 1))) (4 + 4 + 4) (1 + 1 + 1) =
        e.push (I.nodeSteps i (mkNode e st)) 12 3 := by simp [nodeSteps, mkNode]
    rw [he] at h₃
    obtain ⟨db', hr, hs, hmap, hok, hv⟩ := mkLayer_spec hi sts _ _ hX h₃
      (fun s hs => hst s (List.mem_cons_of_mem _ hs))
    refine ⟨db', hr, s₁.trans (s₂.trans (s₃.trans hs)), ?_, ?_,
      by simpa [mkLayer] using le_trans (by omega : e.var ≤ e.var + 3) hv⟩
    · simp only [mkLayer, List.map_cons, hmap]
      rfl
    · simp only [mkLayer, List.mem_cons]
      rintro u (rfl | hu)
      · simp only [ProofLog.push_var] at hv
        refine ⟨hb, hn, Nat.le_succ_of_le hn, Nat.lt_of_lt_of_le (by simp [mkNode]) hv,
          Nat.lt_of_lt_of_le (by simp [mkNode]) hv, Nat.lt_of_lt_of_le (by simp [mkNode]) hv,
          ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        · refine hs.apply ?_
          simp (disch := omega) only [mkNode, lookup_cons, ite_eq_right, ↓reduceIte]
      · exact hok u hu

/-! ### State-variable RUP helpers -/

/-- One RUP step unfolding `S ⇒ W ∧ P` from `lookup db sf`. -/
theorem rupOk_cS_fwd {db : List (ℕ × PBConstr)} {neg : PBConstr} {sf S W P : ℕ}
    {hs : List Hint} {K : List (Literal ℕ)}
    (hsf : lookup db sf = some (impl [(S, true)] (cS W P)).normalize)
    (hS : (S, true) ∈ K) (hrest : RupOk db neg hs ([(W, true), (P, true)] ++ K)) :
    RupOk db neg (.id sf :: hs) K :=
  RupOk.id_imp hsf (nodup_termVar_normalize _) (fun σ hσ hc => by
    rw [holds_normalize, holds_impl] at hc
    have := (holds_cS σ W P).1 (hc (by simp [lit_of hσ hS]))
    simp [Consistent, this]) hrest

/-- Close a RUP derivation by conflict against `W ∧ P ⇒ S` when `W, P` are true and `S` is
false. -/
private theorem rupOk_cS_bwd_conflict {db : List (ℕ × PBConstr)} {neg : PBConstr}
    {sb S W P : ℕ} {hs : List Hint} {K : List (Literal ℕ)}
    (hsb : lookup db sb = some (impl [(S, false)] (cS W P).negate).normalize)
    (hW : (W, true) ∈ K) (hP : (P, true) ∈ K) (hS : (S, false) ∈ K) :
    RupOk db neg (.id sb :: hs) K :=
  RupOk.id_conflict hsb (nodup_termVar_normalize _) fun σ hσ hc => by
    rw [holds_normalize, holds_impl_neg_negate] at hc
    have h1 := hc ((holds_cS σ W P).2 ⟨lit_of hσ hW, lit_of hσ hP⟩)
    have h2 := lit_of hσ hS
    simp [h1] at h2

/-! ### Transitions -/

/-- **A transition runs** (equations (11)–(13) and (17)–(19) of the paper): from a node `u` of
layer `i` by the value `b` to its successor `t`, the two additions and the RUP step derive
`S_u ∧ (xᵢ = b) ⇒ S_t`. -/
private theorem trSteps_spec {i : ℕ} (hi : i < I.n) {e : ProofLog} {db : List (ℕ × PBConstr)}
    (h : I.Run X e db) {u t : Node} {b : Bool} (hu : I.NodeOk i db e.var u)
    (ht : I.NodeOk (i + 1) db e.var t) (hst₁ : t.st.1 ≤ (I.succSt i u.st b).1)
    (hst₂ : t.st.2 ≤ (I.succSt i u.st b).2) :
    ∃ db', I.Run X (e.push (trSteps i u b t e) 3 0) db' ∧ Sub db db' ∧
      lookup db' (e.next + 2) = some (trClause i u b t).normalize := by
  obtain ⟨h₁, s₁⟩ := Run.add I h hu.wf ht.wb
  obtain ⟨h₂, s₂⟩ := Run.add I h₁ (s₁.apply hu.pf) (s₁.apply ht.pb)
  have hb := ht.bnd
  set cA := (impl [(u.W, true)] (I.cW i u.st)).normalize.add
    (impl [(t.W, false)] (I.cW (i + 1) t.st).negate).normalize with hcA
  set cP' := (impl [(u.P, true)] (I.cP i u.st)).normalize.add
    (impl [(t.P, false)] (I.cP (i + 1) t.st).negate).normalize with hcP
  have hlookA : lookup ((e.next + 1, cP') :: (e.next, cA) :: db) e.next = some cA := by
    simp (disch := omega) only [lookup_cons, ite_eq_right, ↓reduceIte]
  have hlookP : lookup ((e.next + 1, cP') :: (e.next, cA) :: db) (e.next + 1) = some cP' :=
    lookup_cons_self
  have hr : rup ((e.next + 1, cP') :: (e.next, cA) :: db)
      (trClause i u b t) [.neg, .id u.sf, .id e.next, .id (e.next + 1), .id t.sb] = true := by
    refine rup_clause ?_
    simp only [List.map_cons, List.map_nil, Std.Internal.Sat.Literal.negate, Bool.not_not,
      Bool.not_false, Bool.not_true, List.append_nil]
    have hdim : ∀ {a : ℕ → ℕ} {pol : Bool} {d dt zu zt k : ℕ} {hs : List Hint}
        {K : List (Literal ℕ)}, i ≤ zu → i + 1 ≤ zt → dt ≤ d + bit b pol (a i) →
        dt ≤ tot a (i + 1) →
        lookup ((e.next + 1, cP') :: (e.next, cA) :: db) k =
          some ((impl [(zu, true)] (dimC a pol i d)).normalize.add
            (impl [(zt, false)] (dimC a pol (i + 1) dt).negate).normalize) →
        (zu, true) ∈ K → (i, b) ∈ K →
        RupOk ((e.next + 1, cP') :: (e.next, cA) :: db) (trClause i u b t).negate hs
          ([(zt, true)] ++ K) →
        RupOk ((e.next + 1, cP') :: (e.next, cA) :: db) (trClause i u b t).negate (.id k :: hs)
          K := fun hzu hzt hdt htot hlk hzuK hiK hrest =>
      RupOk.id_imp hlk (nodup_termVar_normalize _) (fun σ hσ hc => by
        simp [Consistent, trans_dim hzu hzt hdt htot hc (lit_of hσ hzuK) (lit_of hσ hiK)]) hrest
    refine rupOk_cS_fwd (s₂.apply (s₁.apply hu.sf)) (by simp) ?_
    refine hdim (Nat.le_trans hi.le hu.nW) (Nat.le_trans (Nat.succ_le_of_lt hi) ht.nW) hst₁ hb.1
      hlookA (by simp) (by simp) ?_
    refine hdim (Nat.le_trans hi.le hu.nP) (Nat.le_trans (Nat.succ_le_of_lt hi) ht.nP) hst₂ hb.2
      hlookP
      (by simp) (by simp) ?_
    exact rupOk_cS_bwd_conflict (s₂.apply (s₁.apply ht.sb)) (by simp) (by simp) (by simp)
  obtain ⟨h₃, s₃⟩ := Run.rup I h₂ hr (fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact hu.S
    · simpa using Nat.lt_of_lt_of_le hi h.1.base_le
    · exact ht.S)
  refine ⟨_, ?_, s₁.trans (s₂.trans s₃), by simp [lookup_cons]⟩
  simpa [push_push, trSteps] using h₃

/-- The layer `L` has a node that a transition to `st` may go to: one with the state `st`, or,
when `m.dom`, one dominating it. -/
def Cover (m : Mode) (L : List Node) (st : St) : Prop :=
  ∃ t ∈ L, (if m.dom then dominates t.st st else t.st == st) = true

theorem cover_iff {m : Mode} {L : List Node} {st : St} :
    Cover m L st ↔ ∃ t ∈ L, (if m.dom then dominates t.st st else t.st == st) = true := Iff.rfl

private theorem tgt_spec {m : Mode} {L : List Node} {st : St} (h : Cover m L st) :
    tgt m L st ∈ L ∧ (tgt m L st).st.1 ≤ st.1 ∧ (tgt m L st).st.2 ≤ st.2 ∧
      (m.dom = false → (tgt m L st).st = st) := by
  obtain ⟨t, ht, hp⟩ := h
  rcases hf : L.find? (fun t => if m.dom then dominates t.st st else t.st == st) with _ | t'
  · exact absurd (List.find?_eq_none.1 hf t ht) (by simp [hp])
  · have hp' := List.find?_some hf
    refine ⟨by simpa [tgt, hf] using List.mem_of_find?_eq_some hf, ?_⟩
    cases hm : m.dom <;> simp_all [tgt, dominates]

/-- **A pruned transition by addition** (equations (14)–(15) of the paper): the forward half of
`W ⇔ ∑_{j<i} wⱼ xⱼ ≥ d` plus the capacity constraint gives `W ∧ (xᵢ = b) ⇒ d + wᵢ [b] ≤ C`. -/
private theorem prune_dim {i d z : ℕ} (hi : i < I.n) (hz : I.n ≤ z) (hd : d ≤ tot I.w i)
    {σ : ℕ → Bool} {b : Bool}
    (hA : ((impl [(z, true)] (dimC I.w true i d)).normalize.add I.capC.normalize).Holds σ)
    (hu : σ z = true) (hx : σ i = b) : d + bit b true (I.w i) ≤ I.C := by
  have h1 := slack_fwd (c := dimC I.w true i d) (z := z)
    (fun h => Nat.not_lt_of_ge (Nat.le_trans hi.le hz) (vars_sumTerms h))
    (nodup_sumTerms I.w true i) σ
  have h2 := slack_normalize (c := I.capC) (nodup_range I.w false I.n) σ
  have h3 := part_add_part σ I.w true I.n
  have h4 := part_mono σ I.w true (show i + 1 ≤ I.n by omega)
  have h5 : tot I.w (i + 1) ≤ tot I.w I.n := by
    have := part_mono (fun _ => true) I.w true (show i + 1 ≤ I.n by omega)
    rwa [part_const, part_const] at this
  rw [part_succ, hx] at h4
  rw [holds_add_iff] at hA
  simp only [dimC, lhs_sumTerms, hu, ite_true, capC, lhs_range] at h1 h2 hA
  simp only [Bool.not_true] at h3
  rw [tot_succ] at h5
  cases b <;> simp only [bit, Bool.false_eq_true, ↓reduceIte] at h4 ⊢ <;> omega

/-- **A pruned transition runs**: the addition and the RUP step derive `S_u ⇒ xᵢ ≠ b`. -/
private theorem prSteps_spec {m : Mode} {i : ℕ} (hi : i < I.n) {e : ProofLog}
    {db : List (ℕ × PBConstr)}
    (h : I.Run X e db) {u : Node} {b : Bool} (hu : I.NodeOk i db e.var u)
    (hk : I.keep m i u.st b = false) :
    ∃ db', I.Run X (e.push (prSteps i u b e) 2 0) db' ∧ Sub db db' ∧
      lookup db' (e.next + 1) = some (clause [(u.S, false), (i, !b)]).normalize := by
  have hC : I.C < u.st.1 + bit b true (I.w i) := by
    simp only [keep, Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_false_iff_not] at hk
    omega
  obtain ⟨h₁, s₁⟩ := Run.add I h hu.wf h.2.1
  have hr : rup ((e.next, (impl [(u.W, true)] (I.cW i u.st)).normalize.add I.capC.normalize) :: db)
      (clause [(u.S, false), (i, !b)]) [.neg, .id u.sf, .id e.next] = true := by
    refine rup_clause ?_
    simp only [List.map_cons, List.map_nil, Std.Internal.Sat.Literal.negate, Bool.not_not,
      Bool.not_false, List.append_nil]
    refine rupOk_cS_fwd (s₁.apply hu.sf) (by simp) ?_
    refine RupOk.id_conflict lookup_cons_self
      (nodup_termVar_normalize _) fun σ hσ hc => ?_
    have := I.prune_dim (b := b) hi hu.nW hu.bnd.1 hc (lit_of hσ (by simp)) (lit_of hσ (by simp))
    omega
  obtain ⟨h₂, s₂⟩ := Run.rup I h₁ hr (fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact hu.S
    · simpa using Nat.lt_of_lt_of_le hi h.1.base_le)
  exact ⟨_, by simpa [push_push, prSteps] using h₂, s₁.trans s₂, by simp [lookup_cons]⟩

theorem holds_trClause {σ : ℕ → Bool} {i : ℕ} {u t : Node} {b : Bool} :
    (trClause i u b t).normalize.Holds σ ↔
      (σ u.S = true → σ i = b → σ t.S = true) := by
  simp only [trClause, holds_normalize, holds_clause, Literal.eval_mk, List.mem_cons,
    List.not_mem_nil, or_false, or_and_right, exists_or, exists_eq_left, beq_iff_eq]
  cases σ u.S <;> cases σ i <;> cases σ t.S <;> cases b <;> decide

/-- The facts about the implication number `k` for the value `b` out of `u`: it makes some
target of the kept transitions `tr` true when `S_u` and `xᵢ = b` are. -/
def ClsOk (i : ℕ) (db : List (ℕ × PBConstr)) (u : Node) (tr : List Tr) (b : Bool)
    (k : ℕ) : Prop :=
  ∃ c, lookup db k = some c ∧ (c.terms.map termVar).Nodup ∧
    ∀ σ, c.Holds σ → σ u.S = true → σ i = b → ∃ x ∈ tr, σ x.tgt.S = true

theorem clsOk_iff {i : ℕ} {db : List (ℕ × PBConstr)} {u : Node} {tr : List Tr} {b : Bool}
    {k : ℕ} :
    ClsOk i db u tr b k ↔
      ∃ c, lookup db k = some c ∧ (c.terms.map termVar).Nodup ∧
        ∀ σ, c.Holds σ → σ u.S = true → σ i = b → ∃ x ∈ tr, σ x.tgt.S = true := Iff.rfl

/-- The facts about a kept transition out of `u` into `L'`. -/
def TrOk (m : Mode) (i : ℕ) (db : List (ℕ × PBConstr)) (L' : List Node) (u : Node)
    (x : Tr) : Prop :=
  x.tgt ∈ L' ∧ x.tgt.st.1 ≤ (I.succSt i u.st x.val).1 ∧ x.tgt.st.2 ≤ (I.succSt i u.st x.val).2 ∧
    (m.dom = false → x.tgt.st = I.succSt i u.st x.val) ∧
    lookup db x.id = some (trClause i u x.val x.tgt).normalize

theorem trOk_iff {m : Mode} {i : ℕ} {db : List (ℕ × PBConstr)} {L' : List Node} {u : Node}
    {x : Tr} :
    I.TrOk m i db L' u x ↔
      x.tgt ∈ L' ∧ x.tgt.st.1 ≤ (I.succSt i u.st x.val).1 ∧
        x.tgt.st.2 ≤ (I.succSt i u.st x.val).2 ∧
        (m.dom = false → x.tgt.st = I.succSt i u.st x.val) ∧
        lookup db x.id = some (trClause i u x.val x.tgt).normalize := by rfl

private theorem trans1_spec {m : Mode} {i : ℕ} (hi : i < I.n) {L' : List Node} {u : Node} :
    ∀ (bs : List Bool) (e : ProofLog) (db : List (ℕ × PBConstr)), I.Run X e db →
      I.NodeOk i db e.var u → (∀ t ∈ L', I.NodeOk (i + 1) db e.var t) →
      (∀ b ∈ bs, I.keep m i u.st b = true → Cover m L' (I.succSt i u.st b)) →
      ∃ db', I.Run X (I.trans1 m i L' u e bs).acc db' ∧ Sub db db' ∧
        (I.trans1 m i L' u e bs).tr.map (·.val) = bs.filter (I.keep m i u.st) ∧
        (∀ x ∈ (I.trans1 m i L' u e bs).tr, I.TrOk m i db' L' u x) ∧
        (I.trans1 m i L' u e bs).cls.length = bs.length ∧
        (∀ p ∈ bs.zip (I.trans1 m i L' u e bs).cls,
          ClsOk i db' u (I.trans1 m i L' u e bs).tr p.1 p.2) ∧
        (I.trans1 m i L' u e bs).acc.var = e.var
  | [], e, db, h, _, _, _ => ⟨db, h, Sub.refl _, rfl, by simp [trans1], rfl, by simp [trans1],
      rfl⟩
  | b :: bs, e, db, h, hu, hL', hbs => by
    by_cases hk : I.keep m i u.st b = true
    · obtain ⟨htm, hts₁, hts₂, hex⟩ := tgt_spec (hbs b List.mem_cons_self hk)
      obtain ⟨db₁, h₁, s₁, hl₁⟩ := I.trSteps_spec hi h hu (hL' _ htm) hts₁ hts₂
      obtain ⟨db', h', s', hmap, hall, hlen, hcls, hv⟩ := trans1_spec hi bs _ db₁ h₁
        (hu.mono I s₁ (by simp)) (fun t ht => (hL' t ht).mono I s₁ (by simp))
        (fun b hb => hbs b (List.mem_cons_of_mem _ hb))
      simp only [trans1, hk, ↓reduceIte]
      refine ⟨db', h', s₁.trans s', by simp [hmap, hk], ?_, by simp [hlen], ?_, by simpa using hv⟩
      · rintro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨htm, hts₁, hts₂, hex, s'.apply hl₁⟩
        · exact hall x hx
      · rintro p hp
        rcases List.mem_cons.1 hp with rfl | hp
        · exact ⟨_, s'.apply hl₁, nodup_termVar_normalize _,
            fun σ hc hS hx => ⟨_, List.mem_cons_self, holds_trClause.1 hc hS hx⟩⟩
        · obtain ⟨c, hc, hnd, hsem⟩ := hcls p hp
          exact ⟨c, hc, hnd, fun σ hσ hS hx =>
            (hsem σ hσ hS hx).imp fun _ hx => ⟨List.mem_cons_of_mem _ hx.1, hx.2⟩⟩
    · have hk' : I.keep m i u.st b = false := by simpa using hk
      obtain ⟨db₁, h₁, s₁, hl₁⟩ := I.prSteps_spec hi h hu hk'
      obtain ⟨db', h', s', hmap, hall, hlen, hcls, hv⟩ := trans1_spec hi bs _ db₁ h₁
        (hu.mono I s₁ (by simp)) (fun t ht => (hL' t ht).mono I s₁ (by simp))
        (fun b hb => hbs b (List.mem_cons_of_mem _ hb))
      simp only [trans1, hk', Bool.false_eq_true, ↓reduceIte]
      refine ⟨db', h', s₁.trans s', by simp [hmap, hk'], hall, by simp [hlen], ?_,
        by simpa using hv⟩
      rintro p hp
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨_, s'.apply hl₁, nodup_termVar_normalize _, fun σ hc hS hx => by
          simp [holds_normalize, holds_clause, hS, hx] at hc⟩
      · exact hcls p hp

/-- **The facts about the transitions out of a node** of layer `i` into the layer `L'`. -/
structure OutOk (m : Mode) (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (L' : List Node)
    (o : Out) : Prop where
  /-- The node's facts. -/
  u : I.NodeOk i db V o.u
  /-- The kept values. -/
  vals : o.tr.map (·.val) = (vals (I.dom i)).filter (I.keep m i o.u.st)
  /-- The kept transitions' facts. -/
  tr : ∀ x ∈ o.tr, I.TrOk m i db L' o.u x
  /-- `S ⇒ ⋁ S'`. -/
  succ : lookup db o.succ = some (I.succClause i o.u o.tr).normalize

theorem OutOk.mono {m : Mode} {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    {L' : List Node} {o : Out} (h : I.OutOk m i db V L' o) (hs : Sub db db') (hV : V ≤ V') :
    I.OutOk m i db' V' L' o :=
  ⟨h.u.mono I hs hV, h.vals, fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := h.tr x hx
    exact ⟨h1, h2, h3, h4, hs.apply h5⟩, hs.apply h.succ⟩

/-- Derives `S_u ∧ D ⇒ ⋁ S_t` by RUP from per-value clauses `cls` satisfying `ClsOk`. -/
private theorem rup_succClause_of_cls {i : ℕ} {db : List (ℕ × PBConstr)} {u : Node}
    {tr : List Tr} {cls : List ℕ} (hlen : cls.length = (vals (I.dom i)).length)
    (hcls : ∀ p ∈ (vals (I.dom i)).zip cls, ClsOk i db u tr p.1 p.2) :
    rup db (I.succClause i u tr) (.neg :: cls.map .id) = true := by
  refine rup_clause ?_
  set K := ((u.S, false) :: I.fixNeg i ++ tr.map fun x => (x.tgt.S, true)).map
    Std.Internal.Sat.Literal.negate ++ []
  have hK : ∀ x ∈ tr, (x.tgt.S, false) ∈ K := fun x hx =>
    List.mem_append_left _ (List.mem_map.2 ⟨(x.tgt.S, true),
      List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_map.2 ⟨x, hx, rfl⟩)), rfl⟩)
  have hSK : (u.S, true) ∈ K := by simp [K, Std.Internal.Sat.Literal.negate]
  have hkey : ∀ p ∈ (vals (I.dom i)).zip cls, ∃ c, lookup db p.2 = some c ∧
      (c.terms.map termVar).Nodup ∧ ∀ σ, Consistent σ K → c.Holds σ → σ i = !p.1 := by
    intro p hp
    obtain ⟨c, hc, hnd, hsem⟩ := hcls p hp
    refine ⟨c, hc, hnd, fun σ hσ hcσ => ?_⟩
    by_contra hne
    obtain ⟨x, hx', hxS⟩ := hsem σ hcσ (lit_of hσ hSK) (by
      cases h1 : σ i <;> cases h2 : p.1 <;> simp_all)
    have := lit_of hσ (hK x hx')
    simp [hxS] at this
  cases hd : I.dom i with
  | none =>
    rw [hd] at hlen hkey
    obtain ⟨k₀, k₁, rfl⟩ := List.length_eq_two.1 (by simpa [vals] using hlen)
    obtain ⟨c₀, hc₀, hn₀, hs₀⟩ := hkey (false, k₀) (by simp [vals])
    obtain ⟨c₁, hc₁, hn₁, hs₁⟩ := hkey (true, k₁) (by simp [vals])
    refine RupOk.id_imp (L := [(i, true)]) hc₀ hn₀
      (fun σ hσ hc => by simp [Consistent, hs₀ σ hσ hc])
      (RupOk.id_conflict hc₁ hn₁ fun σ hσ hc => by
        have h1 := hs₁ σ (fun l hl => hσ l (List.mem_append_right _ hl)) hc
        have h2 := lit_of hσ (v := i) (b := true) (by simp)
        simp [h1] at h2)
  | some b =>
    rw [hd] at hlen hkey
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.1 (by simpa [vals] using hlen)
    obtain ⟨c, hc, hn, hs⟩ := hkey (b, k) (by simp [vals])
    refine RupOk.id_conflict hc hn fun σ hσ hcσ => by
      have h1 := hs σ hσ hcσ
      have h2 := lit_of hσ (v := i) (b := b)
        (by simp [K, fixNeg, hd, Std.Internal.Sat.Literal.negate])
      grind

/-- **A node's transitions run**, then `S_u ∧ D ⇒ ⋁ S_t` by RUP (equations (16) and (20)). -/
private theorem transOut_spec {m : Mode} {i : ℕ} (hi : i < I.n) {L' : List Node} {e : ProofLog}
    {db : List (ℕ × PBConstr)} (h : I.Run X e db) {u : Node} (hu : I.NodeOk i db e.var u)
    (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hbs : ∀ b ∈ vals (I.dom i), I.keep m i u.st b = true → Cover m L' (I.succSt i u.st b)) :
    ∃ db', I.Run X (I.transOut m i L' e u).1 db' ∧ Sub db db' ∧
      (I.transOut m i L' e u).2.u = u ∧
      I.OutOk m i db' (I.transOut m i L' e u).1.var L' (I.transOut m i L' e u).2 ∧
      (I.transOut m i L' e u).1.var = e.var := by
  obtain ⟨db₁, h₁, s₁, hmap, hall, hlen, hcls, hv⟩ :=
    I.trans1_spec hi (vals (I.dom i)) e db h hu hL' hbs
  have hvo : (I.transOut m i L' e u).1.var = e.var := by simpa [transOut] using hv
  obtain ⟨h₂, s₂⟩ := Run.rup I h₁ (I.rup_succClause_of_cls hlen hcls) (fun v hv' => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv'
    simp only [fixNeg, List.mem_cons, List.mem_append, List.mem_map] at hl
    rw [hv]
    rcases hl with (rfl | hl) | ⟨x, hx, rfl⟩
    · exact hu.S
    · cases hd : I.dom i with
      | none => simp [hd] at hl
      | some c =>
        simp only [hd, Option.map_some, Option.toList_some, List.mem_singleton] at hl
        have := h.1.base_le
        subst hl
        omega
    · exact (hL' _ (hall x hx).1).S)
  refine ⟨_, h₂, s₁.trans s₂, rfl,
    ⟨hu.mono I (s₁.trans s₂) hvo.ge, hmap, fun x hx => ?_, lookup_cons_self⟩, hvo⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall x hx
  exact ⟨h1, h2, h3, h4, s₂.apply h5⟩

private theorem trans_spec {m : Mode} {i : ℕ} (hi : i < I.n) {L' : List Node}
    (L : List Node) (e : ProofLog) (db : List (ℕ × PBConstr)) (h : I.Run X e db)
    (hL : ∀ u ∈ L, I.NodeOk i db e.var u) (hL' : ∀ t ∈ L', I.NodeOk (i + 1) db e.var t)
    (hs : ∀ u ∈ L, ∀ b ∈ vals (I.dom i), I.keep m i u.st b = true →
      Cover m L' (I.succSt i u.st b)) :
    ∃ db', I.Run X (I.trans m i L' e L).1 db' ∧ Sub db db' ∧
      (I.trans m i L' e L).2.map (·.u) = L ∧
      (∀ o ∈ (I.trans m i L' e L).2, I.OutOk m i db' (I.trans m i L' e L).1.var L' o) ∧
      (I.trans m i L' e L).1.var = e.var := by
  have hres := emitMap_spec (f := I.trans m i L') (step := I.transOut m i L')
    (key := Out.u) (keyIn := id)
    (ElemOk := fun db V u => I.NodeOk i db V u ∧ (∀ t ∈ L', I.NodeOk (i + 1) db V t) ∧
      ∀ b ∈ vals (I.dom i), I.keep m i u.st b = true → Cover m L' (I.succSt i u.st b))
    (OutOk := fun db V o => I.OutOk m i db V L' o)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s he => ⟨he.1.mono I s le_rfl, fun t ht => (he.2.1 t ht).mono I s le_rfl, he.2.2⟩)
    (fun s ho => ho.mono I s le_rfl)
    (fun hr he => I.transOut_spec hi hr he.1 he.2.1 he.2.2)
    L e db h (fun u hu => ⟨hL u hu, hL', hs u hu⟩)
  simpa only [List.map_id] using hres

/-! ### At-least-one constraints and the forward pass -/

/-- **The at-least-one constraint of a layer conflicts** with the fixed literals and the falsity
of every node of the layer. -/
theorem rupOk_alo {db : List (ℕ × PBConstr)} {neg : PBConstr} {k : ℕ} {hs : List Hint}
    {L : List Node} {K : List (Literal ℕ)} (halo : lookup db k = some (I.aloClause L).normalize)
    (hD : ∀ l ∈ I.fixedLits, l ∈ K) (hL : ∀ u ∈ L, (u.S, false) ∈ K) :
    RupOk db neg (.id k :: hs) K :=
  RupOk.id_conflict halo (nodup_termVar_normalize _) fun _ hσ =>
    alo_conflict_clause Node.S (fun m hm => hσ m (hD m hm)) fun u hu => lit_of hσ (hL u hu)

/-- Under the fixed literals and the falsity of every node of `L'`, the clause `S_u ∧ D ⇒ ⋁ S_t`
of a node whose targets are in `L'` makes `S_u` false. -/
theorem succ_false {i : ℕ} (hi : i < I.n) {o : Out} {σ : ℕ → Bool}
    {K : List (Literal ℕ)} (hD : ∀ l ∈ I.fixedLits, l ∈ K)
    (hL' : ∀ x ∈ o.tr, (x.tgt.S, false) ∈ K) (hσ : Consistent σ K)
    (hc : (I.succClause i o.u o.tr).normalize.Holds σ) : σ o.u.S = false := by
  rw [holds_normalize, succClause, holds_clause] at hc
  obtain ⟨l, hl, hev⟩ := hc
  simp only [List.mem_cons, List.mem_append, List.mem_map] at hl
  rcases hl with (rfl | hl) | ⟨x, hx, rfl⟩
  · simpa using hev
  · cases hd : I.dom i with
    | none => simp [fixNeg, hd] at hl
    | some b =>
      simp only [fixNeg, hd, Option.map_some, Option.toList_some, List.mem_singleton] at hl
      subst hl
      have := lit_of hσ (hD _ ((I.mem_fixedLits).2 ⟨hi, hd⟩))
      simp [this] at hev
  · have := lit_of hσ (hL' x hx)
    simp [this] at hev

/-- **The at-least-one constraint of the next layer runs** (equations (22)–(23)). -/
private theorem rup_alo {m : Mode} {i : ℕ} (hi : i < I.n) {db : List (ℕ × PBConstr)} {V : ℕ}
    {L L' : List Node} {outs : List Out} {alo : ℕ} (hmap : outs.map (·.u) = L)
    (houts : ∀ o ∈ outs, I.OutOk m i db V L' o)
    (halo : lookup db alo = some (I.aloClause L).normalize) :
    rup db (I.aloClause L') (.neg :: outs.map (fun o => .id o.succ) ++ [.id alo]) = true :=
  rup_alo_clause Node.S Out.u Out.succ hmap
    (fun o ho => ⟨_, (houts o ho).succ, fun _ hσ hc => I.succ_false hi
      (fun _ hl => List.mem_append_left _ hl)
      (fun _ hx => List.mem_append_right _ (List.mem_map.2 ⟨_, ((houts o ho).tr _ hx).1, rfl⟩))
      hσ hc⟩)
    halo

/-- **The facts about a layer** `i` of the forward pass. -/
abbrev LayOk (m : Mode) (i : ℕ) (db : List (ℕ × PBConstr)) (V : ℕ) (r : LayerRec) : Prop :=
  DPLayOk LayerRec.i LayerRec.nodes LayerRec.alo Node.st (I.layM m) I.NodeOk I.aloClause i db V r

theorem LayOk.mono {m : Mode} {i : ℕ} {db db' : List (ℕ × PBConstr)} {V V' : ℕ}
    {r : LayerRec} (h : I.LayOk m i db V r) (hs : Sub db db') (hV : V ≤ V') :
    I.LayOk m i db' V' r :=
  DPLayOk.mono (fun hs' hV' hu => hu.mono I hs' hV') h hs hV

/-- **The layers before layer `j`**, latest first, the nodes of layer `j` being `L'`: each with
its facts and its transitions into the layer after it. -/
abbrev Chain (m : Mode) (db : List (ℕ × PBConstr)) (V : ℕ) :
    ℕ → List Node → List LayerRec → Prop :=
  DPChain LayerRec.i LayerRec.nodes LayerRec.outs LayerRec.alo Node.st Out.u (I.layM m)
    I.NodeOk (I.OutOk m) I.aloClause db V

theorem Chain.mono {m : Mode} {db db' : List (ℕ × PBConstr)} {V V' : ℕ} (hs : Sub db db')
    (hV : V ≤ V') : ∀ {j : ℕ} {L' : List Node} {rs : List LayerRec}, I.Chain m db V j L' rs →
      I.Chain m db' V' j L' rs :=
  DPChain.mono (fun hs' hV' hu => hu.mono I hs' hV') (fun hs' hV' ho => ho.mono I hs' hV') hs hV

private theorem dominates_refl (s : St) : dominates s s = true := by simp [dominates]

private theorem dominates_trans {a b c : St} (h₁ : dominates a b = true)
    (h₂ : dominates b c = true) :
    dominates a c = true := by
  simp only [dominates, Bool.and_eq_true, decide_eq_true_eq] at *
  omega

private theorem dominated_insertSt {C K : List St} (h : ∀ c ∈ C, ∃ t ∈ K, dominates t c = true)
    (s : St) : ∀ c ∈ s :: C, ∃ t ∈ insertSt K s, dominates t c = true := by
  unfold insertSt
  split_ifs with hd
  · obtain ⟨t, ht, hts⟩ := List.any_eq_true.1 hd
    rintro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨t, ht, hts⟩
    · exact h c hc
  · rintro c hc
    rcases List.mem_cons.1 hc with rfl | hc
    · exact ⟨c, List.mem_cons_self, dominates_refl c⟩
    · obtain ⟨t, ht, htc⟩ := h c hc
      by_cases hst : dominates s t = true
      · exact ⟨s, List.mem_cons_self, dominates_trans hst htc⟩
      · exact ⟨t, List.mem_cons_of_mem _ (List.mem_filter.2 ⟨ht, by simpa using hst⟩), htc⟩

private theorem dominated_foldl : ∀ (L : List St) {C K : List St},
    (∀ c ∈ C, ∃ t ∈ K, dominates t c = true) →
    ∀ c ∈ C ++ L, ∃ t ∈ L.foldl insertSt K, dominates t c = true
  | [], _, _, h => by simpa using h
  | s :: L, C, K, h => fun c hc =>
    dominated_foldl L (C := s :: C) (K := insertSt K s) (dominated_insertSt h s) c (by grind)

/-- **Every kept successor is covered** by a state of the next layer: equal to it, or, with
`m.dom`, dominating it. -/
private theorem cover_nextL {m : Mode} {i : ℕ} {L : List St} {st : St} (hst : st ∈ L) {b : Bool}
    (hb : b ∈ vals (I.dom i)) (hk : I.keep m i st b = true) :
    ∃ t ∈ I.nextL m i L, (if m.dom then dominates t (I.succSt i st b)
      else t == I.succSt i st b) = true := by
  have hc : I.succSt i st b ∈ I.cands m i L := by
    simp only [cands, List.mem_flatMap, List.mem_map, List.mem_filter]
    exact ⟨st, hst, b, ⟨hb, hk⟩, rfl⟩
  cases hm : m.dom
  · exact ⟨I.succSt i st b, by simpa [nextL, hm] using List.mem_dedup.2 hc, by simp⟩
  · obtain ⟨t, ht, hdom⟩ := dominated_foldl (I.cands m i L) (C := []) (K := [])
      (by simp) _ (by simpa using hc)
    exact ⟨t, by simpa [nextL, hm] using ht, by simpa using hdom⟩

private theorem cover_of_map {m : Mode} {L' : List Node} {S : List St} (hS : L'.map (·.st) = S)
    {st : St} (h : ∃ t ∈ S, (if m.dom then dominates t st else t == st) = true) :
    Cover m L' st := by
  obtain ⟨_, ht, hp⟩ := h
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (hS ▸ ht)
  exact ⟨u, hu, hp⟩

/-- **The forward pass runs**: from layer `i`, the layers `i + 1, …, n` with their transitions and
at-least-one constraints. -/
private theorem fwd_spec (m : Mode) (hX : I.CtxOk X)
    (k i : ℕ) (e : ProofLog) (L : List Node) (alo : ℕ) (recs : List LayerRec)
    (db : List (ℕ × PBConstr)) (hk : i + k = I.n) (h : I.Run X e db)
    (hL : I.LayOk m i db e.var ⟨i, L, [], alo⟩) (hc : I.Chain m db e.var i L recs)
    (hidx : recs.map (·.i) = (List.range i).reverse) :
    ∃ db', I.Run X (I.fwd m k i e L alo recs).1 db' ∧ Sub db db' ∧
      ∃ rn rs, (I.fwd m k i e L alo recs).2 = rn :: rs ∧
        I.LayOk m I.n db' (I.fwd m k i e L alo recs).1.var rn ∧
        I.Chain m db' (I.fwd m k i e L alo recs).1.var I.n rn.nodes rs ∧
        rs.map (·.i) = (List.range I.n).reverse :=
  emitFwd_spec (Run := I.Run X) (NodeOk := I.NodeOk) (OutOk := I.OutOk m) (D := I.fixedLits)
    (n := I.n) LayerRec.mk LayerRec.i LayerRec.nodes LayerRec.outs LayerRec.alo Node.st Node.S
    Out.u Out.succ (I.layM m) (I.nextL m) I.mkLayer (I.trans m) (I.fwd m)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun hs hV hu => hu.mono I hs hV) (fun hs hV ho => ho.mono I hs hV) (fun hu => hu.S)
    (fun hr hrup hv => Run.rup I hr hrup hv)
    (fun hr _ hl => Nat.lt_of_lt_of_le (I.vars_fixedLits hl) hr.1.base_le)
    (fun hi hr => I.mkLayer_spec (by omega) _ _ _ hX hr fun _ hst => I.le_tot_of_mem_layM hst)
    (fun hi hr hL' hL'' hmap => I.trans_spec hi _ _ _ hr hL' hL'' fun _ hu _ hb hk' =>
      cover_of_map hmap (I.cover_nextL (List.mem_map_of_mem hu) hb hk'))
    (fun hi hmap houts halo => I.rup_alo hi hmap houts halo)
    k i e L alo recs db hk h hL hc hidx

/-- **The forward pass from the start runs**, for a start state numbering its constraints below
`3` over item variables. -/
theorem forward_spec (m : Mode) (hX : I.CtxOk X) {db₀ : List (ℕ × PBConstr)}
    (h₀' : I.Run X ⟨[], 3, I.n⟩ db₀) :
    ∃ db, I.Run X (I.forward m).1 db ∧ Sub db₀ db ∧ ∃ rn rs, (I.forward m).2 = rn :: rs ∧
      I.LayOk m I.n db (I.forward m).1.var rn ∧
      I.Chain m db (I.forward m).1.var I.n rn.nodes rs ∧
      rs.map (·.i) = (List.range I.n).reverse := by
  obtain ⟨db₁, h₀, s₀, hmap₀, hok₀, hv₀⟩ := I.mkLayer_spec (i := 0) (Nat.zero_le _)
    (I.layM m 0) ⟨[], 3, I.n⟩ _ hX h₀' (fun st hst => I.le_tot_of_mem_layM hst)
  set r₀ := I.mkLayer 0 ⟨[], 3, I.n⟩ (I.layM m 0) with hr₀
  obtain ⟨u₀, hu₀, hst₀⟩ := List.map_eq_singleton_iff.1 hmap₀
  have hn₀ := hok₀ u₀ (hu₀ ▸ List.mem_cons_self)
  have hrup : rup db₁ (I.aloClause r₀.2) [.neg, .id (r₀.2.headD noNode).wb,
      .id (r₀.2.headD noNode).pb, .id (r₀.2.headD noNode).sb] = true := by
    rw [hu₀]
    refine rup_clause_append ?_
    simp only [List.headD_cons, List.map_cons, List.map_nil, Std.Internal.Sat.Literal.negate,
      Bool.not_true]
    have hbw : ∀ {z k : ℕ} {c : PBConstr} {hs : List Hint} {K : List (Literal ℕ)},
        lookup db₁ k = some (impl [(z, false)] c.negate).normalize → (∀ σ, c.Holds σ) →
        RupOk db₁ (I.aloClause [u₀]).negate hs ([(z, true)] ++ K) →
        RupOk db₁ (I.aloClause [u₀]).negate (.id k :: hs) K := fun hlk hc =>
      RupOk.id_imp hlk (nodup_termVar_normalize _) fun σ _ h' => by
        rw [holds_normalize, holds_impl_neg_negate] at h'
        simp [Consistent, h' (hc σ)]
    refine hbw hn₀.wb (fun _ => by simp [cW, hst₀, holds_dimC])
      (hbw hn₀.pb (fun _ => by simp [cP, hst₀, holds_dimC])
        (rupOk_cS_bwd_conflict hn₀.sb (by simp) (by simp) (by simp)))
  obtain ⟨h₁, s₁⟩ := Run.rup I h₀ hrup (fun v hv => by
    obtain ⟨l, hl, rfl⟩ := vars_clause hv
    rcases List.mem_append.1 hl with hl | hl
    · have := I.vars_negD hl
      have := h₀.1.base_le
      omega
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hl
      exact (hok₀ t ht).S)
  obtain ⟨db₂, h₂, s₂, rest⟩ := I.fwd_spec m hX I.n 0 _ r₀.2 r₀.1.next [] _ (by omega) h₁
    ⟨rfl, hmap₀, fun u hu => (hok₀ u hu).mono I s₁ (by simp), lookup_cons_self⟩ DPChain.nil rfl
  exact ⟨db₂, h₂, s₀.trans (s₁.trans s₂), rest⟩

/-! ### Reachable states -/

/-- The state of the assignment `σ` after the first `i` items. -/
def stOf (σ : ℕ → Bool) (i : ℕ) : St := (part σ I.w true i, part σ I.p false i)

theorem stOf_def (σ : ℕ → Bool) (i : ℕ) :
    I.stOf σ i = (part σ I.w true i, part σ I.p false i) := by rfl

theorem stOf_succ (σ : ℕ → Bool) (i : ℕ) :
    I.stOf σ (i + 1) = I.succSt i (I.stOf σ i) (σ i) := by
  simp [stOf, succSt, part_succ]

/-- Changing an assignment at item `i` keeps its state after the first `i` items. -/
theorem stOf_update (σ : ℕ → Bool) (i : ℕ) (b : Bool) :
    I.stOf (Function.update σ i b) i = I.stOf σ i := by
  have h : ∀ j < i, Function.update σ i b j = σ j :=
    fun j hj => Function.update_of_ne (Nat.ne_of_lt hj) _ _
  simp only [stOf]
  rw [part_congr h, part_congr h]

/-- **The states of a layer are reached**: by an assignment allowed by the domains, and, with
pruning, within the capacity. -/
theorem exists_of_mem_layM {m : Mode} : ∀ {i : ℕ} {st : St}, st ∈ I.layM m i →
    ∃ σ, I.stOf σ i = st ∧ (m.prune = true → st.1 ≤ I.C)
  | 0, _, h => by
    simp only [layM, List.mem_singleton] at h
    exact ⟨fun _ => false, by simp [h, stOf, part_def], fun _ => by simp [h]⟩
  | i + 1, _, h => by
    obtain ⟨_, h₀, b, -, hk, rfl⟩ := I.mem_nextL h
    obtain ⟨σ, hσ, -⟩ := exists_of_mem_layM h₀
    refine ⟨Function.update σ i b, by simp [stOf_succ, stOf_update, hσ], fun hp => ?_⟩
    simpa [keep, hp, succSt] using hk

end Inst

/-! ### Instances on `Fin n` -/

section

variable {n : ℕ}

theorem map_finRange {α : Type*} (g : ℕ → α) :
    (List.finRange n).map (fun i => g i.val) = (List.range n).map g := by
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  rfl

/-- The capacity constraint of the instance on `Fin n`. -/
theorem Inst.capC_ofFin (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) :
    (Inst.ofFin w p C P dom).capC =
      ⟨(List.finRange n).map fun i => (w i, (i.val, false)),
        ((List.finRange n).map w).sum - C⟩ := by
  simp only [Inst.capC, Inst.tot, Inst.ofFin, ← map_finRange]
  congr 1
  · exact List.map_congr_left fun i _ => by simp [i.isLt]
  · congr 2
    exact List.map_congr_left fun i _ => by simp [i.isLt]

/-- The weight of the items an assignment takes, as the dynamic program counts it. -/
theorem Inst.part_ofFin (σ : ℕ → Bool) (a : Fin n → ℕ) :
    Inst.part σ (fun j => if h : j < n then a ⟨j, h⟩ else 0) true n = ∑ i ∈ chosen n σ, a i := by
  rw [chosen, Finset.sum_filter, Inst.part_def, ← map_finRange
    (fun j => Inst.bit (σ j) true (if h : j < n then a ⟨j, h⟩ else 0)), ← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases σ i.val <;> simp [Inst.bit]

/-- The total weight, as the dynamic program counts it. -/
theorem Inst.tot_ofFin (a : Fin n → ℕ) :
    Inst.tot (fun j => if h : j < n then a ⟨j, h⟩ else 0) n = ∑ i, a i := by
  rw [Inst.tot, ← map_finRange (fun j => if h : j < n then a ⟨j, h⟩ else 0), ← Fin.sum_univ_def]
  exact Finset.sum_congr rfl fun i _ => by simp [i.isLt]

end

end Cslib.Logic.PL.VeriPB.Knapsack

end
