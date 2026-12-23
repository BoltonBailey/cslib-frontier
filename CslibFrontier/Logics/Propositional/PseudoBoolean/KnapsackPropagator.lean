/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Knapsack
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Logics.Propositional.PseudoBoolean.NormalForm
import Mathlib.Algebra.BigOperators.Fin

/-!
# Proof logging for a knapsack propagator

A *knapsack constraint* over `n` items, of weights `w i` and profits `p i`, with a capacity `C`
and a profit bound `P`, asks for a set of items of weight at most `C` and profit at least `P`. As
a propagator in a constraint solver, it receives the current *domains* of the items (each free,
or fixed to `0` or `1`) and removes every value of a domain that no solution of the constraint
agreeing with the domains supports (`Cslib.Logic.PL.VeriPB.Knapsack.Supported`). This file gives
such a propagator, by a dynamic program, that writes a kernel-format VeriPB proof justifying each
removal, after §3.3 of [Demirović, McCreesh, McIlree, Nordström, Oertel and
Sidorov][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024], in the proof-logging framework for
constraint programming of [Gocht, McCreesh and Nordström][GochtMcCreeshNordstrom2022]: a
propagator justifies the implication `D ⇒ xᵢ ≠ b` from its antecedent `D`, the literals that the
domains fix.

**The encoding** (`Cslib.Logic.PL.VeriPB.Knapsack.propFormula`): item `i` is the variable `i`;
the formula is the capacity constraint `∑ wᵢ ¬xᵢ ≥ ∑ wᵢ - C` of the certified knapsack
(`Cslib.Logic.PL.VeriPB.Knapsack.capacity`, `Cslib.Logic.PL.VeriPB.Knapsack.holds_capacity_iff`)
and the profit constraint `∑ pᵢ xᵢ ≥ P` (`Cslib.Logic.PL.VeriPB.Knapsack.profitBound`,
`Cslib.Logic.PL.VeriPB.Knapsack.holds_profitBound_iff`).

**The dynamic program.** Layer `i` holds the states `(w, q)` reachable on the first `i` items
under the domains: the weight taken and the profit left out. States are merged only when they are
equal, as the paper requires of a propagator (§3.3, difference 4). A forward pass builds the
layers; a backward pass finds the states with a feasible completion; the value `b` of item `j` is
removed when no state of layer `j` has a successor by `b` with a feasible completion.

**The proof.** The forward pass is the state-graph emitter of
`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackDP`, shared with the certified knapsack,
run without merging or pruning (`Cslib.Logic.PL.VeriPB.Knapsack.Mode`): as in the paper's
equations (8)–(23), each node `u` of layer `i` gets extension variables, defined by
`Cslib.Logic.PL.VeriPB.reify`:
`W ⇔ ∑_{j<i} wⱼ xⱼ ≥ w`, `P ⇔ ∑_{j<i} pⱼ ¬xⱼ ≥ q` and `S ⇔ W + P ≥ 2`. Then:
* each transition `S_u ∧ (xᵢ = b) ⇒ S_t` is derived by adding halves of the reifications of `W`
  and of `P` and closing by RUP, and `S_u ∧ D ⇒ ⋁ S_t` by RUP from the transitions;
* the at-least-one constraint `D ⇒ ⋁_{u} S_u` of each layer follows by RUP from that of the layer
  before;
* the backward pass refutes each state without a feasible completion, `D ⇒ ¬S_t`: in the last
  layer by adding the forward half of `W` to the capacity constraint, or that of `P` to the profit
  constraint, then RUP; earlier, by RUP from the refutations of its targets;
* each removal `D ⇒ xⱼ ≠ b` follows by RUP from the refutations of the targets by `b`, the
  transitions and the at-least-one constraint of layer `j`.

The proof has no conclusion; it runs with the item variables as the preserved set, so that each
derived constraint over the items holds at every solution of the formula.

**Soundness and completeness.** The checker accepts the proof on every instance
(`Cslib.Logic.PL.VeriPB.Knapsack.checkRed_propagate`), and the database it reaches holds the
removal clause `D ⇒ xⱼ ≠ b` (`Cslib.Logic.PL.VeriPB.Knapsack.remClause`,
`Cslib.Logic.PL.VeriPB.Knapsack.holds_remClause_iff`) of every removed value
(`Cslib.Logic.PL.VeriPB.Knapsack.runTop_propagate`). This is proved, not checked when the proof
runs, for the forward pass by `Cslib.Logic.PL.VeriPB.Knapsack.Inst.forward_spec`: each `rup` step
is shown accepted by the completeness of unit propagation on constraints over
distinct variables (`CslibFrontier.Logics.Propositional.PseudoBoolean.RupComplete`), from the
meaning of the constraints its hints name, and each addition by the slacks of the reification
halves. The propagator removes exactly the unsupported values
(`Cslib.Logic.PL.VeriPB.Knapsack.mem_removed_iff`): a removed value is unsupported because the
checker's soundness makes its derived clause `D ⇒ xⱼ ≠ b` hold at every solution, and an
unsupported value is removed because the dynamic program is exact.

**Departures from the paper.** §3.3 (p. 9:11) cites Trick's propagator for a single `0`–`1`
linear inequality whose sum is an integer variable, and the work of Fahle and Sellmann, Sellmann,
Katriel et al. and Malitsky et al., and MiniZinc's definition, for two linear equalities summing to
two integer variables over items that need not be `0`–`1`. Its proof has states `S^i_{w,p}`
reifying exact sums by four variables (equations (24)–(26)), direct variables for non-Boolean
domains, and propagation on the sum variables. Here the items are `0`–`1` variables with domains
of fixed literals, the sums are bounded by constants, and each state reifies one-sided sums by two
variables, as in §3.1: a weight of at least `w` and a profit left out of at least `q`. Every
condition under which a state is refuted is monotone in both, so the one-sided states suffice,
and the states are still exact. The proof deletes nothing. The integer-domain constraint with sum
variables and the exact states of equations (24)–(26) is tracked in #7222 and formalized in
`CslibFrontier.Logics.Propositional.PseudoBoolean.KnapsackTrick`.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Knapsack.profitBound`, `Cslib.Logic.PL.VeriPB.Knapsack.propFormula`: the
  encoding.
* `Cslib.Logic.PL.VeriPB.Knapsack.Supported`: a value supported under the domains.
* `Cslib.Logic.PL.VeriPB.Knapsack.Propagation`, `Cslib.Logic.PL.VeriPB.Knapsack.propagate`: the
  propagator and its output.
* `Cslib.Logic.PL.VeriPB.Knapsack.remClause`: the removal clause `D ⇒ xⱼ ≠ b`.

## Main results

* `Cslib.Logic.PL.VeriPB.Knapsack.holds_profitBound_iff`: the profit constraint is correct.
* `Cslib.Logic.PL.VeriPB.Knapsack.runTop_propagate`: the propagator's proof runs and derives the
  removal clause of every removed value, whose meaning is
  `Cslib.Logic.PL.VeriPB.Knapsack.holds_remClause_iff`.
* `Cslib.Logic.PL.VeriPB.Knapsack.checkRed_propagate`: the checker accepts every proof of the
  propagator.
* `Cslib.Logic.PL.VeriPB.Knapsack.mem_removed_iff`: the propagator removes exactly the unsupported
  values of the domains.

## References

* [E. Demirović, C. McCreesh, M. J. McIlree, J. Nordström, A. Oertel, K. Sidorov, *Pseudo-Boolean
  Reasoning About States and Transitions to Certify Dynamic Programming and Decision Diagram
  Algorithms*][DemirovicMcCreeshMcIlreeNordstromOertelSidorov2024]
* [S. Gocht, C. McCreesh, J. Nordström, *An Auditable Constraint Programming
  Solver*][GochtMcCreeshNordstrom2022]
-/


namespace Cslib.Logic.PL.VeriPB.Knapsack

open PBConstr

namespace Inst

variable (I : Inst)

/-- The profit constraint `∑ pⱼ xⱼ ≥ P`. -/
private def profC : PBConstr := ⟨(List.range I.n).map fun j => (I.p j, (j, true)), I.P⟩

/-- The formula: the capacity and the profit constraints, numbered `1` and `2`. -/
private def F : List PBConstr := [I.capC, I.profC]

/-- The preserved set: the item variables. -/
private def pres : List ℕ := List.range I.n

/-- The options of the propagator: exact states, no pruning. -/
@[expose] public def exact : Mode := ⟨false, false⟩

/-- The reachable states of layer `i`. -/
private def lay (i : ℕ) : List St := I.layM exact i

/-- A state of the last layer is feasible: weight at most `C` and profit at least `P`. -/
@[expose] public def finalOk (st : St) : Bool :=
  decide (st.1 ≤ I.C) && decide (st.2 + I.P ≤ tot I.p I.n)

/-- The states of layer `i` with a feasible completion. -/
private def alive (i : ℕ) : List St :=
  DynamicProgramming.liveStates I.lay (fun j => vals (I.dom j)) I.succSt I.finalOk (I.n - i) i

/-- Where the propagator's dynamic program starts: the formula, no objective, the item variables
preserved, and the profit constraint numbered `2`. -/
private def X₀ : Ctx := ⟨I.F, none, State.init I.F none (some I.pres), I.profC⟩

/-- The refutation of a state under the domains: `D ⇒ ¬S`. -/
@[expose] public def deadClause (S : ℕ) : PBConstr := clause (I.negD ++ [(S, false)])

/-- The infeasible states of the last layer: add the forward half of `W` to the capacity
constraint, or that of `P` to the profit constraint, then RUP. -/
@[expose] public def deadFinal : ProofLog → List Node → ProofLog × List (ℕ × ℕ)
  | e, [] => (e, [])
  | e, t :: ts =>
    if I.finalOk t.st then deadFinal e ts
    else
      let ops := if t.st.1 ≤ I.C then [PolOp.id t.pf, .id 2, .add] else [.id t.wf, .id 1, .add]
      let r := deadFinal (e.push [.step (.pol ops),
        .step (.rup (I.deadClause t.S) [.neg, .id t.sf, .id e.next])] 2 0) ts
      (r.1, (t.S, e.next + 1) :: r.2)

/-- The states of layer `i` without a feasible completion, from the alive states `A` and the
refutations `dl` of layer `i + 1`: refute `S` by RUP from the refutations of its targets and
`S ⇒ ⋁ S_t`. -/
@[expose] public def deadLayer (i : ℕ) (A : List St) (dl : List (ℕ × ℕ)) :
    ProofLog → List Out → ProofLog × List (ℕ × ℕ) :=
  emitDeadLayer I.negD (vals (I.dom i)) (·.u.S) (·.u.st) (·.tr) (·.tgt.S) (·.succ) (I.succSt i)
    A dl

/-- The backward pass over the layers `rs`, latest first, from the alive states `A` and the
refutations `dl` of the layer after them. Returns each layer with the alive states and the
refutations of the layer after it. -/
@[expose] public def backAll : ProofLog → List St → List (ℕ × ℕ) → List LayerRec →
    ProofLog × List (LayerRec × List St × List (ℕ × ℕ)) :=
  emitBackAll LayerRec.i LayerRec.nodes LayerRec.outs Node.st (fun j => vals (I.dom j)) I.succSt
    I.deadLayer fun r A dl => (r, A, dl)

/-- The removal of the value `b` of item `i`: `D ⇒ xᵢ ≠ b`. -/
private def remClause (i : ℕ) (b : Bool) : PBConstr := clause (I.negD ++ [(i, !b)])

/-- The removals of a layer: the values `b` all of whose transitions lead to refuted states,
derived by RUP from those refutations, the transitions and the at-least-one constraint. -/
@[expose] public def remLayer (r : LayerRec) (A : List St) (dl : List (ℕ × ℕ)) :
    ProofLog → List Bool → ProofLog × List (ℕ × Bool × ℕ) :=
  emitRemLayer I.negD r.outs r.alo A dl (·.u.st) (fun o b => (o.tgt b).S) (·.tau) (I.succSt r.i)
    (fun b => (r.i, !b)) (fun b k => (r.i, b, k))

/-- The removals of all layers. -/
@[expose] public def remAll :
    ProofLog → List (LayerRec × List St × List (ℕ × ℕ)) → ProofLog × List (ℕ × Bool × ℕ)
  | e, [] => (e, [])
  | e, (r, A, dl) :: xs =>
    let q := I.remLayer r A dl e (vals (I.dom r.i))
    let q' := remAll q.1 xs
    (q'.1, q.2 ++ q'.2)

/-- The whole proof, before its conclusion, and the removals with their numbers. -/
@[expose] public def emit : ProofLog × List (ℕ × Bool × ℕ) :=
  let f := I.forward exact
  let rn := f.2.headD ⟨0, [], [], 0⟩
  let d := I.deadFinal f.1 rn.nodes
  let b := I.backAll d.1 ((rn.nodes.map (·.st)).filter I.finalOk) d.2 f.2.tail
  I.remAll b.1 b.2

end Inst

/-- **The output of the propagator**: the removed values `(i, b)`, item `i` no longer taking the
value `b`, and a kernel proof, with no conclusion, deriving `D ⇒ xᵢ ≠ b` for each. -/
public structure Propagation where
  /-- The removed values. -/
  removed : List (ℕ × Bool)
  /-- The proof. -/
  proof : RedProof

/-- The propagator on an ℕ-indexed instance. -/
@[expose] public def Inst.run (I : Inst) : Propagation :=
  ⟨I.emit.2.map fun (j, b, _) => (j, b), ⟨I.emit.1.steps.reverse, .noClaim⟩⟩


namespace Inst

variable (I : Inst)

/-! ### The propagator's start and its exact layers -/

private theorem vars_initDb : ∀ x ∈ initDb I.F, ∀ v ∈ x.2.vars, v < I.n := by
  intro x hx v hv
  simp only [F, initDb, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;>
    simpa [capC, profC, PBConstr.vars] using mem_vars_of_mem_vars_normalize hv

private theorem ctxOk : I.CtxOk I.X₀ where
  tcb := rfl
  order := rfl
  core := I.vars_initDb
  avoid v hv := by simp [State.avoidsVar, X₀, State.init, pres, Nat.not_lt.2 hv]

/-- The proof starts at the formula. -/
private theorem run_init : I.Run I.X₀ ⟨[], 3, I.n⟩ (initDb I.F) :=
  I.run_start (X := I.X₀) (by simp [X₀, State.init, F]) (idOk_initDb I.F).lt I.vars_initDb
    (by simp [lookup, X₀, State.init, F, initDb]) (by simp [lookup, X₀, State.init, F, initDb])


/-! ### The backward pass -/

/-- The refutations `dl` are in the database. -/
private def DeadOk (db : List (ℕ × PBConstr)) (dl : List (ℕ × ℕ)) : Prop :=
  ∀ x ∈ dl, lookup db x.2 = some (I.deadClause x.1).normalize

private theorem DeadOk.mono {db db' : List (ℕ × PBConstr)} {dl : List (ℕ × ℕ)}
    (h : I.DeadOk db dl) (hs : Sub db db') : I.DeadOk db' dl := fun x hx => hs.apply (h x hx)

/-- **The refutations of the last layer run** (equations (14)–(15) of the paper, against the
capacity or the profit constraint). -/
private theorem deadFinal_spec (ts : List Node) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run I.X₀ e db) (hts : ∀ t ∈ ts, I.NodeOk I.n db e.var t) :
    ∃ db', I.Run I.X₀ (I.deadFinal e ts).1 db' ∧ Sub db db' ∧ I.DeadOk db' (I.deadFinal e ts).2 ∧
      (∀ t ∈ ts, I.finalOk t.st = false → ∃ k, (t.S, k) ∈ (I.deadFinal e ts).2) ∧
      (I.deadFinal e ts).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitFilter_spec
    (f := I.deadFinal) (cond := fun t => !I.finalOk t.st)
    (nextLog := fun e t =>
      let ops := if t.st.1 ≤ I.C then [PolOp.id t.pf, .id 2, .add] else [.id t.wf, .id 1, .add]
      e.push [.step (.pol ops),
        .step (.rup (I.deadClause t.S) [.neg, .id t.sf, .id e.next])] 2 0)
    (mkOut := fun t e => (t.S, e.next + 1))
    (ElemOk := fun db V t => I.NodeOk I.n db V t)
    (OutOk := fun db _ y => lookup db y.2 = some (I.deadClause y.1).normalize)
    (fun _ => rfl) (fun _ t _ => by
      simp only [deadFinal]
      cases I.finalOk t.st <;> rfl)
    (fun s ht => ht.mono I s le_rfl) (fun s hy => s.apply hy)
    (fun {e' db' t} hr ht hf => by
      have key : ∃ c, I.Run I.X₀ (e'.push [.step (.pol
            (if t.st.1 ≤ I.C then [PolOp.id t.pf, .id 2, .add] else [.id t.wf, .id 1, .add]))] 1 0)
            ((e'.next, c) :: db') ∧ Sub db' ((e'.next, c) :: db') ∧
          (c.terms.map termVar).Nodup ∧ ∀ σ, σ t.W = true → σ t.P = true → ¬ c.Holds σ := by
        split_ifs with hC
        · obtain ⟨h₁, s₁⟩ := Run.add I hr ht.pf hr.c2
          refine ⟨_, h₁, s₁, nodup_termVar_normalize _, fun σ _ hP hA => ?_⟩
          have := final_dim ht.nP (G := I.profC) (nodup_range _ _ _) (fun _ => lhs_range ..) hA hP
          simp only [finalOk, profC, Bool.not_eq_true', Bool.and_eq_false_iff,
            decide_eq_false_iff_not, hC, not_true_eq_false, false_or] at hf this
          omega
        · obtain ⟨h₁, s₁⟩ := Run.add I hr ht.wf hr.c1
          refine ⟨_, h₁, s₁, nodup_termVar_normalize _, fun σ hW _ hA => ?_⟩
          have := final_dim ht.nW (G := I.capC) (nodup_range _ _ _) (fun _ => lhs_range ..) hA hW
          simp only [capC] at this
          omega
      obtain ⟨c, h₁, s₁, hnd, hsem⟩ := key
      have hr' : rup ((e'.next, c) :: db') (I.deadClause t.S)
          [.neg, .id t.sf, .id e'.next] = true :=
        rup_clause_append <| by
          simp only [List.map_cons, List.map_nil, Std.Internal.Sat.Literal.negate, Bool.not_false]
          exact rupOk_cS_fwd (s₁.apply ht.sf) (by simp) <|
            RupOk.id_conflict lookup_cons_self hnd fun σ hσ hc =>
              hsem σ (lit_of hσ (by simp)) (lit_of hσ (by simp)) hc
      obtain ⟨h₂, s₂⟩ := Run.rup I h₁ hr' fun _ hv => vars_clause_append
        (fun _ hl => Nat.lt_of_lt_of_le (I.vars_fixedLits hl) hr.base.base_le)
        (by simp [ht.S]) hv
      rw [push_push] at h₂
      exact ⟨_, h₂, s₁.trans s₂, lookup_cons_self, by simp [ProofLog.push]⟩)
    ts e db h hts
  exact ⟨db', h', s', fun y hy => (hys y hy).elim fun _ h => h.2.elim fun _ h => h,
    fun t ht hf => (hcov t ht (by simp [hf])).elim fun _ h => ⟨_, h⟩, hv⟩

/-- **The refutations of an earlier layer run**: a state all of whose targets are refuted is
refuted by RUP. -/
private theorem deadLayer_spec {i : ℕ} (hi : i < I.n) {A : List St} {dl : List (ℕ × ℕ)}
    {L' : List Node} (os : List Out) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run I.X₀ e db) (hos : ∀ o ∈ os, I.OutOk exact i db e.var L' o) (hdl : I.DeadOk db dl)
    (hL' : ∀ t ∈ L', t.st ∉ A → ∃ k, (t.S, k) ∈ dl) :
    ∃ db', I.Run I.X₀ (I.deadLayer i A dl e os).1 db' ∧ Sub db db' ∧
      I.DeadOk db' (I.deadLayer i A dl e os).2 ∧
      (∀ o ∈ os, ((vals (I.dom i)).any fun b => I.succSt i o.u.st b ∈ A) = false →
        ∃ k, (o.u.S, k) ∈ (I.deadLayer i A dl e os).2) ∧
      (I.deadLayer i A dl e os).1.var = e.var :=
  emitDeadLayer_spec (Run := I.Run I.X₀) (D := I.fixedLits) (A := A) (dl := dl)
    (f := I.deadLayer i A dl) (OutOk := fun db V o => I.OutOk exact i db V L' o) (vals (I.dom i))
    (·.u.S) (·.u.st) (·.tr) (·.tgt.S) (·.succ) (I.succSt i)
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s ho => ho.mono I s le_rfl)
    (fun hr hrup hv => Run.rup I hr hrup hv)
    (fun hr _ hl => Nat.lt_of_lt_of_le (I.vars_fixedLits hl) hr.base.base_le)
    (fun ho hany x hx => by
      obtain ⟨htm, -, -, hex, -⟩ := (I.trOk_iff).1 (ho.tr x hx)
      exact hL' _ htm fun hA => hany _ (List.mem_filter.1 (ho.vals ▸ List.mem_map_of_mem hx)).1
        (hex rfl ▸ hA))
    (fun ho => ⟨_, ho.succ, fun _ _ hD hT hσ hc => I.succ_false hi hD hT hσ hc⟩)
    (fun ho => ho.u.S) os e db h hos hdl

/-- What the backward pass returns for a layer `r` before the last: its facts, the alive states
and the refutations of the layer `next` after it. -/
private abbrev BackAt (db : List (ℕ × PBConstr)) (V : ℕ) (next : List Node)
    (x : LayerRec × List St × List (ℕ × ℕ)) : Prop :=
  DPBackAt LayerRec.i LayerRec.nodes LayerRec.outs LayerRec.alo Node.st Node.S Out.u
    Prod.fst (fun x => x.2.1) (fun x => x.2.2) I.n I.lay (fun j => vals (I.dom j)) I.succSt
    I.finalOk I.NodeOk (I.OutOk exact) I.aloClause I.DeadOk db V next x

private theorem BackAt.mono {db db' : List (ℕ × PBConstr)} {V V' : ℕ} {next : List Node}
    {x : LayerRec × List St × List (ℕ × ℕ)} (h : I.BackAt db V next x) (hs : Sub db db')
    (hV : V ≤ V') : I.BackAt db' V' next x :=
  DPBackAt.mono (fun hs' hV' hu => hu.mono I hs' hV') (fun hs' hV' ho => ho.mono I hs' hV')
    (fun hs' hd => hd.mono I hs') h hs hV

/-- **The backward pass runs.** -/
private theorem backAll_spec (rs : List LayerRec) (e : ProofLog) (A : List St)
    (dl : List (ℕ × ℕ)) (j : ℕ) (L' : List Node) (db : List (ℕ × PBConstr))
    (h : I.Run I.X₀ e db) (hch : I.Chain exact db e.var j L' rs) (hj : j ≤ I.n)
    (hA : A = I.alive j) (hdl : I.DeadOk db dl)
    (hcov : ∀ t ∈ L', t.st ∉ A → ∃ k, (t.S, k) ∈ dl) :
    ∃ db', I.Run I.X₀ (I.backAll e A dl rs).1 db' ∧ Sub db db' ∧
      (∀ x ∈ (I.backAll e A dl rs).2, ∃ next, I.BackAt db' e.var next x) ∧
      (I.backAll e A dl rs).2.map (·.1) = rs ∧ (I.backAll e A dl rs).1.var = e.var :=
  emitBackAll_spec (Run := I.Run I.X₀) (DeadOk := I.DeadOk) (NodeOk := I.NodeOk)
    (OutOk := I.OutOk exact) (aloClause := I.aloClause)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun s hV hu => hu.mono I s hV) (fun s hV ho => ho.mono I s hV)
    (fun s hd => hd.mono I s) (fun hi hr ho hd hc => I.deadLayer_spec hi _ _ _ hr ho hd hc)
    rs e A dl j L' db h hch hj hA hdl hcov

/-! ### The removals -/

private theorem remLayer_spec {next : List Node} {r : LayerRec} {A : List St}
    {dl : List (ℕ × ℕ)} (bs : List Bool) (e : ProofLog) (db : List (ℕ × PBConstr))
    (h : I.Run I.X₀ e db) (hx : I.BackAt db e.var next (r, A, dl))
    (hbs : ∀ b ∈ bs, b ∈ vals (I.dom r.i)) :
    ∃ db', I.Run I.X₀ (I.remLayer r A dl e bs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remLayer r A dl e bs).2, y.1 = r.i ∧ y.2.1 ∈ bs ∧
        lookup db' y.2.2 = some (I.remClause r.i y.2.1).normalize) ∧
      (∀ b ∈ bs, (r.outs.all fun o => I.succSt r.i o.u.st b ∉ A) = true →
        ∃ k, (r.i, b, k) ∈ (I.remLayer r A dl e bs).2) ∧
      (I.remLayer r A dl e bs).1.var = e.var := by
  obtain ⟨db', h', s', hys, hcov, hv⟩ := emitRemLayer_spec (Run := I.Run I.X₀)
    (StateOk := fun db V => I.BackAt db V next (r, A, dl)) (ValOk := fun b => b ∈ vals (I.dom r.i))
    (D := I.fixedLits) (L := r.nodes) (outs := r.outs) (A := A) (dl := dl) (alo := r.alo)
    (f := I.remLayer r A dl) Node.S Out.u (·.u.st) (·.tau) (fun o b => (o.tgt b).S)
    (I.succSt r.i) (fun b => (r.i, !b)) (fun b k => (r.i, b, k)) hx.outs
    (fun _ => rfl) (fun _ _ _ => rfl) (fun s hx' => BackAt.mono I hx' s le_rfl)
    (fun hr hrup hv => Run.rup I hr hrup hv)
    (fun hr _ hl => Nat.lt_of_lt_of_le (I.vars_fixedLits hl) hr.base.base_le)
    (fun hx' => hx'.dead) (fun hx' => hx'.lay.alo)
    (fun hx' hb hall o ho => by
      obtain ⟨y, hy, hf, rfl⟩ := List.find?_of_mem_map
        ((hx'.out o ho).vals.symm ▸ List.mem_filter.2 ⟨hb, rfl⟩)
      obtain ⟨hym, -, -, hyx, hyl⟩ := (I.trOk_iff).1 ((hx'.out o ho).tr y hy)
      have ht : o.tgt y.val = y.tgt := by simp [Out.tgt, hf]
      have hτ : o.tau y.val = y.id := by simp [Out.tau, hf]
      exact ⟨ht ▸ hx'.cover _ hym (hyx rfl ▸ hall o ho), _, hτ ▸ hyl, fun _ hc hu hlit =>
        ht ▸ holds_trClause.1 hc hu (by simpa [Std.Internal.Sat.Literal.negate] using hlit)⟩)
    (fun hr hx' _ => Nat.lt_of_lt_of_le hx'.lt hr.base.base_le)
    bs e db h hx hbs
  exact ⟨db', h', s', fun y hy => by
    obtain ⟨b, hb, k, rfl, hl⟩ := hys y hy
    exact ⟨rfl, hb, hl⟩, hcov, hv⟩

private theorem remAll_spec (xs : List (LayerRec × List St × List (ℕ × ℕ))) (e : ProofLog)
    (db : List (ℕ × PBConstr)) (h : I.Run I.X₀ e db)
    (hxs : ∀ x ∈ xs, ∃ next, I.BackAt db e.var next x) :
    ∃ db', I.Run I.X₀ (I.remAll e xs).1 db' ∧ Sub db db' ∧
      (∀ y ∈ (I.remAll e xs).2, y.2.1 ∈ vals (I.dom y.1) ∧ y.1 < I.n ∧
        lookup db' y.2.2 = some (I.remClause y.1 y.2.1).normalize) ∧
      (∀ x ∈ xs, ∀ b ∈ vals (I.dom x.1.i),
        (x.1.outs.all fun o => I.succSt x.1.i o.u.st b ∉ x.2.1) = true →
        ∃ k, (x.1.i, b, k) ∈ (I.remAll e xs).2) := by
  obtain ⟨db', h', s', hys, hcov, -⟩ := emitFlatMap_spec
    (f := I.remAll) (step := fun e x => I.remLayer x.1 x.2.1 x.2.2 e (vals (I.dom x.1.i)))
    (ElemOk := fun db V x => ∃ next, I.BackAt db V next x)
    (OutOk := fun db y => y.2.1 ∈ vals (I.dom y.1) ∧ y.1 < I.n ∧
      lookup db y.2.2 = some (I.remClause y.1 y.2.1).normalize)
    (Cov := fun x ys => ∀ b ∈ vals (I.dom x.1.i),
      (x.1.outs.all fun o => I.succSt x.1.i o.u.st b ∉ x.2.1) = true → ∃ k, (x.1.i, b, k) ∈ ys)
    (fun _ => rfl) (fun _ _ _ => rfl)
    (fun s ⟨nx, hn⟩ => ⟨nx, BackAt.mono I hn s le_rfl⟩)
    (fun s ⟨h1, h2, h3⟩ => ⟨h1, h2, s.apply h3⟩)
    (fun {e' db' x} hr ⟨nx, hx⟩ => by
      obtain ⟨db₁, h₁, s₁, hys₁, hcov₁, hv₁⟩ :=
        I.remLayer_spec (vals (I.dom x.1.i)) e' db' hr hx (fun _ hb => hb)
      exact ⟨db₁, h₁, s₁, fun y hy => by
        obtain ⟨h1, h2, h3⟩ := hys₁ y hy
        exact ⟨h1 ▸ h2, h1 ▸ hx.lt, h1 ▸ h3⟩, hcov₁, hv₁⟩)
    xs e db h hxs
  exact ⟨db', h', s', hys, fun x hx b hb hall => by
    obtain ⟨ys, hsub, hc⟩ := hcov x hx
    exact (hc b hb hall).imp fun _ => hsub _⟩

/-! ### The whole proof -/

/-- **The whole proof runs**, and derives the removal clause of every removed value; every value
of a free domain all of whose transitions out of layer `j` lead to states without a feasible
completion is removed. -/
private theorem emit_spec : ∃ db, I.Run I.X₀ I.emit.1 db ∧
    (∀ y ∈ I.emit.2, y.2.1 ∈ vals (I.dom y.1) ∧ y.1 < I.n ∧
      lookup db y.2.2 = some (I.remClause y.1 y.2.1).normalize) ∧
    (∀ j < I.n, ∀ b ∈ vals (I.dom j), (∀ st ∈ I.lay j, I.succSt j st b ∉ I.alive (j + 1)) →
      ∃ k, (j, b, k) ∈ I.emit.2) := by
  obtain ⟨db₂, h₂, -, rn, rs, hf, hrn, hc, hidx⟩ := I.forward_spec exact I.ctxOk I.run_init
  set f := I.forward exact with hfdef
  obtain ⟨db₃, h₃, s₃, hd₃, hall₃, hv₃⟩ := I.deadFinal_spec rn.nodes f.1 db₂ h₂ hrn.nodes
  set d := I.deadFinal f.1 rn.nodes
  have hA : (rn.nodes.map (·.st)).filter I.finalOk = I.alive I.n := by
    simp only [alive, lay, Nat.sub_self, DynamicProgramming.liveStates, hrn.lay]
  obtain ⟨db₄, h₄, s₄, hall₄, hmap₄, hv₄⟩ := I.backAll_spec rs d.1
    ((rn.nodes.map (·.st)).filter I.finalOk) d.2 I.n rn.nodes db₃ h₃
    (hv₃ ▸ Inst.Chain.mono I s₃ le_rfl hc) le_rfl hA hd₃
    (fun t ht hn => hall₃ t ht (by simpa [List.mem_filter, List.mem_map_of_mem ht] using hn))
  set bp := I.backAll d.1 ((rn.nodes.map (·.st)).filter I.finalOk) d.2 rs
  obtain ⟨db₅, h₅, -, hys, hcov⟩ := I.remAll_spec _ _ db₄ h₄ (fun x hx => hv₄.symm ▸ hall₄ x hx)
  have he : I.emit = I.remAll bp.1 bp.2 := by
    simp only [emit, ← hfdef, hf]
    rfl
  rw [he]
  refine ⟨db₅, h₅, hys, fun j hj b hb hall => ?_⟩
  have hjr : j ∈ bp.2.map (fun x => x.1.i) :=
    List.map_map .. ▸ hmap₄.symm ▸ hidx.symm ▸ by simpa using hj
  obtain ⟨x, hx, hxj⟩ := List.mem_map.1 hjr
  obtain ⟨nx, hnx⟩ := hall₄ x hx
  refine (hcov x hx b (hxj ▸ hb) (List.all_eq_true.2 fun o ho => decide_eq_true ?_)).imp
    fun k hk => hxj ▸ hk
  have hst : o.u.st ∈ I.lay x.1.i :=
    hnx.lay.lay ▸ List.mem_map_of_mem (hnx.outs ▸ List.mem_map_of_mem ho)
  exact hnx.alive.symm ▸ hxj.symm ▸ hall _ (hxj ▸ hst)

/-- **The propagator's proof runs and derives every removal clause.** -/
private theorem runTop_run : ∃ s, runTop I.F none (State.init I.F none (some I.pres))
    I.run.proof.steps = some s ∧
      ∀ j b, (j, b) ∈ I.run.removed → ∃ k, lookup s.db k = some (I.remClause j b).normalize := by
  obtain ⟨db, h, hys, -⟩ := I.emit_spec
  have hst := (state_def I.X₀ db I.emit.1.next).symm
  refine ⟨state I.X₀ db I.emit.1.next, hst ▸ h.base.run, fun j b hm => ?_⟩
  obtain ⟨⟨_, _, k⟩, hy, hjb⟩ := List.mem_map.1 hm
  cases hjb
  exact ⟨k, hst ▸ (hys _ hy).2.2⟩

/-- A constraint of the database over item variables holds at every solution of the formula. -/
private theorem holds_of_run {e : ProofLog} {db : List (ℕ × PBConstr)} (h : I.Run I.X₀ e db)
    {k : ℕ} {c : PBConstr} (hk : lookup db k = some c) (hv : ∀ x ∈ c.vars, x < I.n)
    {σ : ℕ → Bool} (hσ : ∀ c ∈ I.F, c.Holds σ) : c.Holds σ :=
  let hs := state_def I.X₀ db e.next
  holds_of_runTop (s := state I.X₀ db e.next) (hs.symm ▸ h.base.run) (congrArg State.pres hs)
    (congrArg State.presChanged hs) (congrArg State.logged hs)
    ((congrArg (fun s => lookup s.db k) hs).trans hk)
    (fun x hx => by simpa [pres] using hv x hx) hσ

/-! ### The dynamic program is exact -/

/-- `σ` takes values in the domains of the items `j < I.n`. -/
private def Allowed (σ : ℕ → Bool) : Prop := ∀ j < I.n, σ j ∈ vals (I.dom j)

/-- The value `b` of item `j` is **supported**: some assignment allowed by the domains, with
`xⱼ = b`, satisfies the knapsack constraint. -/
private def SupportedN (j : ℕ) (b : Bool) : Prop :=
  ∃ σ, I.Allowed σ ∧ σ j = b ∧ I.finalOk (I.stOf σ I.n) = true

/-- **Completeness of the dynamic program**: if no transition by `b` out of layer `j` reaches an
alive state, the value is unsupported, and conversely. -/
private theorem forall_not_alive_iff {j : ℕ} (hj : j < I.n) {b : Bool}
    (hb : b ∈ vals (I.dom j)) :
    (∀ st ∈ I.lay j, I.succSt j st b ∉ I.alive (j + 1)) ↔ ¬ I.SupportedN j b := by
  have h := DynamicProgramming.forall_not_liveStates_iff
    (layer := I.lay) (choices := fun j => vals (I.dom j)) (step := I.succSt)
    (accept := I.finalOk) (n := I.n) (init := (0, 0)) (stateOf := I.stOf)
    rfl (fun _ _ => by simp [lay, layM, nextL, cands, keep, exact])
    (fun _ => by simp [stOf_def, part_def]) (fun σ i => I.stOf_succ σ i) hj hb
  simpa only [alive, SupportedN, Allowed, Nat.zero_le, true_implies] using h

/-! ### The removals are exactly the unsupported values -/

private theorem consistent_fixedLits_of_allowed {σ : ℕ → Bool} (h : I.Allowed σ) :
    Consistent σ I.fixedLits := by
  rintro ⟨j, b⟩ hl
  obtain ⟨hj, hd⟩ := I.mem_fixedLits.1 hl
  simpa [hd, vals] using h j hj

private theorem holds_F_of_finalOk {σ : ℕ → Bool} (h : I.finalOk (I.stOf σ I.n) = true) :
    ∀ c ∈ I.F, c.Holds σ := by
  simp only [finalOk, stOf_def, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := part_add_part σ I.w true I.n
  have h2 := part_add_part σ I.p false I.n
  simp only [F, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    capC, profC, Holds, lhs_range]
  grind

/-- **The removed values are exactly the unsupported values of the domains.** The direction
"removed ⇒ unsupported" holds because the checker accepts the proof, which derives
`D ⇒ xⱼ ≠ b`; the converse is the exactness of the dynamic program. -/
private theorem mem_run_removed_iff {j : ℕ} {b : Bool} :
    (j, b) ∈ I.run.removed ↔ j < I.n ∧ b ∈ vals (I.dom j) ∧ ¬ I.SupportedN j b := by
  obtain ⟨db, h, hys, hcov⟩ := I.emit_spec
  constructor
  · intro hm
    obtain ⟨⟨_, _, k⟩, hy, hjb⟩ := List.mem_map.1 hm
    cases hjb
    obtain ⟨hb, hj, hl⟩ := hys _ hy
    refine ⟨hj, hb, fun ⟨σ, hσ, hσj, hfin⟩ => ?_⟩
    have hc := I.holds_of_run h hl (fun _ hx => vars_clause_append (fun _ hl => I.vars_fixedLits hl)
      (by simp [hj]) (mem_vars_of_mem_vars_normalize hx)) (I.holds_F_of_finalOk hfin)
    have hlit := holds_clause_negD_singleton (I.consistent_fixedLits_of_allowed hσ) hc
    simp [hσj] at hlit
  · rintro ⟨hj, hb, hns⟩
    obtain ⟨k, hk⟩ := hcov j hj b hb ((I.forall_not_alive_iff hj hb).2 hns)
    exact List.mem_map.2 ⟨_, hk, rfl⟩

end Inst

/-! ### The propagator on `Fin n` -/

variable {n : ℕ}

/-- **The profit constraint** `∑ pᵢ xᵢ ≥ P`, with item `i` the variable `i`. -/
@[expose] public def profitBound (p : Fin n → ℕ) (P : ℕ) : PBConstr :=
  ⟨(List.finRange n).map fun i => (p i, (i.val, true)), P⟩

/-- **The knapsack constraint** `∑ wᵢ xᵢ ≤ C ∧ ∑ pᵢ xᵢ ≥ P`: the capacity constraint of the
certified knapsack and the profit constraint. -/
@[expose] public def propFormula (w p : Fin n → ℕ) (C P : ℕ) : List PBConstr :=
  [capacity w C, profitBound p P]

/-- **The knapsack propagator**: for the items of weights `w` and profits `p`, the capacity `C`,
the profit bound `P` and the domains `dom` (`none` for a free item, `some b` for an item fixed to
`b`), the values removed and a kernel proof deriving `D ⇒ xᵢ ≠ b` for each removed value `b` of
item `i`, `D` the domain literals. -/
@[expose] public def propagate (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) :
    Propagation :=
  (Inst.ofFin w p C P dom).run

/-- The value `b` of item `j` is **supported** by the knapsack constraint under the domains:
some set of items that agrees with the domains, contains `j` exactly when `b`, weighs at most `C`
and earns at least `P`. -/
@[expose] public def Supported (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool)
    (j : Fin n) (b : Bool) : Prop :=
  ∃ S : Finset (Fin n), (∀ i c, dom i = some c → (i ∈ S ↔ c = true)) ∧ (j ∈ S ↔ b = true) ∧
    ∑ i ∈ S, w i ≤ C ∧ P ≤ ∑ i ∈ S, p i

/-- **The profit constraint holds exactly when the items taken earn at least `P`.** -/
public theorem holds_profitBound_iff (p : Fin n → ℕ) (P : ℕ) (σ : ℕ → Bool) :
    (profitBound p P).Holds σ ↔ P ≤ ∑ i ∈ chosen n σ, p i := by
  rw [Holds, profitBound, lhs, List.map_map, ← Fin.sum_univ_def, chosen, Finset.sum_filter]
  refine iff_of_eq (congrArg _ (Finset.sum_congr rfl fun i _ => ?_))
  cases h : σ i.val <;> simp [termVal, h]

private theorem F_ofFin (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) :
    (Inst.ofFin w p C P dom).F = propFormula w p C P := by
  simp only [Inst.F, propFormula, Inst.capC_ofFin, Inst.profC, profitBound]
  congr 3
  rw [show (Inst.ofFin w p C P dom).n = n from rfl, ← map_finRange]
  exact List.map_congr_left fun i _ => by simp [Inst.ofFin]

/-- **The removal clause** `D ⇒ xⱼ ≠ b` of the value `b` of item `j`, `D` the literals that the
domains `dom` fix: the clause `⋁_{dom i = some c} xᵢ ≠ c ∨ xⱼ ≠ b`. -/
@[expose] public def remClause (dom : Fin n → Option Bool) (j : Fin n) (b : Bool) : PBConstr :=
  ⟨(((List.finRange n).filterMap fun i => (dom i).map fun c => (i.val, !c)) ++
    [(j.val, !b)]).map ((1, ·)), 1⟩

/-- **The removal clause holds exactly when** an assignment agreeing with the domains does not
give item `j` the value `b`. -/
public theorem holds_remClause_iff (dom : Fin n → Option Bool) (j : Fin n) (b : Bool)
    (σ : ℕ → Bool) :
    (remClause dom j b).Holds σ ↔ ((∀ i c, dom i = some c → σ i = c) → σ j ≠ b) := by
  rw [show remClause dom j b = clause _ from rfl, Inst.holds_clause]
  simp only [List.mem_append, List.mem_filterMap, List.mem_finRange, true_and,
    Option.map_eq_some_iff, List.mem_singleton, Literal.eval_eq_true_iff, or_and_right, exists_or,
    exists_eq_left]
  constructor
  · rintro (⟨_, ⟨i, c, hc, rfl⟩, hev⟩ | hev) hd hj
    · simp [hd i c hc] at hev
    · simp [hj] at hev
  · intro h
    by_contra hne
    push Not at hne
    exact h (fun i c hc => by simpa using hne.1 (i.val, !c) ⟨i, c, hc, rfl⟩)
      (by simpa using hne.2)

private theorem remClause_ofFin (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool)
    (j : Fin n) (b : Bool) : (Inst.ofFin w p C P dom).remClause j.val b = remClause dom j b := by
  have key : ((List.range n).filterMap fun k =>
      (if h : k < n then dom ⟨k, h⟩ else none).map fun c => (k, c)).map
        Std.Internal.Sat.Literal.negate =
      (List.finRange n).filterMap fun i => (dom i).map fun c => (i.val, !c) := by
    rw [← List.map_coe_finRange_eq_range, List.filterMap_map, List.map_filterMap]
    refine List.filterMap_congr rfl fun i _ => ?_
    rcases h : dom i with _ | c <;> simp [i.isLt, h, Std.Internal.Sat.Literal.negate]
  simp only [Inst.remClause, Inst.negD, Inst.fixedLits, Inst.ofFin, remClause, clause, key]

/-- **The propagator's proof runs, and derives the removal clause** `D ⇒ xⱼ ≠ b` of every removed
value `b` of item `j`: the checker, run on the knapsack constraint with the item variables
preserved, reaches a database holding the normalized removal clause. -/
public theorem runTop_propagate (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) :
    ∃ s, runTop (propFormula w p C P) none
        (State.init (propFormula w p C P) none (some (List.range n)))
        (propagate w p C P dom).proof.steps = some s ∧
      ∀ j b, (j.val, b) ∈ (propagate w p C P dom).removed →
        ∃ k, lookup s.db k = some (remClause dom j b).normalize := by
  obtain ⟨s, hs, hrem⟩ := (Inst.ofFin w p C P dom).runTop_run
  exact ⟨s, F_ofFin w p C P dom ▸ hs,
    fun j b hm => remClause_ofFin w p C P dom j b ▸ hrem j.val b hm⟩

/-- **The checker accepts the propagator's proof**, for every knapsack constraint and every
domains, the item variables preserved. -/
public theorem checkRed_propagate (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) :
    checkRed (propFormula w p C P) none (propagate w p C P dom).proof (some (List.range n)) =
      true := by
  obtain ⟨_, hs, -⟩ := runTop_propagate w p C P dom
  rw [checkRed, hs]
  rfl

private theorem supportedN_iff (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool)
    (j : Fin n) (b : Bool) :
    (Inst.ofFin w p C P dom).SupportedN j.val b ↔ Supported w p C P dom j b := by
  have key (σ : ℕ → Bool) : (Inst.ofFin w p C P dom).finalOk
      ((Inst.ofFin w p C P dom).stOf σ n) = true ↔
      ∑ i ∈ chosen n σ, w i ≤ C ∧ P ≤ ∑ i ∈ chosen n σ, p i := by
    have h2 := Inst.part_add_part σ (Inst.ofFin w p C P dom).p true n
    simp only [Inst.finalOk, Inst.stOf_def, Inst.ofFin, Bool.and_eq_true, decide_eq_true_eq,
      Bool.not_true] at h2 ⊢
    grind [Inst.part_ofFin σ w, Inst.part_ofFin σ p, Inst.tot_ofFin p]
  have hallow (σ : ℕ → Bool) : (Inst.ofFin w p C P dom).Allowed σ ↔
      ∀ i c, dom i = some c → (i ∈ chosen n σ ↔ c = true) := by
    refine ⟨fun h i c hc => by
        simpa [Inst.ofFin, i.isLt, hc, Inst.vals, mem_chosen] using h i.val i.isLt,
      fun h k hk => ?_⟩
    cases hc : dom ⟨k, hk⟩ with
    | none => simp [Inst.ofFin, hc, Inst.vals]
    | some c =>
      simp only [Inst.ofFin, show k < n from hk, ↓reduceDIte, hc, Inst.vals, List.mem_singleton]
      exact Bool.eq_iff_iff.2 (by simpa [mem_chosen] using h ⟨k, hk⟩ c hc)
  constructor
  · rintro ⟨σ, hσ, hσj, hfin⟩
    exact ⟨chosen n σ, (hallow σ).1 hσ, by simp [mem_chosen, hσj], (key σ).1 hfin⟩
  · rintro ⟨S, hS, hj, hfin⟩
    obtain ⟨σ, rfl⟩ := exists_chosen_eq S
    exact ⟨σ, (hallow σ).2 hS, Bool.eq_iff_iff.2 (by simpa [mem_chosen] using hj), (key σ).2 hfin⟩

/-- **The propagator removes exactly the unsupported values**: the value `b` of item `j` is
removed exactly when it is in the domain of `j` and no set of items agreeing with the domains,
with `j` taken exactly when `b`, satisfies the knapsack constraint. -/
public theorem mem_removed_iff (w p : Fin n → ℕ) (C P : ℕ) (dom : Fin n → Option Bool) (j : Fin n)
    (b : Bool) :
    (j.val, b) ∈ (propagate w p C P dom).removed ↔
      (dom j = none ∨ dom j = some b) ∧ ¬ Supported w p C P dom j b := by
  rw [propagate, Inst.mem_run_removed_iff, supportedN_iff]
  cases h : dom j <;> cases b <;> simp [Inst.ofFin, j.isLt, h, Inst.vals]

/-- Every removed value is of an item. -/
public theorem lt_of_mem_removed {w p : Fin n → ℕ} {C P : ℕ} {dom : Fin n → Option Bool} {i : ℕ}
    {b : Bool} (h : (i, b) ∈ (propagate w p C P dom).removed) : i < n :=
  ((Inst.ofFin w p C P dom).mem_run_removed_iff.1 h).1

end Cslib.Logic.PL.VeriPB.Knapsack
