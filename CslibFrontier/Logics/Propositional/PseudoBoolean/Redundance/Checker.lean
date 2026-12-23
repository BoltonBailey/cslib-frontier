/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance.WitnessOrder

/-!
# The VeriPB 3.0 kernel-proof checker

Definitions of objectives, proof goals, subproof runners (`runItem`, `runGoals`), rule checks
(`redCheckOn`, `objuCheck`, `Order.defCheck`, `domCheck`, `presChangeCheck`), top-level steps and
state (`TopStep`, `State`, `stepTop`, `runTop`), conclusions (`Conclusion`, `checkConclusion`),
and the checker (`checkRed`), together with its unfolding equations.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Objective`, `Cslib.Logic.PL.VeriPB.TopStep`,
  `Cslib.Logic.PL.VeriPB.State`, `Cslib.Logic.PL.VeriPB.Conclusion`,
  `Cslib.Logic.PL.VeriPB.RedProof`: syntax and checker state.
* `Cslib.Logic.PL.VeriPB.stepTop`, `Cslib.Logic.PL.VeriPB.runTop`,
  `Cslib.Logic.PL.VeriPB.checkConclusion`, `Cslib.Logic.PL.VeriPB.checkRed`: the checker.

## Main results

* `Cslib.Logic.PL.VeriPB.runTop_nil`, `Cslib.Logic.PL.VeriPB.runTop_cons`,
  `Cslib.Logic.PL.VeriPB.runTop_append`, and `stepTop_*` equations.
-/

public section

namespace Cslib.Logic.PL

namespace VeriPB

open PBConstr

/-! ### Objectives -/

/-- An objective `∑ᵥ wᵥ xᵥ + k` to minimize (§3.2 of the VeriPB/CakePB documentation, 22 June
2026 edition), as an integer linear form over variables and a constant. A negative literal
`w ¬x` is `w - w x`. -/
structure Objective where
  /-- The weights `wᵥ`. -/
  lin : List (ℕ × ℤ)
  /-- The constant `k`. -/
  const : ℤ
  deriving @[expose] DecidableEq, Repr

namespace Objective

/-- The value of the objective. -/
@[expose] def eval (f : Objective) (σ : ℕ → Bool) : ℤ := linVal σ f.lin + f.const

/-- The constraint `f ≥ b`. -/
@[expose] def atLeast (f : Objective) (b : ℤ) : PBConstr := fromLinear f.lin (b - f.const)

theorem holds_atLeast (σ : ℕ → Bool) (f : Objective) (b : ℤ) :
    (f.atLeast b).Holds σ ↔ b ≤ f.eval σ := by
  rw [atLeast, holds_fromLinear_iff, eval]
  omega

/-- **The objective-improving constraint** `f ≤ u - 1` (equation (3.6) of the documentation). -/
@[expose] def improving (f : Objective) (u : ℤ) : PBConstr :=
  fromLinear (f.lin.map fun e => (e.1, -e.2)) (f.const - u + 1)

theorem holds_improving (σ : ℕ → Bool) (f : Objective) (u : ℤ) :
    (f.improving u).Holds σ ↔ f.eval σ < u := by
  rw [improving, holds_fromLinear_iff, linVal_map_neg, eval]
  omega

end Objective

/-- The value of an optional objective: a decision problem has the trivial objective `0` (§5 of
the documentation). -/
@[expose] def objValue : Option Objective → (ℕ → Bool) → ℤ
  | some f, σ => f.eval σ
  | none, _ => 0

namespace Witness

/-- An entry `w x` of a linear form under the witness: the entries it becomes and the constant
it contributes. -/
@[expose] def substEntry (ω : Witness) (e : ℕ × ℤ) : List (ℕ × ℤ) × ℤ :=
  match ω.find e.1 with
  | none => ([e], 0)
  | some .zero => ([], 0)
  | some .one => ([], e.2)
  | some (.lit (u, true)) => ([(u, e.2)], 0)
  | some (.lit (u, false)) => ([(u, -e.2)], e.2)

/-- A linear form under the witness: its linear part and its constant. -/
@[expose] def substLin (ω : Witness) (L : List (ℕ × ℤ)) : List (ℕ × ℤ) × ℤ :=
  (L.flatMap fun e => (substEntry ω e).1, (L.map fun e => (substEntry ω e).2).sum)

theorem linVal_apply (σ : ℕ → Bool) (ω : Witness) (L : List (ℕ × ℤ)) :
    linVal (apply σ ω) L = linVal σ (substLin ω L).1 + (substLin ω L).2 := by
  induction L with
  | nil => simp [substLin]
  | cons e L ih =>
    obtain ⟨v, a⟩ := e
    have hstep : a * ((apply σ ω v).toNat : ℤ) =
        linVal σ (substEntry ω (v, a)).1 + (substEntry ω (v, a)).2 := by
      unfold apply substEntry
      cases ω.find v with
      | none => simp
      | some w => cases w with
        | zero | one => simp
        | lit l =>
          obtain ⟨u, b⟩ := l
          cases b <;> cases h : σ u <;> simp [h]
          omega
    simp only [substLin, List.flatMap_cons, List.map_cons, List.sum_cons, linVal_cons] at ih ⊢
    simp only [linVal, List.map_append, List.sum_append] at *
    omega

end Witness

/-! ### The `red` step -/

/-- A proof goal label of a subproof: `#k`, or a constraint of the database by number. For an
order of `N` constraints (§5.4), the goals of `red` are `#1`, the constraint `C|ω` itself,
`#2` … `#N + 1`, the order goals, and `#N + 2`, the objective goal; those of `dom` are `#1` …
`#N`, the order goals, `#N + 1`, the negated order, and `#N + 2`, the objective goal. Those of
the transitivity and reflexivity proofs of an order are its constraints (§5.3), and those of
`obju` are `#1` and `#2` (§5.9). -/
inductive GoalId where
  /-- `#k`. -/
  | hash (k : ℕ)
  /-- The goal `D|ω` of the database constraint with this number. -/
  | db (n : ℕ)
  deriving @[expose] DecidableEq, Repr

/-- An item of the subproof of a `red` step: a derivation step, which may use `¬C`, or a
`proofgoal` block, which starts from the negation of its goal and must derive the contradiction
it names. -/
inductive RedItem where
  /-- A derivation step. -/
  | step (s : Step)
  /-- `proofgoal g … qed : n`: its premises, the negation of the goal or, for the negated order
of `dom`, the constraints to refute, take the next numbers, and the steps must derive the
contradiction `n`. -/
  | goal (g : GoalId) (sub : List Step) (qed : ℕ)
  /-- `scope leq … end scope;` (`geq = false`) or `scope geq … end scope;` (`geq = true`), in
  a subproof of `red` or `dom` with an order loaded (§5.4.1, §5.4.2): the specification
  `S⪯(z↾ω, z, a)`, or `S⪯(z, z↾ω, a)`, takes the next numbers, the items run, and the scope's
  constraints are dropped after it; only the numbering advances. Scopes do not nest. -/
  | scope (geq : Bool) (items : List RedItem)
  deriving Repr

/-- The item is a scope. -/
@[expose] def RedItem.isScope : RedItem → Bool
  | .scope .. => true
  | _ => false

/-- A proof of the transitivity or the reflexivity of an order (§5.3): its items, whose `#k`
goals are the constraints of the order, and an optional closing contradiction. -/
structure OrderProof where
  /-- The items. -/
  items : List RedItem
  /-- The closing contradiction, if any. -/
  qed : Option ℕ
  deriving Repr

/-- The justification of a constraint `C` of the specification of an order (§5.3): a `red` step
`red C : ω [: subproof … qed [: n]]` from the constraints before it, with `none` for no subproof.
The witness may set only auxiliary variables. -/
structure SpecStep where
  /-- The witness `ω`. -/
  witness : Witness
  /-- The subproof, if any. -/
  sub : Option (List RedItem)
  /-- The closing contradiction, if any. -/
  qed : Option ℕ
  deriving Repr

/-- The fresh variables of a transitivity proof (§5.3): `fresh_right w`, as long as the left
variables, and `fresh_aux_1 b` and `fresh_aux_2 c`, as long as the auxiliary variables. -/
structure TransVars where
  /-- The fresh right variables `w`. -/
  right : List ℕ
  /-- The fresh auxiliary variables `b` of `S⪯(v, w, b)` and `O⪯(v, w, b)`. -/
  aux₁ : List ℕ
  /-- The fresh auxiliary variables `c` of `S⪯(u, w, c)` and `O⪯(u, w, c)`. -/
  aux₂ : List ℕ
  deriving Repr

/-- A top-level step of a kernel proof: an implicational step, `red C : ω` with its subproof and
an optional closing contradiction `qed : n`, or the logging of a solution. -/
inductive TopStep where
  /-- An implicational step. -/
  | step (s : Step)
  /-- `red C : ω [: subproof … qed [: n]]`, with `none` for no subproof. Without a subproof,
  `¬C` takes no number and `C` takes the next one; with one, `¬C` takes the next number and `C`
  the number after the subproof (§5.5). -/
  | red (c : PBConstr) (ω : Witness) (sub : Option (List RedItem)) (qed : Option ℕ)
  /-- `sol ρ`: log the solution `ρ` (§5.8.1 of the documentation). -/
  | sol (ρ : List (Literal ℕ))
  /-- `soli ρ`: log the solution `ρ` and add the objective-improving constraint (§5.8.2). -/
  | soli (ρ : List (Literal ℕ))
  /-- `deld ids`: delete derived constraints (§5.7.1). -/
  | deld (ids : List ℕ)
  /-- `delc ids`: the unchecked deletion of core constraints (§5.7.1). -/
  | delc (ids : List ℕ)
  /-- `delc id : ω [: subproof … qed [: n]]`: the checked deletion of a core constraint, a
  redundance check against the remaining core set (§5.7.1), with `none` for no subproof. As for
  `red`, only a subproof gives `¬C` a number. -/
  | delcChecked (id : ℕ) (ω : Witness) (sub : Option (List RedItem)) (qed : Option ℕ)
  /-- `core id ids`: move constraints to the core set (§5.1). -/
  | core (ids : List ℕ)
  /-- `strengthening_to_core on` or `off` (§5.6). -/
  | strengthenToCore (on : Bool)
  /-- `obji v`: add the improving constraint `f ≤ v - 1` without a solution (§5.8.2). -/
  | obji (v : ℤ)
  /-- `obju new g` (`diff = false`) or `obju diff g` (`diff = true`), with an optional subproof
  of the goals `#1` and `#2` (§5.9). -/
  | obju (diff : Bool) (g : Objective) (sub : Option (List RedItem))
  /-- `solx ρ`: log the solution `ρ` and exclude every assignment that agrees with it on the
  preserved set (§5.8.3). With a list `S` of *shrunk* variables, `solx ρ *S` (written
  `solx x1 *x2;`) leaves the variables of `S` unassigned, logs the whole subcube of projections
  that agree with `ρ` outside `S`, and excludes it. Shrunk variables go beyond the 22 June 2026
  documentation and CakePB (`438b8f8`): they follow VeriPB at revision `f50be284`
  (`shrunk_solution` in `docs/grammar.tex`, `rules/solution_logging.rs`). `solx ρ` is the case
  `S = []`. -/
  | solx (ρ : List (Literal ℕ)) (S : List ℕ := [])
  /-- `def_order name …` (§5.3): define the order `O` under this name, with the derivation of its
  specification, the fresh variables and the proof of its transitivity, and the proof of its
  reflexivity. -/
  | defOrder (name : String) (O : Order) (spec : List SpecStep) (fresh : TransVars)
      (trans refl : OrderProof)
  /-- `load_order name z`: load the order of this name over the literals `z`, moving every
  constraint to the core set (§5.3). -/
  | loadOrder (name : String) (z : List (Literal ℕ))
  /-- `load_order;` without arguments: unload the order (§5.3), also when none is loaded, as in
  VeriPB (CakePB rejects that case). -/
  | unloadOrder
  /-- `dom C : ω [: subproof … qed [: n]]`, with `none` for no subproof (§5.4.2), numbered as
  `red`. -/
  | dom (c : PBConstr) (ω : Witness) (sub : Option (List RedItem)) (qed : Option ℕ)
  /-- `eord_def name …` (§5.11.3): the order of this name has exactly the variables of `O`, in
  order, and its specification and definition are those of `O`, in order, up to normalization
  and the order of terms. -/
  | eordDef (name : String) (O : Order)
  /-- `eord_loaded name z` (§5.11.3): the loaded order is the one of this name, over the literals
  `z`, in order. -/
  | eordLoaded (name : String) (z : List (Literal ℕ))
  /-- `preserved_add x : C` (`add = true`) or `preserved_rm x : C` (`add = false`), with an
  optional subproof of the goals `#1`, `x ⇒ C`, and `#2`, `x ⇐ C` (§5.10): add `x` to the
  preserved set, or remove it. -/
  | presChange (add : Bool) (x : ℕ) (c : PBConstr) (sub : Option (List RedItem))
  /-- `epreserved P` (§5.11.4): the preserved set is `P`, as a set of variables. -/
  | epreserved (vars : List ℕ)
  /-- `e C : j` (§5.11.1): the constraint numbered `j` is `C` after normalization, up to the order
  of terms. Like the other checks of §5.11, it changes nothing. -/
  | econstr (c : PBConstr) (j : ℕ)
  deriving Repr

/-- The linear form `L - L'`: `L` with the coefficients of `L'` subtracted. -/
@[expose] def subLinear (L L' : List (ℕ × ℤ)) : List (ℕ × ℤ) :=
  L'.foldr (fun e L => insertCoeff e.1 (-e.2) L) L

/-- **The objective goal** `f|ω ≤ f` of a `red` step (§5.4.1 of the documentation), as the
constraint `∑ᵥ wᵥ xᵥ - (f|ω - k') ≥ k'`, with `k'` the constant that `ω` moves out of `f`. -/
@[expose] def objGoal (f : Objective) (ω : Witness) : PBConstr :=
  fromLinear (subLinear f.lin (Witness.substLin ω f.lin).1) (Witness.substLin ω f.lin).2

/-- The entry `#k` of a list of goals, numbered from `1`. -/
@[expose] def hashAt {α : Type} (l : List α) : ℕ → Option α
  | 0 => none
  | k + 1 => l[k]?

/-- The `#` goals of `red C : ω` (§5.4.1): `C|ω`, the order goals `O⪯(z↾ω, z)` of the loaded
order, if any, and the objective goal `f|ω ≤ f`, if there is an objective. -/
@[expose] def redHashGoals (obj : Option Objective) (ord : Option LoadedOrder) (ω : Witness)
    (c : PBConstr) : List PBConstr :=
  Witness.substC ω c :: ((ord.map (·.leGoals ω)).getD [] ++ (obj.map (objGoal · ω)).toList)

/-- The premises of a `proofgoal` block for the goal `G` to prove: its negation. -/
@[expose] def negGoal (G : PBConstr) : List PBConstr := [G.negate]

/-- The premises of the `proofgoal` blocks of `red C : ω`: the negations of `#k` and of `D|ω`,
with `D` looked up in the database `db₀` of the step. -/
@[expose] def goalOf (obj : Option Objective) (ord : Option LoadedOrder)
    (db₀ : List (ℕ × PBConstr)) (ω : Witness) (c : PBConstr) : GoalId → Option (List PBConstr)
  | .hash k => (hashAt (redHashGoals obj ord ω c) k).map negGoal
  | .db n => (lookup db₀ n).map fun D => negGoal (Witness.substC ω D)

/-- Add the constraints `ps` to the database, numbered from `n`. -/
@[expose] def pushAll : List (ℕ × PBConstr) → ℕ → List PBConstr → List (ℕ × PBConstr) × ℕ
  | db, n, [] => (db, n)
  | db, n, p :: ps => pushAll ((n, p) :: db) (n + 1) ps

/-- A refuted premise list of a subproof, tagged with the scope it was refuted in: `none` outside
the scopes, `some false` in `scope leq` and `some true` in `scope geq`. -/
abbrev Tagged := Option Bool × List PBConstr

mutual

/-- Run one item of a subproof (`Cslib.Logic.PL.VeriPB.runGoals`) in the scope `cur`: a step, a
`proofgoal` block, whose premise list is recorded with the tag `cur` once it is refuted, or a
scope, allowed only outside the scopes. -/
@[expose] def runItem (goal : GoalId → Option (List PBConstr)) :
    (Bool → Option (List PBConstr)) → Option Bool → List (ℕ × PBConstr) → ℕ → RedItem →
      List Tagged → Option (List (ℕ × PBConstr) × ℕ × List Tagged)
  | _, _, db, n, .step s, proved => (runStep db n s).map fun (db', n') => (db', n', proved)
  | _, cur, db, n, .goal g sub q, proved =>
    match goal g with
    | none => none
    | some ps =>
      match runSteps (pushAll db n ps).1 (pushAll db n ps).2 sub with
      | some (db', n') => if namesContra db' q then some (db, n', (cur, ps) :: proved) else none
      | none => none
  | scope, cur, db, n, .scope b inner, proved =>
    if cur.isNone then
      match scope b with
      | none => none
      | some S =>
        match runGoals goal scope (some b) (pushAll db n S).1 (pushAll db n S).2 inner proved with
        | some (_, n', proved') => some (db, n', proved')
        | none => none
    else none

/-- Run the items of a subproof in the scope `cur` (`none` at its top), whose goal labels name the
premises `goal` of their `proofgoal` blocks, collecting the premise lists that the blocks refute,
tagged with their scope, as CakePB's `extract_scoped_pids` keeps the scope of each proof goal. A
block's constraints are dropped after it; only the numbering advances. A scope `scope leq`
(`false`) or `scope geq` (`true`) adds the premises `scope b`, if it is allowed; its constraints
are dropped after it, and scopes do not nest. -/
@[expose] def runGoals (goal : GoalId → Option (List PBConstr)) :
    (Bool → Option (List PBConstr)) → Option Bool → List (ℕ × PBConstr) → ℕ → List RedItem →
      List Tagged → Option (List (ℕ × PBConstr) × ℕ × List Tagged)
  | _, _, db, n, [], proved => some (db, n, proved)
  | scope, cur, db, n, it :: items, proved =>
    match runItem goal scope cur db n it proved with
    | some (db', n', proved') => runGoals goal scope cur db' n' items proved'
    | none => none

end

/-- The premise lists refuted outside the scopes or in the scope `b`: those that count for a goal
proved there (CakePB's `extract_scoped_pids` and `find_scope_1`). -/
@[expose] def visible (b : Bool) (proved : List Tagged) : List (List PBConstr) :=
  (proved.filter fun e => e.1.all (· == b)).map (·.2)

/-- No scopes: `scope` allows none. -/
@[expose] def noScope : Bool → Option (List PBConstr) := fun _ => none

/-- The sum of the positive coefficients of a linear form. -/
@[expose] def posMass (L : List (ℕ × ℤ)) : ℕ := (L.map fun e => e.2.toNat).sum

/-- **Weak syntactic implication**: `D` implies `C` because the slack of `C` exceeds that of `D`
on every assignment. In the linear forms `∑ dᵥ xᵥ ≥ A` and `∑ cᵥ xᵥ ≥ B`, it suffices that
`B + ∑ᵥ max(0, dᵥ - cᵥ) ≤ A`. This holds when `C` follows from `D` by adding literal axioms. -/
@[expose] def weakImplies (D C : PBConstr) : Bool :=
  decide (((C.degree : ℤ) - negSum C.terms) +
      posMass (subLinear (toLinear D.terms) (toLinear C.terms)) ≤
    (D.degree : ℤ) - negSum D.terms)

/-- `C` and `D` are the same constraint up to the order of their terms. -/
@[expose] def sameUpToOrder (C D : PBConstr) : Bool :=
  C.degree == D.degree && C.terms.isPerm D.terms

/-- A goal `G` of `obju` needs no subproof: it is trivially true after normalization, it is a
constraint of `core` up to the order of terms, or a `proofgoal` block refuted its negation. -/
@[expose] def objuCovered (core : List (ℕ × PBConstr)) (proved : List (List PBConstr))
    (G : PBConstr) : Bool :=
  G.normalize.degree == 0 || core.any (fun e => sameUpToOrder e.2 G.normalize) ||
    proved.contains (negGoal G)

/-- A goal constraint `G` needs no subproof, given the negation `negC` of the constraint being
added: it is covered as a goal of `obju` with the database `db₀`
(`Cslib.Logic.PL.VeriPB.objuCovered`), or `negC` weakly syntactically implies it. -/
@[expose] def goalCovered (db₀ : List (ℕ × PBConstr)) (proved : List (List PBConstr))
    (negC G : PBConstr) : Bool :=
  objuCovered db₀ proved G || weakImplies negC G

/-- The goals that `red` and `dom` share, given the premises `db₀` and the refuted premise lists
`proved`: the objective goal `f|ω ≤ f` is covered, and so is `D|ω` for every constraint `D` of
`gs`, also when `ω` sets every literal of `D` it touches true or `D` weakly syntactically implies
`D|ω` (§5.5.1, items 2a–2f). -/
@[expose] def substCovered (obj : Option Objective) (db₀ gs : List (ℕ × PBConstr)) (ω : Witness)
    (c : PBConstr) (proved : List (List PBConstr)) : Bool :=
  obj.all (fun f => goalCovered db₀ proved c.negate (objGoal f ω)) &&
    gs.all fun e => Witness.touchedTrue ω e.2 || weakImplies e.2 (Witness.substC ω e.2) ||
      goalCovered db₀ proved c.negate (Witness.substC ω e.2)

/-- **The freshness check** of CakePB's `check_fresh_aspo` and `fresh_aux` for the loaded order
`L`: its auxiliary variables occur in no constraint of `db`, not in `c`, not in the objective,
and not in a literal that the witness gives a variable. -/
@[expose] def LoadedOrder.fresh (L : LoadedOrder) (db : List (ℕ × PBConstr))
    (obj : Option Objective) (c : PBConstr) (ω : Witness) : Bool :=
  db.all (L.order.avoids ·.2) && L.order.avoids c &&
    obj.all (fun f => f.lin.all fun e => !L.order.aux.contains e.1) && L.imageAvoids ω

/-- The premises of the scopes of `red C : ω` (§5.4.1): `scope leq` adds the specification
`S⪯(z↾ω, z, a)` of the loaded order, normalized, and nothing without an order; there is no
`scope geq`. -/
@[expose] def redScope (ord : Option LoadedOrder) (ω : Witness) : Bool → Option (List PBConstr)
  | false => some (((ord.map (·.leSpec ω)).getD []).map normalize)
  | true => none

/-- The end of a `red` subproof with premises `db₀` and goals for the constraints `gs`: the
closing constraint is a contradiction, or every goal is covered. The order goals are also covered
when the witness leaves the variables of the order alone (§5.5.1, item 1c). A goal proved in the
scope `scope leq` counts. If a scope is used (`hs`) or the witness touches the order, the
auxiliary variables must be fresh, as in CakePB's `check_red`. -/
@[expose] def redOk (obj : Option Objective) (ord : Option LoadedOrder)
    (db₀ gs : List (ℕ × PBConstr)) (ω : Witness) (c : PBConstr) (hs : Bool)
    (db' : List (ℕ × PBConstr)) (proved : List Tagged) : Option ℕ → Bool
  | some q => namesContra db' q
  | none =>
    let proved := visible false proved
    ord.all (fun L => !(hs || !L.untouched ω) || L.fresh (db₀ ++ gs) obj c ω) &&
      goalCovered db₀ proved c.negate (Witness.substC ω c) &&
      ord.all (fun L => L.untouched ω || (L.leGoals ω).all (goalCovered db₀ proved c.negate)) &&
      substCovered obj db₀ gs ω c proved

/-- **The redundance check with separate goals**: as `Cslib.Logic.PL.VeriPB.redCheck`, for the
loaded order `ord`, if any, with premises `db₀` but goals `D|ω` only for the constraints `D` of
`gs`. In strengthening-to-core mode, `gs` is the core set (§5.6 of the documentation); for a
checked deletion, premises and goals are the remaining core set (§5.7.1). With an order loaded,
the order goals `O⪯(z↾ω, z, a)` must be covered too, and the scope `scope leq` adds
`S⪯(z↾ω, z, a)` to the premises (§5.4.1). -/
@[expose] def redCheckOn (obj : Option Objective) (ord : Option LoadedOrder)
    (db₀ gs : List (ℕ × PBConstr)) (n : ℕ) (c : PBConstr) (ω : Witness) (items : List RedItem)
    (qed : Option ℕ) : Option ℕ :=
  (runGoals (goalOf obj ord db₀ ω c)
      (if items.any RedItem.isScope then redScope ord ω else noScope) none ((n, c.negate) :: db₀)
      (n + 1) items []).bind fun (db', n', proved) =>
    if redOk obj ord db₀ gs ω c (items.any RedItem.isScope) db' proved qed then some n' else none

/-- **The redundance check** of `red C : ω` for the objective `obj`, without an order: `¬C` takes
the number `n`, the subproof runs, and then either the closing contradiction is derived, or `C|ω`
is covered, so is `f|ω ≤ f` for an objective `f`, and so is `D|ω` for every constraint `D` of the
database, `D|ω` also when `ω` sets every literal of `D` it touches true. Returns the next number
after the subproof. -/
@[expose] def redCheck (obj : Option Objective) (db₀ : List (ℕ × PBConstr)) (n : ℕ) (c : PBConstr)
    (ω : Witness) (items : List RedItem) (qed : Option ℕ) : Option ℕ :=
  redCheckOn obj none db₀ db₀ n c ω items qed

/-! ### Objective updates -/

/-- The objective `f + g`, with the weights of each variable merged and zero weights dropped, as
CakePB's `add_obj` (§5.9 of the documentation). -/
@[expose] def Objective.add (f g : Objective) : Objective :=
  ⟨((f.lin ++ g.lin).foldr (fun e L => insertCoeff e.1 e.2 L) []).filter (·.2 != 0),
    f.const + g.const⟩

private theorem linVal_filter_ne_zero (σ : ℕ → Bool) (L : List (ℕ × ℤ)) :
    linVal σ (L.filter (·.2 != 0)) = linVal σ L := by
  induction L with
  | nil => rfl
  | cons e L ih => by_cases h : e.2 = 0 <;> simp [h, ih]

private theorem linVal_foldr_insertCoeff (σ : ℕ → Bool) (L : List (ℕ × ℤ)) :
    linVal σ (L.foldr (fun e L => insertCoeff e.1 e.2 L) []) = linVal σ L := by
  induction L with
  | nil => rfl
  | cons e L ih => simp [linVal_insertCoeff, ih]

@[simp] theorem Objective.eval_add (f g : Objective) (σ : ℕ → Bool) :
    (f.add g).eval σ = f.eval σ + g.eval σ := by
  simp only [Objective.add, Objective.eval, linVal_filter_ne_zero, linVal_foldr_insertCoeff]
  simp only [linVal, List.map_append, List.sum_append]
  omega

/-- The constraint `g ≥ h` between objectives. -/
@[expose] def Objective.geGoal (g h : Objective) : PBConstr :=
  fromLinear (subLinear g.lin h.lin) (h.const - g.const)

/-- The premises of the goals of `obju` from `f` to `f'`: `#1` is `f' ≥ f` and `#2` is
`f ≥ f'`. -/
@[expose] def objuGoal (f f' : Objective) : GoalId → Option (List PBConstr)
  | .hash k => (hashAt [f'.geGoal f, f.geGoal f'] k).map negGoal
  | .db _ => none

/-- **The check of `obju`** from the objective `f` to `f'` (§5.9): goal `#1` is `f' ≥ f` and
goal `#2` is `f ≥ f'`, both derived from the core set `core` alone. Returns the next number after
the subproof. -/
@[expose] def objuCheck (core : List (ℕ × PBConstr)) (n : ℕ) (f f' : Objective)
    (items : List RedItem) : Option ℕ :=
  (runGoals (objuGoal f f') noScope none core n items []).bind fun (_, n', proved) =>
    if objuCovered core (visible false proved) (f'.geGoal f) &&
        objuCovered core (visible false proved) (f.geGoal f') then
      some n'
    else none

/-! ### Solutions -/

/-- The assignment of a list of literals: a variable is true when it is listed positively, and
false otherwise. -/
@[expose] def assignOf (ρ : List (Literal ℕ)) (v : ℕ) : Bool := ρ.contains (v, true)

/-- **A logged solution** `ρ` solves the constraints `cs` (§5.8.1 of the documentation, without
propagation as in the kernel format, §6.1): no literal is listed with its negation, and the
coefficients of the terms of each constraint whose literals are listed reach its degree. -/
@[expose] def solves (ρ : List (Literal ℕ)) (cs : List PBConstr) : Bool :=
  ρ.all (fun l => !ρ.contains (Std.Internal.Sat.Literal.negate l)) &&
    cs.all fun c => decide (c.degree ≤ coeffSum (c.terms.filter fun t => ρ.contains t.2))

/-- A list of literals assigning `σ` to the variables below `m` solves the constraints over those
variables that `σ` satisfies. -/
theorem solves_range {σ : ℕ → Bool} {m : ℕ} {cs : List PBConstr}
    (hc : ∀ c ∈ cs, c.Holds σ) (hv : ∀ c ∈ cs, ∀ v ∈ c.vars, v < m) :
    solves ((List.range m).map fun v => (v, σ v)) cs = true := by
  have hmem : ∀ v b, (v, b) ∈ (List.range m).map (fun v => (v, σ v)) ↔ v < m ∧ b = σ v := by
    intro v b
    grind
  simp only [solves, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  refine ⟨fun ⟨v, b⟩ hl => ?_, fun c hc' => ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, List.contains_iff_mem]
    have := (hmem v b).1 hl
    cases b <;> simp_all [Std.Internal.Sat.Literal.negate]
  · have hf : (c.terms.filter fun t => ((List.range m).map fun v => (v, σ v)).contains t.2) =
        c.terms.filter fun t => Literal.eval σ t.2 :=
      List.filter_congr fun ⟨a, v, b⟩ ht => Bool.eq_iff_iff.2 <| by
        have hvm : v < m := hv c hc' v (List.mem_map_of_mem (f := termVar) ht)
        cases b <;> cases h : σ v <;> simp [hmem, hvm, h]
    rw [hf, ← lhs_eq_coeffSum_filter]
    exact hc c hc'

/-- `ρ` assigns every variable of `P`, as `solx` requires in the kernel format (§6.1). -/
@[expose] def assignsAll (ρ : List (Literal ℕ)) (P : List ℕ) : Bool :=
  P.all fun x => ρ.contains (x, true) || ρ.contains (x, false)

/-- `ρ` assigns every variable of the objective, as `soli` requires (§5.8.2). -/
@[expose] def assigns (ρ : List (Literal ℕ)) (f : Objective) : Bool :=
  assignsAll ρ (f.lin.map (·.1))

/-- Lower the bound `d`, if any, to `v`. -/
@[expose] def lowerTo (d : Option ℤ) (v : ℤ) : Option ℤ := some (d.elim v (min · v))

/-! ### Preserved sets -/

/-- The values of the preserved variables `P` under `σ`: the projection of `σ` to `P`. -/
@[expose] def proj (P : List ℕ) (σ : ℕ → Bool) : List Bool := P.map σ

/-- **The solution-excluding constraint** of `ρ` over `P` (§5.8.3): `∑ x` over the variables of
`P` false in `ρ`, plus `∑ ¬x` over those true, at least `1`. It holds exactly at the assignments
whose projection to `P` differs from that of `ρ`. A variable listed twice in `P` gives one term, so
the constraint is normalized: `preserved:` is a set (VeriPB and CakePB). -/
@[expose] def exclusion (P : List ℕ) (ρ : List (Literal ℕ)) : PBConstr :=
  ⟨P.dedup.map fun x => (1, (x, !assignOf ρ x)), 1⟩

/-! ### Shrunk variables

A `solx` step may mark preserved variables as *shrunk* (`solx x1 *x2;`), as VeriPB does at
revision `f50be284` (beyond the 22 June 2026 documentation and CakePB). The step logs the subcube
of the projections that agree with `ρ` on the preserved variables outside the shrunk set `S`,
and its solution-excluding constraint is the clause over those variables only. -/

/-- The preserved variables `P` outside the shrunk set `S`: those that a `solx` with shrunk
variables `S` must assign, and over which its solution-excluding constraint is taken. -/
@[expose] def unshrunk (P S : List ℕ) : List ℕ := P.filter fun x => !S.contains x

/-- **The shrunk variables `S` are admissible** for `ρ` and the preserved set `P`: each is
preserved, and `ρ` assigns none of them (VeriPB's `SolutionShrunkVarNotPreserved` and
`SolutionShrunkVarAssigned`). -/
@[expose] def shrunkOk (ρ : List (Literal ℕ)) (P S : List ℕ) : Bool :=
  S.all fun x => P.contains x && !ρ.contains (x, true) && !ρ.contains (x, false)

/-- **The subcube logged** by `solx ρ` with the shrunk variables `S` over the preserved set `P`:
one entry per distinct preserved variable, the value of `ρ`, or a hole (`none`) for a shrunk
variable. -/
@[expose] def cube (P S : List ℕ) (ρ : List (Literal ℕ)) : List (Option Bool) :=
  P.dedup.map fun x => if S.contains x then none else some (assignOf ρ x)

/-- **The number of projections of a subcube**: `2 ^ k` for `k` holes. -/
@[expose] def cubeSize (c : List (Option Bool)) : ℕ := 2 ^ c.countP (·.isNone)

/-- **The count of a log of subcubes**: the sum of their sizes, which `ENUMERATION` compares with
its claim. Each `solx` without shrunk variables counts `1`. -/
@[expose] def logCount (L : List (List (Option Bool))) : ℕ := (L.map cubeSize).sum

/-- The witness `ω` leaves the preserved variables, if any, alone (CakePB's `check_pres`). -/
@[expose] def presFree (pres : Option (List ℕ)) (ω : Witness) : Bool :=
  pres.all fun P => ω.all fun e => !P.contains e.1

/-- The lists `P` and `Q` name the same set of variables: each contains the other, whatever the
order and the duplicates (`epreserved`, §5.11.4, and the preserved sets of `EQUIENUMERABLE`). -/
@[expose] def sameVars (P Q : List ℕ) : Bool := P.all Q.contains && Q.all P.contains

theorem sameVars_iff {P Q : List ℕ} : sameVars P Q = true ↔ ∀ x, x ∈ P ↔ x ∈ Q := by
  simp only [sameVars, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  grind

/-- The redundance check, with a witness that leaves the preserved variables alone. -/
@[expose] def redCheckP (pres : Option (List ℕ)) (obj : Option Objective) (ord : Option LoadedOrder)
    (db₀ gs : List (ℕ × PBConstr)) (n : ℕ) (c : PBConstr) (ω : Witness) (items : List RedItem)
    (qed : Option ℕ) : Option ℕ :=
  if presFree pres ω then redCheckOn obj ord db₀ gs n c ω items qed else none

/-! ### Defining orders -/

/-- The end of a proof of the goals `gs`: the closing constraint is a contradiction, or every
goal is trivially true or proved by a `proofgoal` block. -/
@[expose] def hashGoalsOk (gs : List PBConstr) (db' : List (ℕ × PBConstr))
    (proved : List (List PBConstr)) : Option ℕ → Bool
  | some q => namesContra db' q
  | none => gs.all fun G => G.normalize.degree == 0 || proved.contains (negGoal G)

/-- **The check of the goals `#1` … `#N`**, the constraints `gs`, from the premises `db` whose next
number is `n` (`Cslib.Logic.PL.VeriPB.hashGoalsOk`). Returns the next number after the proof. -/
@[expose] def hashGoalsCheck (db : List (ℕ × PBConstr)) (n : ℕ) (gs : List PBConstr)
    (p : OrderProof) : Option ℕ :=
  (runGoals (fun | .hash k => (hashAt gs k).map negGoal | .db _ => none) noScope none db n
      p.items []).bind fun (db', n', proved) =>
    if hashGoalsOk gs db' (visible false proved) p.qed then some n' else none

namespace Order

/-- **The check of a specification** (§5.3; CakePB's `check_spec`): each constraint `C` follows
by `red C : ω` from the constraints before it, numbered from `n`, with a witness that sets only
auxiliary variables (CakePB's `check_support`). -/
@[expose] def specCheckFrom (O : Order) :
    List (ℕ × PBConstr) → ℕ → List PBConstr → List SpecStep → Bool
  | _, _, [], [] => true
  | db, n, c :: cs, p :: ps =>
    p.witness.all (fun e => O.aux.contains e.1) &&
      match redCheck none db n c p.witness (p.sub.getD []) p.qed with
      | some n' =>
        let m := if p.sub.isSome then n' else n
        specCheckFrom O ((m, c.normalize) :: db) (m + 1) cs ps
      | none => false
  | _, _, _, _ => false

/-- **The transitivity check** (§5.3) with the fresh variables `w`, `b` and `c`, as CakePB's
`check_transitivity`: `w` is as long as `u`, `b` and `c` as `a`, and `u`, `v`, `a`, `w`, `b`, `c`
are distinct variables. The premises `S⪯(u, v, a)`, `S⪯(v, w, b)`, `S⪯(u, w, c)`, `O⪯(u, v, a)`
and `O⪯(v, w, b)` are numbered from `1`, and the goals are the constraints of `O⪯(u, w, c)`.
Returns the next number, from which the reflexivity proof is numbered, as in VeriPB and
CakePB. -/
@[expose] def transCheck (O : Order) (w : TransVars) (p : OrderProof) : Option ℕ :=
  if w.right.length == O.left.length && w.aux₁.length == O.aux.length &&
      w.aux₂.length == O.aux.length && decide (O.vars ++ w.right ++ w.aux₁ ++ w.aux₂).Nodup then
    let u := posVals O.left
    let v := posVals O.right
    let a := posVals O.aux
    let x := posVals w.right
    let prem := O.specC u v a ++ O.specC v x (posVals w.aux₁) ++ O.specC u x (posVals w.aux₂) ++
      O.instC u v a ++ O.instC v x (posVals w.aux₁)
    hashGoalsCheck (initDb prem) (prem.length + 1) (O.instC u x (posVals w.aux₂)) p
  else none

/-- **The reflexivity check** (§5.3), numbered from `n`: the premises `S⪯(u, u, a)`, normalized,
take the numbers from `n`, and the goals are the constraints of `O⪯(u, u, a)`. -/
@[expose] def reflCheck (O : Order) (n : ℕ) (p : OrderProof) : Bool :=
  let prem := (O.specC (posVals O.left) (posVals O.left) (posVals O.aux)).map normalize
  (hashGoalsCheck (pushAll [] n prem).1 (pushAll [] n prem).2
    (O.instC (posVals O.left) (posVals O.left) (posVals O.aux)) p).isSome

/-- **The check of `def_order`** (§5.3; CakePB's `check_spec`, `check_good_aord`,
`check_transitivity` and `check_reflexivity`): the order is well formed, the derivation `spec`
of its specification, numbered from `1`, is accepted, and so are its transitivity proof, with the
fresh variables `w`, and its reflexivity proof. -/
@[expose] def defCheck (O : Order) (spec : List SpecStep) (w : TransVars)
    (trans refl : OrderProof) : Bool :=
  O.wellFormed && specCheckFrom O [] 1 O.spec spec &&
    match O.transCheck w trans with
    | some n => O.reflCheck n refl
    | none => false

end Order

/-! ### Dominance -/

/-- The premises of the `#` goals of `dom C : ω` (§5.4.2) for the loaded order `L`: the negations
of the order goals `O⪯(z↾ω, z, a)`, then the constraints `O⪯(z, z↾ω, a)` to refute, normalized,
then the negation of the objective goal `f|ω ≤ f`, if there is an objective. -/
@[expose] def domHashPremises (obj : Option Objective) (L : LoadedOrder) (ω : Witness) :
    List (List PBConstr) :=
  (L.leGoals ω).map negGoal ++ [(L.geGoals ω).map normalize] ++
    (obj.map fun f => negGoal (objGoal f ω)).toList

/-- The premises of the scopes of `dom C : ω` (§5.4.2): `scope leq` adds `S⪯(z↾ω, z, a)` and
`scope geq` adds `S⪯(z, z↾ω, a)`, normalized. -/
@[expose] def domScope (L : LoadedOrder) (ω : Witness) : Bool → Option (List PBConstr)
  | false => some ((L.leSpec ω).map normalize)
  | true => some ((L.geSpec ω).map normalize)

/-- The end of a `dom` subproof (`Cslib.Logic.PL.VeriPB.domCheck`). Goal `#N + 1` counts when
proved outside the scopes or in `scope geq`; the others when proved outside the scopes or in
`scope leq`. -/
@[expose] def domOk (obj : Option Objective) (L : LoadedOrder) (db core : List (ℕ × PBConstr))
    (ω : Witness) (c : PBConstr) (db' : List (ℕ × PBConstr)) (proved : List Tagged) :
    Option ℕ → Bool
  | some q => namesContra db' q
  | none =>
    (visible true proved).contains ((L.geGoals ω).map normalize) &&
      (L.leGoals ω).all (goalCovered db (visible false proved) c.negate) &&
      substCovered obj db core ω c (visible false proved)

/-- **The dominance check** of `dom C : ω` (§5.4.2) for the loaded order `L`, the database `db`
and its core set `core`, as CakePB's `Dom` step of `check_cstep`. The witness must leave the
preserved variables alone, and the auxiliary variables of `L` must be fresh
(`Cslib.Logic.PL.VeriPB.LoadedOrder.fresh`). `¬C` takes the number `n`, and the subproof runs
from the database and `¬C`, the scope `scope leq` adding `S⪯(z↾ω, z, a)` and `scope geq` adding
`S⪯(z, z↾ω, a)`; then either the closing constraint is a contradiction, or
* goal `#N + 1`, the constraints `O⪯(z, z↾ω, a)`, was refuted by a `proofgoal` block outside the
  scopes or in `scope geq`,
* the order goals `O⪯(z↾ω, z, a)` and the objective goal `f|ω ≤ f`, for an objective `f`, are
  covered,
* and `D|ω` is covered for every constraint `D` of the core set (not of the derived set), its
  label being its number,

the last two outside the scopes or in `scope leq`. Returns the next number after the subproof. -/
@[expose] def domCheck (pres : Option (List ℕ)) (obj : Option Objective) (L : LoadedOrder)
    (db core : List (ℕ × PBConstr)) (n : ℕ) (c : PBConstr) (ω : Witness) (items : List RedItem)
    (qed : Option ℕ) : Option ℕ :=
  if presFree pres ω && L.fresh (db ++ core) obj c ω then
    (runGoals (fun
        | .hash k => hashAt (domHashPremises obj L ω) k
        | .db i => (lookup core i).map fun D => negGoal (Witness.substC ω D))
      (domScope L ω) none ((n, c.negate) :: db) (n + 1) items []).bind fun (db', n', proved) =>
      if domOk obj L db core ω c db' proved qed then some n' else none
  else none

/-! ### Changing the preserved set -/

/-- The constraint `ℓ ∨ C`: the literal `ℓ` with the degree of `C` as coefficient, added to `C`. -/
@[expose] def orLit (l : Literal ℕ) (c : PBConstr) : PBConstr :=
  ⟨(c.degree, l) :: c.terms, c.degree⟩

/-- **The goals of `preserved_add x : C` and `preserved_rm x : C`** (§5.10): `#1` is `x ⇒ C`, that
is `¬x ∨ C`, and `#2` is `x ⇐ C`, that is `x ∨ ¬C`, as CakePB's `change_pres_subgoals`; together
they say `x ⇔ C`. -/
@[expose] def presGoals (x : ℕ) (c : PBConstr) : List PBConstr :=
  [orLit (x, false) c.normalize, orLit (x, true) c.negate]

/-- **The check of `preserved_add x : C` and `preserved_rm x : C`** with the preserved set `P`, as
CakePB's `check_change_pres`: the variables of `C` are in `P` and are not `x` (`pres_only`), and
the goals `x ⇒ C` and `x ⇐ C` follow from the core set `core`: each is trivially true or proved
by a `proofgoal` block, whose negated goal takes the next number from `n`. Returns the next number
after the subproof. -/
@[expose] def presChangeCheck (core : List (ℕ × PBConstr)) (n : ℕ) (P : List ℕ) (x : ℕ)
    (c : PBConstr) (items : List RedItem) : Option ℕ :=
  if c.normalize.terms.all fun t => P.contains (termVar t) && termVar t != x then
    hashGoalsCheck core n (presGoals x c) ⟨items, none⟩
  else none

/-! ### Proofs and the checker -/

/-- The state of the checker between top-level steps. -/
structure State where
  /-- The constraint database. -/
  db : List (ℕ × PBConstr)
  /-- The next constraint number. -/
  next : ℕ
  /-- The best value, if any, of a logged solution or of an `obji` step: the value that the lower
  bounds are checked against (CakePB's `dbound`). -/
  dbound : Option ℤ
  /-- The best value, if any, of a certifying logged solution: one logged while no unchecked
  deletion had happened, at its value under the objective of that time, or one that solves the
  input formula, at its value under the input objective. It certifies `SAT` and finite upper
  bounds (CakePB's `bound`). -/
  bound : Option ℤ
  /-- The core set: the constraints of the database that are core constraints (§3.4). -/
  core : List (ℕ × PBConstr)
  /-- No unchecked deletion of a core constraint has happened. -/
  chk : Bool
  /-- Strengthening-to-core mode is on (§5.6). -/
  tcb : Bool
  /-- The current objective, which `obju` changes (§5.9). -/
  obj : Option Objective
  /-- The current preserved set, if any: that of the input (`preserved:`), as changed by
  `preserved_add` and `preserved_rm` (§5.10). -/
  pres : Option (List ℕ)
  /-- The subcubes of projections to the preserved set logged by `solx`, latest first
  (`Cslib.Logic.PL.VeriPB.cube`); a `solx` without shrunk variables logs a single projection. -/
  logged : List (List (Option Bool))
  /-- The orders defined by `def_order`, by name, latest first (§5.3). -/
  orders : List (String × Order)
  /-- The loaded order, if any (§5.3). -/
  order : Option LoadedOrder
  /-- The name of the loaded order, if any, for `eord_loaded` (§5.11.3). -/
  orderName : Option String
  /-- The preserved set has been changed (§5.10); `solx` is then rejected (§5.8.3). -/
  presChanged : Bool
  deriving @[expose] DecidableEq, Repr

/-- The initial state for the formula `F`, the objective `obj` and the preserved set `pres`: the
constraints, numbered from `1`, form the database and the core set. -/
@[expose] def State.init (F : List PBConstr) (obj : Option Objective) (pres : Option (List ℕ)) :
    State :=
  ⟨initDb F, F.length + 1, none, none, initDb F, true, false, obj, pres, [], [], none, none,
    false⟩

/-- Log the solution `ρ` of the database in the state `s` for the formula `F` and the input
objective `obj`. Its value under the current objective lowers `dbound`. It lowers `bound` too
if no unchecked deletion has happened, at that value, or else if it solves `F`, at its value
under the input objective. Any other solution leaves `bound` unchanged. -/
@[expose] def State.log (F : List PBConstr) (obj : Option Objective) (s : State)
    (ρ : List (Literal ℕ)) : State :=
  { s with dbound := lowerTo s.dbound (objValue s.obj (assignOf ρ)),
           bound :=
             if s.chk then lowerTo s.bound (objValue s.obj (assignOf ρ))
             else if solves ρ (F.map normalize) then lowerTo s.bound (objValue obj (assignOf ρ))
             else s.bound }

/-- Add the constraint `c` to the database and the core set at the next number, as `soli`, `obji`
and `solx` do (§5.8). -/
@[expose] def State.addCore (s : State) (c : PBConstr) : State :=
  { s with db := (s.next, c) :: s.db, core := (s.next, c) :: s.core, next := s.next + 1 }

/-- Assert the value `v` of the objective `f` in the state `s`, the effect shared by `soli` and
`obji` (§5.8.2): the objective-improving constraint `f ≤ v - 1` joins the database and the core set
at the next number, and the bound `dbound` is lowered to `v`. -/
@[expose] def State.improve (f : Objective) (s : State) (v : ℤ) : State :=
  { s.addCore (f.improving v).normalize with dbound := lowerTo s.dbound v }

/-- Add the constraint `c`, derived by `red` or `dom`, to the state `s` under the number `m`: it is
a derived constraint, or a core constraint in strengthening-to-core mode (§5.6). -/
@[expose] def State.addStrengthened (s : State) (m : ℕ) (c : PBConstr) : State :=
  { s with
    db := (m, c.normalize) :: s.db, next := m + 1,
    core := if s.tcb then (m, c.normalize) :: s.core else s.core }

/-- The constraint numbers that a step deletes. -/
@[expose] def Step.delIds : Step → List ℕ
  | .del ids => ids
  | _ => []

/-- The orders `O` and `O'` have the same variables, in order, and the same constraints in their
specifications and definitions, in order, up to normalization and the order of terms
(`eord_def`, §5.11.3). -/
@[expose] def sameOrder (O O' : Order) : Bool :=
  O.left == O'.left && O.right == O'.right && O.aux == O'.aux &&
    O.spec.isEqv O'.spec (fun c d => sameUpToOrder c.normalize d.normalize) &&
    O.defn.isEqv O'.defn (fun c d => sameUpToOrder c.normalize d.normalize)

/-- **One top-level step** for the input formula `F` and the objective `obj`.

* An implicational step adds a derived constraint. The untyped deletion `del id` of a core
  constraint counts as unchecked, and it is rejected in strengthening-to-core mode or while an
  order is loaded.
* `red` adds a derived constraint, or, in strengthening-to-core mode, a core constraint whose
  goals cover only the core set (§5.6).
* `sol` and `soli` log a solution of the database; `soli` adds its improving constraint to the
  core set (§5.8).
* `deld` deletes derived constraints; `delc` deletes core constraints unchecked, which in
  strengthening-to-core mode needs an empty derived set (§5.7.4).
* A checked `delc` of a core constraint `C` is a redundance check of `C` against the remaining
  core set alone, as in CakePB; in strengthening-to-core mode it is a proof by contradiction: its
  witness must be empty and its subproof must close with a contradiction `qed : n` (§5.7.4, as
  CakePB's `check_tcb_idopt`).
* `core id` moves constraints to the core set and needs at least one ID; promoting a constraint
  already in the core set changes nothing (§5.1). `strengthening_to_core on` moves all of them.
* `def_order` stores an order whose specification, definition, transitivity and reflexivity
  check; `load_order` loads a stored order over as many literals as it has left variables, none
  on an auxiliary variable, and moves every constraint to the core set; `load_order;` unloads it.
  `eord_def` and `eord_loaded` check the stored and the loaded order and change nothing.
* `dom` needs a loaded order, and adds a derived constraint, or a core constraint in
  strengthening-to-core mode.
* While an order is loaded (§5.7.4), as in strengthening-to-core mode, an unchecked deletion of
  core constraints needs an empty derived set. `red` and checked deletion get the order goals; as
  in VeriPB and CakePB, a checked deletion may still take a witness, which §5.7.4 forbids. -/
@[expose] def stepTop (F : List PBConstr) (obj : Option Objective) (s : State) :
    TopStep → Option State
  | .step st =>
    match runStep s.db s.next st with
    | some (db', n') =>
      if (s.tcb || s.order.isSome) && s.core.any (fun e => st.delIds.contains e.1) then none
      else some { s with
        db := db', next := n',
        core := s.core.filter (fun e => !st.delIds.contains e.1),
        chk := s.chk && !s.core.any (fun e => st.delIds.contains e.1) }
    | none => none
  | .red c ω sub q =>
    match redCheckP s.pres s.obj s.order s.db (if s.tcb then s.core else s.db) s.next c ω
      (sub.getD []) q with
    | some n' => some (s.addStrengthened (if sub.isSome then n' else s.next) c)
    | none => none
  | .sol ρ => if solves ρ (s.db.map (·.2)) then some (s.log F obj ρ) else none
  | .soli ρ =>
    match s.obj with
    | some f =>
      if solves ρ (s.db.map (·.2)) && assigns ρ f then
        some ((s.log F obj ρ).improve f (f.eval (assignOf ρ)))
      else none
    | none => none
  | .deld ids =>
    if decide ids.Nodup && ids.all (fun i => (lookup s.db i).isSome) &&
        !s.core.any (fun e => ids.contains e.1) then
      some { s with db := s.db.filter fun e => !ids.contains e.1 }
    else none
  | .delc ids =>
    if decide ids.Nodup && ids.all (fun i => s.core.any (·.1 == i)) &&
        (!s.tcb && s.order.isNone || s.db.all (s.core.contains ·)) then
      some { s with
        db := s.db.filter (fun e => !ids.contains e.1),
        core := s.core.filter (fun e => !ids.contains e.1), chk := false }
    else none
  | .delcChecked i ω sub q =>
    match lookup s.core i with
    | some c =>
      if !s.tcb || ω.isEmpty && q.isSome then
        match redCheckP s.pres s.obj s.order (s.core.filter (·.1 != i))
            (s.core.filter (·.1 != i)) s.next c ω (sub.getD []) q with
        | some n' =>
          some { s with
            db := s.db.filter (·.1 != i), core := s.core.filter (·.1 != i),
            next := if sub.isSome then n' else s.next }
        | none => none
      else none
    | none => none
  | .core ids =>
    if !ids.isEmpty && ids.all fun i => (lookup s.db i).isSome then
      some { s with
        core := s.db.filter (fun e => ids.contains e.1 && !s.core.contains e) ++ s.core }
    else none
  | .strengthenToCore b =>
    some (if b then { s with core := s.db, tcb := true } else { s with tcb := false })
  | .obji v =>
    match s.obj with
    | some f => some (s.improve f v)
    | none => none
  | .obju diff g sub =>
    match s.obj with
    | some f =>
      match objuCheck s.core s.next f (if diff then f.add g else g) (sub.getD []) with
      | some n' =>
        some { s with
          obj := some (if diff then f.add g else g), next := n' }
      | none => none
    | none => none
  | .solx ρ S =>
    match s.pres, s.obj with
    | some P, none =>
      if s.chk && !s.presChanged && shrunkOk ρ P S && solves ρ (s.db.map (·.2)) &&
          assignsAll ρ (unshrunk P S) then
        some { (s.log F obj ρ).addCore (exclusion (unshrunk P S) ρ) with
          logged := cube P S ρ :: s.logged }
      else none
    | _, _ => none
  | .defOrder name O sp w tp rp =>
    if O.defCheck sp w tp rp then some { s with orders := (name, O) :: s.orders } else none
  | .loadOrder name z =>
    match s.orders.lookup name with
    | some O =>
      if z.length == O.left.length && z.all (fun l => !O.aux.contains l.1) then
        some { s with core := s.db, order := some ⟨O, z⟩, orderName := some name }
      else none
    | none => none
  | .unloadOrder => some { s with order := none, orderName := none }
  | .eordDef name O =>
    if (s.orders.lookup name).any (sameOrder O) then some s else none
  | .eordLoaded name z =>
    if s.orderName == some name && s.order.any (·.lits == z) then some s else none
  | .presChange add x c sub =>
    match s.pres with
    | some P =>
      match presChangeCheck s.core s.next P x c (sub.getD []) with
      | some n' =>
        some { s with
          pres := some (if add then P.insert x else P.filter (· != x)), presChanged := true,
          next := n' }
      | none => none
    | none => none
  | .epreserved vs =>
    if s.pres.any (sameVars vs) then some s else none
  | .econstr c j =>
    if (lookup s.db j).any (fun d => sameUpToOrder d.normalize c.normalize) then some s else none
  | .dom c ω sub q =>
    match s.order with
    | some L =>
      match domCheck s.pres s.obj L s.db s.core s.next c ω (sub.getD []) q with
      | some n' => some (s.addStrengthened (if sub.isSome then n' else s.next) c)
      | none => none
    | none => none

/-- Run the top-level steps for the input formula `F` and the objective `obj`. -/
@[expose] def runTop (F : List PBConstr) (obj : Option Objective) :
    State → List TopStep → Option State
  | s, [] => some s
  | s, t :: ts =>
    match stepTop F obj s t with
    | some s' => runTop F obj s' ts
    | none => none

/-- The conclusion of a kernel proof (§4.3 of the documentation). -/
inductive Conclusion where
  /-- `conclusion UNSAT : q`: the constraint `q` is a contradiction. -/
  | unsat (q : ℕ)
  /-- `conclusion SAT [: ρ]`: certified by the assignment `ρ` if given, which must solve the input
  formula, and otherwise by a logged solution. -/
  | sat (asg : Option (List (Literal ℕ)))
  /-- `conclusion BOUNDS lb : q ub [: ρ]`, with `none` for `INF`: the optimum lies in `[lb, ub]`.
  For a finite `ub`, the assignment `ρ`, if given, must be a solution of the input of value `ub`;
  otherwise the bound `bound` certifies `ub`. -/
  | bounds (lb : Option ℤ) (q : ℕ) (ub : Option ℤ) (asg : Option (List (Literal ℕ)))
  /-- `conclusion NONE`: no claim. -/
  | noClaim
  /-- `conclusion ENUMERATION_PARTIAL n`: at least `n` solutions, counted by their projections
  to the preserved set. -/
  | enumPartial (n : ℕ)
  /-- `conclusion ENUMERATION_COMPLETE n : q`: exactly `n` solutions, counted by their
  projections to the preserved set, the contradiction `q` showing there are no others. -/
  | enumComplete (n : ℕ) (q : ℕ)
  deriving @[expose] DecidableEq, Repr

/-- A kernel proof with redundance and solution-logging steps. -/
structure RedProof where
  /-- The steps. -/
  steps : List TopStep
  /-- The conclusion. -/
  conclusion : Conclusion
  deriving Repr

/-- The check of `BOUNDS lb : q ub [: ρ]` for the formula `F`, the input objective `f₀` and the
final objective `f` in the final state `s` (§4.3). The lower bound: for `INF`, `q` is a
contradiction, no solution was logged and no `obji` step was taken; otherwise `lb` is at most the
bound `dbound`, and `q` is a contradiction or weakly syntactically implies `f ≥ lb`. The upper
bound, unless `INF`: the assignment `ρ`, if given, solves `F`, assigns every variable of `f₀` and
has value `ub` under `f₀`; otherwise `bound` is `ub`. The bound need not be the value of a solution
of `F`; it guarantees that some solution of `F` has value at most `ub` under `f₀`. As in VeriPB,
an assignment after `INF` is not checked. -/
@[expose] def boundsOk (F : List PBConstr) (f₀ f : Objective) (s : State) (lb : Option ℤ) (q : ℕ)
    (ub : Option ℤ) (asg : Option (List (Literal ℕ))) : Bool :=
  (match lb with
    | none => s.dbound.isNone && namesContra s.db q
    | some l =>
      s.dbound.all (fun d => decide (l ≤ d)) &&
        (namesContra s.db q || (lookup s.db q).any fun D => weakImplies D (f.atLeast l))) &&
  match ub, asg with
  | none, _ => true
  | some u, none => s.bound == some u
  | some u, some ρ => solves ρ (F.map normalize) && assigns ρ f₀ && f₀.eval (assignOf ρ) == u

/-- **The check of a conclusion** for the formula `F` and the input objective `obj` in the final
state `s` (§4.3).
* `UNSAT : q` needs the contradiction `q`, and `dbound` unset: no logged solution and no `obji`
  step.
* `SAT : ρ` needs `ρ` to solve `F`; `SAT` alone needs `bound` set, which guarantees some solution
  of `F` but need not come from one.
* `BOUNDS` needs an objective and `Cslib.Logic.PL.VeriPB.boundsOk`, the lower bound read against
  the final objective `s.obj`.
* `NONE` claims nothing and is always accepted once the steps check.

`UNSAT` and `SAT` are also accepted under an objective, an extension of this checker: §4.3 of the
documentation gives `BOUNDS` for optimization problems. -/
@[expose] def checkConclusion (F : List PBConstr) (obj : Option Objective) (s : State) :
    Conclusion → Bool
  | .unsat q => s.dbound.isNone && namesContra s.db q
  | .sat none => s.bound.isSome
  | .sat (some ρ) => solves ρ (F.map normalize)
  | .bounds lb q ub asg =>
    match obj, s.obj with
    | some f₀, some f => boundsOk F f₀ f s lb q ub asg
    | _, _ => false
  | .noClaim => true
  | .enumPartial n => obj.isNone && s.pres.isSome && logCount s.logged == n
  | .enumComplete n q =>
    obj.isNone && s.pres.isSome && logCount s.logged == n && namesContra s.db q

/-- **The checker** for the formula `F`, the objective `obj` and the preserved set `pres`, if
any: run the steps from the formula, numbered from `1`, and check the conclusion. -/
@[expose] def checkRed (F : List PBConstr) (obj : Option Objective) (P : RedProof)
    (pres : Option (List ℕ) := none) : Bool :=
  match runTop F obj (State.init F obj pres) P.steps with
  | some s => checkConclusion F obj s P.conclusion
  | none => false

/-! ### Equations of the checker -/

theorem runTop_nil (F : List PBConstr) (obj : Option Objective) (s : State) :
    runTop F obj s [] = some s := rfl

theorem runTop_cons (F : List PBConstr) (obj : Option Objective) (s : State) (t : TopStep)
    (ts : List TopStep) :
    runTop F obj s (t :: ts) = (stepTop F obj s t).bind fun s' => runTop F obj s' ts := by
  simp only [runTop]
  cases stepTop F obj s t <;> rfl

/-- Running a concatenation of steps runs the first part, then the second from its result. -/
theorem runTop_append (F : List PBConstr) (obj : Option Objective) (s : State)
    (ts ts' : List TopStep) :
    runTop F obj s (ts ++ ts') = (runTop F obj s ts).bind fun s' => runTop F obj s' ts' := by
  induction ts generalizing s with
  | nil => simp [runTop_nil]
  | cons t ts ih =>
    rw [List.cons_append, runTop_cons, runTop_cons]
    cases stepTop F obj s t <;> simp [ih]

/-- An implicational step that deletes nothing changes only the database and the next number. -/
theorem stepTop_step_of_ne_del (F : List PBConstr) (obj : Option Objective) (s : State)
    {st : Step} (h : ∀ ids, st ≠ .del ids) :
    stepTop F obj s (.step st) =
      (runStep s.db s.next st).map fun r => { s with db := r.1, next := r.2 } := by
  have hd : st.delIds = [] := by cases st <;> simp_all [Step.delIds]
  simp only [stepTop, hd]
  cases runStep s.db s.next st <;> simp

/-- The untyped deletion `del id ids` (§5.7.2). -/
theorem stepTop_step_del (F : List PBConstr) (obj : Option Objective) (s : State) (ids : List ℕ) :
    stepTop F obj s (.step (.del ids)) =
      match runStep s.db s.next (.del ids) with
      | some (db', n') =>
        if (s.tcb || s.order.isSome) && s.core.any (fun e => ids.contains e.1) then none
        else some { s with
          db := db', next := n',
          core := s.core.filter (fun e => !ids.contains e.1),
          chk := s.chk && !s.core.any (fun e => ids.contains e.1) }
      | none => none := rfl

/-- The deletion `deld ids` of derived constraints (§5.7.1). -/
theorem stepTop_deld (F : List PBConstr) (obj : Option Objective) (s : State) (ids : List ℕ) :
    stepTop F obj s (.deld ids) =
      if decide ids.Nodup && ids.all (fun i => (lookup s.db i).isSome) &&
          !s.core.any (fun e => ids.contains e.1) then
        some { s with db := s.db.filter fun e => !ids.contains e.1 }
      else none := rfl

/-- The unchecked deletion `delc ids` of core constraints (§5.7.1). -/
theorem stepTop_delc (F : List PBConstr) (obj : Option Objective) (s : State) (ids : List ℕ) :
    stepTop F obj s (.delc ids) =
      if decide ids.Nodup && ids.all (fun i => s.core.any (·.1 == i)) &&
          (!s.tcb && s.order.isNone || s.db.all (s.core.contains ·)) then
        some { s with
          db := s.db.filter (fun e => !ids.contains e.1),
          core := s.core.filter (fun e => !ids.contains e.1), chk := false }
      else none := rfl

/-- The move `core id ids` of constraints to the core set (§5.1). -/
theorem stepTop_core (F : List PBConstr) (obj : Option Objective) (s : State) (ids : List ℕ) :
    stepTop F obj s (.core ids) =
      if !ids.isEmpty && ids.all fun i => (lookup s.db i).isSome then
        some { s with
          core := s.db.filter (fun e => ids.contains e.1 && !s.core.contains e) ++ s.core }
      else none := rfl

end VeriPB

end Cslib.Logic.PL

end
