/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.PseudoBoolean.Redundance.Counting
public import Mathlib.Data.Set.Card

/-!
# A VeriPB kernel-proof checker: redundance, objectives, solution logging and conclusions

The rule `red C : ω` of VeriPB [Bogaerts, Gocht, McCreesh and
Nordström][BogaertsGochtMcCreeshNordstrom2023] adds a constraint `C` that need not follow from
the database, justified by a *witness* `ω`: a substitution of variables by `0`, `1` or literals
(`Cslib.Logic.PL.VeriPB.Witness`). Applying `ω` to a constraint `D` gives `D|ω`
(`Cslib.Logic.PL.VeriPB.Witness.substC`), and `σ` satisfies `D|ω` exactly when `σ ∘ ω`
(`Cslib.Logic.PL.VeriPB.Witness.apply`) satisfies `D`
(`Cslib.Logic.PL.VeriPB.Witness.holds_substC`). Citations of sections below are to the
VeriPB/CakePB documentation, 22 June 2026 edition.

**Objectives.** An optimization problem minimizes an objective `f = ∑ wᵥ xᵥ + k` with integer
weights (§3.2; `Cslib.Logic.PL.VeriPB.Objective`); a decision problem has the trivial objective
`0` (§5, `Cslib.Logic.PL.VeriPB.objValue`). The rule `red` must then preserve an *optimal*
solution, not only a solution (§5.4.1, equation (5.3)): every assignment `σ` satisfying the
database and violating `C` must be repaired by `ω`, so that `σ ∘ ω` satisfies the database and
`C`, *and does not increase the objective*, `f|ω ≤ f`. The *proof goals* are `C|ω` (label `#1`),
`D|ω` for every constraint `D` of the database, and `f|ω ≤ f`
(`Cslib.Logic.PL.VeriPB.objGoal`; label `#N + 2` for an order of `N` constraints), each to be
shown from the database and `¬C`; with an order loaded, also the order goals described below.

**The step** (`Cslib.Logic.PL.VeriPB.redCheck`), as in VeriPB and CakePB: `¬C` takes the next
number and the subproof runs. Its items are derivation steps (`Cslib.Logic.PL.VeriPB.Step`,
including deletion), which may use `¬C`, and `proofgoal` blocks
(`Cslib.Logic.PL.VeriPB.RedItem.goal`), each starting from the negation of its goal and ending at
a contradiction, after which its constraints are dropped; a block is checked by
`Cslib.Logic.PL.VeriPB.subproofRefutes`, as a `pbc` subproof is. The step is
accepted when the subproof closes with a contradiction (then `C` follows outright), or when every
goal is covered (`Cslib.Logic.PL.VeriPB.goalCovered`), following the autoproven goals of the
kernel format (§5.5.1): trivially true after normalization, in the database up to the order of
terms, proved by a `proofgoal` block, or weakly syntactically implied by `¬C`
(`Cslib.Logic.PL.VeriPB.weakImplies`). A database goal `D|ω` is also covered when `ω` sets every
literal of `D` it touches true, or when `D` weakly syntactically implies it. `C` takes the number
after the subproof, whose constraints are dropped. The premise `f ≤ v - 1` of (5.3), for the best
value `v` logged so far, is not added: it is not needed for soundness, and a proof can use the
objective-improving constraint in the database instead.

**Weak syntactic implication.** The test is that, in the linear forms `∑ dᵥ xᵥ ≥ A` of `D` and
`∑ cᵥ xᵥ ≥ B` of `C`, `B + ∑ᵥ max(0, dᵥ - cᵥ) ≤ A`. It bounds the slack of `C` below by that of
`D` on every assignment (`Cslib.Logic.PL.VeriPB.Holds.of_weakImplies`), and it covers a `C`
obtained from `D` by adding literal axioms.

**Solution logging** (§5.8). `sol ρ` and `soli ρ` log a solution `ρ`, a list of literals
(`Cslib.Logic.PL.VeriPB.TopStep`). As in the kernel format (§6.1), `ρ` is not propagated: its
literals must be consistent and must satisfy every constraint of the database on their own
(`Cslib.Logic.PL.VeriPB.solves`), so that every assignment extending `ρ` is a solution; the
values below are taken at the extension `Cslib.Logic.PL.VeriPB.assignOf` setting every other
variable false. `soli ρ` also needs an objective that `ρ` assigns completely, and adds the
objective-improving constraint `f ≤ f(ρ) - 1` (equation (3.6);
`Cslib.Logic.PL.VeriPB.Objective.improving`). `obji v` adds the improving constraint `f ≤ v - 1`
without a solution (§5.8.2).

**Objective updates** (§5.9). `obju new g` replaces the current objective `f` by `g`, and
`obju diff g` by `f + g` (`Cslib.Logic.PL.VeriPB.objuCheck`), whose weights are merged per
variable and whose zero weights are dropped (`Cslib.Logic.PL.VeriPB.Objective.add`), so that
`soli` need not assign a variable the update cancels. Its goals are `#1`, the
constraint `f' ≥ f` for the new objective `f'`, and `#2`, `f ≥ f'`. Both must follow from the
core set alone: each is trivially true, a constraint of the core up to the order of terms, or
proved by a `proofgoal` block run on the core. So the two objectives agree on every solution of
the core (`Cslib.Logic.PL.VeriPB.objuCheck_sound`). The state carries the current objective,
which the rules after the update use. Values logged earlier are kept as numbers, as CakePB keeps
`bound` and `dbound`: a solution's value under a later objective could differ.

**Projected enumeration** (§5.8.3, §4.3). An input may name a *preserved set* `P` of
variables. `solx ρ` logs a solution `ρ` of the database that assigns every variable of `P`, and
adds to the core its *solution-excluding constraint*, which holds exactly at the assignments
whose projection to `P` differs from that of `ρ` (`Cslib.Logic.PL.VeriPB.exclusion`). As in
CakePB, `solx` needs no objective and no earlier unchecked deletion, and the witnesses of `red`
and of checked deletion must leave the variables of `P` alone (`Cslib.Logic.PL.VeriPB.presFree`,
CakePB's `check_pres`). `ENUMERATION_PARTIAL n` claims `n` distinct projections of solutions;
`ENUMERATION_COMPLETE n : q` claims exactly `n`, with the contradiction `q`. Both need a
preserved set, even for `n = 0`: VeriPB 3.0.2 and CakePB accept `ENUMERATION_* 0` without a
`preserved:` line, and this checker rejects it. A variable listed twice in the preserved set
counts once.

**Shrunk variables.** Beyond the 22 June 2026 documentation and CakePB (`438b8f8`), and
following VeriPB at revision `f50be284` (`shrunk_solution` and the `solx` rule of its
`docs/grammar.tex`, `excluding_constraint` and `num_excluded_solutions` in
`veripb-checker/src/rules/solution_logging.rs`), `solx ρ S`, written `solx x1 *x2;`, marks the
variables of `S` as shrunk. They must be preserved and left unassigned by `ρ` (VeriPB's
`SolutionShrunkVarNotPreserved` and `SolutionShrunkVarAssigned`), and `ρ` must assign the other
preserved variables (`Cslib.Logic.PL.VeriPB.unshrunk`). Since `solves` reads only the literals
of `ρ`, every value of the shrunk variables then gives a solution of the database. The step adds
the solution-excluding clause over the unshrunk preserved variables only, logs the subcube of
the projections that agree with `ρ` outside `S` (`Cslib.Logic.PL.VeriPB.cube`), and counts
`2 ^ k` for its `k` distinct shrunk variables (`Cslib.Logic.PL.VeriPB.cubeSize_cube`): a
variable shrunk twice counts once, as in VeriPB. If `S` covers the preserved set, the clause is
the contradiction `0 ≥ 1`. `ENUMERATION` compares its claim with the sum of the sizes of the
logged subcubes (`Cslib.Logic.PL.VeriPB.logCount`). `solx ρ` is the case `S = []`, of count `1`.
VeriPB also propagates the given literals before checking a solution; the kernel format, and so
this checker, does not.

**Changing the preserved set** (§5.10, §5.11.4). `preserved_add x : C` adds `x` to the current
preserved set `P` and `preserved_rm x : C` removes it (`Cslib.Logic.PL.VeriPB.presChangeCheck`,
CakePB's `check_change_pres`): the variables of `C` are in `P` and are not `x`, and the goals
`#1`, `x ⇒ C`, and `#2`, `x ⇐ C`, follow from the core set, each trivially or by a `proofgoal`
block, as the kernel format requires (§6.1). So `x ⇔ C` on every solution of the core set
(`Cslib.Logic.PL.VeriPB.presChangeCheck_sound`). `epreserved P` checks that the current preserved
set is `P`, as a set (`Cslib.Logic.PL.VeriPB.sameVars`). As CakePB's `update_pres`, adding a
variable already in `P` or removing one not in it leaves `P` as it is; VeriPB 3.0.2 rejects both
(`PreservedAddVariableAlreadyInSet`, `PreservedRemoveVariableNotInSet`). After a change, `solx`
is rejected, as §5.8.3 requires (CakePB accepts it), and the witnesses of `red`, `dom` and checked
deletion must leave the *current* preserved set alone, as in CakePB.

The conclusions keep their statements against the preserved set of the *input*: `ENUMERATION`
counts the projections of the input's solutions to the input's preserved set, which is what §4.3
claims about the input. An output section compares the input with an output formula preserving
the *final* set, and its guarantee is a bijection between the projections to the two sets
(CakePB's `sem_output`). The counting injections below carry the projections across each change:
`x ⇔ C` holds on the solutions of the core set, with `C` over variables of both sets, so the
projections to the old and to the new set determine each other
(`Cslib.Logic.PL.VeriPB.proj_eq_iff_of_presChangeCheck`). After a change, `solx` adds no
projection, so the logged projections, all taken before it, stay counted against the input's set,
and a final contradiction still shows every input projection logged. The order invariant follows
the current preserved set: a repair keeps `P`, hence `C`, hence `x` (`x ⇔ C` on the core set), as
CakePB's `sat_obj_po` follows `pres`.

**Orders** (§5.3). `def_order` defines an order `O⪯(u, v, a)` over its left variables `u`, right
variables `v` and auxiliary variables `a` (`Cslib.Logic.PL.VeriPB.Order`), by the constraints of a
*specification* `S⪯(u, v, a)` and of a *definition* `O⪯(u, v, a)`. It relates the value vectors
`x ⪯ y` when `∃ ρ, S⪯(x, y, ρ) ∧ O⪯(x, y, ρ)` (§5.4). An order without auxiliary variables has an
empty specification, and then `x ⪯ y` when `O⪯(x, y)` holds. The checks of `def_order`
(`Cslib.Logic.PL.VeriPB.Order.defCheck`), as in CakePB's `check_cstep`:
* the specification is derived from no premises by `red` steps whose witnesses set only
  auxiliary variables (CakePB's `check_spec`), so every assignment of `u` and `v` extends to one
  of `a` satisfying it (CakePB's `is_spec`);
* transitivity: from the premises `S⪯(u, v, a)`, `S⪯(v, w, b)`, `S⪯(u, w, c)`, `O⪯(u, v, a)`
  and `O⪯(v, w, b)`, numbered from `1`, for the fresh variables `w`, `b`, `c` of `fresh_right`,
  `fresh_aux_1` and `fresh_aux_2` (CakePB's `check_ws`), the goals of `O⪯(u, w, c)` are proved;
* reflexivity: from the premises `S⪯(u, u, a)`, the goals of `O⪯(u, u, a)` are proved, numbered
  after the transitivity proof, as in VeriPB and CakePB.

An accepted order is a specification and a preorder on vectors as long as `u`
(`Cslib.Logic.PL.VeriPB.Order.good_of_defCheck`). `load_order name z` applies it to the literals
`z`, of the same length and on no auxiliary variable (CakePB's `guard_ord_t`;
`Cslib.Logic.PL.VeriPB.LoadedOrder`), relating the assignments `α ⪯ β` when `z↾α ⪯ z↾β`; this is
a preorder (`Cslib.Logic.PL.VeriPB.LoadedOrder.isPreorder`), whose strict part is well founded
because it depends only on the finitely many values of `z`
(`Cslib.Logic.PL.VeriPB.LoadedOrder.wellFounded`). Loading an order moves every constraint to the
core set; `load_order;` unloads it. `eord_def` and `eord_loaded` (§5.11.3) check that a stored
order, or the loaded one and its literals, are as stated, and change nothing.

With an order loaded, `red C : ω` also has the order goals `O⪯(z↾ω, z, a)`, labelled `#2` …
`#N + 1` (§5.4.1), so that `α ∘ ω ⪯ α`; they are covered as `#1` is, or when `ω` leaves the
variables of `z` alone (§5.5.1, item 1c). Its subproof may enter the scope `scope leq`, which adds
the premises `S⪯(z↾ω, z, a)`; goals proved there count. If a scope is used or `ω` touches `z`,
the auxiliary variables must be *fresh* (CakePB's `check_fresh_aspo`,
`Cslib.Logic.PL.VeriPB.LoadedOrder.fresh`): they occur neither in the database, nor in `C`, nor
in the objective, nor in a value of `ω`. Then a solution `α` of the database violating `C` can be
given values of `a` satisfying `S⪯(z↾ω, z, a)`, as `S⪯` is a specification, without changing
anything else, and the goals hold there.

**Dominance** (§5.4.2). `dom C : ω` needs a loaded order whose auxiliary variables are fresh
(`Cslib.Logic.PL.VeriPB.domCheck`). From the database and `¬C`, it must derive `D|ω` only for the
constraints `D` of the core set, the order goals `O⪯(z↾ω, z, a)` (`#1` … `#N`), and the
objective goal (`#N + 2`), outside the scopes or in `scope leq`, which adds `S⪯(z↾ω, z, a)`; and a
`proofgoal #N + 1` block outside the scopes or in `scope geq`, which adds `S⪯(z, z↾ω, a)`, must
refute `O⪯(z, z↾ω, a)`. So `α ∘ ω` satisfies the core set and is strictly below `α`
(`Cslib.Logic.PL.VeriPB.domCheck_sound`). The constraint is derived, or core in
strengthening-to-core mode.

**Scopes** (§5.5). The constraints of a scope are dropped after it; only the numbering advances.
Each refuted `proofgoal` block is tagged with its scope, and a goal counts only when proved
outside the scopes or in a scope where it may be proved, as CakePB's `extract_scoped_pids`: for
`red`, `scope leq`; for `dom`, `scope geq` for goal `#N + 1` and `scope leq` for the others.
Scopes do not nest, and each may be entered more than once, as in VeriPB 3.0.2 and
CakePB. A goal proved in a scope where it does not count is not rejected but left to the other
coverage rules, as in CakePB; VeriPB 3.0.2 rejects it.

**Core and derived constraints** (§3.4). The database is split into a *core set* and a *derived
set* (`Cslib.Logic.PL.VeriPB.State`). The input constraints start in the core. Implicational
steps and `red` add derived constraints. `soli` adds its improving constraint to the core, and
`core id` moves constraints there; promoting a core constraint again is a no-op (§5.1, as
CakePB's `do_transfer`). Deletion is typed (§5.7.1):
* `deld` deletes derived constraints only.
* `delc` deletes core constraints without a check. Such an *unchecked deletion* clears the flag
  `chk`.
* The checked deletion `delc id : ω` must show that the deleted constraint `C` is redundant with
  respect to the remaining core set alone. It is the redundance check
  (`Cslib.Logic.PL.VeriPB.redCheckOn`) with premises and goals taken from the core without `C`,
  as in CakePB (`CheckedDelete` in `check_cstep`). It does not check that `C` is the only core
  constraint with its number: the core invariant guarantees it.

In *strengthening-to-core mode* (§5.6), switched on by `strengthening_to_core on`, which moves
every constraint to the core, `red` adds core constraints, and its goals cover only the core set
and not the derived set. In this mode a checked deletion is a proof by contradiction: it takes no
witness and its subproof must end in a contradiction `qed : n`, as CakePB requires
(`check_tcb_idopt`); VeriPB 3.0.2 also accepts a subproof without it. An unchecked core deletion
needs an empty derived set (§5.7.4). The untyped deletion `del id` of the augmented format
(`Cslib.Logic.PL.VeriPB.Step.del`, §5.7.2) is unchecked when it deletes a core constraint, and this
checker rejects such a deletion in strengthening-to-core mode.

While an order is loaded (§5.7.4), as in strengthening-to-core mode, an unchecked deletion of core
constraints needs an empty derived set, and `del id` of a core constraint is rejected. A checked
deletion gets the order goals; as in VeriPB and CakePB, it may still take a witness, which
§5.7.4 forbids. Unloading with no order loaded (`load_order;`) is accepted, as VeriPB accepts it
and as §5.3 describes unloading as loading the empty order; CakePB rejects it (its
`UnloadOrder` needs a loaded order). A checked deletion that must check freshness checks it on its
premises, the remaining core set, and so accepts an auxiliary variable in a derived constraint, as
VeriPB does; CakePB's `check_fresh_aspo` scans the whole database and rejects it. This is sound,
since derived constraints are not premises of a checked deletion.

**Solutions and conclusions.** The checker keeps a bound and a logged solution, as CakePB keeps
`dbound` and `bound` (`update_dbound`, `update_bound` and `check_hconcl` in
`npbc_checkScript.sml`).
* The bound `dbound` is the least value of a logged solution or of an `obji` step. The lower
  bounds are checked against it. As `obji` asserts its value without a solution, `dbound` need
  not be the value of any solution.
* The bound `bound` certifies `SAT` and finite upper bounds. It is the least value of a solution
  logged while `chk` held, as in VeriPB and CakePB, at its value under the objective of that time,
  or of one that solves the input formula, which this checker tests when the solution is logged,
  at its value under the input objective (`Cslib.Logic.PL.VeriPB.State.log`). Any other logged
  solution leaves `bound` unchanged.

The conclusions (§4.3; `Cslib.Logic.PL.VeriPB.Conclusion`):
* `UNSAT : q` needs a contradiction `q`, no logged solution and no `obji` step.
* `SAT` needs `bound` set. `SAT : ρ` instead needs the stated assignment `ρ` to solve the input
  formula, whatever was logged.
* `BOUNDS lb : q ub` needs an objective. The lower bound `lb` must be at most `dbound`, and `q`
  must be a contradiction or weakly syntactically imply `f ≥ lb` for the final objective `f`;
  `lb = INF` is checked as `UNSAT`. The upper bound `ub`, unless `INF`, must be `bound`; with an
  assignment `BOUNDS lb : q ub : ρ`, `ρ` must instead solve the input formula, assign every
  objective variable and have value `ub` under the input objective, as in VeriPB. As in VeriPB,
  an assignment after an infinite upper bound is not checked.
* `NONE` claims nothing; the proof is still checked step by step.

§4.3 gives `BOUNDS` for optimization problems; accepting `UNSAT` and `SAT` under an objective as
well is an extension of this checker.

**The invariants.** Each step keeps the invariants below (`Cslib.Logic.PL.VeriPB.stepTop_inv`,
`Cslib.Logic.PL.VeriPB.stepTop_ordInv`, `Cslib.Logic.PL.VeriPB.stepTop_injInv`), as CakePB's
`check_csteps_correct` does (CakeML commit `14856fcf`); they hold after every run
(`Cslib.Logic.PL.VeriPB.invariants_of_runTop`).
* *The core invariant* (`Cslib.Logic.PL.VeriPB.Inv`). The core set lies in the database. In
  strengthening-to-core mode, the core set implies the database, which justifies the smaller
  goal set of `red` there; this is `valid_conf` of CakePB. While `chk` holds, every solution of
  the core set gives a solution of the input formula with no larger objective value, so `bound`
  is at least the input value of some input solution. The numbers of the database are distinct
  and below the next number, as CakePB's `id_ok` (`Cslib.Logic.PL.VeriPB.IdOk`): every step
  numbers its new constraints, and those of its subproofs, from the next number on. So two core
  constraints with the same number are the same.
* *The counting injections* (`Cslib.Logic.PL.VeriPB.InjInv`), CakePB's `bimp_pres_obj` with the
  logged projections of its `bimp_pres`. For each bound `v` on the objective, there are
  injections between the projections of the solutions of value at most `v`:
  * forward, below `dbound` or without an objective, from the projections to the input's preserved
    set of the input's solutions into those to the current preserved set of the database's
    solutions, together with the logged projections;
  * backward, from the projections to the current preserved set of the core set's solutions,
    while `chk` holds, together with the logged projections, into those of the input's
    solutions.

  The logged projections are counted by their indices: those of each logged subcube take the
  next `2 ^ k` of them. While the preserved set is unchanged both
  injections are the identity on projections of solutions. They rest on what one step does to
  one solution:
  * forward (`Cslib.Logic.PL.VeriPB.stepTop_fwd`): an implicational step keeps every solution of
    the database, a deletion enlarges the set of solutions, and a `red` step repairs a solution
    without raising the objective or moving a preserved variable (in strengthening-to-core mode,
    the repaired solution satisfies the core, hence the database); `soli ρ` and `obji v` cut off
    only solutions of objective at least the new `dbound`, and `solx` only those of the subcube
    it logs;
  * backward (`Cslib.Logic.PL.VeriPB.stepTop_back`): adding core constraints only shrinks the
    solutions of the core, a checked deletion of `C` repairs a solution of the remaining core into
    one of the whole core without raising the objective, with a witness that leaves the preserved
    set alone, and `obju` keeps the objective's values on the core;
  * a change of the preserved set composes both injections with the bijection between the old and
    the new projections.

  Their existence halves are the lower-bound invariant (`Cslib.Logic.PL.VeriPB.Reaches`,
  CakePB's `bimp_obj`; `Cslib.Logic.PL.VeriPB.InjInv.reaches`): some solution of the database has
  objective at most the value of a solution of the input, or `dbound` is at most it, which gives
  the lower bounds. Their counting halves give the count of `ENUMERATION`
  (`Cslib.Logic.PL.VeriPB.projections`): the backward injection maps the logged projections into
  the input's projected solutions, and once the database has no solution the forward injection
  maps those into the logged ones. The output sections
  (`CslibFrontier.Logics.Propositional.PseudoBoolean.Output`) rest on them. The backward injection
  holds for every `v`, not only below `bound` as in CakePB.
* *The order invariant* (`Cslib.Logic.PL.VeriPB.OrdInv`, `Cslib.Logic.PL.VeriPB.stepTop_ordInv`):
  every defined order is good, and while an order is loaded every solution of the core set gives
  a solution of the database below it in the order, of no larger objective value and with the same
  projection (`Cslib.Logic.PL.VeriPB.SatObjPo`, CakePB's `sat_obj_po` in `valid_conf`). Loading an
  order makes the core set the database, where it holds by reflexivity; each later step keeps it,
  `red` by transitivity. It is what `dom`, whose goals cover only the core set, needs: a solution
  of the database violating `C` is mapped by `ω` to a solution of the core set strictly below it,
  and so, by the invariant, to a solution of the database below it, and so on. As the strict part
  of the order is well founded, this ends at a solution of the database and `C`, below the first
  in the order and the objective, with the same projection
  (`Cslib.Logic.PL.VeriPB.SatObjPo.dom`, CakePB's `dominance_conf_valid`). This keeps the forward
  injection through `dom`.

**Monotonicity** (`Cslib.Logic.PL.VeriPB.Mono`, `Cslib.Logic.PL.VeriPB.stepTop_mono`,
`Cslib.Logic.PL.VeriPB.runTop_mono`), as CakePB's `check_csteps_correct` states it: the numbering
only advances, `dbound` and `bound` only decrease, `chk` is never restored, and the logged
projections only grow and, without `chk`, are frozen. Without `chk`, CakePB also freezes `bound`;
here it can still fall to the input value of a logged solution that solves the input formula.

The soundness theorems follow CakePB's semantics of conclusions (`sem_concl`, `npbcScript.sml`).
In particular a finite upper bound `ub` certifies a solution of value at most `ub`.

**Scope.** Neither deletion by specification and levels (§5.7.2) is supported, nor `UNSAT`
without a constraint ID (the kernel format requires one). Matching VeriPB, `red` and `dom` steps
are not cutting-planes steps, and the translation of
`Cslib.Logic.PL.VeriPB.exists_isProof_contra_of_check` covers only proofs without them.

## Main definitions

* `Cslib.Logic.PL.VeriPB.Witness`, `Cslib.Logic.PL.VeriPB.Witness.substC`: witnesses and
  substitution.
* `Cslib.Logic.PL.VeriPB.Objective`, `Cslib.Logic.PL.VeriPB.objGoal`: objectives and the
  objective goal of `red`.
* `Cslib.Logic.PL.VeriPB.TopStep`, `Cslib.Logic.PL.VeriPB.Conclusion`,
  `Cslib.Logic.PL.VeriPB.RedProof`, `Cslib.Logic.PL.VeriPB.checkRed`: proofs with `red`,
  solution-logging, core and deletion steps, their conclusions, and their checker.
* `Cslib.Logic.PL.VeriPB.State`, `Cslib.Logic.PL.VeriPB.stepTop`: the checker state, with its
  core set, and one top-level step.
* `Cslib.Logic.PL.VeriPB.Order`, `Cslib.Logic.PL.VeriPB.Order.defCheck`,
  `Cslib.Logic.PL.VeriPB.LoadedOrder`: orders, the check of `def_order`, and loaded orders.
* `Cslib.Logic.PL.VeriPB.domCheck`: the check of `dom`.
* `Cslib.Logic.PL.VeriPB.Objective.add`, `Cslib.Logic.PL.VeriPB.objuCheck`: the sum of
  objectives and the check of an objective update `obju`.
* `Cslib.Logic.PL.VeriPB.proj`, `Cslib.Logic.PL.VeriPB.exclusion`,
  `Cslib.Logic.PL.VeriPB.presFree`, `Cslib.Logic.PL.VeriPB.projections`: projections to the
  preserved set, the solution-excluding constraint of `solx`, witnesses that leave the preserved
  set alone, and the projected solutions that `ENUMERATION` counts.
* `Cslib.Logic.PL.VeriPB.sameVars`: two lists name the same set of variables (`epreserved` and
  `EQUIENUMERABLE`).
* `Cslib.Logic.PL.VeriPB.presChangeCheck`: the check of `preserved_add` and `preserved_rm`.
* `Cslib.Logic.PL.VeriPB.solsLE`, `Cslib.Logic.PL.VeriPB.InjInv`: the solutions of value at most
  a bound, and the counting injections between their projections.

## Main results

* `Cslib.Logic.PL.VeriPB.Witness.holds_substC`: `σ ⊨ D|ω` iff `σ ∘ ω ⊨ D`.
* `Cslib.Logic.PL.VeriPB.redCheck_sound`, `Cslib.Logic.PL.VeriPB.redCheckOn_sound`: a checked
  `red` step repairs a solution of the database without raising the objective.
* `Cslib.Logic.PL.VeriPB.Order.good_of_defCheck`, `Cslib.Logic.PL.VeriPB.LoadedOrder.isPreorder`,
  `Cslib.Logic.PL.VeriPB.LoadedOrder.wellFounded`: an accepted order is a specification and a
  preorder with a well founded strict part.
* `Cslib.Logic.PL.VeriPB.domCheck_sound`, `Cslib.Logic.PL.VeriPB.SatObjPo.dom`: soundness of
  `dom`; `Cslib.Logic.PL.VeriPB.stepTop_ordInv`: the order invariant.
* `Cslib.Logic.PL.VeriPB.objuCheck_sound`: a checked objective update keeps the objective's
  values on the solutions of the core set; `Cslib.Logic.PL.VeriPB.Objective.eval_add`: the value
  of a sum of objectives.
* `Cslib.Logic.PL.VeriPB.stepTop_inv`: the core invariant;
  `Cslib.Logic.PL.VeriPB.stepTop_fwd`, `Cslib.Logic.PL.VeriPB.stepTop_back`: what one step does to
  one solution; `Cslib.Logic.PL.VeriPB.stepTop_injInv`: the counting injections;
  `Cslib.Logic.PL.VeriPB.invariants_of_runTop`: all invariants after a run.
* `Cslib.Logic.PL.VeriPB.stepTop_mono`, `Cslib.Logic.PL.VeriPB.runTop_mono`: the monotonicity
  facts of a step and of a run.
* `Cslib.Logic.PL.VeriPB.not_satisfiable_of_checkRed`,
  `Cslib.Logic.PL.VeriPB.not_satisfiable_cnf_of_checkRed`: soundness for `UNSAT`.
* `Cslib.Logic.PL.VeriPB.exists_satisfies_of_checkRed`: soundness for `SAT`.
* `Cslib.Logic.PL.VeriPB.le_eval_of_checkRed`,
  `Cslib.Logic.PL.VeriPB.not_satisfiable_of_checkRed_bounds`,
  `Cslib.Logic.PL.VeriPB.exists_eval_le_of_checkRed`: soundness for `BOUNDS`, its lower bound,
  infinite lower bound and upper bound.
* `Cslib.Logic.PL.VeriPB.holds_exclusion`: the solution-excluding constraint holds exactly off the
  logged projection.
* `Cslib.Logic.PL.VeriPB.holds_of_solves_of_eval`: every extension of a logged solution, whatever
  the values of its unassigned (in particular its shrunk) variables, is a solution.
* `Cslib.Logic.PL.VeriPB.cubeSize_cube`, `Cslib.Logic.PL.VeriPB.logCount_runTop`: a `solx` with
  `k` distinct shrunk variables counts `2 ^ k`, and the count of a run is the sum over its steps.
* `Cslib.Logic.PL.VeriPB.presChangeCheck_sound`: a checked change of the preserved set gives
  `x ⇔ C` on the core set.
* `Cslib.Logic.PL.VeriPB.proj_eq_iff_of_presChangeCheck`: after a checked change of the
  preserved set, the projections of the core set's solutions to the old and to the new set
  determine each other.
* `Cslib.Logic.PL.VeriPB.isSome_of_checkRed_enum`,
  `Cslib.Logic.PL.VeriPB.le_encard_of_checkRed_enum`,
  `Cslib.Logic.PL.VeriPB.encard_eq_of_checkRed_enumComplete`: soundness for `ENUMERATION`.
* `Cslib.Logic.PL.VeriPB.checkRed_map_step`: without `red` and solutions, the checker of
  `Cslib.Logic.PL.VeriPB.check`.

## References

* [B. Bogaerts, S. Gocht, C. McCreesh, J. Nordström, *Certified Dominance and Symmetry Breaking for
  Combinatorial Optimisation*][BogaertsGochtMcCreeshNordstrom2023]
-/

public section

namespace Cslib.Logic.PL

open PBConstr

namespace VeriPB

/-! ### Soundness of the conclusions -/

variable {pres : Option (List ℕ)}

/-- The final state of an accepted proof meets the core invariant and the counting injections. -/
private theorem checkRed_eq_true {F : List PBConstr} {obj : Option Objective} {P : RedProof}
    (h : checkRed F obj P pres = true) :
    ∃ s, checkConclusion F obj s P.conclusion = true ∧ Inv F obj s ∧ InjInv F obj pres s := by
  unfold checkRed at h
  split at h <;> first | exact ⟨_, h, invariants_of_runTop ‹_›⟩ | cases h

private theorem not_reaches_of_contra {w : ℤ} {s : State} {q : ℕ}
    (hd : s.dbound = none) (hq : namesContra s.db q = true) : ¬ Reaches w s := fun hr => by
  rcases reaches_iff.1 hr with ⟨_, hτ, -⟩ | ⟨_, hd', -⟩
  · simp [hτ.not_namesContra] at hq
  · simp [hd] at hd'

/-- **Soundness for `UNSAT`**: a formula with a checked proof of `UNSAT` has no solution. -/
theorem not_satisfiable_of_checkRed {F : List PBConstr} {obj : Option Objective} {P : RedProof}
    {q : ℕ} (h : checkRed F obj P pres = true) (hc : P.conclusion = .unsat q) (σ : ℕ → Bool) :
    ¬ ∀ c ∈ F, c.Holds σ := fun hF => by
  obtain ⟨_, hconc, -, he⟩ := checkRed_eq_true h
  simp only [hc, checkConclusion, Bool.and_eq_true, Option.isNone_iff_eq_none] at hconc
  exact not_reaches_of_contra hconc.1 hconc.2 (he.reaches hF)

/-- **Soundness for CNF**: a CNF whose clauses, as pseudo-Boolean constraints, have a checked
proof of `UNSAT` is unsatisfiable. -/
theorem not_satisfiable_cnf_of_checkRed {φ : CNF ℕ} {obj : Option Objective} {P : RedProof}
    {q : ℕ} (h : checkRed (φ.map Clause.toPB) obj P pres = true) (hc : P.conclusion = .unsat q) :
    ¬ φ.Satisfiable := fun ⟨σ, hσ⟩ =>
  not_satisfiable_of_checkRed h hc σ (List.forall_mem_map.2 fun cl hcl =>
    (Clause.holds_toPB_iff σ cl).2 ((CNF.eval_eq_true_iff σ φ).1 hσ cl hcl))

/-- **Soundness for `SAT : ρ`**: the stated assignment is a solution of the formula. -/
theorem holds_of_checkRed_sat {F : List PBConstr} {obj : Option Objective} {P : RedProof}
    {ρ : List (Literal ℕ)} (h : checkRed F obj P pres = true) (hc : P.conclusion = .sat (some ρ)) :
    ∀ c ∈ F, c.Holds (assignOf ρ) :=
  let ⟨_, hconc, _, _⟩ := checkRed_eq_true h
  holds_of_solves_normalize (show checkConclusion F obj _ (.sat (some ρ)) = true from hc ▸ hconc)

/-- **Soundness for `SAT`**: a formula with a checked proof of `SAT`, with or without an
assignment, has a solution. -/
theorem exists_satisfies_of_checkRed {F : List PBConstr} {obj : Option Objective}
    {P : RedProof} {asg : Option (List (Literal ℕ))} (h : checkRed F obj P pres = true)
    (hc : P.conclusion = .sat asg) : ∃ σ, ∀ c ∈ F, c.Holds σ := by
  rcases asg with _ | ρ
  · obtain ⟨_, hconc, hinv, -⟩ := checkRed_eq_true h
    obtain ⟨_, hρ⟩ := Option.isSome_iff_exists.1 (hc ▸ hconc)
    obtain ⟨σ, hσ, -⟩ := hinv.wit _ hρ
    exact ⟨σ, hσ⟩
  · exact ⟨_, holds_of_checkRed_sat h hc⟩

/-- An accepted `BOUNDS` conclusion has a final objective, and `boundsOk` holds for it. -/
private theorem boundsOk_of_checkConclusion {F : List PBConstr} {f : Objective} {s : State}
    {lb : Option ℤ} {q : ℕ} {ub : Option ℤ} {asg : Option (List (Literal ℕ))}
    (h : checkConclusion F (some f) s (.bounds lb q ub asg) = true) :
    ∃ f', s.obj = some f' ∧ boundsOk F f f' s lb q ub asg = true := by
  rcases hs : s.obj with _ | f'
  · simp [checkConclusion, hs] at h
  · exact ⟨f', rfl, by simpa [checkConclusion, hs] using h⟩

/-- **Soundness for the lower bound of `BOUNDS`**: if the checker accepts
`conclusion BOUNDS lb : q ub` with a finite `lb` for the formula `F` and the objective `f`, then
every solution of `F` has objective at least `lb`. -/
theorem le_eval_of_checkRed {F : List PBConstr} {f : Objective} {P : RedProof} {lb : ℤ}
    {q : ℕ} {ub : Option ℤ} {asg : Option (List (Literal ℕ))}
    (h : checkRed F (some f) P pres = true)
    (hc : P.conclusion = .bounds (some lb) q ub asg) (σ : ℕ → Bool) (hσ : ∀ c ∈ F, c.Holds σ) :
    lb ≤ f.eval σ := by
  obtain ⟨_, hconc, -, he⟩ := checkRed_eq_true h
  obtain ⟨f', hf', hconc⟩ := boundsOk_of_checkConclusion (hc ▸ hconc)
  simp only [boundsOk, Bool.and_eq_true, Option.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Option.any_eq_true] at hconc
  rcases reaches_iff.1 (he.reaches hσ) with ⟨τ, hτ, hw⟩ | ⟨ρ, hρ, hw⟩
  · rcases hconc.1.2 with hq | ⟨D, hD, himp⟩
    · simp [hτ.not_namesContra] at hq
    · exact ((Objective.holds_atLeast τ f' lb).1
        (Holds.of_weakImplies (hτ.lookup hD) himp)).trans (by simpa [hf', objValue] using hw)
  · exact (hconc.1.1 ρ hρ).trans hw

/-- **Soundness for an infinite lower bound**: if the checker accepts
`conclusion BOUNDS INF : q ub` for the formula `F` and the objective `f`, then `F` has no
solution. -/
theorem not_satisfiable_of_checkRed_bounds {F : List PBConstr} {f : Objective} {P : RedProof}
    {q : ℕ} {ub : Option ℤ} {asg : Option (List (Literal ℕ))}
    (h : checkRed F (some f) P pres = true)
    (hc : P.conclusion = .bounds none q ub asg) (σ : ℕ → Bool) :
    ¬ ∀ c ∈ F, c.Holds σ := fun hF => by
  obtain ⟨_, hconc, -, he⟩ := checkRed_eq_true h
  obtain ⟨_, -, hconc⟩ := boundsOk_of_checkConclusion (hc ▸ hconc)
  simp only [boundsOk, Bool.and_eq_true, Option.isNone_iff_eq_none] at hconc
  exact not_reaches_of_contra hconc.1.1 hconc.1.2 (he.reaches hF)

/-- **Soundness for `BOUNDS lb : q ub : ρ`**: the stated assignment is a solution of the formula
with objective value exactly `ub`. -/
theorem holds_of_checkRed_bounds {F : List PBConstr} {f : Objective} {P : RedProof}
    {lb : Option ℤ} {q : ℕ} {ub : ℤ} {ρ : List (Literal ℕ)} (h : checkRed F (some f) P pres = true)
    (hc : P.conclusion = .bounds lb q (some ub) (some ρ)) :
    (∀ c ∈ F, c.Holds (assignOf ρ)) ∧ f.eval (assignOf ρ) = ub := by
  obtain ⟨_, hconc, -, -⟩ := checkRed_eq_true h
  obtain ⟨_, -, hconc⟩ := boundsOk_of_checkConclusion (hc ▸ hconc)
  simp only [boundsOk, Bool.and_eq_true, beq_iff_eq] at hconc
  exact ⟨holds_of_solves_normalize hconc.2.1.1, hconc.2.2⟩

/-- **Soundness for the upper bound of `BOUNDS`**: if the checker accepts
`conclusion BOUNDS lb : q ub` with a finite `ub` for the formula `F` and the objective `f`, then
some solution of `F` has objective at most `ub`. With the lower bound
(`Cslib.Logic.PL.VeriPB.le_eval_of_checkRed`), the optimum lies in `[lb, ub]`. -/
theorem exists_eval_le_of_checkRed {F : List PBConstr} {f : Objective} {P : RedProof}
    {lb : Option ℤ} {q : ℕ} {ub : ℤ} {asg : Option (List (Literal ℕ))}
    (h : checkRed F (some f) P pres = true) (hc : P.conclusion = .bounds lb q (some ub) asg) :
    ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ f.eval σ ≤ ub := by
  rcases asg with _ | ρ
  · obtain ⟨_, hconc, hinv, -⟩ := checkRed_eq_true h
    obtain ⟨_, -, hconc⟩ := boundsOk_of_checkConclusion (hc ▸ hconc)
    simp only [boundsOk, Bool.and_eq_true, beq_iff_eq] at hconc
    simpa only [objValue] using hinv.wit ub hconc.2
  · obtain ⟨hσ, hval⟩ := holds_of_checkRed_bounds h hc
    exact ⟨_, hσ, hval.le⟩

/-! ### Soundness of `ENUMERATION` -/

/-- The projections to `P` of the solutions of `F`: the solutions counted by a projected
enumeration (§4.3). -/
def projections (F : List PBConstr) (P : List ℕ) : Set (List Bool) :=
  {l | ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ proj P σ = l}

theorem projections_def (F : List PBConstr) (P : List ℕ) :
    projections F P = {l | ∃ σ, (∀ c ∈ F, c.Holds σ) ∧ proj P σ = l} := by rfl

private theorem enumConclusion_spec {F : List PBConstr} {obj : Option Objective} {s : State}
    {c : Conclusion} {n : ℕ} (hconc : checkConclusion F obj s c = true)
    (hc : c = .enumPartial n ∨ ∃ q, c = .enumComplete n q) :
    obj = none ∧ s.pres.isSome = true ∧ logCount s.logged = n := by
  rcases hc with rfl | ⟨_, rfl⟩ <;>
    simp only [checkConclusion, Bool.and_eq_true, beq_iff_eq,
      Option.isNone_iff_eq_none] at hconc <;>
    tauto

/-- An accepted `ENUMERATION` conclusion needs a preserved set. -/
theorem isSome_of_checkRed_enum {F : List PBConstr} {obj : Option Objective} {P : RedProof}
    {n : ℕ} (h : checkRed F obj P pres = true)
    (hc : P.conclusion = .enumPartial n ∨ ∃ q, P.conclusion = .enumComplete n q) :
    pres.isSome :=
  let ⟨_, hconc, _, he⟩ := checkRed_eq_true h
  he.pres_some ▸ (enumConclusion_spec hconc hc).2.1

/-- Without an objective, the solutions of value at most `0` are all the solutions. -/
private theorem image_solsLE_none (F : List PBConstr) (P : List ℕ) :
    proj P '' solsLE F none 0 = projections F P := by
  ext l
  simp [solsLE_def, projections, objValue]

/-- **Soundness of the enumeration count**: if the checker accepts
`conclusion ENUMERATION_PARTIAL n` or `conclusion ENUMERATION_COMPLETE n : q` for the formula
`F` with the preserved set `Pres`, then `F` has at least `n` solutions with distinct projections
to `Pres`: the backward injection maps the `n` logged indices injectively into them. The count
`n` is that of the log (`Cslib.Logic.PL.VeriPB.logCount_runTop`): `2 ^ k` for each `solx` with
`k` distinct shrunk variables, and `1` for each `solx` without. -/
theorem le_encard_of_checkRed_enum {F : List PBConstr} {obj : Option Objective} {P : RedProof}
    {Pres : List ℕ} {n : ℕ} (h : checkRed F obj P (some Pres) = true)
    (hc : P.conclusion = .enumPartial n ∨ ∃ q, P.conclusion = .enumComplete n q) :
    (n : ℕ∞) ≤ (projections F Pres).encard := by
  obtain ⟨s, hconc, -, he⟩ := checkRed_eq_true h
  obtain ⟨rfl, -, hlen⟩ := enumConclusion_spec hconc hc
  obtain ⟨_, hinj, hmaps, -⟩ := he.bwd 0
  have hsub : Sum.inr '' {k | k < logCount s.logged} ⊆ s.bwdSource 0 := fun _ ⟨k, hk, h⟩ =>
    h ▸ (State.bwdSource_def s 0).symm ▸ .inr ⟨k, ⟨hk, le_rfl⟩, rfl⟩
  rw [← hlen, ← Set.Nat.encard_range, ← Sum.inr_injective.injOn.encard_image, ← image_solsLE_none]
  exact Set.encard_le_encard_of_injOn (hmaps.mono_left hsub) (hinj.mono hsub)

/-- **Soundness of a complete enumeration**: if the checker accepts
`conclusion ENUMERATION_COMPLETE n : q` for the formula `F` with the preserved set `Pres`, then
the solutions of `F` have exactly `n` distinct projections to `Pres`: the database has no
solution, so the forward injection maps them injectively into the `n` logged indices, `2 ^ k`
for each `solx` with `k` distinct shrunk variables (`Cslib.Logic.PL.VeriPB.logCount_runTop`). -/
theorem encard_eq_of_checkRed_enumComplete {F : List PBConstr} {obj : Option Objective}
    {P : RedProof} {Pres : List ℕ} {n q : ℕ} (h : checkRed F obj P (some Pres) = true)
    (hc : P.conclusion = .enumComplete n q) : (projections F Pres).encard = n := by
  refine le_antisymm ?_ (le_encard_of_checkRed_enum h (.inr ⟨q, hc⟩))
  obtain ⟨s, hconc, -, he⟩ := checkRed_eq_true h
  simp only [hc, checkConclusion, Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hconc
  obtain ⟨⟨⟨rfl, -⟩, hlen⟩, hq⟩ := hconc
  obtain ⟨_, hinj, hmaps, -⟩ := he.fwd 0 (.inr rfl)
  have hsub : s.fwdTarget 0 ⊆ Sum.inr '' {k | k < logCount s.logged} := fun _ hx => by
    rcases State.fwdTarget_def s 0 ▸ hx with ⟨_, ⟨_, ⟨hτ, -⟩, -⟩, -⟩ | ⟨k, ⟨hk, -⟩, rfl⟩
    · simp [hτ.not_namesContra] at hq
    · exact ⟨k, hk, rfl⟩
  rw [← image_solsLE_none]
  exact (Set.encard_le_encard_of_injOn (hmaps.mono_right hsub) hinj).trans_eq
    (by rw [Sum.inr_injective.injOn.encard_image, Set.Nat.encard_range, hlen])

/-! ### Proofs without redundance and solutions -/

theorem runTop_map_step (F : List PBConstr) (obj : Option Objective) (s : State)
    (hs : s.tcb = false) (ho : s.order = none) (ss : List Step) :
    (runTop F obj s (ss.map .step)).map (fun s' => (s'.db, s'.dbound)) =
      (runSteps s.db s.next ss).map fun p => (p.1, s.dbound) := by
  induction ss generalizing s with
  | nil => rfl
  | cons st ss ih =>
    simp only [List.map_cons, runTop, runSteps, stepTop]
    rcases runStep s.db s.next st with _ | ⟨db', n'⟩
    · rfl
    · simpa [hs, ho] using ih _ rfl rfl

/-- On proofs of `UNSAT` without `red` and solutions, the checker is the checker of
implicational steps. -/
theorem checkRed_map_step (F : List PBConstr) (obj : Option Objective) (P : Proof) :
    checkRed F obj ⟨P.steps.map .step, .unsat P.conclusion⟩ = check F P := by
  have hmap := runTop_map_step F obj (State.init F obj none) rfl rfl P.steps
  unfold checkRed check
  rcases h1 : runTop F obj (State.init F obj none) (P.steps.map .step) with _ | s <;>
    rcases h2 : runSteps (initDb F) (F.length + 1) P.steps with _ | ⟨db, n⟩ <;>
    simp_all [State.init, checkConclusion]

end VeriPB

end Cslib.Logic.PL

end
