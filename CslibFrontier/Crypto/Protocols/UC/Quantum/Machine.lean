/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Device
public import CslibFrontier.Crypto.Protocols.UC.Machine
public import CslibFrontier.Languages.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.QueryCount.Scale

/-!
# Quantum machines

A quantum machine `QMachine O LI I LE E` is a `Machine I E` with a private register of wires `O`
and ports that lend wires. A call of the export `q` lends `LE q` wires of the caller; the activation
acts on its own wires and the lent ones (`O ⊕ LE q`), and its call of the import `i` lends `LI i` of
them. A classical port lends `Empty`. A lifted classical machine (`QMachine.ofMachine`) has
`O = Empty`, its imports lend nothing, and it ignores the wires it is lent.

A quantum machine placed below a caller with wires `WC` is an ordinary cslib `Machine`
(`QMachine.host`): the caller's device calls pass through, and a call lending `e` runs the
activation with its own wires on the right of the caller's and its lent wires at `e`. So `link`,
`runFrom` and `runWith` are the classical ones. Sequential composition `QMachine.comp` is
`Machine.comp` of the hosted machines, with the wires put back in the local order; the registers
add. The only quantum-specific step is closing the device (`QMachine.run`): the register of the
caller and the machine is placed in a finite register (`Wires`), the machine's wires start in
`|0⟩`, and the program runs against the device handler.

## Main definitions

* `QMachine`: an interactive machine with a private register and ports that lend wires.
* `wireMap`, `resolve`: renaming wires, and placing an activation's wires below a caller.
* `QMachine.host`, `QMachine.comp`, `QMachine.ofMachine`, `QMachine.IsBounded`.
* `liftC`: a classical call, lending no wires.
* `Wires`, `closedHandler`, `QMachine.run`: closing the device.
* `compWires`, `outerWires`, `innerWires`, `QMachine.below`: the wires of an activation in a
  composition, and the inner machine as one activation of the outer machine sees it.

## Main results

* `QMachine.host_runFrom_wireMap`, `QMachine.host_link_wireMap`: `host` is natural in the caller's
  wires.
* `QMachine.host_comp_handle`, `QMachine.host_comp_link`: hosting a composition is composing the
  hosts, up to the order of the wires.
* `QMachine.comp_handle_run_below`, `QMachine.host_comp_handle_inr`: one activation of a
  composition, hosted or not, is the outer activation run against the inner machine below it.
* `QMachine.run_eq_bind`, `QMachine.run_of_init_pure`, `QMachine.run_of_init_map`: running against a
  closed machine, from its initial state.
* `QMachine.ofMachine_host_runFrom`, `QMachine.ofMachine_host_link`: a hosted classical machine
  answers classical calls as the machine does.
* `QMachine.run_wires_irrel`: the placement `Wires O` of a machine's register does not change what
  runs against it.
* `QMachine.host_link_comp`, `QMachine.run_comp`: linking against and running against a
  composition, as `Machine.link_comp` and `Machine.run_comp`.
* `QMachine.run_comp_assoc`: composition is associative when run.
* `QMachine.IsBounded.host`, `QMachine.isQueryBounded_host_runFrom`,
  `QMachine.isQueryBounded_host_link`, `QMachine.IsBounded.comp`: budgets of the hosted machine and
  of compositions, as those of `CslibFrontier.Crypto.Protocols.UC.Linking`.
* `QMachine.isBounded_ofMachine`: a classical machine has its classical budgets.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

/-! ### The machine -/

/-- A quantum machine: `Machine` with a private register of wires `O` and ports that lend wires.
A call of the export `q` lends `LE q` wires of the caller; the activation acts on the device of its
own and the lent wires, `O ⊕ LE q`, and its call of the import `i` lends `LI i` of them. A
classical port lends `Empty`, and a classical machine has `O = Empty` (`QMachine.ofMachine`). The
register starts in `|0⟩` (`QMachine.run`). -/
structure QMachine (O : Type) {ιI ιE : Type} (LI : ιI → Type) (I : ιI → Type)
    (LE : ιE → Type) (E : ιE → Type) : Type 1 where
  /-- The private classical state. -/
  State : Type
  /-- The initial state sampler. -/
  init : ProbComp State
  /-- The activation answering `q`, over the device of `O ⊕ LE q` and the imports. -/
  handle : (q : ιE) → StateT State (ProbOracleComp (QPorts (O ⊕ LE q) LI I)) (E q)

variable {O OA OP : Type} {ιI ιJ ιE : Type} {LI : ιI → Type} {I : ιI → Type}
  {LJ : ιJ → Type} {J : ιJ → Type} {LE : ιE → Type} {E : ιE → Type} {α : Type}

/-- Rename the wires of every device operation and of every lent set. -/
@[expose] def wireMap {ι : Type} {L Q : ι → Type} {V V' : Type} (f : V ↪ V') :
    (q : QOp V ⊕ (Σ g : ι, L g ↪ V)) → ProbOracleComp (QPorts V' L Q) ((QPorts V L Q) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V' L Q) (.inl (op.map f))
  | .inr ⟨g, e⟩ => ProbOracleComp.query (spec := QPorts V' L Q) (.inr ⟨g, e.trans f⟩)

/-- A device call renamed by `wireMap` is the device call on the renamed wires. -/
@[simp] theorem wireMap_inl {ι : Type} {L Q : ι → Type} {V V' : Type} (f : V ↪ V') (op : QOp V) :
    wireMap (L := L) (Q := Q) f (.inl op) =
      ProbOracleComp.query (spec := QPorts V' L Q) (.inl (op.map f)) := rfl

/-- A port call renamed by `wireMap` lends the renamed wires. -/
@[simp] theorem wireMap_inr {ι : Type} {L Q : ι → Type} {V V' : Type} (f : V ↪ V') (g : ι)
    (e : L g ↪ V) :
    wireMap (L := L) (Q := Q) f (.inr ⟨g, e⟩) =
      ProbOracleComp.query (spec := QPorts V' L Q) (.inr ⟨g, e.trans f⟩) := rfl

/-- Where an activation's wires lie below a caller with wires `WC`, for a call lending `e`: its own
wires on the right of the caller's, its lent wires at `e`. Injective by construction. -/
@[expose] def resolve {LE' WC : Type} (e : LE' ↪ WC) : O ⊕ LE' ↪ WC ⊕ O :=
  (Function.Embedding.sumMap (Function.Embedding.refl O) e).trans
    (Equiv.sumComm O WC).toEmbedding

@[simp] theorem resolve_inl {LE' WC : Type} (e : LE' ↪ WC) (o : O) :
    resolve e (.inl o) = .inr o := rfl

@[simp] theorem resolve_inr {LE' WC : Type} (e : LE' ↪ WC) (l : LE') :
    resolve (O := O) e (.inr l) = .inl (e l) := rfl

namespace QMachine

/-- The machine placed below a caller whose wires are `WC`: an ordinary cslib `Machine`. The
caller's device calls pass through, on the left of the joint register; a call lending `e` runs the
activation on `resolve e`. -/
abbrev host (M : QMachine O LI I LE E) (WC : Type) :
    Machine (QPorts (WC ⊕ O) LI I) (QPorts WC LE E) where
  State := M.State
  init := M.init
  handle
    | .inl op => StateT.lift (ProbOracleComp.query (spec := QPorts (WC ⊕ O) LI I)
        (.inl (op.map Function.Embedding.inl)))
    | .inr ⟨q, e⟩ => fun s =>
        ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle q).run s)

/-- Sequential composition, as `Machine.comp`: `A.comp P` answers a query of `A`'s exports by
running `A`'s activation, whose calls to `J` are answered by `P`. The registers add. It is
`Machine.comp` of the two hosted machines, with the wires put back in the local order. -/
abbrev comp (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) :
    QMachine (OA ⊕ OP) LI I LE E where
  State := A.State × P.State
  init := do
    let sP ← P.init
    let sA ← A.init
    return (sA, sP)
  handle q := fun s =>
    ProbOracleComp.simulate
      (wireMap ((Equiv.sumAssoc (LE q) OA OP).trans (Equiv.sumComm _ _)).toEmbedding)
      ((((A.host (LE q)).comp (P.host (LE q ⊕ OA))).handle
        (.inr ⟨q, Function.Embedding.refl _⟩)).run s)

/-- The per-activation call budget `t`, as `Machine.IsBounded`: the initial sampler and every
activation, from every state, make at most `t` calls on every path. Device operations, port calls
and private samples all count (`OracleComp.IsQueryBounded`); one arbitrary unitary is one call. -/
@[expose] def IsBounded (M : QMachine O LI I LE E) (t : ℕ) : Prop :=
  OracleComp.IsQueryBounded M.init t ∧ ∀ q s, OracleComp.IsQueryBounded ((M.handle q).run s) t

/-- A larger budget is still a budget. -/
theorem IsBounded.mono {M : QMachine O LI I LE E} {t t' : ℕ} (h : M.IsBounded t)
    (htt' : t ≤ t') : M.IsBounded t' :=
  ⟨h.1.mono htt', fun q s => (h.2 q s).mono htt'⟩

end QMachine

/-! ### Laws of `host` -/

/-- Renaming twice is renaming along the composite. -/
theorem simulate_wireMap_wireMap {ι : Type} {L Q : ι → Type} {V V' V'' β : Type} (f : V ↪ V')
    (g : V' ↪ V'') (p : ProbOracleComp (QPorts V L Q) β) :
    ProbOracleComp.simulate (wireMap g) (ProbOracleComp.simulate (wireMap f) p) =
      ProbOracleComp.simulate (wireMap (f.trans g)) p := by
  rw [ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨i, e⟩ <;> exact ProbOracleComp.simulate_query _ _

/-- Renaming the caller's wires after resolving is resolving the renamed lending. -/
private theorem resolve_trans_sumMap {LE' WC WC' : Type} (e : LE' ↪ WC) (f : WC ↪ WC') :
    (resolve (O := O) e).trans (Function.Embedding.sumMap f (Function.Embedding.refl O)) =
      resolve (e.trans f) := by
  ext x; rcases x with o | l <;> rfl

namespace QMachine

/-- A device call of the caller passes through, on the left of the joint register. -/
theorem host_handle_inl (M : QMachine O LI I LE E) (WC : Type) (op : QOp WC) (s : M.State) :
    ((M.host WC).handle (.inl op)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts (WC ⊕ O) LI I) (.inl (op.map Function.Embedding.inl)) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- A call lending `e` runs the activation with its wires resolved by `e`. -/
theorem host_handle_inr (M : QMachine O LI I LE E) (WC : Type) (q : ιE) (e : LE q ↪ WC)
    (s : M.State) :
    ((M.host WC).handle (.inr ⟨q, e⟩)).run s =
      ProbOracleComp.simulate (wireMap (resolve e)) ((M.handle q).run s) := rfl

/-- One activation of a composition, unfolded. -/
theorem comp_handle_run (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) (q : ιE)
    (s : A.State × P.State) :
    ((A.comp P).handle q).run s =
      ProbOracleComp.simulate
        (wireMap ((Equiv.sumAssoc (LE q) OA OP).trans (Equiv.sumComm _ _)).toEmbedding)
        (Equiv.prodAssoc _ _ _ <$> (P.host (LE q ⊕ OA)).runFrom
          (ProbOracleComp.simulate (wireMap (resolve (Function.Embedding.refl (LE q))))
            ((A.handle q).run s.1)) s.2) := rfl

/-- `host` is natural in the caller's wires, call by call. -/
private theorem host_wireMap_handle (M : QMachine O LI I LE E) {WC WC' : Type}
    (f : WC ↪ WC') (q : QOp WC ⊕ (Σ i : ιE, LE i ↪ WC)) (s : M.State) :
    (M.host WC').runFrom (wireMap f q) s =
      ProbOracleComp.simulate (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
        (((M.host WC).handle q).run s) := by
  rcases q with op | ⟨i, e⟩ <;> refine (Machine.runFrom_query (M.host WC') _ s).trans ?_
  · rfl
  · rw [host_handle_inr, host_handle_inr, simulate_wireMap_wireMap, resolve_trans_sumMap]

/-- **Naturality of `host`**: renaming the caller's wires renames the hosted machine's. -/
theorem host_runFrom_wireMap (M : QMachine O LI I LE E) {WC WC' β : Type}
    (f : WC ↪ WC') (Y : ProbOracleComp (QPorts WC LE E) β) (s : M.State) :
    (M.host WC').runFrom (ProbOracleComp.simulate (wireMap f) Y) s =
      ProbOracleComp.simulate (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
        ((M.host WC).runFrom Y s) := by
  refine (Machine.runFrom_simulate_left (M.host WC') (M.host WC) _root_.id (wireMap f)
    (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
    (fun q s => (M.host_wireMap_handle f q s).trans (id_map _).symm) Y s).trans ?_
  exact id_map _

/-- `host_runFrom_wireMap` for linking: a program with renamed wires, linked against the hosted
machine, is the linked program with renamed wires. -/
theorem host_link_wireMap (M : QMachine O LI I LE E) {WC WC' β : Type} (f : WC ↪ WC')
    (Y : ProbOracleComp (QPorts WC LE E) β) :
    (M.host WC').link (ProbOracleComp.simulate (wireMap f) Y) =
      ProbOracleComp.simulate (wireMap (Function.Embedding.sumMap f (Function.Embedding.refl O)))
        ((M.host WC).link Y) := by
  simp only [Machine.link, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_map]
  exact bind_congr fun s => congrArg _ (M.host_runFrom_wireMap f Y s)

/-- **Hosting a composition is composing the hosts**, activation by activation, up to the order
of the wires. -/
theorem host_comp_handle (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J)
    (WC : Type) (q : QOp WC ⊕ (Σ i : ιE, LE i ↪ WC)) (s : A.State × P.State) :
    (((A.comp P).host WC).handle q).run s =
      ProbOracleComp.simulate (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
        ((((A.host WC).comp (P.host (WC ⊕ OA))).handle q).run s) := by
  rcases s with ⟨sA, sP⟩
  change _ = ProbOracleComp.simulate _ (Equiv.prodAssoc _ _ _ <$>
    (P.host (WC ⊕ OA)).runFrom (((A.host WC).handle q).run sA) sP)
  rcases q with op | ⟨q, e⟩
  · rfl
  · have hres : resolve (O := OA) e = (resolve (Function.Embedding.refl (LE q))).trans
        (Function.Embedding.sumMap e (Function.Embedding.refl OA)) :=
      (resolve_trans_sumMap (Function.Embedding.refl (LE q)) e).symm
    have hwires : ((Equiv.sumAssoc (LE q) OA OP).trans (Equiv.sumComm _ _)).toEmbedding.trans
          (resolve e) =
        (Function.Embedding.sumMap (Function.Embedding.sumMap e (Function.Embedding.refl OA))
          (Function.Embedding.refl OP)).trans (Equiv.sumAssoc WC OA OP).toEmbedding := by
      ext x; rcases x with (l | a) | p <;> rfl
    rw [host_handle_inr, comp_handle_run, host_handle_inr, hres, ← simulate_wireMap_wireMap,
      host_runFrom_wireMap P (Function.Embedding.sumMap e (Function.Embedding.refl OA))]
    simp only [ProbOracleComp.simulate_map, simulate_wireMap_wireMap, hwires]

/-- Hosting a composition is composing the hosts, up to the order of the wires: a program linked
against the hosted composition is the program linked against the composed hosts, with its wires
reassociated. -/
theorem host_comp_link (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J)
    (WC : Type) (Z : ProbOracleComp (QPorts WC LE E) α) :
    ((A.comp P).host WC).link Z =
      ProbOracleComp.simulate (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
        (((A.host WC).comp (P.host (WC ⊕ OA))).link Z) :=
  Machine.link_simulate ((A.comp P).host WC) ((A.host WC).comp (P.host (WC ⊕ OA))) _root_.id
    (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding) (id_map _).symm
    (fun q s => (A.host_comp_handle P WC q s).trans (id_map _).symm) Z

end QMachine

/-! ### Stepping a composition -/

/-- Where `comp` puts the wires of an activation of its outer machine: the outer machine's own wires
among the composition's register `OA ⊕ OP`, and the wires lent to the activation after them. -/
@[expose] def compWires {OA OP L : Type} : OA ⊕ L ↪ (OA ⊕ OP) ⊕ L :=
  (resolve (Function.Embedding.refl L)).trans (Function.Embedding.inl.trans
    ((Equiv.sumAssoc L OA OP).trans (Equiv.sumComm _ _)).toEmbedding)

/-- Where the outer machine of a composition hosted below a caller with wires `WC` puts the wires of
an activation lent `e`, in the joint register `WC ⊕ (OA ⊕ OP)`: its own wires among the outer
register, its lent wires at `e`. In the UC execution the outer machine is the adversary. -/
@[expose] def outerWires {OA OP L WC : Type} (e : L ↪ WC) : OA ⊕ L ↪ WC ⊕ (OA ⊕ OP) :=
  compWires.trans (resolve e)

/-- Where the inner machine of a composition puts the wires of an activation called by an outer
activation with lending `f`, when the composition's register and the outer activation's lent wires
are placed by `ρ`: the inner machine's own wires among its register, the lent wires where `f` and
`ρ` put them. -/
@[expose] def innerWires {OA OP L L' V : Type} (ρ : (OA ⊕ OP) ⊕ L ↪ V) (f : L' ↪ OA ⊕ L) :
    OP ⊕ L' ↪ V :=
  (resolve (f.trans (resolve (Function.Embedding.refl L)))).trans
    (((Equiv.sumAssoc L OA OP).trans (Equiv.sumComm _ _)).toEmbedding.trans ρ)

@[simp] theorem compWires_inl {OA OP L : Type} (a : OA) :
    compWires (OP := OP) (L := L) (.inl a) = .inl (.inl a) := rfl

@[simp] theorem compWires_inr {OA OP L : Type} (l : L) :
    compWires (OA := OA) (OP := OP) (.inr l) = .inr l := rfl

@[simp] theorem outerWires_inl {OA OP L WC : Type} (e : L ↪ WC) (a : OA) :
    outerWires (OP := OP) e (.inl a) = .inr (.inl a) := rfl

@[simp] theorem outerWires_inr {OA OP L WC : Type} (e : L ↪ WC) (l : L) :
    outerWires (OA := OA) (OP := OP) e (.inr l) = .inl (e l) := rfl

@[simp] theorem innerWires_inl {OA OP L L' V : Type} (ρ : (OA ⊕ OP) ⊕ L ↪ V)
    (f : L' ↪ OA ⊕ L) (p : OP) : innerWires ρ f (.inl p) = ρ (.inl (.inr p)) := rfl

namespace QMachine

/-- The inner machine `P` of a composition `A.comp P`, as one activation of `A` sees it: a cslib
`Machine` over the device of the register `V` in which the composition's register and the
activation's lent wires are placed by `ρ`. The activation's device calls act on
`compWires.trans ρ`, and its calls of `P`'s ports run `P`'s activation on `innerWires ρ`. A
composition hosted below a caller lending `e` has `ρ = resolve e` (`host_comp_handle_inr`); a
composition by itself has `ρ = refl` (`comp_handle_run_below`). Classically this is `P` itself, as
in `Machine.comp`. -/
abbrev below (P : QMachine OP LI I LJ J) (OA : Type) {L V : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) : Machine (QPorts V LI I) (QPorts (OA ⊕ L) LJ J) where
  State := P.State
  init := P.init
  handle
    | .inl op => StateT.lift (ProbOracleComp.query (spec := QPorts V LI I)
        (.inl (op.map (compWires.trans ρ))))
    | .inr ⟨j, f⟩ => fun s =>
        ProbOracleComp.simulate (wireMap (innerWires ρ f)) ((P.handle j).run s)

/-- A device call of the outer activation acts on its wires `compWires.trans ρ`. Not `@[simp]`:
`simp` proves it by unfolding `below`. -/
theorem below_handle_inl (P : QMachine OP LI I LJ J) (OA : Type) {L V : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) (op : QOp (OA ⊕ L)) (s : P.State) :
    ((P.below OA ρ).handle (.inl op)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts V LI I) (.inl (op.map (compWires.trans ρ))) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- A port call of the outer activation runs the inner machine's activation on `innerWires`. -/
@[simp] theorem below_handle_inr (P : QMachine OP LI I LJ J) (OA : Type) {L V : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) (j : ιJ) (f : LJ j ↪ OA ⊕ L) (s : P.State) :
    ((P.below OA ρ).handle (.inr ⟨j, f⟩)).run s =
      ProbOracleComp.simulate (wireMap (innerWires ρ f)) ((P.handle j).run s) :=
  rfl

/-- The inner machine hosted beside the outer activation's wires, with the composition's register
placed by `ρ`, is `below`. -/
private theorem simulate_host_runFrom (P : QMachine OP LI I LJ J) {L V β : Type}
    (ρ : (OA ⊕ OP) ⊕ L ↪ V) (Y : ProbOracleComp (QPorts (OA ⊕ L) LJ J) β) (s : P.State) :
    ProbOracleComp.simulate
        (wireMap (((Equiv.sumAssoc L OA OP).trans (Equiv.sumComm _ _)).toEmbedding.trans ρ))
        ((P.host (L ⊕ OA)).runFrom
          (ProbOracleComp.simulate (wireMap (resolve (Function.Embedding.refl L))) Y) s) =
      (P.below OA ρ).runFrom Y s := by
  refine (((Machine.runFrom_simulate (P.below OA ρ) (P.host (L ⊕ OA)) _root_.id
    (fun q => ProbOracleComp.query q) (wireMap (resolve (Function.Embedding.refl L)))
    (wireMap (((Equiv.sumAssoc L OA OP).trans (Equiv.sumComm _ _)).toEmbedding.trans ρ))
    (fun q s => ?_) Y s).trans (id_map _)).symm.trans
    (congrArg (fun p => (P.below OA ρ).runFrom p s) (ProbOracleComp.simulate_query_self Y)))
  refine (Machine.runFrom_query _ _ _).trans ((id_map _).trans ?_).symm
  rcases q with op | ⟨j, f⟩
  · rw [below_handle_inl]
    change ProbOracleComp.simulate _ ((P.host (L ⊕ OA)).runFrom
      (ProbOracleComp.query (.inl (op.map (resolve (Function.Embedding.refl L))))) s) = _
    rw [Machine.runFrom_query, host_handle_inl, ProbOracleComp.simulate_map,
      ProbOracleComp.simulate_query]
    rfl
  · rw [below_handle_inr]
    change ProbOracleComp.simulate _ ((P.host (L ⊕ OA)).runFrom
      (ProbOracleComp.query (.inr ⟨j, f.trans (resolve (Function.Embedding.refl L))⟩)) s) = _
    rw [Machine.runFrom_query, host_handle_inr, simulate_wireMap_wireMap]
    rfl

/-- **One activation of a composition**, as `Machine.comp`: the outer machine's activation runs
against the inner machine placed below it (`below`), the composition's register and the lent wires
in their local order. -/
theorem comp_handle_run_below (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) (q : ιE)
    (s : (A.comp P).State) :
    ((A.comp P).handle q).run s = Equiv.prodAssoc _ _ _ <$>
      (P.below OA (Function.Embedding.refl _)).runFrom ((A.handle q).run s.1) s.2 := by
  rw [comp_handle_run, ProbOracleComp.simulate_map]
  exact congrArg _ (simulate_host_runFrom P (Function.Embedding.refl _) _ s.2)

/-- **An activation of a hosted composition** is the outer machine's activation run against the
inner machine placed below it (`below`), the composition's register placed beside the caller's
wires and the lent wires at `e` (`resolve e`). The outer activation's wires lie at
`outerWires e`. -/
theorem host_comp_handle_inr (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) (WC : Type)
    (q : ιE) (e : LE q ↪ WC) (s : ((A.comp P).host WC).State) :
    (((A.comp P).host WC).handle (.inr ⟨q, e⟩)).run s = Equiv.prodAssoc _ _ _ <$>
      (P.below OA (resolve e)).runFrom ((A.handle q).run s.1) s.2 := by
  rw [host_handle_inr, comp_handle_run, simulate_wireMap_wireMap, ProbOracleComp.simulate_map]
  exact congrArg _ (simulate_host_runFrom P (resolve e) _ s.2)

end QMachine

/-! ### Classical machines -/

/-- Lending from an empty family lends nothing: a sum of empty families is empty. It is scoped to
this namespace, where the classical embeddings need it. -/
scoped instance isEmpty_sumElim {β γ : Type} {f : β → Type} {g : γ → Type} [∀ b, IsEmpty (f b)]
    [∀ c, IsEmpty (g c)] (x : β ⊕ γ) : IsEmpty (Sum.elim f g x) :=
  match x with
  | .inl b => inferInstanceAs (IsEmpty (f b))
  | .inr c => inferInstanceAs (IsEmpty (g c))

/-- A classical call: the query, lending no wires. -/
abbrev liftC {ι V : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι) :
    ProbOracleComp (QPorts V L Q) (Q i) :=
  ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, Function.Embedding.ofIsEmpty⟩)

/-- A classical machine is a quantum machine with no register whose imports
lend nothing; it ignores the wires its callers lend. Its calls are made by `liftC`. -/
abbrev QMachine.ofMachine (LI : ιI → Type) (LE : ιE → Type)
    [∀ i, IsEmpty (LI i)] (M : Machine I E) : QMachine Empty LI I LE E where
  State := M.State
  init := M.init
  handle q := fun s => ProbOracleComp.simulate liftC ((M.handle q).run s)

/-- Lending no wires is lending the empty embedding: the lending of a classical call is unique
only propositionally. -/
theorem query_eq_liftC {ι V : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι)
    (e : L i ↪ V) : ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, e⟩) = liftC i := by
  rw [show e = Function.Embedding.ofIsEmpty from Function.Embedding.ext fun x => isEmptyElim x]

/-- `query_eq_liftC` under a continuation. -/
theorem bind_query_eq_liftC {ι V β : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)] (i : ι)
    (e : L i ↪ V) (k : Q i → ProbOracleComp (QPorts V L Q) β) :
    ProbOracleComp.query (spec := QPorts V L Q) (.inr ⟨i, e⟩) >>= k = liftC i >>= k := by
  rw [query_eq_liftC]

/-- Renaming the wires of a classical program changes nothing. -/
theorem simulate_wireMap_liftC {ι V V' β : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)]
    (f : V ↪ V') (p : ProbOracleComp Q β) :
    ProbOracleComp.simulate (wireMap (L := L) (Q := Q) f)
        (ProbOracleComp.simulate (liftC (V := V)) p) =
      ProbOracleComp.simulate (liftC (V := V')) p := by
  rw [ProbOracleComp.simulate_simulate]
  exact congrArg (fun h => ProbOracleComp.simulate h p) (funext fun i =>
    (ProbOracleComp.simulate_query _ _).trans (query_eq_liftC i _))

namespace QMachine

variable [∀ i, IsEmpty (LI i)] [∀ q, IsEmpty (LE q)]

/-- The hosted classical machine answers classical calls as the machine does. -/
theorem ofMachine_host_runFrom (M : Machine I E) (WC : Type) {β : Type}
    (Y : ProbOracleComp E β) (s : M.State) :
    ((ofMachine LI LE M).host WC).runFrom
        (ProbOracleComp.simulate (liftC (V := WC) (L := LE)) Y) s =
      ProbOracleComp.simulate (liftC (V := WC ⊕ Empty) (L := LI)) (M.runFrom Y s) := by
  refine (Machine.runFrom_simulate_left ((ofMachine LI LE M).host WC) M _root_.id liftC liftC
    (fun q s => (Machine.runFrom_query _ _ _).trans <|
      (simulate_wireMap_liftC (resolve (O := Empty) (Function.Embedding.ofIsEmpty : LE q ↪ WC))
        ((M.handle q).run s)).trans (id_map _).symm) Y s).trans ?_
  exact id_map _

/-- A classical program linked against a hosted classical machine is the program linked against
the machine. -/
theorem ofMachine_host_link (M : Machine I E) (WC : Type) {β : Type}
    (Z : ProbOracleComp E β) :
    ((ofMachine LI LE M).host WC).link (ProbOracleComp.simulate (liftC (V := WC) (L := LE)) Z) =
      ProbOracleComp.simulate (liftC (V := WC ⊕ Empty) (L := LI)) (M.link Z) := by
  simp only [Machine.link, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
    ProbOracleComp.simulate_map]
  exact bind_congr fun s => congrArg _ (ofMachine_host_runFrom M WC Z s)

end QMachine

/-! ### Closing the device -/

/-- A wire type with a chosen position in a finite register. -/
class Wires (W : Type) where
  /-- The number of wires. -/
  card : ℕ
  /-- Their positions. -/
  equiv : W ≃ Fin card

instance (k : ℕ) : Wires (Fin k) := ⟨k, Equiv.refl _⟩

instance : Wires Empty := ⟨0, Equiv.equivOfIsEmpty _ _⟩

/-- The wires of a sum: those of the left summand first. -/
instance instWiresSum {A B : Type} [Wires A] [Wires B] : Wires (A ⊕ B) :=
  ⟨Wires.card A + Wires.card B, (Equiv.sumCongr Wires.equiv Wires.equiv).trans finSumFinEquiv⟩

/-- The device of a whole register `V`, placed by `Wires`; there are no other imports left. -/
@[expose] noncomputable def closedHandler (V : Type) [Wires V] {Ref : Type} [Fintype Ref]
    [DecidableEq Ref] :
    (q : QOp V ⊕ (Σ g : Empty, (fun _ : Empty => Empty) g ↪ V)) →
      StateT (DeviceState (Wires.card V) Ref Unit) PMF
        ((QPorts V (fun _ : Empty => Empty) OracleSpec.empty) q)
  | .inl op => qHandler (op.map (Wires.equiv (W := V)).toEmbedding)
  | .inr ⟨g, _⟩ => g.elim

/-- Run a program with wires `WZ` against a closed machine, from a state `ρ` of the program's
wires entangled with a reference: `Machine.link` of the hosted machine, then the device handler,
with the machine's register appended in `|0⟩`. The classical `Machine.run` is this with
`closeProgram` in place of the device handler. -/
@[expose] noncomputable def QMachine.run {WZ : Type} [Wires WZ] [Wires O]
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) : PMF α :=
  (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) ((M.host WZ).link Z)
    (zeroExtend ρ (Wires.card O))).map Prod.fst

section Closed

variable {V : Type} [Wires V] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- A unitary of the closed device evolves the joint state, placed at the positions of its wires.
The reply is stated at the port's reply type, so that rewriting under a continuation works. -/
@[simp] theorem closedHandler_unitary {k : ℕ} (w : Fin k ↪ V) (U : Gate k)
    (s : DeviceState (Wires.card V) Ref Unit) :
    closedHandler V (.inl ⟨k, w, .unitary U⟩) s =
      PMF.pure (α := QPorts V (fun _ : Empty => Empty) OracleSpec.empty (.inl ⟨k, w, .unitary U⟩) ×
          DeviceState (Wires.card V) Ref Unit)
        ((), s.evolve (place (w.trans (Wires.equiv (W := V)).toEmbedding) U)) :=
  rfl

/-- A measurement of the closed device reads the positions of its wires. The outcome is stated at
the port's reply type, so that rewriting under a continuation works. -/
@[simp] theorem closedHandler_measure {k : ℕ} (w : Fin k ↪ V)
    (s : DeviceState (Wires.card V) Ref Unit) :
    closedHandler V (.inl ⟨k, w, .measure⟩) s =
      DeviceState.measure
        (Outcome := QPorts V (fun _ : Empty => Empty) OracleSpec.empty (.inl ⟨k, w, .measure⟩))
        (fun x => x ∘ (w.trans (Wires.equiv (W := V)).toEmbedding)) s :=
  rfl

end Closed

namespace QMachine

variable {WZ : Type} [Wires WZ] [Wires O] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Running against a closed machine** samples the machine's initial state, runs the program
against the hosted machine from it, and closes the device on the program's wires with the machine's
register appended in `|0⟩`. -/
theorem run_eq_bind (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run Z ρ = M.init.eval.bind fun s =>
      (ProbOracleComp.runWith (closedHandler (WZ ⊕ O)) (Prod.fst <$> (M.host WZ).runFrom Z s)
        (zeroExtend ρ (Wires.card O))).map Prod.fst := by
  unfold QMachine.run Machine.link
  change PMF.map Prod.fst (ProbOracleComp.runWith _ (ProbOracleComp.sample M.init >>= _) _) = _
  rw [ProbOracleComp.runWith_sample_bind, PMF.map_bind]

/-- `run_eq_bind` for a machine whose initial state is fixed. -/
theorem run_of_init_pure (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (s₀ : M.State) (h : M.init = pure s₀) :
    M.run Z ρ = (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
      (Prod.fst <$> (M.host WZ).runFrom Z s₀) (zeroExtend ρ (Wires.card O))).map Prod.fst := by
  rw [run_eq_bind, h, ProbComp.eval_pure, PMF.pure_bind]

/-- `run_eq_bind` for a machine whose initial state is a function of a sample. -/
theorem run_of_init_map (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit)
    {β : Type} (X : ProbComp β) (g : β → M.State) (h : M.init = g <$> X) :
    M.run Z ρ = X.eval.bind fun x => (ProbOracleComp.runWith (closedHandler (WZ ⊕ O))
      (Prod.fst <$> (M.host WZ).runFrom Z (g x)) (zeroExtend ρ (Wires.card O))).map Prod.fst := by
  rw [run_eq_bind, h, ProbComp.eval_map]
  exact PMF.bind_map _ _ _

end QMachine

namespace QMachine

open Cslib.Quantum

variable {O O' WZ Ref ι α β : Type} [Wires O] [Wires O'] [Wires WZ] [Fintype Ref]
  [DecidableEq Ref] {LE E : ι → Type}
  (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)

/-- Running a program that maps its output gives the image of its output distribution. -/
theorem run_map (f : α → β) (Z : ProbOracleComp (QPorts WZ LE E) α)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    M.run (f <$> Z) ρ = (M.run Z ρ).map f := by
  rw [run_eq_bind, run_eq_bind, PMF.map_bind]
  refine congrArg M.init.eval.bind (funext fun s => ?_)
  simp only [Machine.runFrom_map, Functor.map_map, ProbOracleComp.runWith_map, PMF.map_comp]
  rfl

/-- Boolean observations determine the full output law at the same initial state. -/
theorem run_eq_of_bool (N : QMachine O' (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (ρ : DeviceState (Wires.card WZ) Ref Unit)
    (h : ∀ B : ProbOracleComp (QPorts WZ LE E) Bool, M.run B ρ = N.run B ρ)
    (Z : ProbOracleComp (QPorts WZ LE E) α) : M.run Z ρ = N.run Z ρ := by
  classical
  ext b
  have hb := h ((fun z => decide (z = b)) <$> Z)
  rw [run_map, run_map] at hb
  simpa [PMF.map_apply] using congrArg (fun p : PMF Bool => p true) hb

end QMachine

/-! ### Moving the wires of the closed register

A state of a register `V` is a state of any register `V'` in bijection with it, the wire at
position `Wires.equiv v` moved to position `Wires.equiv (f v)` (`relabelState`). Running a program
commutes with moving the wires (`runWith_closedHandler_wireMap`), so the placement `Wires O` of a
machine's register does not change what runs against it (`QMachine.run_wires_irrel`). The device
semantics is used only through its public laws: a map of device states acting on the joint density
matrix by a reindexing commutes with the unitaries and the readouts. -/

section Relabel

open Matrix
open scoped Kronecker ComplexOrder

/-- Supported continuations of equal laws agree when they agree pointwise. -/
private theorem bindOnSupport_congr {α β : Type*} {p q : PMF α} (h : p = q)
    {f : ∀ a ∈ p.support, PMF β} {g : ∀ a ∈ q.support, PMF β}
    (hfg : ∀ a (ha : a ∈ p.support) (hb : a ∈ q.support), f a ha = g a hb) :
    p.bindOnSupport f = q.bindOnSupport g := by
  subst h
  congr 1
  funext a ha
  exact hfg a ha ha

/-- Reindexing along an equivalence preserves the trace. -/
private theorem trace_submatrix_equiv {α β : Type*} [Fintype α] [Fintype β] (M : Matrix β β ℂ)
    (e : α ≃ β) : (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
  exact e.sum_comp (fun i => M i i)

/-- Conjugation commutes with reindexing along an equivalence. -/
private theorem densityConj_submatrix {α β : Type*} [Fintype α] [Fintype β] (A M : Matrix α α ℂ)
    (e : β ≃ α) :
    densityConj (A.submatrix e e) (M.submatrix e e) = (densityConj A M).submatrix e e := by
  rw [densityConj_apply, densityConj_apply, conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv]

/-- Conjugating by a matrix with reindexed rows reindexes the result. -/
private theorem densityConj_submatrix_left {α β γ : Type*} [Fintype β] (A : Matrix α β ℂ)
    (M : Matrix β β ℂ) (e : γ → α) :
    densityConj (A.submatrix e id) M = (densityConj A M).submatrix e e := by
  rw [densityConj_apply, densityConj_apply, conjTranspose_submatrix]
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, id]

/-- A classical readout branch commutes with reindexing along an equivalence. -/
private theorem classicalDensityBranch_submatrix {α β A : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [DecidableEq A] (f : β → A) (y : A) (e : α ≃ β)
    (M : Matrix β β ℂ) :
    (classicalDensityBranch f y M).submatrix e e =
      classicalDensityBranch (f ∘ e) y (M.submatrix e e) := by
  ext i j
  simp only [submatrix_apply, classicalDensityBranch_apply, Function.comp_apply]

variable {σ : Type}

/-- A map of device states acting on densities by `Φ` commutes with a unitary, if `Φ` intertwines
the two conjugations. -/
theorem evolve_map_of_density {m m' : ℕ} {R R' : Type} [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R']
    (V : unitaryGroup (Fin m → Bool) ℂ) (V' : unitaryGroup (Fin m' → Bool) ℂ)
    (Φ : Matrix ((Fin m → Bool) × R) ((Fin m → Bool) × R) ℂ →
      Matrix ((Fin m' → Bool) × R') ((Fin m' → Bool) × R') ℂ)
    (hconj : ∀ M, Φ (densityConj ((V : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R R ℂ)) M) =
      densityConj ((V' : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R' R' ℂ)) (Φ M))
    (T : DeviceState m R σ → DeviceState m' R' σ) (hT : ∀ s, (T s).density = Φ s.density)
    (hTs : ∀ s, (T s).serviceState = s.serviceState) (s : DeviceState m R σ) :
    T (s.evolve V) = (T s).evolve V' := by
  apply DeviceState.ext
  · rw [hT, DeviceState.evolve_density, DeviceState.evolve_density, hconj, hT]
  · simp only [hTs, DeviceState.evolve_serviceState]

/-- A map of device states acting on densities by a trace-preserving, real-homogeneous `Φ` that
carries each readout branch of `read` to the branch of `read'` commutes with the readout. -/
theorem measure_map_of_density {m m' : ℕ} {R R' O : Type} [Fintype R] [DecidableEq R]
    [Fintype R'] [DecidableEq R'] [DecidableEq O]
    (read : (Fin m → Bool) → O) (read' : (Fin m' → Bool) → O)
    (Φ : Matrix ((Fin m → Bool) × R) ((Fin m → Bool) × R) ℂ →
      Matrix ((Fin m' → Bool) × R') ((Fin m' → Bool) × R') ℂ)
    (hsmul : ∀ (c : ℝ) M, Φ (c • M) = c • Φ M)
    (htrace : ∀ M, (Φ M).trace = M.trace)
    (hbranch : ∀ y M, Φ (classicalDensityBranch (read ∘ Prod.fst) y M) =
      classicalDensityBranch (read' ∘ Prod.fst) y (Φ M))
    (T : DeviceState m R σ → DeviceState m' R' σ) (hT : ∀ s, (T s).density = Φ s.density)
    (hTs : ∀ s, (T s).serviceState = s.serviceState) (s : DeviceState m R σ) :
    (s.measure read).map (fun p => (p.1, T p.2)) = (T s).measure read' := by
  have hl := DeviceState.measure_bind read s (fun y t => PMF.pure (y, T t))
  have hr := DeviceState.measure_bind read' (T s) (fun y t => PMF.pure (y, t))
  have hr' : ((T s).measure read').bind (fun p => PMF.pure (p.1, p.2)) = (T s).measure read' :=
    PMF.bind_pure _
  refine (hl.trans ?_).trans (hr.symm.trans hr')
  refine bindOnSupport_congr ?_ ?_
  · ext y
    rw [map_measureDensity_basis_apply, map_measureDensity_basis_apply, hT s, ← hbranch, htrace]
  · intro y _ _
    refine congrArg (fun t => PMF.pure (y, t)) (DeviceState.ext ?_ ?_)
    · simp only [hT]
      rw [← hbranch, normalizeDensity_apply, normalizeDensity_apply, hsmul, htrace]
    · simp only [hTs]

/-- The positions of `V` among those of `V'`, along `f : V ≃ V'`. -/
private def posEquiv {V V' : Type} [Wires V] [Wires V'] (f : V ≃ V') :
    Fin (Wires.card V) ≃ Fin (Wires.card V') :=
  (Wires.equiv (W := V)).symm.trans (f.trans Wires.equiv)

private theorem posEquiv_apply {V V' : Type} [Wires V] [Wires V'] (f : V ≃ V') (v : V) :
    posEquiv f (Wires.equiv v) = Wires.equiv (f v) := by
  simp [posEquiv]

/-- Read a joint basis index of `c` wires off one of `c'` wires, along positions `p`. -/
private def bitsEquiv {c c' : ℕ} (p : Fin c ≃ Fin c') (Ref : Type) :
    (Fin c' → Bool) × Ref ≃ (Fin c → Bool) × Ref :=
  Equiv.prodCongr (Equiv.arrowCongr p.symm (Equiv.refl Bool)) (Equiv.refl Ref)

private theorem bitsEquiv_apply {c c' : ℕ} (p : Fin c ≃ Fin c') {Ref : Type}
    (y : Fin c' → Bool) (r : Ref) : bitsEquiv p Ref (y, r) = (y ∘ p, r) :=
  rfl

/-- A state of the register `V` as a state of the register `V'`, along `f : V ≃ V'`: the wire at
position `Wires.equiv v` moves to position `Wires.equiv (f v)`. The reference and the service state
are unchanged. -/
noncomputable def relabelState {V V' : Type} [Wires V] [Wires V'] (f : V ≃ V') {Ref : Type}
    [Fintype Ref] (s : DeviceState (Wires.card V) Ref σ) : DeviceState (Wires.card V') Ref σ where
  density := s.density.submatrix (bitsEquiv (posEquiv f) Ref) (bitsEquiv (posEquiv f) Ref)
  isDensityMatrix :=
    ⟨s.isDensityMatrix.posSemidef.submatrix _,
      ((bitsEquiv (posEquiv f) Ref).sum_comp (fun p => s.density p p)).trans
        s.isDensityMatrix.trace_eq_one⟩
  serviceState := s.serviceState

private theorem relabelState_density {V V' : Type} [Wires V] [Wires V'] (f : V ≃ V') {Ref : Type}
    [Fintype Ref] (s : DeviceState (Wires.card V) Ref σ) :
    (relabelState f s).density =
      s.density.submatrix (bitsEquiv (posEquiv f) Ref) (bitsEquiv (posEquiv f) Ref) :=
  rfl

/-- Moving wires along an equivalence preserves the all-zero state. -/
theorem relabelState_basis_zero {V V' : Type} [Wires V] [Wires V'] (f : V ≃ V') :
    relabelState f (basis fun _ => false) = basis fun _ => false := by
  apply DeviceState.ext
  · ext ⟨a, u⟩ ⟨b, v⟩
    simp only [relabelState_density, Matrix.submatrix_apply, bitsEquiv_apply, basis,
      pureState_apply, ket_apply, Prod.mk.injEq, and_true]
    have h (x : Fin (Wires.card V') → Bool) :
        x ∘ posEquiv f = (fun _ => false) ↔ x = (fun _ => false) :=
      ⟨fun h => funext fun i => by
        obtain ⟨j, rfl⟩ := (posEquiv f).surjective i
        exact congrFun h j, fun h => by rw [h]; rfl⟩
    congr 1
    · exact if_congr (h a) rfl rfl
    · exact congrArg star (if_congr (h b) rfl rfl)
  · rfl

/-- Placing a gate along positions moved by `p` is placing it before the move. -/
private theorem place_trans_equiv {k c c' : ℕ} (w : Fin k ↪ Fin c) (p : Fin c ≃ Fin c')
    (U : Gate k) (y y' : Fin c' → Bool) :
    (place (w.trans p.toEmbedding) U : Matrix _ _ ℂ) y y' =
      (place w U : Matrix _ _ ℂ) (y ∘ p) (y' ∘ p) := by
  rw [place_apply, place_apply]
  refine if_congr ⟨fun h j hj => h (p j) fun ⟨i, hi⟩ => hj ⟨i, p.injective (by rw [← hi]; rfl)⟩,
    fun h j hj => ?_⟩ rfl rfl
  obtain ⟨j, rfl⟩ := p.surjective j
  exact h j fun ⟨i, hi⟩ => hj ⟨i, by rw [← hi]; rfl⟩

private theorem place_kronecker_relabel {k c c' : ℕ} {R : Type} [DecidableEq R]
    (w : Fin k ↪ Fin c) (p : Fin c ≃ Fin c') (U : Gate k) :
    (place (w.trans p.toEmbedding) U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R R ℂ) =
      ((place w U : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix R R ℂ)).submatrix (bitsEquiv p R)
        (bitsEquiv p R) := by
  ext ⟨y, r⟩ ⟨y', r'⟩
  rw [submatrix_apply, kroneckerMap_apply, kroneckerMap_apply, place_trans_equiv]
  rfl

variable {V V' : Type} [Wires V] [Wires V'] {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **Moving the wires, call by call**: an operation of the closed device on `V`, followed by
moving the wires along `f`, is the renamed operation on the moved state. -/
private theorem closedHandler_relabelState (f : V ≃ V') (op : QOp V)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (closedHandler V (.inl op) s).map (fun x => (x.1, relabelState f x.2)) =
      closedHandler V' (.inl (op.map f.toEmbedding)) (relabelState f s) := by
  obtain ⟨k, w, a⟩ := op
  have hw : (w.trans f.toEmbedding).trans (Wires.equiv (W := V')).toEmbedding =
      (w.trans (Wires.equiv (W := V)).toEmbedding).trans (posEquiv f).toEmbedding := by
    ext i
    simp [posEquiv]
  cases a with
  | unitary U =>
    change PMF.map _ (PMF.pure ((), s.evolve (place (w.trans Wires.equiv.toEmbedding) U))) =
      PMF.pure ((), (relabelState f s).evolve
        (place ((w.trans f.toEmbedding).trans Wires.equiv.toEmbedding) U))
    rw [PMF.pure_map, hw]
    refine congrArg (fun t => PMF.pure ((), t)) ?_
    exact evolve_map_of_density _ _
      (fun M => M.submatrix (bitsEquiv (posEquiv f) Ref) (bitsEquiv (posEquiv f) Ref))
      (fun M => by rw [place_kronecker_relabel, densityConj_submatrix]) (relabelState f)
      (fun _ => rfl) (fun _ => rfl) s
  | measure =>
    change PMF.map _ (s.measure (fun x => x ∘ (w.trans Wires.equiv.toEmbedding))) =
      (relabelState f s).measure (fun x => x ∘ ((w.trans f.toEmbedding).trans
        Wires.equiv.toEmbedding))
    rw [hw]
    exact measure_map_of_density (O := Fin k → Bool) _ _
      (fun M => M.submatrix (bitsEquiv (posEquiv f) Ref) (bitsEquiv (posEquiv f) Ref))
      (fun _ _ => rfl) (fun M => trace_submatrix_equiv M _)
      (fun y M => by rw [classicalDensityBranch_submatrix]; rfl) (relabelState f)
      (fun _ => rfl) (fun _ => rfl) s

/-- **Moving the wires of the closed register**: running a program on the register `V` and then
moving the wires along `f : V ≃ V'` is running the renamed program on the moved state. -/
theorem runWith_closedHandler_wireMap {α : Type} (f : V ≃ V')
    (p : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (ProbOracleComp.runWith (closedHandler V) p s).map (fun x => (x.1, relabelState f x.2)) =
      ProbOracleComp.runWith (closedHandler V')
        (ProbOracleComp.simulate (wireMap f.toEmbedding) p) (relabelState f s) := by
  rw [ProbOracleComp.runWith_simulate]
  refine ProbOracleComp.runWith_map_state (closedHandler V)
    (fun q => ProbOracleComp.runWith (closedHandler V') (wireMap f.toEmbedding q))
    (relabelState f) (fun q t => ?_) p s
  rcases q with op | ⟨g, _⟩
  · exact (closedHandler_relabelState f op t).trans (ProbOracleComp.runWith_query _ _ _).symm
  · exact g.elim

/-- Renaming along the identity changes nothing. -/
theorem simulate_wireMap_refl {ι W β : Type} {L Q : ι → Type}
    (p : ProbOracleComp (QPorts W L Q) β) :
    ProbOracleComp.simulate (wireMap (L := L) (Q := Q) (Equiv.refl W).toEmbedding) p = p := by
  conv_rhs => rw [← ProbOracleComp.simulate_query_self p]
  congr 1
  funext q
  rcases q with op | ⟨i, e⟩ <;> rfl

/-- Relabeling a register carries a basis map `f` to `g` when the two maps agree wire by
wire along `F`. The reference component of the joint density matrix stays in place. -/
theorem relabelState_density_of_embed {a : ℕ} (F : V ≃ V')
    (f : (Fin a → Bool) → Fin (Wires.card V) → Bool)
    (g : (Fin a → Bool) → Fin (Wires.card V') → Bool)
    (ρ : DeviceState a Ref Unit) (s : DeviceState (Wires.card V) Ref Unit)
    (hs : s.density = densityConj (embedMatrix (Prod.map f (id : Ref → Ref))) ρ.density)
    (h : ∀ x v, g x (Wires.equiv (F v)) = f x (Wires.equiv v)) :
    (relabelState F s).density =
      densityConj (embedMatrix (Prod.map g (id : Ref → Ref))) ρ.density := by
  have hE : embedMatrix (Prod.map g (id : Ref → Ref)) =
      (embedMatrix (Prod.map f (id : Ref → Ref))).submatrix (bitsEquiv (posEquiv F) Ref) id := by
    ext ⟨y, r⟩ ⟨x, r'⟩
    have hb : (f x, r') = bitsEquiv (posEquiv F) Ref (g x, r') := by
      rw [bitsEquiv_apply]
      refine Prod.ext (funext fun j => ?_) rfl
      obtain ⟨v, rfl⟩ := Wires.equiv.surjective j
      simp only [Function.comp_apply, posEquiv_apply, h]
    simp only [embedMatrix, Matrix.submatrix_apply, id, Prod.map_apply, hb, Equiv.apply_eq_iff_eq]
  rw [relabelState_density, hs, hE, densityConj_submatrix_left]

/-- **Moving fresh wires**: moving the wires of `WZ ⊕ O` along a bijection that fixes `WZ` keeps
`ρ` on `WZ` and the fresh wires in `|0⟩`. -/
theorem relabelState_zeroExtend {WZ O O' : Type} [Wires WZ] [Wires O] [Wires O']
    (F : WZ ⊕ O ≃ WZ ⊕ O') (hF : ∀ w, F (.inl w) = .inl w)
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    relabelState F (zeroExtend ρ (Wires.card O)) = zeroExtend ρ (Wires.card O') := by
  apply DeviceState.ext
  · refine relabelState_density_of_embed F (zeroIndex (Wires.card O))
      (zeroIndex (Wires.card O')) ρ _ rfl ?_
    intro x v
    rcases v with w | o
    · rw [hF]
      change Fin.append x (fun _ => false) (Fin.castAdd _ (Wires.equiv w)) =
        Fin.append x (fun _ => false) (Fin.castAdd _ (Wires.equiv w))
      rw [Fin.append_left, Fin.append_left]
    · cases h : F (.inr o) with
      | inl w => exact absurd (F.injective (h.trans (hF w).symm)) Sum.inr_ne_inl
      | inr o' =>
        change Fin.append x (fun _ => false) (Fin.natAdd _ (Wires.equiv o')) =
          Fin.append x (fun _ => false) (Fin.natAdd _ (Wires.equiv o))
        rw [Fin.append_right, Fin.append_right]
  · rfl

end Relabel

namespace QMachine

/-- **The placement of a machine's register does not matter**: running a program against a closed
machine has the same law whichever `Wires O` places the machine's register. -/
theorem run_wires_irrel {WZ : Type} [Wires WZ] (w₁ w₂ : Wires O)
    (M : QMachine O (fun _ : Empty => Empty) OracleSpec.empty LE E)
    (Z : ProbOracleComp (QPorts WZ LE E) α) {Ref : Type} [Fintype Ref] [DecidableEq Ref]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (letI := w₁; M.run Z ρ) = (letI := w₂; M.run Z ρ) := by
  have h := @runWith_closedHandler_wireMap (WZ ⊕ O) (WZ ⊕ O) (@instWiresSum WZ O _ w₂)
    (@instWiresSum WZ O _ w₁) Ref _ _ α (Equiv.refl _) ((M.host WZ).link Z)
    (@zeroExtend _ Ref _ _ ρ (@Wires.card O w₂))
  rw [simulate_wireMap_refl,
    @relabelState_zeroExtend Ref _ _ WZ O O _ w₂ w₁ (Equiv.refl _) (fun _ => rfl) ρ] at h
  dsimp only [QMachine.run]
  rw [← h, PMF.map_comp]
  rfl

end QMachine

/-! ### Running a composition

Classically a program run against a closed composition is its link against the outer machine, run
against the inner one (`Machine.run_comp`). Quantumly the same holds at the level of the output
law: the hosted outer machine is linked into the program, and the inner machine runs below the
program's wires and the outer register. The two runs place the registers in different orders,
`WZ ⊕ (OA ⊕ OP)` and `(WZ ⊕ OA) ⊕ OP`; the bijection `Equiv.sumAssoc` between them moves the fresh
wires to fresh wires (`relabelState_sumAssoc_zeroExtend`), and the closed device does not see it
(`runWith_closedHandler_wireMap_fst`). -/

section RunComp

open Matrix

variable {Ref : Type} [Fintype Ref] [DecidableEq Ref]

/-- **The closed device does not see a bijection of its wires**: running a program renamed along
`f : V ≃ V'` from the moved state has the output law of running the program. -/
theorem runWith_closedHandler_wireMap_fst {V V' : Type} [Wires V] [Wires V'] {α : Type}
    (f : V ≃ V') (p : ProbOracleComp (QPorts V (fun _ : Empty => Empty) OracleSpec.empty) α)
    (s : DeviceState (Wires.card V) Ref Unit) :
    (ProbOracleComp.runWith (closedHandler V')
        (ProbOracleComp.simulate (wireMap f.toEmbedding) p) (relabelState f s)).map Prod.fst =
      (ProbOracleComp.runWith (closedHandler V) p s).map Prod.fst := by
  rw [← runWith_closedHandler_wireMap, PMF.map_comp]
  rfl

/-- The `0/1` matrices of maps compose as the maps do. -/
theorem embedMatrix_mul {X Y Y' : Type} [Fintype Y] [DecidableEq Y] [DecidableEq Y']
    (g : Y → Y') (f : X → Y) : embedMatrix g * embedMatrix f = embedMatrix (g ∘ f) := by
  ext z x
  simp only [embedMatrix, Matrix.mul_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, Function.comp_apply]

/-- **Fresh wires in two steps**: appending the fresh wires of `O₁` and then those of `O₂` is
appending the fresh wires of `O₁ ⊕ O₂` at once, once the wires are moved along `Equiv.sumAssoc`.
This is `zeroExtend (zeroExtend ρ a) b = zeroExtend ρ (a + b)` across `Nat.add_assoc`, in the form
`runWith_closedHandler_wireMap_fst` consumes. -/
private theorem relabelState_sumAssoc_zeroExtend {WZ O₁ O₂ : Type} [Wires WZ] [Wires O₁] [Wires O₂]
    (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    relabelState (Equiv.sumAssoc WZ O₁ O₂)
        (zeroExtend (zeroExtend ρ (Wires.card O₁)) (Wires.card O₂)) =
      zeroExtend ρ (Wires.card (O₁ ⊕ O₂)) := by
  apply DeviceState.ext
  · refine relabelState_density_of_embed (Equiv.sumAssoc WZ O₁ O₂)
      (zeroIndex (Wires.card O₂) ∘ zeroIndex (Wires.card O₁))
      (zeroIndex (Wires.card (O₁ ⊕ O₂))) ρ _ ?_ ?_
    · simp only [zeroExtend, ← densityConj_mul, embedMatrix_mul]
      rfl
    intro x v
    rcases v with (w | o) | o
    · change Fin.append x (fun _ => false) (Fin.castAdd _ (Wires.equiv w)) =
        Fin.append (Fin.append x (fun _ => false)) (fun _ => false)
          (Fin.castAdd _ (Fin.castAdd _ (Wires.equiv w)))
      rw [Fin.append_left, Fin.append_left, Fin.append_left]
    · change Fin.append x (fun _ => false) (Fin.natAdd _ (Fin.castAdd _ (Wires.equiv o))) =
        Fin.append (Fin.append x (fun _ => false)) (fun _ => false)
          (Fin.castAdd _ (Fin.natAdd _ (Wires.equiv o)))
      rw [Fin.append_right, Fin.append_left, Fin.append_right]
    · change Fin.append x (fun _ => false) (Fin.natAdd _ (Fin.natAdd _ (Wires.equiv o))) =
        Fin.append (Fin.append x (fun _ => false)) (fun _ => false) (Fin.natAdd _ (Wires.equiv o))
      rw [Fin.append_right, Fin.append_right]
  · rfl

namespace QMachine

/-- Linking a program against a hosted composition, as `Machine.link_comp`: link it against the
hosted outer machine, then against the inner machine hosted below the program's wires and the outer
register, and reassociate the wires. -/
theorem host_link_comp (A : QMachine OA LJ J LE E) (P : QMachine OP LI I LJ J) (WC : Type)
    (Z : ProbOracleComp (QPorts WC LE E) α) :
    ((A.comp P).host WC).link Z =
      ProbOracleComp.simulate (wireMap (Equiv.sumAssoc WC OA OP).toEmbedding)
        ((P.host (WC ⊕ OA)).link ((A.host WC).link Z)) := by
  rw [host_comp_link, Machine.link_comp]

/-- **Running against a closed composition**, as `Machine.run_comp`: running a program against
`A.comp P` has the law of running its link against the hosted `A` against `P`, from the program's
state with `A`'s register appended in `|0⟩`. -/
theorem run_comp {WZ : Type} [Wires WZ] [Wires OA] [Wires OP] (A : QMachine OA LJ J LE E)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LJ J)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    (A.comp P).run Z ρ = P.run ((A.host WZ).link Z) (zeroExtend ρ (Wires.card OA)) := by
  unfold QMachine.run
  rw [host_link_comp, ← relabelState_sumAssoc_zeroExtend, runWith_closedHandler_wireMap_fst]

/-- **Composition is associative when run**: running a program against `(A.comp B).comp P` has the
law of running it against `A.comp (B.comp P)`. The two registers, `(OA ⊕ OB) ⊕ OP` and
`OA ⊕ (OB ⊕ OP)`, differ by `Equiv.sumAssoc`, which moves fresh wires to fresh wires. -/
theorem run_comp_assoc {OB ιK : Type} {LK : ιK → Type} {K : ιK → Type} {WZ : Type} [Wires WZ]
    [Wires OA] [Wires OB] [Wires OP] (A : QMachine OA LJ J LE E) (B : QMachine OB LK K LJ J)
    (P : QMachine OP (fun _ : Empty => Empty) OracleSpec.empty LK K)
    (Z : ProbOracleComp (QPorts WZ LE E) α) (ρ : DeviceState (Wires.card WZ) Ref Unit) :
    ((A.comp B).comp P).run Z ρ = (A.comp (B.comp P)).run Z ρ := by
  have hlink : (((A.comp B).comp P).host WZ).link Z =
      ProbOracleComp.simulate
        (wireMap (Equiv.sumCongr (Equiv.refl WZ) (Equiv.sumAssoc OA OB OP).symm).toEmbedding)
        (((A.comp (B.comp P)).host WZ).link Z) := by
    simp only [host_link_comp, host_link_wireMap, simulate_wireMap_wireMap]
    congr 2
    ext x
    rcases x with ((w | a) | b) | p <;> rfl
  unfold QMachine.run
  rw [hlink, ← relabelState_zeroExtend
    (Equiv.sumCongr (Equiv.refl WZ) (Equiv.sumAssoc OA OB OP).symm) (fun _ => rfl) ρ,
    runWith_closedHandler_wireMap_fst]

end QMachine

end RunComp

/-! ### Budgets

The budgets of the hosted machine and of compositions, as those of
`CslibFrontier.Crypto.Protocols.UC.Linking`. As in `Machine.IsBounded`, every call counts: device
operations, port calls and private samples (`OracleComp.IsQueryBounded`). A device call of the
caller passes through a hosted machine as one call, so a machine with budget `t`, hosted below a
caller, is a `Machine` with budget `t + 1` (`QMachine.IsBounded.host`, the twin of
`Machine.isBounded_liftRight`), and a call of a program run against it costs at most `t + 1` calls,
as a call against a classical machine does (`QMachine.isQueryBounded_host_runFrom`, the twin of
`Machine.isQueryBounded_runFrom`). A classical machine has its classical budgets
(`QMachine.isBounded_ofMachine`). -/

section Budgets

/-- Renaming wires makes one call per call. -/
theorem isQueryBounded_wireMap_call {ι : Type} {L Q : ι → Type} {V V' : Type} (f : V ↪ V')
    (q : QOp V ⊕ (Σ g : ι, L g ↪ V)) :
    OracleComp.IsQueryBounded (wireMap (L := L) (Q := Q) f q) 1 := by
  rcases q with op | ⟨g, e⟩ <;> exact OracleComp.IsCostBounded.query _

/-- A classical program, its calls made by `liftC`, makes as many calls as the program, private
samples included. -/
theorem isQueryBounded_simulate_liftC_iff {ι V β : Type} {L Q : ι → Type} [∀ i, IsEmpty (L i)]
    (p : ProbOracleComp Q β) (m : ℕ) :
    OracleComp.IsQueryBounded (ProbOracleComp.simulate (liftC (V := V) (L := L)) p) m ↔
      OracleComp.IsQueryBounded p m := by
  induction p using OracleComp.induction generalizing m with
  | pure a => exact ⟨fun _ => .pure a m, fun _ => .pure a m⟩
  | query_bind q cont ih =>
    refine Iff.trans ?_ OracleComp.IsCostBounded.liftBind_iff.symm
    rcases q with k | i <;>
      exact OracleComp.IsCostBounded.liftBind_iff.trans
        (and_congr_right fun _ => forall_congr' fun a => ih a _)

/-- A machine each of whose activations makes at most `t ≥ 1` calls answers a program with at most
`m` calls with at most `m * t` calls; a private sample of the program is one call. -/
private theorem isQueryBounded_runFrom_of_handle {ιI ιE β : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Machine I E) {t m : ℕ} (ht : 1 ≤ t)
    (hM : ∀ q s, OracleComp.IsQueryBounded ((M.handle q).run s) t)
    {Y : ProbOracleComp E β} (hY : OracleComp.IsQueryBounded Y m) (s : M.State) :
    OracleComp.IsQueryBounded (M.runFrom Y s) (m * t) := by
  refine OracleComp.IsCostBounded.run_interpret (cost := fun _ => t) (fun q s => ?_)
    (hY.isCostBounded_mul_of_forall_le fun _ => le_rfl) s
  cases q with
  | inl k =>
    change OracleComp.IsQueryBounded
      ((StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k))).run s) _
    rw [StateT.run_lift, bind_pure_comp]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((Machine.isQueryBounded_sample
        (OracleComp.IsCostBounded.query (spec := unifSpec) k)).mono ht)
  | inr q => exact hM q s

namespace QMachine

/-- **The hosted machine's budget**, as `Machine.isBounded_liftRight`: a machine with budget `t`,
hosted below a caller, is a `Machine` with budget `t + 1`. Its initial sampler is the machine's, a
device call of the caller passes through as one call, and a call lending wires runs an activation
with its calls renamed one for one. -/
theorem IsBounded.host {M : QMachine O LI I LE E} {t : ℕ} (hM : M.IsBounded t) (WC : Type) :
    (M.host WC).IsBounded (t + 1) := by
  refine ⟨hM.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with op | ⟨q, e⟩
  · rw [host_handle_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left 1 t))
  · rw [host_handle_inr]
    exact (ProbOracleComp.isQueryBounded_simulate_withSamples
      (isQueryBounded_wireMap_call _) (hM.2 q s)).mono
      (Nat.le_succ t)

/-- A program with at most `m` calls, run against a hosted machine with budget `t`, makes at most
`m * (t + 1)` calls, as `Machine.isQueryBounded_runFrom`. -/
theorem isQueryBounded_host_runFrom {M : QMachine O LI I LE E} {t m : ℕ} (hM : M.IsBounded t)
    {WC β : Type} {Y : ProbOracleComp (QPorts WC LE E) β} (hY : OracleComp.IsQueryBounded Y m)
    (s : M.State) : OracleComp.IsQueryBounded ((M.host WC).runFrom Y s) (m * (t + 1)) :=
  isQueryBounded_runFrom_of_handle (M.host WC) (Nat.le_add_left 1 t) (hM.host WC).2 hY s

/-- A program with at most `m` calls, linked against a hosted machine with budget `t`, makes at
most `t + m * (t + 1)` calls, as `Machine.isQueryBounded_link`. -/
theorem isQueryBounded_host_link {M : QMachine O LI I LE E} {t m : ℕ} (hM : M.IsBounded t)
    {WC β : Type} {Y : ProbOracleComp (QPorts WC LE E) β} (hY : OracleComp.IsQueryBounded Y m) :
    OracleComp.IsQueryBounded ((M.host WC).link Y) (t + m * (t + 1)) :=
  (Machine.isQueryBounded_sample hM.1).bind fun s =>
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (isQueryBounded_host_runFrom hM hY s)

/-- The inner machine placed below an outer activation (`below`), with budget `t`, is a `Machine`
with budget `t + 1`, as `IsBounded.host`. -/
theorem IsBounded.below {P : QMachine OP LI I LJ J} {t : ℕ} (hP : P.IsBounded t) (OA : Type)
    {L V : Type} (ρ : (OA ⊕ OP) ⊕ L ↪ V) : (P.below OA ρ).IsBounded (t + 1) := by
  refine ⟨hP.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with op | ⟨j, f⟩
  · rw [below_handle_inl]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (Nat.le_add_left 1 t))
  · rw [below_handle_inr]
    exact (ProbOracleComp.isQueryBounded_simulate_withSamples
      (isQueryBounded_wireMap_call _) (hP.2 j s)).mono
      (Nat.le_succ t)

/-- **The budget of a composition**, as `Machine.IsBounded.comp`: a machine with at most `u` calls
per activation on top of a machine with at most `t` makes at most `u * (t + 1) + t` calls per
activation. -/
theorem IsBounded.comp {A : QMachine OA LJ J LE E} {P : QMachine OP LI I LJ J} {u t : ℕ}
    (hA : A.IsBounded u) (hP : P.IsBounded t) : (A.comp P).IsBounded (u * (t + 1) + t) :=
  ⟨(hP.1.bind fun _ => hA.1.bind fun _ => .pure _ 0).mono (by rw [Nat.mul_succ]; omega),
    fun q s => by
      rw [comp_handle_run_below]
      exact ((OracleComp.isCostBounded_map_iff _ _ _).mpr
        (isQueryBounded_runFrom_of_handle (P.below OA (Function.Embedding.refl _))
          (Nat.le_add_left 1 t) (hP.below OA _).2 (hA.2 q s.1) s.2)).mono
        (Nat.le_add_right _ _)⟩

section Classical

variable [∀ i, IsEmpty (LI i)]

/-- **A classical machine has its classical budgets**: `ofMachine` neither adds nor removes a
call. -/
theorem isBounded_ofMachine (M : Machine I E) (t : ℕ) :
    (ofMachine LI LE M).IsBounded t ↔ M.IsBounded t :=
  and_congr_right fun _ => forall_congr' fun q => forall_congr' fun s =>
    isQueryBounded_simulate_liftC_iff ((M.handle q).run s) t

end Classical

end QMachine

end Budgets

end Cslib.Crypto.Protocols.UC.Quantum
