/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Machine
public import CslibFrontier.Crypto.Protocols.UC.Composition
import CslibFrontier.Crypto.Protocols.UC.Machine.Simulate
import CslibFrontier.Languages.Probabilistic.QueryCount.StateT

/-!
# The classical combinators, with lending

The combinators route calls of a quantum machine and pass the caller's lent wires on to the
destination port.

## Main definitions

* `QMachine.liftRight` adds a port that passes through the machine, as in `Machine.liftRight`.
* `QMachine.routeCorrupt` routes party calls according to a static corruption set.
* `QMachine.hybridWrap` routes subroutine calls and exposes the subroutine's network port.

## Main results

* `QMachine.liftRight_ofMachine`, `QMachine.routeCorrupt_ofMachine`: lifting and corruption
  routing agree with their classical counterparts on classical machines.
* `QMachine.routeCorrupt_comp`: routing a composition routes its outer machine.
* `QMachine.liftRight_comp`: lifting a composition lifts both machines.
* `QMachine.isBounded_liftRight`, `QMachine.isBounded_routeCorrupt`,
  `QMachine.isBounded_hybridWrap`: lifting or wrapping adds at most one call per activation,
  and corruption routing preserves the budget.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

variable {O : Type} {ιI ιE ιL ιR : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type} {LR : ιR → Type} {R : ιR → Type}

/-! ### Lifting past a port -/

/-- Send the imports `R` to the right summand of `L ⊕ₒ R`, keeping their lending. -/
@[expose] def liftImports (LL : ιL → Type) (L : ιL → Type) {V : Type} :
    (q : QOp V ⊕ (Σ g : ιR, LR g ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) ((QPorts V LR R) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inl op)
  | .inr ⟨g, e⟩ =>
      ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inr ⟨.inr g, e⟩)

namespace QMachine

/-- `Machine.liftRight`: the port `L` passes through, with the wires lent to it re-lent. -/
@[expose] def liftRight (LL : ιL → Type) (L : ιL → Type) (M : QMachine O LR R LE E) :
    QMachine O (Sum.elim LL LR) (L ⊕ₒ R) (Sum.elim LL LE) (L ⊕ₒ E) where
  State := M.State
  init := M.init
  handle
    | .inl p => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LL p) (Sum.elim LL LR) (L ⊕ₒ R))
        (.inr ⟨.inl p, Function.Embedding.inr⟩))
    | .inr q => fun s => ProbOracleComp.simulate (liftImports LL L) ((M.handle q).run s)

@[simp] theorem liftRight_handle_inl (LL : ιL → Type) (L : ιL → Type) (M : QMachine O LR R LE E)
    (p : ιL) (s : (M.liftRight LL L).State) :
    ((M.liftRight LL L).handle (.inl p)).run s = (fun a => (a, s)) <$> ProbOracleComp.query
      (spec := QPorts (O ⊕ Sum.elim LL LE (.inl p)) (Sum.elim LL LR) (L ⊕ₒ R))
      (.inr ⟨.inl p, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

@[simp] theorem liftRight_handle_inr (LL : ιL → Type) (L : ιL → Type) (M : QMachine O LR R LE E)
    (q : ιE) (s : (M.liftRight LL L).State) :
    ((M.liftRight LL L).handle (.inr q)).run s =
      ProbOracleComp.simulate (liftImports LL L) ((M.handle q).run s) :=
  rfl

end QMachine

@[simp] theorem liftImports_inl (LL : ιL → Type) (L : ιL → Type) {V : Type} (op : QOp V) :
    liftImports (LR := LR) (R := R) LL L (.inl op) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inl op) :=
  rfl

@[simp] theorem liftImports_inr (LL : ιL → Type) (L : ιL → Type) {V : Type} (g : ιR)
    (e : LR g ↪ V) :
    liftImports (R := R) LL L (.inr ⟨g, e⟩) =
      ProbOracleComp.query (spec := QPorts V (Sum.elim LL LR) (L ⊕ₒ R)) (.inr ⟨.inr g, e⟩) :=
  rfl

/-! ### Corruption routing and hybrids -/

section UC

variable {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type} {LN : NetQ → Type}

/-- `routeCorrupt` of `CslibFrontier.Crypto.Protocols.UC.Composition`: the routed network port
lends, for a corrupted party's input, what that party's port lends.

Routing restricts who may activate party `i`: the environment for an honest party, the adversary
for a corrupted one. It does not restrict which wires an activation acts on: every activation of
`P` may act on all of `P`'s register `O`, as every activation of a classical protocol may read and
write all of its state. Ownership of the register is per machine, not per party; isolation between
the parties' wires is a property of a particular protocol, not of the routing. A distributed form,
with one register per party, is future work. -/
@[expose] def QMachine.routeCorrupt (C : Finset (Fin n))
    (P : QMachine O LI I (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR)) :
    QMachine O LI I (Sum.elim LP (Sum.elim LP LN))
      (protocolSpec n In Out (RoutedNetQ n In NetQ) (RoutedNetR Out NetR)) where
  State := P.State
  init := P.init
  handle
    | .inl (i, x) => if i ∈ C then pure none else P.handle (.inl (i, x))
    | .inr (.inl (i, x)) =>
        if i ∈ C then
          (Sum.inl <$> P.handle (.inl (i, x)) :
            StateT P.State (ProbOracleComp (QPorts (O ⊕ LP (i, x)) LI I)) (RoutedNetR Out NetR))
        else pure (.inl none)
    | .inr (.inr q) =>
        (Sum.inr <$> P.handle (.inr q) :
          StateT P.State (ProbOracleComp (QPorts (O ⊕ LN q) LI I)) (RoutedNetR Out NetR))

section RouteCorrupt

variable (C : Finset (Fin n))
  (P : QMachine O LI I (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR))

/-- An honest party's input reaches the protocol. -/
@[simp] theorem QMachine.routeCorrupt_handle_inl_of_notMem {i : Fin n} (hi : i ∉ C) (x : In) :
    (P.routeCorrupt C).handle (.inl (i, x)) = P.handle (.inl (i, x)) := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- A corrupted party's input is refused: the adversary speaks for that party. -/
@[simp] theorem QMachine.routeCorrupt_handle_inl_of_mem {i : Fin n} (hi : i ∈ C) (x : In) :
    (P.routeCorrupt C).handle (.inl (i, x)) = pure none := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- The adversary's input for a corrupted party reaches the protocol, with its lending. -/
@[simp] theorem QMachine.routeCorrupt_handle_inr_inl_of_mem {i : Fin n} (hi : i ∈ C) (x : In) :
    (P.routeCorrupt C).handle (.inr (.inl (i, x))) =
      (Sum.inl <$> P.handle (.inl (i, x)) :
        StateT P.State (ProbOracleComp (QPorts (O ⊕ LP (i, x)) LI I)) (RoutedNetR Out NetR)) := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- The adversary's input for an honest party is refused. -/
@[simp] theorem QMachine.routeCorrupt_handle_inr_inl_of_notMem {i : Fin n} (hi : i ∉ C)
    (x : In) : (P.routeCorrupt C).handle (.inr (.inl (i, x))) = pure (.inl none) := by
  simp only [QMachine.routeCorrupt, hi, ↓reduceIte]
  rfl

/-- A network call reaches the protocol's network port, with its lending. -/
@[simp] theorem QMachine.routeCorrupt_handle_inr_inr (q : NetQ) :
    (P.routeCorrupt C).handle (.inr (.inr q)) =
      (Sum.inr <$> P.handle (.inr q) :
        StateT P.State (ProbOracleComp (QPorts (O ⊕ LN q) LI I)) (RoutedNetR Out NetR)) :=
  rfl

/-- Running `QMachine.routeCorrupt` on an honest party forwards the activation unchanged. -/
theorem QMachine.routeCorrupt_handle_inl_of_notMem_run {i : Fin n} (hi : i ∉ C) (x : In)
    (s : (P.routeCorrupt C).State) :
    StateT.run (α := Option Out) ((P.routeCorrupt C).handle (.inl (i, x))) s =
      (P.handle (.inl (i, x))).run s :=
  congrArg (fun m => StateT.run m s) (QMachine.routeCorrupt_handle_inl_of_notMem C P hi x)

/-- Running `QMachine.routeCorrupt` on a corrupted party directly returns `none`. -/
theorem QMachine.routeCorrupt_handle_inl_of_mem_run {i : Fin n} (hi : i ∈ C) (x : In)
    (s : (P.routeCorrupt C).State) :
    StateT.run (α := Option Out) ((P.routeCorrupt C).handle (.inl (i, x))) s =
      pure ((none : protocolSpec n In Out (RoutedNetQ n In NetQ)
        (RoutedNetR Out NetR) (.inl (i, x))), s) :=
  congrArg (fun m => StateT.run m s) (QMachine.routeCorrupt_handle_inl_of_mem C P hi x)

/-- Running `QMachine.routeCorrupt` on an adversary's corrupted-party call maps the reply with
`Sum.inl`. -/
theorem QMachine.routeCorrupt_handle_inr_inl_of_mem_run {i : Fin n} (hi : i ∈ C) (x : In)
    (s : (P.routeCorrupt C).State) :
    StateT.run (α := Option Out ⊕ NetR) ((P.routeCorrupt C).handle (.inr (.inl (i, x)))) s =
      Functor.map
        (f := ProbOracleComp
          (QPorts (O ⊕ Sum.elim LP (Sum.elim LP LN) (.inr (.inl (i, x)))) LI I))
        (α := Option Out × (P.routeCorrupt C).State)
        (β := protocolSpec n In Out (RoutedNetQ n In NetQ)
          (RoutedNetR Out NetR) (.inr (.inl (i, x))) × (P.routeCorrupt C).State)
        (fun r => (Sum.inl r.1, r.2))
        (StateT.run (σ := (P.routeCorrupt C).State) (α := Option Out)
          (P.handle (.inl (i, x))) s) :=
  (congrArg (fun m => StateT.run m s) (QMachine.routeCorrupt_handle_inr_inl_of_mem C P hi x)).trans
    (StateT.run_map (m := ProbOracleComp _) Sum.inl (P.handle (.inl (i, x))) s)

/-- Running `QMachine.routeCorrupt` on an adversary's honest-party call returns `.inl none`. -/
theorem QMachine.routeCorrupt_handle_inr_inl_of_notMem_run {i : Fin n} (hi : i ∉ C) (x : In)
    (s : (P.routeCorrupt C).State) :
    StateT.run (α := Option Out ⊕ NetR) ((P.routeCorrupt C).handle (.inr (.inl (i, x)))) s =
      pure ((.inl none : protocolSpec n In Out (RoutedNetQ n In NetQ)
        (RoutedNetR Out NetR) (.inr (.inl (i, x)))), s) :=
  congrArg (fun m => StateT.run m s) (QMachine.routeCorrupt_handle_inr_inl_of_notMem C P hi x)

/-- Running `QMachine.routeCorrupt` on a native network call maps the reply with `Sum.inr`. -/
theorem QMachine.routeCorrupt_handle_inr_inr_run (q : NetQ) (s : (P.routeCorrupt C).State) :
    StateT.run (α := Option Out ⊕ NetR) ((P.routeCorrupt C).handle (.inr (.inr q))) s =
      Functor.map
        (f := ProbOracleComp (QPorts (O ⊕ Sum.elim LP (Sum.elim LP LN) (.inr (.inr q))) LI I))
        (α := NetR × (P.routeCorrupt C).State)
        (β := protocolSpec n In Out (RoutedNetQ n In NetQ)
          (RoutedNetR Out NetR) (.inr (.inr q)) × (P.routeCorrupt C).State)
        (fun r => (Sum.inr r.1, r.2))
        (StateT.run (σ := (P.routeCorrupt C).State) (α := NetR) (P.handle (.inr q)) s) :=
  StateT.run_map (m := ProbOracleComp _) Sum.inr (P.handle (.inr q)) s

end RouteCorrupt

variable {SubIn SubOut NQ NR : Type} {LS : Fin n × SubIn → Type} {LNQ : NQ → Type}

/-- `liftParty` of `CslibFrontier.Crypto.Protocols.UC.Composition`: the subroutine's party port,
among the ports of a protocol, keeping its lending. -/
@[expose] def liftSub {V : Type} :
    (q : QOp V ⊕ (Σ g : Fin n × SubIn, LS g ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR))
        ((QPorts V LS (partySpec n SubIn SubOut)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)) (.inl op)
  | .inr ⟨g, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)) (.inr ⟨.inl g, e⟩)

/-- `hybridWrap` of `CslibFrontier.Crypto.Protocols.UC.Composition`: the hybrid protocol's
subroutine calls go to the party port of an imported protocol, whose network port is exposed beside
the hybrid protocol's own, re-lent. -/
@[expose] def QMachine.hybridWrap
    (M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)) :
    QMachine O (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR)
      (Sum.elim LP (Sum.elim LN LNQ)) (protocolSpec n In Out (NetQ ⊕ NQ) (NetR ⊕ NR)) where
  State := M.State
  init := M.init
  handle
    | .inl p => fun s => ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR))
        ((M.handle (.inl p)).run s)
    | .inr (.inl q) => fun s => ProbOracleComp.simulate (liftSub (SubOut := SubOut) (NR := NR))
        (((Sum.inl <$> M.handle (.inr q) :
          StateT M.State (ProbOracleComp (QPorts (O ⊕ LN q) LS (partySpec n SubIn SubOut)))
            (NetR ⊕ NR))).run s)
    | .inr (.inr q) => StateT.lift (Sum.inr <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ LNQ q) (Sum.elim LS LNQ) (protocolSpec n SubIn SubOut NQ NR))
        (.inr ⟨.inr q, Function.Embedding.inr⟩))

end UC

/-! ### Classical machines -/

namespace QMachine

/-- `QMachine.liftRight` of a classical machine is the classical `Machine.liftRight`. -/
theorem liftRight_ofMachine (LL L : ιL → Type) [∀ p, IsEmpty (LL p)] [∀ r, IsEmpty (LR r)]
    (M : Machine R E) :
    (ofMachine LR LE M).liftRight LL L =
      ofMachine (Sum.elim LL LR) (Sum.elim LL LE) (Machine.liftRight L M) := by
  change QMachine.mk M.State M.init _ = QMachine.mk M.State M.init _
  congr 1
  funext q s
  rcases q with p | q
  · exact (bind_query_eq_liftC _ _ _).trans rfl
  · refine (ProbOracleComp.simulate_simulate _ _ _).trans (Eq.trans ?_
      ((ProbOracleComp.simulate_simulate _ _ _).symm.trans
        (congrArg (ProbOracleComp.simulate _)
          (Machine.liftRightProgram_eq_simulate L _).symm)))
    exact congrArg (fun h => ProbOracleComp.simulate h _) (funext fun i =>
      (ProbOracleComp.simulate_query (liftImports LL L) _).trans
        (ProbOracleComp.simulate_query
          (liftC (V := Empty ⊕ LE q) (L := Sum.elim LL LR) (Q := L ⊕ₒ R)) (Sum.inr i)).symm)

/-- `QMachine.routeCorrupt` of a classical machine is the classical `routeCorrupt`. -/
theorem routeCorrupt_ofMachine {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type}
    {LN : NetQ → Type} [∀ i, IsEmpty (LI i)] (C : Finset (Fin n))
    (P : Machine I (protocolSpec n In Out NetQ NetR)) :
    (ofMachine LI (Sum.elim LP LN) P).routeCorrupt C =
      ofMachine LI (Sum.elim LP (Sum.elim LP LN)) (UC.routeCorrupt C P) := by
  change QMachine.mk P.State P.init _ = QMachine.mk P.State P.init _
  congr 1
  funext q s
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C <;> simp only [UC.routeCorrupt, hi, ↓reduceIte] <;> rfl
  · by_cases hi : i ∈ C <;> simp only [UC.routeCorrupt, routeNet, hi, ↓reduceIte]
    · exact (StateT.run_map (m := ProbOracleComp _) _ _ _).trans
        ((ProbOracleComp.simulate_map _ _ _).symm.trans
        (congrArg (ProbOracleComp.simulate _) (StateT.run_map (m := ProbOracleComp _) _ _ _).symm))
    · rfl
  · exact (StateT.run_map (m := ProbOracleComp _) _ _ _).trans
      ((ProbOracleComp.simulate_map _ _ _).symm.trans
      (congrArg (ProbOracleComp.simulate _) (StateT.run_map (m := ProbOracleComp _) _ _ _).symm))

/-- **Routing a composition routes its outer machine**: corruption routing of `M.comp P` is the
routed `M` composed with `P`, as the classical `Cslib.Crypto.Protocols.UC.routeCorrupt_comp`.
Routing acts on the exports only, and those are `M`'s. -/
theorem routeCorrupt_comp {n : ℕ} {In Out NetQ NetR : Type} {LP : Fin n × In → Type}
    {LN : NetQ → Type} {OP ιJ : Type} {LJ : ιJ → Type} {J : ιJ → Type} (C : Finset (Fin n))
    (M : QMachine O LJ J (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR))
    (P : QMachine OP LI I LJ J) :
    (M.comp P).routeCorrupt C = (M.routeCorrupt C).comp P := by
  have key : ∀ q (s : M.State × P.State), (((M.comp P).routeCorrupt C).handle q).run s =
      (((M.routeCorrupt C).comp P).handle q).run s := by
    rintro (⟨i, x⟩ | ⟨i, x⟩ | q) s
    · by_cases hi : i ∈ C
      · refine (QMachine.routeCorrupt_handle_inl_of_mem_run C (M.comp P) hi x s).trans
          (Eq.trans ?_ (QMachine.comp_handle_run (M.routeCorrupt C) P (.inl (i, x)) s).symm)
        rw [QMachine.routeCorrupt_handle_inl_of_mem_run C M hi]
        simp only [ProbOracleComp.simulate_pure, Machine.runFrom_pure, map_pure]
        rfl
      · refine (QMachine.routeCorrupt_handle_inl_of_notMem_run C (M.comp P) hi x s).trans
          (Eq.trans ?_ (QMachine.comp_handle_run (M.routeCorrupt C) P (.inl (i, x)) s).symm)
        rw [QMachine.routeCorrupt_handle_inl_of_notMem_run C M hi]
        exact QMachine.comp_handle_run M P (.inl (i, x)) s
    · by_cases hi : i ∈ C
      · refine (QMachine.routeCorrupt_handle_inr_inl_of_mem_run C (M.comp P) hi x s).trans
          (Eq.trans ?_ (QMachine.comp_handle_run_below (M.routeCorrupt C) P
            (.inr (.inl (i, x))) s).symm)
        rw [QMachine.routeCorrupt_handle_inr_inl_of_mem_run C M hi]
        refine (congrArg _ (QMachine.comp_handle_run_below M P (.inl (i, x)) s)).trans ?_
        refine (Functor.map_map _ _ _).trans
          (Eq.trans ?_ (congrArg _ (Machine.runFrom_map (P.below O _) _ _ s.2).symm))
        refine Eq.trans ?_ (Functor.map_map (f := ProbOracleComp _) _ _ _).symm
        exact congrArg (· <$> _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
      · refine (QMachine.routeCorrupt_handle_inr_inl_of_notMem_run C (M.comp P) hi x s).trans
          (Eq.trans ?_ (QMachine.comp_handle_run (M.routeCorrupt C) P (.inr (.inl (i, x))) s).symm)
        rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem_run C M hi]
        simp only [ProbOracleComp.simulate_pure, Machine.runFrom_pure, map_pure]
        rfl
    · refine (QMachine.routeCorrupt_handle_inr_inr_run C (M.comp P) q s).trans
        (Eq.trans ?_ (QMachine.comp_handle_run_below (M.routeCorrupt C) P (.inr (.inr q)) s).symm)
      rw [QMachine.routeCorrupt_handle_inr_inr_run C M q]
      refine (congrArg _ (QMachine.comp_handle_run_below M P (.inr q) s)).trans ?_
      refine (Functor.map_map _ _ _).trans
        (Eq.trans ?_ (congrArg _ (Machine.runFrom_map (P.below O _) _ _ s.2).symm))
      refine Eq.trans ?_ (Functor.map_map (f := ProbOracleComp _) _ _ _).symm
      exact congrArg (· <$> _) (funext fun ⟨⟨_, _⟩, _⟩ => rfl)
  exact congrArg (QMachine.mk (M.comp P).State (M.comp P).init) (funext fun q => funext (key q))

/-- Renaming the wires commutes with sending the imports to the right summand. -/
private theorem simulate_wireMap_liftImports (LL : ιL → Type) (L : ιL → Type) {V V' β : Type}
    (g : V ↪ V') (p : ProbOracleComp (QPorts V LR R) β) :
    ProbOracleComp.simulate (wireMap g) (ProbOracleComp.simulate (liftImports LL L) p) =
      ProbOracleComp.simulate (liftImports LL L) (ProbOracleComp.simulate (wireMap g) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨r, e⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

/-- The lifted inner machine below an outer activation is the inner machine below it, with the
imports sent to the right summand. -/
private theorem liftRight_below_runFrom (LL : ιL → Type) (L : ιL → Type) {OA OP ιJ : Type}
    {LJ : ιJ → Type} {J : ιJ → Type} (P : QMachine OP LR R LJ J) {Lw V β : Type}
    (ρ : (OA ⊕ OP) ⊕ Lw ↪ V) (X : ProbOracleComp (QPorts (OA ⊕ Lw) LJ J) β) (s : P.State) :
    ((P.liftRight LL L).below OA ρ).runFrom (ProbOracleComp.simulate (liftImports LL L) X) s =
      ProbOracleComp.simulate (liftImports LL L) ((P.below OA ρ).runFrom X s) := by
  refine (Machine.runFrom_simulate_left ((P.liftRight LL L).below OA ρ) (P.below OA ρ) _root_.id
    (liftImports LL L) (liftImports LL L) (fun q s => ?_) X s).trans (id_map _)
  rcases q with op | ⟨j, f⟩ <;> refine (Machine.runFrom_query _ _ _).trans ?_
  · refine (below_handle_inl _ _ _ _ _).trans ?_
    rw [below_handle_inl, ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
    exact (id_map _).symm
  · exact (simulate_wireMap_liftImports LL L _ _).trans (id_map _).symm

/-- **Lifting a composition lifts both machines**: passing the port `L` through `A.comp P` is
passing it through `A` and then through `P`, as the classical `Machine.liftRight_comp`. -/
theorem liftRight_comp (LL : ιL → Type) (L : ιL → Type) {OA OP ιJ : Type} {LJ : ιJ → Type}
    {J : ιJ → Type} (A : QMachine OA LJ J LE E) (P : QMachine OP LR R LJ J) :
    (A.comp P).liftRight LL L = (A.liftRight LL L).comp (P.liftRight LL L) := by
  have key : ∀ q (s : A.State × P.State), (((A.comp P).liftRight LL L).handle q).run s =
      (((A.liftRight LL L).comp (P.liftRight LL L)).handle q).run s := by
    rintro (p | q) s
    · erw [liftRight_handle_inl]
    · erw [liftRight_handle_inr, comp_handle_run_below, comp_handle_run_below,
        liftRight_handle_inr, ProbOracleComp.simulate_map, liftRight_below_runFrom]
      rfl
  exact congrArg (QMachine.mk (A.comp P).State (A.comp P).init) (funext fun q => funext (key q))

end QMachine

/-! ### Budgets

Every private sample and every port call contributes to the budget. A forwarded call costs one
call, and replacing each import by a single call preserves the bound
(`ProbOracleComp.isQueryBounded_simulate_withSamples`). -/

section Budgets

/-- Post-processing an activation keeps its budget. -/
private theorem isQueryBounded_run_map {ι σ α β : Type} {spec : ι → Type}
    {x : StateT σ (ProbOracleComp spec) α} {f : α → β} {s : σ} {m : ℕ}
    (hx : OracleComp.IsQueryBounded (x.run s) m) :
    OracleComp.IsQueryBounded ((f <$> x).run s) m := by
  rw [StateT.run_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr hx

/-- A post-processed activation, substituted by single calls, keeps its budget. -/
private theorem isQueryBounded_simulate_run_map {ι ι' σ α β : Type} {spec : ι → Type}
    {spec' : ι' → Type} {h : (q : ι) → ProbOracleComp spec' (spec q)}
    (hh : ∀ q, OracleComp.IsQueryBounded (h q) 1) {x : StateT σ (ProbOracleComp spec) α}
    {f : α → β} {s : σ} {m : ℕ} (hx : OracleComp.IsQueryBounded (x.run s) m) :
    OracleComp.IsQueryBounded (ProbOracleComp.simulate h ((f <$> x).run s)) m := by
  rw [StateT.run_map, ProbOracleComp.simulate_map]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.isQueryBounded_simulate_withSamples hh hx)

namespace QMachine

/-- Lifting a machine with budget `t` past a port gives budget `t + 1`, as
`Machine.isBounded_liftRight`: a call of the port passes through as one call. -/
theorem isBounded_liftRight (LL : ιL → Type) (L : ιL → Type) {M : QMachine O LR R LE E} {t : ℕ}
    (h : M.IsBounded t) : (M.liftRight LL L).IsBounded (t + 1) := by
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  cases q with
  | inl p =>
    exact (ProbOracleComp.isQueryBounded_run_lift_query _ s).mono (Nat.le_add_left 1 t)
  | inr q =>
    rw [liftRight_handle_inr]
    exact (ProbOracleComp.isQueryBounded_simulate_withSamples
       (fun q => by
      rcases q with op | ⟨g, e⟩ <;> exact OracleComp.IsCostBounded.query _)
      (h.2 q s)).mono (Nat.le_succ t)

end QMachine

section UC

variable {n : ℕ} {In Out NetQ NetR SubIn SubOut NQ NR : Type} {LP : Fin n × In → Type}
  {LN : NetQ → Type} {LS : Fin n × SubIn → Type} {LNQ : NQ → Type}

/-- Corruption routing adds no call, as `isBounded_routeCorrupt`. -/
theorem QMachine.isBounded_routeCorrupt (C : Finset (Fin n))
    {P : QMachine O LI I (Sum.elim LP LN) (protocolSpec n In Out NetQ NetR)} {t : ℕ}
    (h : P.IsBounded t) : (P.routeCorrupt C).IsBounded t := by
  refine ⟨h.1, fun q s => ?_⟩
  rcases q with ⟨i, x⟩ | ⟨i, x⟩ | q
  · by_cases hi : i ∈ C
    · rw [QMachine.routeCorrupt_handle_inl_of_mem C P hi]
      exact OracleComp.IsCostBounded.pure _ _
    · rw [QMachine.routeCorrupt_handle_inl_of_notMem C P hi]
      exact h.2 _ s
  · by_cases hi : i ∈ C
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_mem C P hi]
      exact isQueryBounded_run_map (h.2 (.inl (i, x)) s)
    · rw [QMachine.routeCorrupt_handle_inr_inl_of_notMem C P hi]
      exact OracleComp.IsCostBounded.pure _ _
  · rw [QMachine.routeCorrupt_handle_inr_inr]
    exact isQueryBounded_run_map (h.2 (.inr q) s)

/-- Wrapping a hybrid protocol with budget `t` gives budget `t + 1`, as `isBounded_hybridWrap`: a
call of the subroutine's network port passes through, re-lent, as one call. -/
theorem QMachine.isBounded_hybridWrap
    {M : QMachine O LS (partySpec n SubIn SubOut) (Sum.elim LP LN)
      (protocolSpec n In Out NetQ NetR)} {t : ℕ} (h : M.IsBounded t) :
    (M.hybridWrap (LNQ := LNQ) (NQ := NQ) (NR := NR)).IsBounded (t + 1) := by
  have hsub : ∀ {V : Type} (q : QOp V ⊕ (Σ g : Fin n × SubIn, LS g ↪ V)),
      OracleComp.IsQueryBounded (liftSub (LNQ := LNQ) (SubOut := SubOut) (NR := NR) q) 1 :=
    fun q => by rcases q with op | ⟨g, e⟩ <;> exact OracleComp.IsCostBounded.query _
  refine ⟨h.1.mono (Nat.le_succ t), fun q s => ?_⟩
  rcases q with p | q | q
  · dsimp only [QMachine.hybridWrap]
    exact (ProbOracleComp.isQueryBounded_simulate_withSamples
      hsub (h.2 (.inl p) s)).mono (Nat.le_succ t)
  · dsimp only [QMachine.hybridWrap]
    exact (isQueryBounded_simulate_run_map hsub (h.2 (.inr q) s)).mono (Nat.le_succ t)
  · exact (ProbOracleComp.isQueryBounded_run_lift_map_query _ _ s).mono (Nat.le_add_left 1 t)

end UC

end Budgets

end Cslib.Crypto.Protocols.UC.Quantum
