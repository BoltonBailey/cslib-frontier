/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup
public import CslibFrontier.Crypto.Protocols.UC.GlobalSetup.Authenticated

/-!
# Authenticated shared setup in quantum UC

A caller selects an origin from the positions available to it. The execution drops
the proof of permission and passes the origin, request and ordered wire loan to the
setup. The permissions come from the classical model. The setup need not inspect
any of the borrowed wires to identify the caller.

## Main definitions

* `bindTarget` restricts the protocol to its reserved positions.
* `bindAdv` renames an adversary's setup requests while retaining its network interface.
* `routeAccess` gives a `ScopedAdv` the adversary origin and the reserved positions
  owned by corrupted parties.
* `bindEnv` installs the environment's view. In `exec` this includes the adversary's
  origins and all positions outside the reservation.

## Main results

* `onRight_wireMap` shows that installing an origin commutes with placing a caller's
  wires in a larger register.
* `stamp_scoped` restricts direct setup calls even after arbitrary replies.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum.GlobalPort

open Cslib.Quantum Cslib.Crypto.Protocols.UC.GlobalPort

section Routing

variable {Q R J V W α : Type} {B L : R → Type} {E K : J → Type}

/-- Rename the setup request, keeping local operations, local calls and wire loans intact. -/
@[expose] def onRight (K E : J → Type) (f : Q → R) :
    (q : QOp V ⊕ (Σ i : J ⊕ Q, Sum.elim K (fun a => L (f a)) i ↪ V)) →
      ProbOracleComp (QPorts V (Sum.elim K L) (E ⊕ₒ B))
        ((QPorts V (Sum.elim K (fun a => L (f a))) (E ⊕ₒ (fun a => B (f a)))) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inl op)
  | .inr ⟨.inl j, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inr ⟨.inl j, e⟩)
  | .inr ⟨.inr q, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim K L) (E ⊕ₒ B)) (.inr ⟨.inr (f q), e⟩)

/-- Stamping and placement commute, including on arbitrary adaptive continuations. -/
theorem onRight_wireMap (f : Q → R) (g : V ↪ W)
    (p : ProbOracleComp (QPorts V (Sum.elim K (fun a => L (f a)))
      (E ⊕ₒ (fun a => B (f a)))) α) :
    ProbOracleComp.simulate (wireMap g)
        (ProbOracleComp.simulate (Quantum.GlobalPort.onRight (B := B) (L := L) K E f) p) =
      ProbOracleComp.simulate (Quantum.GlobalPort.onRight (B := B) (L := L) K E f)
        (ProbOracleComp.simulate (wireMap g) p) := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  refine congrArg (fun h => ProbOracleComp.simulate h p) (funext fun q => ?_)
  rcases q with op | ⟨i | j, e⟩ <;>
    exact (ProbOracleComp.simulate_query _ _).trans (ProbOracleComp.simulate_query _ _).symm

/-- Rename a machine's setup requests, preserving its network calls and private operations. -/
@[expose] def bindAdv {O NQ NR AQ AR : Type} {LN : NQ → Type} {LA : AQ → Type}
    (B L : R → Type) (f : Q → R)
    (A : QMachine O (Sum.elim LN (fun a => L (f a)))
      (netSpec NQ NR ⊕ₒ (fun a => B (f a))) LA (netSpec AQ AR)) :
    QMachine O (Sum.elim LN L) (netSpec NQ NR ⊕ₒ B) LA (netSpec AQ AR) where
  State := A.State
  init := A.init
  handle q s := ProbOracleComp.simulate
    (Quantum.GlobalPort.onRight (B := B) (L := L) LN (netSpec NQ NR) f) ((A.handle q).run s)

end Routing

variable {I Q J V : Type} {B L : Q → Type} {R K : J → Type}
  {n : ℕ} {D : Set I} {owner : I → Option (Fin n)}

/-- Install an authorized origin on the setup port shared with a local interface. -/
abbrev stamp (P : Set (Caller I)) :=
  Quantum.GlobalPort.onRight (V := V) (B := Stamped I B) (L := Stamped I L) K R
    (install (Q := Q) P)

/-- Direct setup calls have a permitted origin for every continuation of the caller,
including continuations after arbitrary replies. -/
theorem stamp_scoped {α : Type} (P : Set (Caller I))
    (x : ProbOracleComp (QPorts V (Sum.elim K (Inside P L)) (R ⊕ₒ Inside P B)) α) :
    ProbOracleComp.QueriesSatisfy (fun q => match q with
      | .inr ⟨.inr r, _⟩ => r.1 ∈ P
      | _ => True)
      (ProbOracleComp.simulate (stamp (R := R) (B := B) (K := K) (L := L) P) x) := by
  apply ProbOracleComp.queriesSatisfy_simulate
  rintro (op | ⟨j | r, e⟩)
  · exact ProbOracleComp.QueriesSatisfy.query trivial
  · exact ProbOracleComp.QueriesSatisfy.query trivial
  · exact ProbOracleComp.QueriesSatisfy.query r.1.property

/-- Install a reserved position of the protocol. -/
@[expose] def component (D : Set I) :
    (q : QOp V ⊕ (Σ i : D × Q, Inside D L i ↪ V)) →
      ProbOracleComp (QPorts V (Stamped I L) (Stamped I B)) ((QPorts V (Inside D L) (Inside D B)) q)
  | .inl op => ProbOracleComp.query (spec := QPorts V (Stamped I L) (Stamped I B)) (.inl op)
  | .inr ⟨r, e⟩ => ProbOracleComp.query (spec := QPorts V (Stamped I L) (Stamped I B))
      (.inr ⟨inside D r, e⟩)

variable {In Out NQ NR AQ AR : Type} {LG : ℕ → Q → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NQ → Type} {LA : ℕ → AQ → Type}

/-- The protocol can originate calls only at positions in its reservation. -/
@[expose] def bindTarget (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B)
    O LP LN) : QGlobalProtocol n In Out NQ NR (fun k => Stamped I (LG k)) (Stamped I B) O LP LN :=
  fun k C => {
    State := (π k C).State
    init := (π k C).init
    handle q s := ProbOracleComp.simulate (component (B := B) (L := LG k) D)
      (((π k C).handle q).run s) }

/-- A single register family and a handler for each static corruption set.
The handler can use the adversary origin and precisely the delegated positions. -/
structure ScopedAdv (n : ℕ) (D : Set I) (owner : I → Option (Fin n)) (In Out NQ NR AQ AR : Type)
    (LG : ℕ → Q → Type) (B : Q → Type) (LP : ℕ → Fin n × In → Type)
    (LN : ℕ → NQ → Type) (LA : ℕ → AQ → Type) where
  /-- Private wires, independent of the corruption set. -/
  Reg : ℕ → Type
  /-- Finite wire layout of the private register. -/
  [wires : ∀ k, Wires (Reg k)]
  /-- Handler with the imports allowed by the current corruption set. -/
  machine : (k : ℕ) → (C : Finset (Fin n)) →
    QMachine (Reg k) (Sum.elim (Sum.elim (LP k) (LN k)) (Inside (access D owner C) (LG k)))
      (netSpec (RoutedNetQ n In NQ) (RoutedNetR Out NR) ⊕ₒ Inside (access D owner C) B)
      (LA k) (netSpec AQ AR)

attribute [instance] ScopedAdv.wires

/-- Route the adversary's permitted direct setup calls without changing its network calls. -/
@[expose] def routeAccess (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA) :
    QGlobalExecAdversary n In Out NQ NR AQ AR (fun k => Stamped I (LG k)) (Stamped I B)
      LP LN LA where
  Reg := A.Reg
  machine k C := Quantum.GlobalPort.bindAdv (Stamped I B) (Stamped I (LG k))
    (install (access D owner C)) (A.machine k C)

/-- Bind the environment separately. It can invoke other controllers even before the
target protocol's first activation. -/
@[expose] def bindEnv (P : Set (Caller I)) (Z : QGlobalEnvironment n In Out AQ AR
    (fun k => Inside P (LG k)) (Inside P B) LP LA) :
    QGlobalEnvironment n In Out AQ AR (fun k => Stamped I (LG k)) (Stamped I B) LP LA where
  Reg := Z.Reg
  init := Z.init
  prog k z := ProbOracleComp.simulate
    (stamp (R := execSpec n In Out AQ AR) (B := B)
      (K := Sum.elim (LP k) (LA k)) (L := LG k) P) (Z k z)

/-- Run the shared execution with one static corruption set for the network router,
the adversary's permissions and the environment's permissions. -/
@[expose] noncomputable def exec [∀ k, Wires (O k)]
    (G : QGlobalSetup (fun k => Stamped I (LG k)) (Stamped I B))
    (π : QGlobalProtocol n In Out NQ NR (fun k => Inside D (LG k)) (Inside D B) O LP LN)
    (A : ScopedAdv n D owner In Out NQ NR AQ AR LG B LP LN LA) (C : Finset (Fin n))
    (Z : QGlobalEnvironment n In Out AQ AR
      (fun k => Inside (outside D owner C) (LG k)) (Inside (outside D owner C) B) LP LA)
    (k : ℕ) (z : List Bool) : PMF Bool :=
  qgExec G (bindTarget (LG := LG) (B := B) (D := D) π) (routeAccess A) C
    (bindEnv (LG := LG) (B := B) (outside D owner C) Z) k z

end Cslib.Crypto.Protocols.UC.Quantum.GlobalPort
