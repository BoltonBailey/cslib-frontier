/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.PPT
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.DependentInterface
public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Lowering
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution

/-!
# Quantum UC environments with security-dependent ports

At each security parameter, the environment uses the corresponding typed ports.
One word program must implement its behavior across the whole family.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC

open Turing.MultiTapeTM

namespace Quantum

open Cslib.Quantum Cslib.Probability

variable {n : ℕ} {O : ℕ → Type} {ιI ιE : ℕ → Type}
  {LI I : (κ : ℕ) → ιI κ → Type} {LE E : (κ : ℕ) → ιE κ → Type}

/-- An environment with security-dependent reply and wire types. -/
structure DepQEnvironmentOn {ι : ℕ → Type}
    (L S : (κ : ℕ) → ι κ → Type) : Type 1 where
  /-- Private wires at each security parameter. -/
  Reg : ℕ → Type
  /-- Layout of the private wires. -/
  [wires : ∀ κ, Wires (Reg κ)]
  /-- Initial device state for the given input word. -/
  init : (κ : ℕ) → List Bool → DeviceState (Wires.card (Reg κ)) Unit Unit
  /-- Interactive program producing the distinguishing bit. -/
  prog : (κ : ℕ) → List Bool → ProbOracleComp (QPorts (Reg κ) (L κ) (S κ)) Bool

attribute [instance] DepQEnvironmentOn.wires

instance {ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type} :
    CoeFun (DepQEnvironmentOn L S)
      (fun Z => (κ : ℕ) → List Bool → ProbOracleComp (QPorts (Z.Reg κ) (L κ) (S κ)) Bool) :=
  ⟨DepQEnvironmentOn.prog⟩

namespace DepQEnvironmentOn

variable {ι : ℕ → Type} {L S : (κ : ℕ) → ι κ → Type}

/-- Take the diagonal of a family with security-dependent typed interfaces.
At parameter `κ`, run the `κ`-th environment at `κ` with its own initial state. -/
abbrev diagonal {ι : ℕ → Type} {S : (κ : ℕ) → ι κ → Type}
    {LL : (κ : ℕ) → ℕ → ι κ → Type}
    (Z : ∀ κ, QEnvironmentOn (LL κ) (S κ)) :
    DepQEnvironmentOn (fun κ => LL κ κ) S where
  Reg κ := (Z κ).Reg κ
  init κ := (Z κ).init κ
  prog κ := Z κ κ

/-- View an environment with fixed request and reply types as a dependent family. -/
abbrev ofFixed {ι : Type} {L : ℕ → ι → Type} {S : ι → Type}
    (Z : QEnvironmentOn L S) : DepQEnvironmentOn L (fun _ => S) :=
  diagonal (ι := fun _ => ι) (S := fun _ => S) (LL := fun _ => L) (fun _ => Z)

/-- A single uniform controller and elementary gates, with a condition on the chosen
wire placement. The placement and program are fixed before the auxiliary input and
reply bound. The predicate `allowed` is the only constraint on the initial state.
For example, `IsQPT` requires zero initialization at every parameter and input. -/
@[expose]
def HasQPTController (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S)
    {cardS : ∀ κ, ι κ → ℕ} (lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s))
    (allowed : (∀ κ, WirePos (Z.Reg κ)) → Prop) : Prop :=
  ∃ own : ∀ κ, WirePos (Z.Reg κ),
    IsOraclePPTOn (Operation := DeviceOperation ⊕ iS.Channel) encEnvParam encBool (fun e =>
      qLowerWith (iS.atParam e.secParam) (lendS e.secParam) (own e.secParam)
        e.replyBound (Z e.secParam e.aux)) ∧
    (∀ κ z, OracleComp.QueriesSatisfy IsElementaryReq (Z κ z)) ∧
    allowed own

/-- One strict oracle-PPT interpreter runs all lowered programs, uniformly over the
security parameter, auxiliary input and imported reply bound. Every unitary is elementary,
and every wire starts at zero. -/
@[expose]
def IsQPT (Z : DepQEnvironmentOn L S) (iS : DepWordInterface S) {cardS : ∀ κ, ι κ → ℕ}
    (lendS : ∀ κ s, L κ s ≃ Fin (cardS κ s)) : Prop :=
  Z.HasQPTController iS lendS fun _ => ∀ κ z, Z.init κ z = basis fun _ => false

/-- Link against the machine at the same security parameter, using the
native hosted machine and adjoining its fresh zero register. -/
@[expose]
def link [∀ κ, Wires (O κ)] (Z : DepQEnvironmentOn LE E)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) (I κ) (LE κ) (E κ))
    (C : Finset (Fin n)) : DepQEnvironmentOn LI I where
  Reg κ := Z.Reg κ ⊕ O κ
  init κ z := zeroExtend (Z.init κ z) (Wires.card (O κ))
  prog κ z := ((M κ C).host (Z.Reg κ)).link (Z κ z)

end DepQEnvironmentOn

/-- Link a fixed-port environment through the same hosted machine as for growing ports. -/
@[expose]
def QEnvironmentOn.link {ι ιI : Type} {L : ℕ → ι → Type} {S : ι → Type}
    {LI : ℕ → ιI → Type} {I : ιI → Type} [∀ κ, Wires (O κ)] (Z : QEnvironmentOn L S)
    (M : (κ : ℕ) → Finset (Fin n) → QMachine (O κ) (LI κ) I (L κ) S) (C : Finset (Fin n)) :
    QEnvironmentOn LI I :=
  let linked := (DepQEnvironmentOn.ofFixed Z).link (I := fun _ => I) M C
  { Reg := linked.Reg, init := linked.init, prog := linked.prog }

end Quantum
end Cslib.Crypto.Protocols.UC
end
