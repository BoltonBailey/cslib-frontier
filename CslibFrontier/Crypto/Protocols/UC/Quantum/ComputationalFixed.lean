/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.QPT.Predicates
public import CslibFrontier.Crypto.Protocols.UC.Quantum.Computational

/-!
# Fixed interfaces in computational quantum UC

A fixed port is a constant family of message types. Its wire set can still depend on the
security parameter. The conversions preserve the initialization law, word interpreter and
chosen wire order.

## Main definitions

`Boundary.const`, `Network.const` and `RoutedPort.const` present constant message types.
`Family.const` embeds a fixed-port protocol in such a family.

## Main results

`Profile.eligible_all_const_iff` and `Profile.tests_all_const_iff` recover the original
strict-QPT conditions for fixed interfaces.
-/

public noncomputable section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum DepWordInterface

variable {n : ℕ}

namespace Computational

/-- The empty lending order of a classical port. -/
abbrev noLend {α : Type} (_ : ℕ) (_ : α) : Empty ≃ Fin 0 := Equiv.equivOfIsEmpty _ _

variable {In Out NQ NR Q R : Type} {LP : ℕ → Fin n × In → Type}
  {LN : ℕ → NQ → Type} {LA : ℕ → Q → Type} {cp : ℕ → Fin n × In → ℕ}
  {cn : ℕ → NQ → ℕ} {ca : ℕ → Q → ℕ}
  (party : WordPort (Fin n × In) (Option Out)) (control : WordPort Q R)
  (lendP : ∀ k x, LP k x ≃ Fin (cp k x)) (lendA : ∀ k x, LA k x ≃ Fin (ca k x))
  (net : WordPort NQ NR) (lendN : ∀ k x, LN k x ≃ Fin (cn k x))

variable {U V : ℕ → Type} {L : (k : ℕ) → ℕ → U k → Type}

/-- Use a fixed party port with an arbitrary family of control ports. Only the diagonal
wire order enters the computational certificates. -/
abbrev Boundary.withControl (party : WordPort (Fin n × In) (Option Out))
    (lendP : ∀ k x, LP k x ≃ Fin (cp k x))
    (ctl : Presentation (fun k => L k k) (fun k => netSpec (U k) (V k))) : Boundary n where
  input _ := In
  output _ := Out
  query := U
  reply := V
  partyLend _ := LP
  controlLend := L
  party := ⟨DepWordInterface.const (WordInterface.net party), cp, lendP⟩
  control := ctl

/-- Present a fixed party interface and a fixed adversary control port. -/
abbrev Boundary.const : Boundary n :=
  Boundary.withControl (U := fun _ => Q) (V := fun _ => R) (L := fun _ => LA)
    party lendP ⟨DepWordInterface.const (WordInterface.net control), ca, lendA⟩

/-- Present a fixed raw network interface. -/
abbrev Network.const (LN : ℕ → NQ → Type) (NR : Type) : Network :=
  ⟨fun _ => NQ, fun _ => NR, fun _ => LN⟩

/-- Route party and network requests independently of the external control port. -/
abbrev RoutedPort.withControl (party : WordPort (Fin n × In) (Option Out))
    (lendP : ∀ κ x, LP κ x ≃ Fin (cp κ x))
    (ctl : Presentation (fun κ => L κ κ) (fun κ => netSpec (U κ) (V κ)))
    (net : WordPort NQ NR) (lendN : ∀ κ x, LN κ x ≃ Fin (cn κ x)) :
    RoutedPort (Boundary.withControl (L := L) party lendP ctl) (Network.const LN NR) :=
  ⟨DepWordInterface.const (WordInterface.net (WordPort.sum party net)),
    fun κ => Sum.elim (cp κ) (cn κ), lendSum lendP lendN⟩

/-- The routed fixed port uses the ordinary party/network sum encoding. -/
abbrev RoutedPort.const : RoutedPort (Boundary.const party control lendP lendA)
    (Network.const LN NR) :=
  RoutedPort.withControl (U := fun _ => Q) (V := fun _ => R) (L := fun _ => LA)
    party lendP ⟨DepWordInterface.const (WordInterface.net control), ca, lendA⟩ net lendN

/-- A fixed protocol places no restriction on how the adversary and environment communicate. -/
abbrev Family.withControl {O : ℕ → Type} [∀ k, Wires (O k)]
    (π : QProtocol n In Out NQ NR O LP LN)
    (party : WordPort (Fin n × In) (Option Out)) (lendP : ∀ k x, LP k x ≃ Fin (cp k x))
    (ctl : Presentation (fun k => L k k) (fun k => netSpec (U k) (V k))) :
    Family (Boundary.withControl (L := L) party lendP ctl) (Network.const LN NR) where
  reg _ := O
  protocol _ := π

/-- View a native protocol as a family on constant message types. -/
abbrev Family.const {O : ℕ → Type} [∀ k, Wires (O k)]
    (π : QProtocol n In Out NQ NR O LP LN)
    (party : WordPort (Fin n × In) (Option Out)) (control : WordPort Q R)
    (lendP : ∀ k x, LP k x ≃ Fin (cp k x)) (lendA : ∀ k x, LA k x ≃ Fin (ca k x)) :
    Family (Boundary.const party control lendP lendA) (Network.const LN NR) :=
  Family.withControl (U := fun _ => Q) (V := fun _ => R) (L := fun _ => LA)
    π party lendP ⟨DepWordInterface.const (WordInterface.net control), ca, lendA⟩

/-- On fixed ports the unrestricted profile admits exactly the original QPT adversaries. -/
theorem Profile.eligible_all_const_iff
    (A : QExecAdversary n In Out NQ NR Q R LP LN LA) :
    (Profile.all (RoutedPort.const party control lendP lendA net lendN)).Eligible
      (fun _ => A) ↔
    A.IsQPT (WordInterface.net (WordPort.sum party net)) control (lendSum lendP lendN) lendA :=
  Profile.eligible_all_iff _ _

/-- On fixed ports the unrestricted profile admits exactly the original QPT environments. -/
theorem Profile.tests_all_const_iff
    (A : Adversary (Boundary.const party control lendP lendA) (Network.const LN NR))
    (C : Corruptions n) (Z : QEnvironment n In Out Q R LP LA) :
    (Profile.all (RoutedPort.const party control lendP lendA net lendN)).Tests A C
      (fun _ => Z) ↔ Z.IsQPT (WordInterface.exec party control) (lendSum lendP lendA) :=
  Profile.tests_all_iff _ _ _ _

end Computational
end Cslib.Crypto.Protocols.UC.Quantum
