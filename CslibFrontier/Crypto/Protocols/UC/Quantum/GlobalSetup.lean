/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.Execution

/-!
# Native quantum UC execution with one global setup

A direct setup call lends the caller's wires to a shared resource. The execution
places the resource below the corruption router and both communication ports,
as in the classical global execution. In particular a direct environment call
leaves the protocol and adversary states untouched.

## Main definitions

* `QGlobalSetup` has persistent classical state and operates only on borrowed wires.
  Its initialization is independent of the corruption set.
* `QGlobalProtocol`, `QGlobalExecAdversary` and `QGlobalEnvironment` give each
  participant access to the same setup. Only the environment supplies initial advice.
* `QMachine.shareRight` exposes the setup alongside the routed protocol.
  `QMachine.gLiftAdversary` forwards party and setup requests and uses
  `liftNetImportsWithG` to route the adversary's own requests.
* `qgExecMachine` links the participants to one setup. `qgExec` gives the output law.

## Main results

* `qgExecMachine_init` describes initialization of the three linked machines.
* `qgExecMachine_host_setup` and `qgExecMachine_host_adv` describe direct setup
  calls and adversary activations with their ordered wire loans.
* `qgExecMachine_host_party_of_notMem` routes an honest party's input.
  `qgExecMachine_host_party_of_mem` returns no reply and leaves the state unchanged
  on a disabled party port.

These laws describe execution with static corruptions. They make no security claim.
-/

public section

namespace Cslib.Crypto.Protocols.UC.Quantum

open Cslib.Quantum

section Share
variable {O : Type} {ιI ιE : Type} {LI : ιI → Type} {I : ιI → Type} {LE : ιE → Type}
  {E : ιE → Type}

namespace QMachine

/-- Expose the imports of `M` on a second port. A call on that port forwards the
caller's loan unchanged and leaves the state of `M` untouched. -/
@[expose] def shareRight (M : QMachine O LI I LE E) :
    QMachine O LI I (Sum.elim LE LI) (E ⊕ₒ I) where
  State := M.State
  init := M.init
  handle
    | .inl e => M.handle e
    | .inr i => StateT.lift (ProbOracleComp.query (spec := QPorts (O ⊕ LI i) LI I)
        (.inr ⟨i, Function.Embedding.inr⟩))

@[simp] theorem shareRight_handle_inl (M : QMachine O LI I LE E) (q : ιE) :
    M.shareRight.handle (.inl q) = M.handle q :=
  rfl

@[simp] theorem shareRight_handle_inr (M : QMachine O LI I LE E) (i : ιI)
    (s : M.shareRight.State) :
    (M.shareRight.handle (.inr i)).run s = (fun a => (a, s)) <$>
      ProbOracleComp.query (spec := QPorts (O ⊕ Sum.elim LE LI (.inr i)) LI I)
        (.inr ⟨i, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end QMachine

end Share

/-! ### Global setups -/

section Global
variable {O : Type}

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type} {ιG : Type} {LG : ιG → Type}
  {GSpec : ιG → Type} {V : Type} {LP : Fin n × In → Type} {LN : NetQ → Type} {LAdv : AdvQ → Type}

/-- Route network calls through the protocol and setup calls directly to the shared
resource. The ordered embedding of the borrowed wires is unchanged in both cases. -/
@[expose] def liftNetImportsWithG :
    (q : QOp V ⊕ (Σ j : NetQ ⊕ ιG, Sum.elim LN LG j ↪ V)) →
      ProbOracleComp
        (QPorts V (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        ((QPorts V (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec)) q)
  | .inl op => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inl op)
  | .inr ⟨.inl nq, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inl (.inr nq), e⟩)
  | .inr ⟨.inr g, e⟩ => ProbOracleComp.query
      (spec := QPorts V (Sum.elim (Sum.elim LP LN) LG)
        (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)) (.inr ⟨.inr g, e⟩)

/-- Run the adversary at its own port and forward party and setup calls with their loans. -/
@[expose] def QMachine.gLiftAdversary
    (A : QMachine O (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR)) :
    QMachine O (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec)
      (Sum.elim (Sum.elim LP LAdv) LG) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) where
  State := A.State
  init := A.init
  handle
    | .inl (.inl p) => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LP p) (Sum.elim (Sum.elim LP LN) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩))
    | .inl (.inr q) => fun s =>
        ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (In := In) (Out := Out) (n := n))
          ((A.handle q).run s)
    | .inr g => StateT.lift (ProbOracleComp.query
        (spec := QPorts (O ⊕ LG g) (Sum.elim (Sum.elim LP LN) LG)
          (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inr g, Function.Embedding.inr⟩))

namespace QMachine

variable (A : QMachine O (Sum.elim LN LG) (netSpec NetQ NetR ⊕ₒ GSpec) LAdv (netSpec AdvQ AdvR))

/-- A party call passes by the adversary, re-lent. -/
@[simp] theorem gLiftAdversary_handle_party (p : Fin n × In)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inl (.inl p))).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ Sum.elim (Sum.elim LP LAdv) LG (.inl (.inl p)))
          (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inl (.inl p), Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

/-- An adversary activation runs the adversary, its network calls going to the protocol's network
port and its calls of the setup to the setup. -/
@[simp] theorem gLiftAdversary_handle_adv (q : AdvQ)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inl (.inr q))).run s =
      ProbOracleComp.simulate (liftNetImportsWithG (LP := LP) (In := In) (Out := Out) (n := n))
        ((A.handle q).run s) :=
  rfl

/-- A call of the setup passes by the adversary, re-lent. -/
@[simp] theorem gLiftAdversary_handle_setup (g : ιG)
    (s : (A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).State) :
    ((A.gLiftAdversary (LP := LP) (In := In) (Out := Out)).handle (.inr g)).run s =
      (fun a => (a, s)) <$> ProbOracleComp.query
        (spec := QPorts (O ⊕ Sum.elim (Sum.elim LP LAdv) LG (.inr g))
          (Sum.elim (Sum.elim LP LN) LG) (protocolSpec n In Out NetQ NetR ⊕ₒ GSpec))
        (.inr ⟨.inr g, Function.Embedding.inr⟩) :=
  (StateT.run_lift _ _).trans (bind_pure_comp _ _)

end QMachine

end Global

/-! ### Participants -/

section Participants

variable (n : ℕ) (In Out NetQ NetR AdvQ AdvR : Type) {ιG : Type}

/-- A shared resource at each security parameter. Its classical state persists across
calls. A request `g` lends the resource `LG κ g` wires for that activation. The resource
has no private wires and its initialization is independent of the corruption set. -/
abbrev QGlobalSetup (LG : ℕ → ιG → Type) (GSpec : ιG → Type) : Type 1 :=
  (κ : ℕ) → QMachine Empty (fun _ : Empty => Empty) OracleSpec.empty (LG κ) GSpec

/-- A protocol whose party and network handlers can call the shared setup. -/
abbrev QGlobalProtocol (LG : ℕ → ιG → Type) (GSpec : ιG → Type) (O : ℕ → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) : Type 1 :=
  (κ : ℕ) → Finset (Fin n) →
    QMachine (O κ) (LG κ) GSpec (Sum.elim (LP κ) (LN κ)) (protocolSpec n In Out NetQ NetR)

/-- An adversary with access to the routed network port and a direct setup port. -/
abbrev QGlobalExecAdversary (LG : ℕ → ιG → Type) (GSpec : ιG → Type)
    (LP : ℕ → Fin n × In → Type) (LN : ℕ → NetQ → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QAdversary n AdvQ AdvR (netSpec (RoutedNetQ n In NetQ) (RoutedNetR Out NetR) ⊕ₒ GSpec)
    (fun κ => Sum.elim (Sum.elim (LP κ) (LN κ)) (LG κ)) LAdv

/-- An environment with party, adversary and direct setup ports. The environment
chooses its initial quantum state and the wires to lend at each call. -/
abbrev QGlobalEnvironment (LG : ℕ → ιG → Type) (GSpec : ιG → Type)
    (LP : ℕ → Fin n × In → Type) (LAdv : ℕ → AdvQ → Type) : Type 1 :=
  QEnvironmentOn (fun κ => Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ))
    (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec)

end Participants

variable {n : ℕ} {In Out NetQ NetR AdvQ AdvR : Type}
  {ιG : Type} {LG : ℕ → ιG → Type} {GSpec : ιG → Type} {O : ℕ → Type}
  {LP : ℕ → Fin n × In → Type} {LN : ℕ → NetQ → Type} {LAdv : ℕ → AdvQ → Type}

/-! ### The execution -/

/-- Connect the adversary and the protocol to one instance of `G`. The environment
can also call that instance directly. Only the adversary and protocol have private registers. -/
@[expose] def qgExecMachine (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (κ : ℕ)
    (C : Finset (Fin n)) :
    QMachine ((A.Reg κ ⊕ O κ) ⊕ Empty) (fun _ : Empty => Empty) OracleSpec.empty
      (Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ)) (execSpec n In Out AdvQ AdvR ⊕ₒ GSpec) :=
  (((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).comp
    ((π κ C).routeCorrupt C).shareRight).comp (G κ)

/-- The distribution of the environment's output bit under static corruptions `C`.
The environment starts in `Z.init κ z`. The other registers start in the all-zero state. -/
@[expose] noncomputable def qgExec [∀ κ, Wires (O κ)] (G : QGlobalSetup LG GSpec)
    (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
    (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv)
    (C : Finset (Fin n)) (Z : QGlobalEnvironment n In Out AdvQ AdvR LG GSpec LP LAdv) (κ : ℕ)
    (z : List Bool) : PMF Bool :=
  (qgExecMachine G π A κ C).run (Z κ z) (Z.init κ z)

/-! ### Stepping the execution

The state is `((sA, sP), sG)`. The environment calls the system on a loan `e` from its
register `WZ`. The two uses of `QMachine.below` locate the setup and protocol inside
the joint register, so each activation acts on the original wires.
-/

section Steps

variable (G : QGlobalSetup LG GSpec) (π : QGlobalProtocol n In Out NetQ NetR LG GSpec O LP LN)
  (A : QGlobalExecAdversary n In Out NetQ NetR AdvQ AdvR LG GSpec LP LN LAdv) (κ : ℕ)
  (C : Finset (Fin n)) {WZ : Type}

/-- Initialize the setup first, then the protocol and finally the adversary. -/
theorem qgExecMachine_init :
    (qgExecMachine G π A κ C).init = do
      let sG ← (G κ).init
      let sP ← (π κ C).init
      let sA ← (A κ C).init
      return ((sA, sP), sG) := by
  change ((G κ).init >>= fun sG => ((π κ C).init >>= fun sP => (A κ C).init >>= fun sA =>
    pure (sA, sP)) >>= fun sAP => pure (sAP, sG)) = _
  simp only [bind_assoc, pure_bind]
  rfl

/-- A direct call activates the setup on the borrowed wires and preserves both
intermediate states. -/
theorem qgExecMachine_host_setup (g : ιG)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inr g) ↪ WZ)
    (s : ((qgExecMachine G π A κ C).host WZ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inr g, e⟩)).run s =
      (fun p => (p.1, (s.1, p.2))) <$> ProbOracleComp.simulate
        (wireMap (innerWires (OA := A.Reg κ ⊕ O κ) (OP := Empty) (L' := LG κ g) (resolve e)
          Function.Embedding.inr))
        (((G κ).handle g).run s.2) := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr]
  erw [show ((((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).comp
      ((π κ C).routeCorrupt C).shareRight).handle (.inr g)).run s.1 =
      (fun a => (a, s.1)) <$> ProbOracleComp.query
        (spec := QPorts ((A.Reg κ ⊕ O κ) ⊕ Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inr g))
          (LG κ) GSpec)
        (.inr ⟨g, Function.Embedding.inr⟩) from rfl]
  erw [Machine.runFrom_map, Machine.runFrom_query, QMachine.below_handle_inr, Functor.map_map]
  rfl

/-- An honest party activation can call the setup and leaves the adversary state unchanged. -/
theorem qgExecMachine_host_party_of_notMem {i : Fin n} (hi : i ∉ C) (x : In)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x))) ↪ WZ)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inl (i, x)), e⟩)).run
        ((sA, sP), sG) =
      (fun ((r, sP'), sG') => (r, ((sA, sP'), sG'))) <$>
        ((G κ).below (A.Reg κ ⊕ O κ) (resolve e)).runFrom (ProbOracleComp.simulate
          (wireMap (innerWires (OA := A.Reg κ) (OP := O κ)
            (L' := Sum.elim (LP κ) (LN κ) (.inl (i, x)))
            (Function.Embedding.refl ((A.Reg κ ⊕ O κ) ⊕
              Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x)))))
            Function.Embedding.inr))
          (((π κ C).handle (.inl (i, x))).run sP)) sG := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below,
    QMachine.gLiftAdversary_handle_party, Machine.runFrom_map, Machine.runFrom_map,
    Machine.runFrom_query, QMachine.below_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inl_of_notMem C _ hi, Machine.runFrom_map]
  simp only [Functor.map_map]
  rfl

/-- A direct call to a corrupted party returns `none` and leaves the entire state unchanged. -/
theorem qgExecMachine_host_party_of_mem {i : Fin n} (hi : i ∈ C) (x : In)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inl (i, x))) ↪ WZ)
    (s : ((qgExecMachine G π A κ C).host WZ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inl (i, x)), e⟩)).run s =
      pure (none, s) := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below,
    QMachine.gLiftAdversary_handle_party, Machine.runFrom_map, Machine.runFrom_map,
    Machine.runFrom_query, QMachine.below_handle_inr, QMachine.shareRight_handle_inl,
    QMachine.routeCorrupt_handle_inl_of_mem C _ hi]
  rfl

/-- Run an adversary activation with access to the routed protocol and shared setup. -/
theorem qgExecMachine_host_adv (a : AdvQ)
    (e : Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inr a)) ↪ WZ)
    (sA : (A κ C).State) (sP : (π κ C).State) (sG : (G κ).State) :
    (((qgExecMachine G π A κ C).host WZ).handle (.inr ⟨.inl (.inr a), e⟩)).run ((sA, sP), sG) =
      Equiv.prodAssoc _ _ _ <$> ((G κ).below (A.Reg κ ⊕ O κ) (resolve e)).runFrom
        (Equiv.prodAssoc _ _ _ <$> Machine.runFrom
          (((π κ C).routeCorrupt C).shareRight.below (A.Reg κ) (Function.Embedding.refl
            ((A.Reg κ ⊕ O κ) ⊕ Sum.elim (Sum.elim (LP κ) (LAdv κ)) (LG κ) (.inl (.inr a)))))
          ((((A κ C).gLiftAdversary (LP := LP κ) (In := In) (Out := Out)).handle
            (.inl (.inr a))).run sA) sP) sG := by
  unfold qgExecMachine
  erw [QMachine.host_comp_handle_inr, QMachine.comp_handle_run_below]

end Steps

end Cslib.Crypto.Protocols.UC.Quantum
