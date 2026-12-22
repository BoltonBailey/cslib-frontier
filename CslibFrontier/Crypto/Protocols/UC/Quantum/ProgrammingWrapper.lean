/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Quantum.GlobalSetup.Authenticated
public import CslibFrontier.Crypto.Protocols.UC.Quantum.ProgrammableRO

/-!
# Stateless programming at an ideal functionality's position

The simulator may ask the ideal functionality to program the shared oracle. It
supplies a batch of typed assignments. The wrapper fixes the session when it is
constructed, so the request cannot name another session.

* `controller_private` excludes the controller from direct calls by the adversary
  and environment, even under full party corruption.
* `wrap_program` shows which origin the execution stamps on a forwarded request.
  Repeated batches are allowed and leave the functionality's state unchanged.
* `wrap_input` and `wrap_control` preserve ordinary inputs and scheduling commands.
* `wrap_isBounded` counts calls. It does not bound the length of a batch.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC.Quantum

/-- Run an ideal functionality at a global boundary without using the setup.
This gives the ordinary input and control calls against which we compare the wrapper. -/
def QIdealFunctionality.toQGlobalProtocol {n : ℕ} {In Out BackQ BackR ιG : Type}
    {LP : ℕ → Fin n × In → Type} {LB : ℕ → BackQ → Type}
    {LG : ℕ → ιG → Type} {GSpec : ιG → Type}
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) :
    QGlobalProtocol n In Out BackQ BackR LG GSpec (fun _ => Empty) LP LB :=
  fun k C => {
    State := F.State
    init := F.init k C
    handle
      | .inl (i, x) => fun st => ProbOracleComp.simulate lentOp ((F.onInput k i x).run st)
      | .inr q => fun st => ProbOracleComp.simulate lentOp ((F.onBackdoor k q).run st) }

end Cslib.Crypto.Protocols.UC.Quantum

namespace Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO

open Cslib.Quantum
open Cslib.Crypto.Protocols.UC.GlobalPort
open UC.ProgrammableRO (Position Writes)

variable {n : ℕ} {Sid X In Out BackQ BackR : Type} {V : X → Type}
  {LP : ℕ → Fin n × In → Type} {LB : ℕ → BackQ → Type}

/-- Reserve the functionality and all party positions of a session. -/
def held (s : Sid) (n : ℕ) : Set (Position Sid n) := { i | i.sid = s }

/-- Different SIDs suffice for the reservation premise of a replacement. -/
theorem disjoint {s t : Sid} (h : s ≠ t) (n : ℕ) : Disjoint (held s n) (held t n) :=
  Set.disjoint_left.mpr fun _ hs ht => h (Eq.trans (Eq.symm hs) ht)

/-- Another controller is accessible to a surrounding execution. -/
theorem outside_controller {s t : Sid} (h : s ≠ t) (C : Finset (Fin n)) :
    Caller.component ⟨t, none⟩ ∈ outside (held s n) Position.party C := by
  intro ht
  exact (h (Eq.symm ht)).elim

/-- Full party corruption still does not delegate the functionality's position. -/
theorem controller_private (s : Sid) (C : Finset (Fin n)) :
    Caller.component ⟨s, none⟩ ∉ access (held s n) Position.party C ∧
    Caller.component ⟨s, none⟩ ∉ outside (held s n) Position.party C := by
  refine ⟨no_access_of_unowned rfl _ _, fun h => ?_⟩
  obtain ⟨i, _, hi⟩ := h rfl
  cases hi

/-- A write is classical, whereas an existing backdoor call keeps its original lending. -/
abbrev controlLend (V : X → Type) (LB : ℕ → BackQ → Type) (k : ℕ) :
    BackQ ⊕ Writes V → Type := Sum.elim (LB k) (fun _ => Empty)

/-- There is no SID field in the writes, and no persistent state beyond that of F. -/
def wrap (a b : ℕ) (s : Sid) (V : X → Type)
    (F : QIdealFunctionality n In Out BackQ BackR LP LB) :
    QGlobalProtocol n In Out (BackQ ⊕ Writes V) (BackR ⊕ Bool)
      (fun _ => Inside (held s n) (Lend a b)) (Inside (held s n) (Reply V))
      (fun _ => Empty) LP (controlLend V LB) :=
  fun k C =>
    let base := F.toQGlobalProtocol (LG := fun _ => Inside (held s n) (Lend a b))
      (GSpec := Inside (held s n) (Reply V)) k C
    { State := base.State
      init := base.init
      handle
        | .inl p => base.handle (.inl p)
        | .inr (.inl q) => fun st =>
          Prod.map Sum.inl id <$> (base.handle (.inr q)).run st
        | .inr (.inr w) => fun st =>
          (fun ok => (Sum.inr ok, st)) <$> ProbOracleComp.query
            (spec := QPorts (Empty ⊕ Empty) (Inside (held s n) (Lend a b))
              (Inside (held s n) (Reply V)))
            (.inr ⟨(⟨⟨s, none⟩, rfl⟩, .program w), Function.Embedding.inr⟩) }

variable (a b : ℕ) (s : Sid) (F : QIdealFunctionality n In Out BackQ BackR LP LB)
  (k : ℕ) (C : Finset (Fin n))

/-- Calls from a party have exactly their ordinary ideal semantics. -/
theorem wrap_input (V : X → Type) (p : Fin n × In) (st : F.State) :
    ((wrap a b s V F k C).handle (.inl p)).run st =
      ((F.toQGlobalProtocol (LG := fun _ => Inside (held s n) (Lend a b))
        (GSpec := Inside (held s n) (Reply V)) k C).handle (.inl p)).run st := rfl

/-- The wrapper preserves ordinary control replies and successor state. -/
theorem wrap_control (V : X → Type) (q : BackQ) (st : F.State) :
    ((wrap a b s V F k C).handle (.inr (.inl q))).run st =
      Prod.map Sum.inl id <$> ((F.toQGlobalProtocol (LG := fun _ => Inside (held s n) (Lend a b))
        (GSpec := Inside (held s n) (Reply V)) k C).handle (.inr q)).run st := rfl

/-- After binding, the execution authenticates the control call from this functionality.
Both outcomes leave the ordinary state intact. -/
theorem wrap_program (w : Writes V) (st : F.State) :
    ((Quantum.GlobalPort.bindTarget (LG := fun _ => Lend a b) (B := Reply V)
      (D := held s n) (wrap a b s V F) k C).handle (.inr (.inr w))).run st =
      (fun ok => (Sum.inr ok, st)) <$> ProbOracleComp.query
        (spec := QPorts (Empty ⊕ Empty) (Stamped (Position Sid n) (Lend a b))
          (Stamped (Position Sid n) (Reply V)))
        (.inr ⟨(.component ⟨s, none⟩, .program w), Function.Embedding.inr⟩) := by
  change ProbOracleComp.simulate _ (_ <$> ProbOracleComp.query _) = _
  erw [ProbOracleComp.simulate_map, ProbOracleComp.simulate_query]
  rfl

/-- The forwarding command uses exactly one call for any batch. The existing
functionality's activation bound suffices for all ordinary calls. -/
theorem wrap_isBounded (V : X → Type) (t : ℕ)
    (h : (F.toQGlobalProtocol (LG := fun _ => Inside (held s n) (Lend a b))
      (GSpec := Inside (held s n) (Reply V)) k C).IsBounded t) :
    (wrap a b s V F k C).IsBounded (max t 1) := by
  refine ⟨h.1.mono (le_max_left _ _), ?_⟩
  rintro (p | q | w) st
  · erw [wrap_input]
    exact (h.2 (.inl p) st).mono (le_max_left _ _)
  · erw [wrap_control]
    exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((h.2 (.inr q) st).mono (le_max_left _ _))
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.IsCostBounded.query _).mono (le_max_right _ _))

end Cslib.Crypto.Protocols.UC.Quantum.ProgrammableRO
