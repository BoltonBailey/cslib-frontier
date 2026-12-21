/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.UC.Constructions.ReceiverAnd.Protocol

/-!
# Perfect simulation of receiver-output AND

The coupling extracts the second committed table entry and preserves the receiver's choice.
It records the first entry only for a corrupted sender. A finite transition check establishes
the coupling for every query; machine intertwining then applies to arbitrary interactive
environments, including ones with private randomness.
-/

namespace Cslib.Crypto.Protocols.UC.ReceiverAnd

private abbrev RealState := Option Bool × OTState Bool
private abbrev IdealState := SimState × SFEState 2 Bool

/-- The honesty constraints and the public consistency of an OT store reachable by the hybrid. -/
private def valid (C : Finset (Fin 2)) (s : RealState) : Bool :=
  (decide (0 ∈ C) || !(s.2.senderMsgs.any (·.m₀))) &&
  (decide (1 ∈ C) || decide (s.1 = s.2.receiverChoice)) &&
  !(s.2.delivered && s.2.aborted)

/-- The corrupted raw OT ports determine exactly which extra bits the simulator retains. -/
private def projection (C : Finset (Fin 2)) (s : RealState) : IdealState :=
  (⟨if 0 ∈ C then s.2.senderMsgs.map (·.m₀) else none,
    if 1 ∈ C then s.2.receiverChoice else none⟩,
   { inputs := fun i => if i = 0 then s.2.senderMsgs.map (·.m₁) else s.2.receiverChoice
     delivered := fun i => decide (i = 1) && s.2.delivered
     aborted := s.2.aborted })

private abbrev Query := (Fin 2 × SFEInput Bool) ⊕ NetQ
private abbrev Reply := execSpec 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR

private abbrev realMachine (C : Finset (Fin 2)) :=
  corruptRouter C (compose inOT (fot Bool).toProtocol 0 C)

private abbrev idealMachine (C : Finset (Fin 2)) :=
  execMachine functionality.toProtocol simulator 0 C

-- Injective projections into core types for kernel-checked transition certificates, avoiding
-- `import all` on unexposed derived `DecidableEq` instances from OT, SFE, and `Protocol`.
private def replyKey : (q : Query) → Reply q → Nat × Bool × Bool × Bool × Bool
  | .inl _, none | .inr _, .inl none => (0, false, false, false, false)
  | .inl _, some (.output b) | .inr _, .inl (some (.output b)) => (1, b, false, false, false)
  | .inl _, some .aborted | .inr _, .inl (some .aborted) => (2, false, false, false, false)
  | .inr _, .inr (.inl ()) => (3, false, false, false, false)
  | .inr _, .inr (.inr (.inl none)) => (4, false, false, false, false)
  | .inr _, .inr (.inr (.inl (some (.delivered b)))) => (5, b, false, false, false)
  | .inr _, .inr (.inr (.inl (some .aborted))) => (6, false, false, false, false)
  | .inr _, .inr (.inr (.inr .ack)) => (7, false, false, false, false)
  | .inr _, .inr (.inr (.inr (.status s))) =>
    (8, s.senderReady, s.receiverReady, s.delivered, s.aborted)

private theorem replyKey_inj {q : Query} {r t : Reply q} (h : replyKey q r = replyKey q t) :
    r = t := by
  rcases q with ⟨_, _⟩ | _
  · rcases r with _ | (_ | _) <;> rcases t with _ | (_ | _) <;> simp_all [replyKey]
  · rcases r with (_ | (_ | _)) | ⟨⟩ | (_ | (_ | _)) | (⟨_, _, _, _⟩ | _) <;>
      rcases t with (_ | (_ | _)) | ⟨⟩ | (_ | (_ | _)) | (⟨_, _, _, _⟩ | _) <;>
      simp_all [replyKey]

private def idealKey (v : IdealState) :=
  (v.1.firstEntry, v.1.choice, v.2.inputs 0, v.2.inputs 1,
    v.2.delivered 0, v.2.delivered 1, v.2.aborted)

private theorem idealKey_inj {v w : IdealState} (h : idealKey v = idealKey w) : v = w := by
  rcases v with ⟨⟨_, _⟩, ⟨vi, vd, _⟩⟩
  rcases w with ⟨⟨_, _⟩, ⟨wi, wd, _⟩⟩
  simp only [idealKey, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, hi0, hi1, hd0, hd1, rfl⟩ := h
  have hi : vi = wi := funext fun i => by fin_cases i <;> assumption
  have hd : vd = wd := funext fun i => by fin_cases i <;> assumption
  subst wi wd
  rfl

/-- One deterministic activation of each actual linked UC machine. -/
private def agrees (C : Finset (Fin 2)) (q : Query)
    (real : ProbOracleComp OracleSpec.empty (Reply q × RealState))
    (ideal : ProbOracleComp OracleSpec.empty (Reply q × IdealState)) : Bool :=
  match real, ideal with
  | .pure (r, u), .pure (t, v) =>
    decide (replyKey q r = replyKey q t) && valid C u &&
      decide (idealKey v = idealKey (projection C u))
  | _, _ => false

private def checkStep (C : Finset (Fin 2)) (q : Query) (s : RealState) : Bool :=
  !(valid C s) || agrees C q (((realMachine C).handle q).run s)
    (((idealMachine C).handle q).run (projection C s))

private def coalition (sender receiver : Bool) : Finset (Fin 2) :=
  (if sender then {0} else ∅) ∪ (if receiver then {1} else ∅)

private def table (t : Bool × Bool) : OTMessages Bool := ⟨t.1, t.2⟩

private def checkAllStates (q : Query) : Prop :=
  ∀ (c₀ c₁ : Bool) (first : Option Bool) (msg : Option (Bool × Bool))
    (choice : Option Bool) (d a : Bool),
    checkStep (coalition c₀ c₁) q (first, ⟨msg.map table, choice, d, a⟩) = true

private instance (q : Query) : Decidable (checkAllStates q) :=
  inferInstanceAs (Decidable (∀ (_ _ : Bool) (_ : Option Bool) (_ : Option (Bool × Bool))
    (_ : Option Bool) (_ _ : Bool), _))

private theorem checkParty (i : Fin 2) (x : SFEInput Bool) : checkAllStates (.inl (i,x)) := by
  fin_cases i <;> cases x with
  | input b => cases b <;> decide
  | query => decide

private theorem checkRoutedParty (i : Fin 2) (x : SFEInput Bool) :
    checkAllStates (.inr (.inl (i,x))) := by
  fin_cases i <;> cases x with
  | input b => cases b <;> decide
  | query => decide

private theorem checkRawSender (x : OTInput Bool) :
    checkAllStates (.inr (.inr (.inr (.inl (0,x))))) := by
  cases x with
  | send m => obtain ⟨a,b⟩ := m; cases a <;> cases b <;> decide
  | choose b => cases b <;> decide
  | query => decide

private theorem checkRawReceiver (x : OTInput Bool) :
    checkAllStates (.inr (.inr (.inr (.inl (1,x))))) := by
  cases x with
  | send m => obtain ⟨a,b⟩ := m; cases a <;> cases b <;> decide
  | choose b => cases b <;> decide
  | query => decide

private theorem checkSchedule (cmd : OTBackdoor) :
    checkAllStates (.inr (.inr (.inr (.inr cmd)))) := by
  cases cmd <;> decide

private theorem checkEveryQuery (q : Query) : checkAllStates q := by
  rcases q with ⟨i, x⟩ | ⟨⟨i, x⟩ | ⟨u | ⟨⟨i, x⟩ | cmd⟩⟩⟩
  · exact checkParty i x
  · exact checkRoutedParty i x
  · cases u; decide
  · fin_cases i
    · exact checkRawSender x
    · exact checkRawReceiver x
  · exact checkSchedule cmd

private theorem checkStep_true (C : Finset (Fin 2)) (q : Query) (s : RealState) :
    checkStep C q s = true := by
  have hc : coalition (decide (0 ∈ C)) (decide (1 ∈ C)) = C := by
    ext i
    fin_cases i <;> by_cases h₀ : (0 : Fin 2) ∈ C <;> by_cases h₁ : (1 : Fin 2) ∈ C <;>
      simp [coalition, h₀, h₁]
  obtain ⟨first, msgs, b, d, a⟩ := s
  have h := checkEveryQuery q (decide (0 ∈ C)) (decide (1 ∈ C)) first
    (msgs.map fun m => (m.m₀, m.m₁)) b d a
  rw [hc] at h
  cases msgs <;> exact h

private theorem bind_agrees {C : Finset (Fin 2)} {q : Query} {β : Type}
    {real : ProbOracleComp OracleSpec.empty (Reply q × RealState)}
    {ideal : ProbOracleComp OracleSpec.empty (Reply q × IdealState)}
    (h : agrees C q real ideal = true)
    (k : Reply q × RealState → ProbOracleComp OracleSpec.empty β)
    (l : Reply q × IdealState → ProbOracleComp OracleSpec.empty β)
    (hcont : ∀ r s, valid C s = true → k (r, s) = l (r, projection C s)) :
    real >>= k = ideal >>= l := by
  cases real with
  | liftBind => simp [agrees] at h
  | pure u =>
    cases ideal with
    | liftBind => simp [agrees] at h
    | pure v =>
      obtain ⟨r, s⟩ := u
      obtain ⟨t, v⟩ := v
      simp only [agrees, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hr, hs⟩, hv⟩ := h
      rw [replyKey_inj hr, idealKey_inj hv]
      exact hcont t s hs

/-- Every interactive environment, including one that directly activates the corrupted raw OT
ports, has exactly the same execution for the hybrid and the ideal receiver-output AND. -/
public theorem exec_inOT_eq (C : Finset (Fin 2))
    (Z : Environment 2 (SFEInput Bool) (SFEOutput Bool) NetQ NetR) (κ : ℕ) (z : List Bool) :
    exec (compose inOT (fot Bool).toProtocol) (dummyAdversary 2 _ _) C Z κ z =
      exec functionality.toProtocol simulator C Z κ z := by
  rw [exec_dummyAdversary]
  dsimp only [exec, Machine.run, Machine.link]
  congr 1
  change (ProbOracleComp.sample (pure (none, ({} : OTState Bool))) >>= fun s : RealState =>
      Prod.fst <$> (realMachine C).runFrom (Z κ z) s) =
    (ProbOracleComp.sample (pure (({} : SimState), ({} : SFEState 2 Bool))) >>=
      fun s : IdealState => Prod.fst <$> (idealMachine C).runFrom (Z κ z) s)
  rw [ProbOracleComp.sample_pure, ProbOracleComp.sample_pure, pure_bind, pure_bind]
  rw [← bind_pure_comp, ← bind_pure_comp]
  refine Machine.runFrom_intertwine (realMachine C) (idealMachine C) (fun _ => True)
    (fun s t => valid C s = true ∧ t = projection C s) (Z κ z)
    (OracleComp.QueriesSatisfy.of_forall (fun q => by cases q <;> trivial) _)
    (none, {}) ({}, {}) ?_ (fun p => pure p.1) (fun p => pure p.1) (fun _ _ _ _ => rfl) ?_
  · constructor
    · simp [valid]
    · simp only [projection, Option.map_none, ite_self, Bool.and_false]
      rfl
  · intro q s t k l _ h hcont
    obtain ⟨hs, rfl⟩ := h
    have hstep := checkStep_true C q s
    simp only [checkStep, hs, Bool.not_true, Bool.false_or] at hstep
    exact bind_agrees hstep k l fun r s' hs' => hcont r s' _ ⟨hs', rfl⟩

/-- One ideal bit OT realizes one receiver-output AND in the static, call-bounded UC model
with an explicit one-call simulator and zero distinguishing advantage. -/
public theorem realizes_receiverAnd :
    Realizes (compose inOT (fot Bool).toProtocol) functionality := by
  rw [Realizes, emulates_iff_emulatesDummy]
  refine ⟨simulator, 1, simulator_polyBounded, fun _ =>
    ⟨fun _ => 0, negligible_zero, fun C Z _ κ z => ?_⟩⟩
  rw [advantage, exec_inOT_eq, Game.advantage_self]

/-- Substituting any protocol that realizes bit OT preserves the AND realization. -/
public theorem realizes_of_realizes_fot {NQ NR : Type}
    {π : Protocol 2 (OTInput Bool) (OTOutput Bool) NQ NR} (hπ : Realizes π (fot Bool)) :
    Realizes (compose inOT π) functionality :=
  Realizes.compose_trans inOT_polyBounded hπ realizes_receiverAnd

end Cslib.Crypto.Protocols.UC.ReceiverAnd
