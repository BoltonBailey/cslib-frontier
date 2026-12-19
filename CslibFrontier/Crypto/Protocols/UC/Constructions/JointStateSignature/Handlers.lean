/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Defs
import CslibFrontier.Crypto.Protocols.UC.Norm

/-!
# Joint-state signatures: the activations of the two executions

The proof that the joint-state signature protocol realizes the multi-session signature
functionality compares two closed machines: the protocol `jucSigProtocol` behind static-corruption
routing (`jucRealMachine`), which is its execution with the dummy adversary, and the multi-session
functionality with the simulator `jucSigSim` (`jucIdealMachine`). Both machines are deterministic.
This module shows that an activation of either machine returns the value of the corresponding
function of `CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Defs.lean`.

The statements are library infrastructure for the proof in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature.lean`; they are not results
of the literature.

## Main definitions

* `Cslib.Crypto.Protocols.UC.jucRealMachine`, `Cslib.Crypto.Protocols.UC.jucIdealMachine`: the two
  closed machines.

## Main results

* `Cslib.Crypto.Protocols.UC.jucRealMachine_handle_inl_of_notMem`,
  `Cslib.Crypto.Protocols.UC.jucRealMachine_handle_inl_of_mem`,
  `Cslib.Crypto.Protocols.UC.jucRealMachine_handle_net`: the activations of the protocol machine.
* `Cslib.Crypto.Protocols.UC.jucIdealMachine_handle_inl_of_notMem`,
  `Cslib.Crypto.Protocols.UC.jucIdealMachine_handle_inl_of_mem`,
  `Cslib.Crypto.Protocols.UC.jucIdealMachine_handle_net`: the activations of the simulator
  machine.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

/-! ### The two closed machines -/

/-- The closed machine of the execution of `jucSigProtocol` with the dummy adversary: the protocol
over the shared functionality behind static-corruption routing. Its state is the state of the
protocol and the state of the shared functionality. -/
abbrev jucRealMachine (m κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (protocolSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR) :=
  corruptRouter C (jucSigProtocol m κ C)

/-- The closed machine of the execution of the multi-session signature functionality with the
simulator `jucSigSim`. Its state is the simulator's state and the state of the functionality. -/
abbrev jucIdealMachine (m κ : ℕ) (C : Finset (Fin 2)) :
    Machine OracleSpec.empty
      (execSpec 2 (SubSessionInput (Fin m) SigInput) SigOutput (JucRoutedQ m) JucRoutedR) :=
  execMachine (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) κ C

/-- Party-input handler reduction for `fsig.multiSession (Fin m)`. -/
theorem multi_onInput_run (m : ℕ) (i : Fin 2) (req : SubSessionInput (Fin m) SigInput)
    (t : MultiSessionState 2 (Fin m) SigState) :
    ((fsig.multiSession (Fin m)).onInput i req).run t = pure (jucMultiInput i req t) := by
  unfold jucMultiInput jucCopy
  simp only [IdealFunctionality.multiSession, lazySessionStep, StateT.run]
  cases t.sessions req.ssid <;> rfl

/-- Backdoor-query handler reduction for `fsig.multiSession (Fin m)`. -/
private theorem multi_onBackdoor_run (m : ℕ) (req : SubSessionBackdoor (Fin m) SigBackQ)
    (t : MultiSessionState 2 (Fin m) SigState) :
    ((fsig.multiSession (Fin m)).onBackdoor req).run t =
      pure ((fsigOnBackdoor req.query (jucCopy t req.ssid)).1,
        ({ t with
            sessions := Function.update t.sessions req.ssid
              (some (fsigOnBackdoor req.query (jucCopy t req.ssid)).2) } :
          MultiSessionState 2 (Fin m) SigState)) := by
  unfold jucCopy
  simp only [IdealFunctionality.multiSession, lazySessionStep, StateT.run]
  cases t.sessions req.ssid <;> rfl

/-- Network-step reduction for `corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C)`. -/
theorem multi_router_net (m κ : ℕ) (C : Finset (Fin 2)) (q : JucIdealQ m)
    (t : MultiSessionState 2 (Fin m) SigState) :
    ((corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C)).handle (.inr q)).run t =
      pure (jucMultiNet C q t) := by
  refine ((fsig.multiSession (Fin m)).corruptRouter_handle_inr_run_pure κ C
    (multi_onInput_run m) (multi_onBackdoor_run m) q t).trans ?_
  rcases q with ⟨i, req⟩ | req
  · by_cases hi : i ∈ C <;>
      simp only [routedPure, jucMultiNet_inl, routeNet_inl, hi, ↓reduceIte] <;> rfl
  · rfl

attribute [local uc_norm] fsig_router_party fsig_router_net multi_router_net

private theorem sigRoutedCall_sigPoll (C : Finset (Fin 2)) (i : Fin 2) (e : SigState) :
    sigRoutedCall C i (sigPoll i) e = (sigPolled C i e, e) := by
  by_cases h : i ∈ C
  · simp only [sigPolled, sigRoutedCall, h, ↓reduceIte]
  · fin_cases i <;> simp only [sigPolled, sigRoutedCall, h, ↓reduceIte] <;> rfl

private theorem sigRoutedCall_pollKey_snd (C : Finset (Fin 2)) (e : SigState) :
    (sigRoutedCall C 0 .pollKey e).2 = e := by
  by_cases h : (0 : Fin 2) ∈ C <;> simp only [sigRoutedCall, h, ↓reduceIte]
  rfl

/-! ### The protocol machine -/

section Real

variable (m κ : ℕ) (C : Finset (Fin 2))

/-- The run of a program of the hybrid protocol against the shared functionality behind its
routing, as an activation of the composed machine returns it. -/
private abbrev sigRun {α : Type}
    (prog : ProbOracleComp (partySpec 2 SigInput SigOutput) (α × JucState m)) (e : SigState) :
    ProbOracleComp OracleSpec.empty (α × JucState m × SigState) :=
  Equiv.prodAssoc α (JucState m) SigState <$>
    (corruptRouter C (fsig.toProtocol κ C)).runFrom
      (liftParty (NetQ := RoutedNetQ 2 SigInput SigBackQ) (NetR := RoutedNetR SigOutput SigBackR)
        prog) e

/-- One call of the program reaches the shared functionality behind its routing. -/
private theorem sigRun_call {α : Type} (i : Fin 2) (x : SigInput)
    (next : Option SigOutput → ProbOracleComp (partySpec 2 SigInput SigOutput) (α × JucState m))
    (e : SigState) :
    sigRun m κ C
        (ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) (i, x) >>= next) e =
      sigRun m κ C (next (sigRoutedCall C i x e).1) (sigRoutedCall C i x e).2 := by
  dsimp only [sigRun]
  uc_norm

/-- The poll that opens every activation reads the shared functionality and leaves it as is. -/
private theorem sigRun_poll {α : Type} (i : Fin 2)
    (next : Option SigOutput → ProbOracleComp (partySpec 2 SigInput SigOutput) (α × JucState m))
    (e : SigState) :
    sigRun m κ C
        (ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) (i, sigPoll i) >>= next)
        e =
      sigRun m κ C (next (sigPolled C i e)) e := by
  rw [sigRun_call, sigRoutedCall_sigPoll]

/-- A program that returns a value keeps returning the image of the value when its reply is
relabelled. -/
private theorem sigRun_map_of_pure {α β : Type} (f : α → β)
    {prog : ProbOracleComp (partySpec 2 SigInput SigOutput) (α × JucState m)} {e : SigState}
    {v : α} {st : JucState m × SigState} (h : sigRun m κ C prog e = pure (v, st)) :
    sigRun m κ C ((fun p : α × JucState m => (f p.1, p.2)) <$> prog) e = pure (f v, st) := by
  have hm : sigRun m κ C ((fun p : α × JucState m => (f p.1, p.2)) <$> prog) e =
      (fun p : α × JucState m × SigState => (f p.1, p.2)) <$> sigRun m κ C prog e := by
    uc_norm [sigRun]
  uc_norm [hm, h]

private theorem sigRun_party (i : Fin 2) (req : SubSessionInput (Fin m) SigInput)
    (s : JucState m) (e : SigState) :
    sigRun m κ C (((jucSigHybrid m κ C).handle (.inl (i, req))).run s) e =
      pure (jucRealParty C i req (s, e)) :=
  (sigRun_poll m κ C i (fun r => pure (s.onParty r i req)) e).trans rfl

/-- Library infrastructure (no cited result): an input for a corrupted party does not reach the
protocol. -/
theorem jucRealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C)
    (req : SubSessionInput (Fin m) SigInput) (s : JucState m) (e : SigState) :
    ((jucRealMachine m κ C).handle (.inl (i, req))).run (s, e) =
      pure ((none : Option SigOutput), (s, e)) := by
  rw [corruptRouter_handle_inl_of_mem C _ hi]
  rfl

/-- Library infrastructure (no cited result): an activation of an honest party of the protocol
machine is `jucRealParty`. -/
theorem jucRealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C)
    (req : SubSessionInput (Fin m) SigInput) (s : JucState m) (e : SigState) :
    ((jucRealMachine m κ C).handle (.inl (i, req))).run (s, e) =
      pure (jucRealParty C i req (s, e)) := by
  rw [corruptRouter_handle_inl_of_notMem C _ hi]
  exact sigRun_party m κ C i req s e

private theorem sigRun_key_aux (b : Bool) (S₁ : Option SigOutput → JucState m) (S₀ : JucState m)
    (e : SigState) :
    sigRun m κ C (if b = true then
        ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput)
            ((0 : Fin 2), SigInput.keyGen) >>= fun _ =>
          ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput)
              ((0 : Fin 2), SigInput.pollKey) >>= fun k =>
            pure ((), S₁ k)
      else pure ((), S₀)) e =
      pure ((), if b = true then
        (S₁ (sigRoutedCall C 0 .pollKey (sigRoutedCall C 0 .keyGen e).2).1,
          (sigRoutedCall C 0 .keyGen e).2)
      else (S₀, e)) := by
  cases b
  · rfl
  · refine ((sigRun_call m κ C 0 .keyGen _ e).trans (sigRun_call m κ C 0 .pollKey _ _)).trans ?_
    rw [sigRoutedCall_pollKey_snd]
    rfl

private theorem sigRun_submit_aux (i : Fin 2) (o : Option SigInput) (S₁ S₀ : JucState m)
    (e : SigState) :
    sigRun m κ C (match o with
        | some x =>
          ProbOracleComp.query (spec := partySpec 2 SigInput SigOutput) (i, x) >>= fun _ =>
            pure ((), S₁)
        | none => pure ((), S₀)) e =
      pure ((), o.elim (S₀, e) fun x => (S₁, (sigRoutedCall C i x e).2)) := by
  cases o with
  | none => rfl
  | some x => exact (sigRun_call m κ C i x _ e).trans rfl

private theorem sigRun_net (nq : JucNetQ m) (s : JucState m) (e : SigState) :
    sigRun m κ C (((jucSigHybrid m κ C).handle (.inr nq)).run s) e =
      pure ((), (jucRealNet C (.inr (.inl nq)) (s, e)).2) := by
  cases nq with
  | key j => exact (sigRun_poll m κ C 0 _ e).trans ((sigRun_key_aux m κ C _ _ _ e).trans rfl)
  | submit i j =>
    exact (sigRun_poll m κ C i _ e).trans ((sigRun_submit_aux m κ C i _ _ _ e).trans rfl)

/-- Library infrastructure (no cited result): a network activation of the protocol machine is
`jucRealNet`. -/
theorem jucRealMachine_handle_net (q : JucRoutedQ m) (s : JucState m) (e : SigState) :
    ((jucRealMachine m κ C).handle (.inr q)).run (s, e) = pure (jucRealNet C q (s, e)) := by
  rcases q with ⟨i, req⟩ | nq | q
  · by_cases hi : i ∈ C
    · uc_norm [corruptRouter_handle_inr_inl_of_mem C _ hi]
      refine (congrArg (_ <$> ·) (sigRun_party m κ C i req s e)).trans ?_
      uc_norm [jucRealNet_inl, hi, ↓reduceIte]
    · uc_norm [corruptRouter_handle_inr_inl_of_notMem C _ hi, jucRealNet_inl, hi, ↓reduceIte]
  · uc_norm [corruptRouter_handle_inr_inr]
    refine (congrArg (_ <$> ·) ((congrArg (fun prog => sigRun m κ C prog e)
      (StateT.run_map _ _ _)).trans (sigRun_map_of_pure m κ C Sum.inl
        (sigRun_net m κ C nq s e)))).trans ?_
    cases nq <;> uc_norm
  · uc_norm [corruptRouter_handle_inr_inr]
    change _ <$> (Equiv.prodAssoc _ _ _ <$> (corruptRouter C (fsig.toProtocol κ C)).runFrom
      ((StateT.lift (Sum.inr <$> queryAdv q)).run s) e) = _
    uc_norm

end Real

/-! ### The simulator machine -/

section Ideal

variable (m κ : ℕ) (C : Finset (Fin 2))

/-- The run of a program of the simulator against the multi-session functionality behind its
routing, as an activation of the execution machine returns it. -/
private abbrev multiRun {α : Type}
    (prog : ProbOracleComp (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR))
      (α × SigState))
    (t : MultiSessionState 2 (Fin m) SigState) :
    ProbOracleComp OracleSpec.empty (α × SigState × MultiSessionState 2 (Fin m) SigState) :=
  Equiv.prodAssoc α SigState (MultiSessionState 2 (Fin m) SigState) <$>
    (corruptRouter C ((fsig.multiSession (Fin m)).toProtocol κ C)).runFrom (liftNet prog) t

/-- One call of the simulator reaches the multi-session functionality behind its routing. -/
private theorem multiRun_call {α : Type} (q : JucIdealQ m)
    (next : RoutedNetR SigOutput SigBackR →
      ProbOracleComp (netSpec (JucIdealQ m) (RoutedNetR SigOutput SigBackR)) (α × SigState))
    (t : MultiSessionState 2 (Fin m) SigState) :
    multiRun m κ C (queryNet q >>= next) t =
      multiRun m κ C (next (jucMultiNet C q t).1) (jucMultiNet C q t).2 := by
  dsimp only [multiRun, liftNet]
  uc_norm

/-- Library infrastructure (no cited result): an input of a corrupted party in the execution with
the simulator returns `none` and changes nothing. -/
theorem jucIdealMachine_handle_inl_of_mem {i : Fin 2} (hi : i ∈ C)
    (req : SubSessionInput (Fin m) SigInput) (e : SigState)
    (t : MultiSessionState 2 (Fin m) SigState) :
    ((jucIdealMachine m κ C).handle (.inl (i, req))).run (e, t) =
      pure ((none : Option SigOutput), (e, t)) :=
  congrFun (execMachine_handle_inl_of_mem (fsig.multiSession (Fin m)).toProtocol (jucSigSim m)
    κ C hi req) (e, t)

/-- Library infrastructure (no cited result): an input of an honest party in the execution with
the simulator is the party step `jucMultiInput` of the multi-session functionality. -/
theorem jucIdealMachine_handle_inl_of_notMem {i : Fin 2} (hi : i ∉ C)
    (req : SubSessionInput (Fin m) SigInput) (e : SigState)
    (t : MultiSessionState 2 (Fin m) SigState) :
    ((jucIdealMachine m κ C).handle (.inl (i, req))).run (e, t) =
      pure ((jucMultiInput i req t).1, (e, (jucMultiInput i req t).2)) := by
  refine (execMachine_handle_inl_of_notMem (fsig.multiSession (Fin m)).toProtocol (jucSigSim m)
    κ C hi req (e, t)).trans ?_
  change (fun p : Option SigOutput × MultiSessionState 2 (Fin m) SigState => (p.1, (e, p.2))) <$>
    ProbOracleComp.sample (((fsig.multiSession (Fin m)).onInput i req).run t) = _
  rw [multi_onInput_run]
  rfl

private theorem multiRun_forward_aux (o : Option (SubSessionBackdoor (Fin m) SigBackQ))
    (r : JucRoutedR) (e' : SigState) (t : MultiSessionState 2 (Fin m) SigState) :
    multiRun m κ C ((match o with
        | some d => queryNet (NetQ := JucIdealQ m) (.inr d) >>= fun _ => pure ()
        | none => pure ()) >>= fun _ => pure (r, e')) t =
      pure (r, (e', o.elim t fun d => (jucMultiNet C (.inr d) t).2)) := by
  cases o with
  | none => uc_norm
  | some d => uc_norm [multiRun_call]

private theorem multiRun_key_aux (j : Fin m) (c : Prop) [Decidable c] (o : Option (List Bool))
    (e₁ e₀ : SigState) (t : MultiSessionState 2 (Fin m) SigState) :
    multiRun m κ C (if c then
        (match o with
          | some pk =>
            queryNet (NetQ := JucIdealQ m) (.inr ⟨j, .deliverKeyGen pk⟩) >>= fun _ => pure ()
          | none => pure ()) >>= fun _ => pure ((.inr (.inl ()) : JucRoutedR), e₁)
      else pure ((.inr (.inl ()) : JucRoutedR), e₀)) t =
      pure ((.inr (.inl ()) : JucRoutedR),
        if c then (e₁, o.elim t fun pk => (jucMultiNet C (.inr ⟨j, .deliverKeyGen pk⟩) t).2)
        else (e₀, t)) := by
  by_cases hc : c <;> simp only [hc, ↓reduceIte]
  · cases o <;> uc_norm [multiRun_call]
  · rfl

private theorem multiRun_submit_aux (c : Prop) [Decidable c] (q : JucIdealQ m)
    (F : RoutedNetR SigOutput SigBackR → SigState) (e : SigState)
    (t : MultiSessionState 2 (Fin m) SigState) :
    multiRun m κ C (if c then pure ((.inr (.inl ()) : JucRoutedR), e)
      else queryNet q >>= fun r => pure ((.inr (.inl ()) : JucRoutedR), F r)) t =
      pure ((.inr (.inl ()) : JucRoutedR),
        if c then (e, t) else (F (jucMultiNet C q t).1, (jucMultiNet C q t).2)) := by
  by_cases hc : c <;> uc_norm [hc, ↓reduceIte, multiRun_call]

private theorem multiRun_net (q : JucRoutedQ m) (e : SigState)
    (t : MultiSessionState 2 (Fin m) SigState) :
    multiRun m κ C (((jucSigSim m κ C).handle q).run e) t = pure (jucIdealNet C q (e, t)) := by
  rcases q with p | (j | ⟨i, j⟩) | q
  · exact (multiRun_call m κ C _ _ t).trans rfl
  · refine (multiRun_call m κ C _ _ t).trans ?_
    exact (multiRun_key_aux m κ C j
      ((jucMultiNet C (.inr ⟨j, .pollKeyGen⟩) t).1 = .inr (.keyGenPending true)) _ _ _ _).trans rfl
  · exact (multiRun_submit_aux m κ C _ _ _ _ t).trans rfl
  · exact (multiRun_forward_aux m κ C _ _ _ t).trans rfl

/-- Library infrastructure (no cited result): a network activation of the simulator machine is
`jucIdealNet`. -/
theorem jucIdealMachine_handle_net (q : JucRoutedQ m) (e : SigState)
    (t : MultiSessionState 2 (Fin m) SigState) :
    ((jucIdealMachine m κ C).handle (.inr q)).run (e, t) = pure (jucIdealNet C q (e, t)) :=
  (execMachine_handle_inr (fsig.multiSession (Fin m)).toProtocol (jucSigSim m) κ C q
    (e, t)).trans (multiRun_net m κ C q e t)

/-- Polling the simulator for the pending signing request is pure and leaves its state unchanged. -/
theorem jucSigSim_handle_pollSign (e : SigState) :
    ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollSign)))).run e =
      pure (.inr (.inr (.inr (.signPending e.pendingSign))), e) := rfl

/-- Polling the simulator for the pending verification request is pure and leaves its state
unchanged. -/
theorem jucSigSim_handle_pollVerify (e : SigState) :
    ((jucSigSim m κ C).handle (.inr (.inr (.inr .pollVerify)))).run e =
      pure (.inr (.inr (.inr (.verifyPending e.pendingVerify))), e) := rfl

end Ideal

end Cslib.Crypto.Protocols.UC
