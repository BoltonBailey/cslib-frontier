/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Invariant

/-!
# The simulation of the joint-state signature construction

This module completes the proof that the relation `JucSim` of
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Invariant.lean` is a
simulation between the protocol `jucSigProtocol` with its shared copy of `fsig` and the simulator
`jucSigSim` with the multi-session functionality `fsig.multiSession (Fin m)`. It treats the
backdoor queries of the adversary to the shared copy, where the ledger of `fsig` decides.

* A poll changes nothing, and the registration of the shared key changes no copy: a copy receives
  the key when its session fetches it.
* When the adversary delivers a signature that the shared copy accepts for an honest signer, the
  simulator delivers the same signature to the copy of the session named by the tag of the signed
  message (`jucForward`), and that copy accepts it as well.
* When the adversary answers the verification request of an honest verifier, the simulator
  delivers the verdict of the shared copy to the copy of the session named by the tag. The copy
  reaches the same verdict: where a rule of the copy applies before the proposal (the pair was
  signed, the message was never signed under an honest signer, or a verdict is recorded), the
  relation gives the same verdict in the shared copy (`SigState.Inv.verdict_of_settled`), and
  otherwise the copy takes the proposal, which is the verdict of the shared copy.

The results `JucSim.init`, `JucSim.party` and `JucSim.net` state the simulation in the form that
`Machine.runFrom_intertwine` uses: related states give equal replies and related next states.
They are constructions of this library for its execution model, with static corruption, a fixed
number of sessions and pulled messages (#8377) and over the ideal `fsig` (#6043); none is a
result of the cited papers.

## Main definitions

This module has no definitions of its own; the relation is defined in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Invariant.lean`.

## Main results

* `Cslib.Crypto.Protocols.UC.JucSim.init`: the initial states are related.
* `Cslib.Crypto.Protocols.UC.JucSim.party`: an input of a party returns equal results from related
  states and keeps the relation.
* `Cslib.Crypto.Protocols.UC.JucSim.net`: a network query returns equal replies from related
  states and keeps the relation.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: the multi-session extension of a functionality and signatures with joint state.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

public section

namespace Cslib.Crypto.Protocols.UC

variable {m : ℕ}

/-! ### Shared-functionality backdoor preservation -/

/-- A registered key is never replaced. -/
private theorem vk_onBackdoor (q : SigBackQ) {s : SigState} {pk : List Bool}
    (h : s.vk = some pk) : (fsigOnBackdoor q s).2.vk = some pk := by
  cases q with
  | deliverKeyGen pk' =>
    rcases fsigOnBackdoor_deliverKeyGen pk' s with h' | ⟨-, ha, -⟩
    · exact (congrArg SigState.vk h').trans h
    · simp [SigState.acceptsKey, h] at ha
  | deliverSign sig =>
    rcases fsigOnBackdoor_deliverSign sig s with h' | ⟨msg, -, -, h'⟩ <;>
      exact (congrArg SigState.vk h').trans h
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨-, h'⟩ | ⟨pk', msg, sig, -, h'⟩ <;>
      exact (congrArg SigState.vk h').trans h
  | _ => exact h

/-- A delivered signature stays in the ledger. -/
private theorem mem_signedPairs_onBackdoor (q : SigBackQ) {s : SigState}
    {x : List Bool × List Bool} (h : x ∈ s.signedPairs) :
    x ∈ (fsigOnBackdoor q s).2.signedPairs := by
  cases q with
  | deliverKeyGen pk =>
    rcases fsigOnBackdoor_deliverKeyGen pk s with h' | ⟨-, -, h'⟩ <;> rw [h'] <;> exact h
  | deliverSign sig =>
    rcases fsigOnBackdoor_deliverSign sig s with h' | ⟨msg, -, -, h'⟩
    · rw [h']
      exact h
    · rw [h']
      exact List.mem_cons_of_mem _ h
  | deliverVerify ok =>
    rcases fsigOnBackdoor_deliverVerify ok s with ⟨-, h'⟩ | ⟨pk', msg, sig, -, h'⟩ <;> rw [h'] <;>
      exact h
  | _ => exact h

/-- A backdoor query to the shared functionality keeps the agreement with a copy that is not
changed, provided that the new signatures on messages of the session are in the copy. -/
private theorem CopyRel.shared_onBackdoor {j : Fin m} {c e : SigState} (h : CopyRel j c e)
    (he : e.Inv) (q : SigBackQ)
    (ht : e.signerCorrupt = false → ∀ sig msg,
      (sig, tagSession j msg) ∈ (fsigOnBackdoor q e).2.signedPairs → (sig, msg) ∈ c.signedPairs) :
    CopyRel j c (fsigOnBackdoor q e).2 :=
  ⟨h.inv, h.corrupt.trans (fsigOnBackdoor_signerCorrupt q e).symm,
    fun pk hk => vk_onBackdoor q (h.key pk hk),
    fun sig msg hm => mem_signedPairs_onBackdoor q (h.signed sig msg hm),
    fun hc => ht ((fsigOnBackdoor_signerCorrupt q e).symm.trans hc),
    fun b pk msg sig hm => he.settled_onBackdoor (h.settled b pk msg sig hm) q⟩

/-! ### Deliveries to the parties -/

/-- A collected local state with an active session is the local state itself. -/
private theorem JucSide.eq_of_collect_active {d : JucSide m} {r : Option SigOutput} {a : Fin m}
    (h : (d.collect r).active = some a) : d.collect r = d := by
  obtain ⟨sl, ac⟩ := d
  cases r with
  | none => rfl
  | some out =>
    cases ac with
    | none => rfl
    | some a' => exact (Option.some_ne_none a h.symm).elim

/-- A party with the active session `a` collects a result into the slots of session `a`. -/
private theorem JucSide.collect_some {d : JucSide m} {a : Fin m} (h : d.active = some a)
    (out : SigOutput) :
    d.collect (some out) =
      { slots := Function.update d.slots a ((d.slots a).deliver out), active := none } := by
  obtain ⟨sl, ac⟩ := d
  obtain rfl : ac = some a := h
  rfl

/-- A delivery to party `i`: the result enters the slots of the active session `a` and the copy
of session `a`, and the shared functionality has no unanswered request of the party left. -/
private theorem SideRel.deliver {C : Finset (Fin 2)} {i : Fin 2} {V : JucSide m}
    {e e₂ : SigState} {copy : Fin m → SigState} (h : SideRel C i V e copy) (a : Fin m)
    (out : SigOutput) (c : SigState)
    (hs : c.toSigSlots.restrict i = ((V.slots a).deliver out).restrict i)
    (he : e₂.unanswered i = none) :
    SideRel C i { slots := Function.update V.slots a ((V.slots a).deliver out), active := none }
      e₂ (Function.update copy a c) := by
  refine ⟨fun j' => ?_, fun _ _ => he, fun a' _ ha => (Option.some_ne_none a' ha.symm).elim⟩
  change (Function.update copy a c j').toSigSlots.restrict i =
    (Function.update V.slots a ((V.slots a).deliver out) j').restrict i
  by_cases hj : j' = a
  · rw [hj, Function.update_self, Function.update_self]
    exact hs
  · rw [Function.update_of_ne hj, Function.update_of_ne hj]
    exact h.slots j'

private theorem restrict_deliver_signature (p : SigSlots) (sig : List Bool) (i : Fin 2)
    (hi : i ≠ 0) : (p.deliver (.signature sig)).restrict i = p.restrict i := by
  revert i
  exact Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩

private theorem restrict_deliver_verified (p : SigSlots) (ok : Bool) (i : Fin 2) (hi : i ≠ 1) :
    (p.deliver (.verified ok)).restrict i = p.restrict i := by
  revert i
  exact Fin.forall_fin_two.2 ⟨fun _ => rfl, fun h => absurd rfl h⟩

private theorem onBackdoor_deliverSign_of {s : SigState} {msg sig : List Bool}
    (hp : s.pendingSign = some msg) (ha : s.acceptsSig msg sig = true) :
    (fsigOnBackdoor (.deliverSign sig) s).2 =
      { s with pendingSign := none, sigOut := some sig,
               signedPairs := (sig, msg) :: s.signedPairs } := by
  simp only [fsigOnBackdoor, hp, ha, ↓reduceIte]

private theorem jucForward_deliverSign_of_mem {C : Finset (Fin 2)} (h0 : (0 : Fin 2) ∈ C)
    (e : SigState) (sig : List Bool) :
    jucForward (m := m) C e (.inr (.deliverSign sig)) = none :=
  ite_eq_left h0

private theorem jucForward_deliverSign_of_reject (C : Finset (Fin 2)) (e : SigState)
    (sig : List Bool)
    (h : e.pendingSign = none ∨
      ∃ msg, e.pendingSign = some msg ∧ ¬e.acceptsSig msg sig = true) :
    jucForward (m := m) C e (.inr (.deliverSign sig)) = none := by
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, pairs, table⟩ := e
  by_cases h0 : (0 : Fin 2) ∈ C
  · exact ite_eq_left h0
  · rcases h with hp | ⟨msg, hp, ha⟩
    · obtain rfl : ps = none := hp
      exact ite_eq_right h0
    · obtain rfl : ps = some msg := hp
      exact (ite_eq_right h0).trans (ite_eq_right ha)

private theorem jucForward_deliverSign_accept {C : Finset (Fin 2)} {e : SigState}
    {w sig : List Bool} (h0 : (0 : Fin 2) ∉ C) (hp : e.pendingSign = some w)
    (ha : e.acceptsSig w sig = true) :
    jucForward (m := m) C e (.inr (.deliverSign sig)) =
      (untagSession w).map fun p =>
        (⟨p.1, .deliverSign sig⟩ : SubSessionBackdoor (Fin m) SigBackQ) := by
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, pairs, table⟩ := e
  obtain rfl : ps = some w := hp
  exact (ite_eq_right h0).trans (ite_eq_left ha)

/-- A change of the shared functionality that keeps its agreement with the copies and the slots
of the honest parties keeps the relation. -/
private theorem JucRel.of_shared_restrict {C : Finset (Fin 2)} {s : JucState m}
    {e e₂ : SigState} {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t)
    (hinv : e₂.Inv) (hcor : e₂.signerCorrupt = e.signerCorrupt)
    (hcopy : ∀ j, CopyRel j (jucCopy t j) e₂)
    (hres : ∀ i, i ∉ C → e₂.toSigSlots.restrict i = e.toSigSlots.restrict i) :
    JucRel C s e₂ t :=
  h.of_shared hinv hcor hcopy (fun i hi => sigPolled_eq_of_restrict C i (hres i hi)) fun i hi =>
    SigSlots.restrict_congr_fun (g := fun p : SigSlots => p.unanswered i)
      (fun p => SigSlots.unanswered_restrict p i) (hres i hi)

/-- A party that has an active session after collecting had nothing to collect: its view is its
local state, to which its part of the relation applies. -/
private theorem JucRel.side_of_active {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) {i : Fin 2} {a : Fin m}
    (hact : (s.view C e i).active = some a) :
    s.view C e i = s.side i ∧ (s.side i).active = some a ∧
      SideRel C i (s.side i) e (jucCopy t) := by
  have hV : s.view C e i = s.side i := JucSide.eq_of_collect_active hact
  exact ⟨hV, hV ▸ hact, hV ▸ h.side i⟩

/-- An honest party whose request the shared functionality has not answered has an active
session, and the request is the tagged request of that session. -/
private theorem SideRel.active_of_unanswered {C : Finset (Fin 2)} {i : Fin 2} {V : JucSide m}
    {e : SigState} {copy : Fin m → SigState} (h : SideRel C i V e copy) (hi : i ∉ C)
    {x : SigInput} (hun : e.unanswered i = some x) :
    ∃ a, V.active = some a ∧ (V.slots a).unanswered i ≠ none ∧
      e.unanswered i = ((V.slots a).unanswered i).map (tagInput a) := by
  cases hact : V.active with
  | none => exact (Option.some_ne_none _ (hun.symm.trans (h.idle hi hact))).elim
  | some a => exact ⟨a, rfl, h.busy a hi hact⟩

/-- A delivery of a key to the shared functionality keeps the relation: no copy has a key
before the shared functionality has one. -/
private theorem JucRel.onDeliverKeyGen {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (pk : List Bool) :
    JucRel C s (fsigOnBackdoor (.deliverKeyGen pk) e).2 t := by
  rcases fsigOnBackdoor_deliverKeyGen pk e with he | ⟨-, -, he⟩
  · rw [he]
    exact h
  · have hx : ∀ i, sigPolled C i (fsigOnBackdoor (.deliverKeyGen pk) e).2 = sigPolled C i e ∧
        (fsigOnBackdoor (.deliverKeyGen pk) e).2.unanswered i = e.unanswered i := by
      rw [he]
      exact fun i => sigPolled_unanswered_of_fields C (e := e)
        (e₂ := { e with keyGenPending := false, vk := some pk }) rfl rfl rfl rfl i
    refine h.of_shared (h.inv.onBackdoor (.deliverKeyGen pk)) (fsigOnBackdoor_signerCorrupt _ e)
      (fun j => (h.copy j).shared_onBackdoor h.inv (.deliverKeyGen pk) fun hc σ msg' hm => ?_)
      (fun i _ => (hx i).1) fun i _ => (hx i).2
    rw [he] at hm
    exact (h.copy j).tagged hc σ msg' hm

/-- Replacing the copy of a session by a copy with the same key keeps the fetched keys. -/
private theorem JucRel.keys_update {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (a j' : Fin m)
    {c : SigState} (hc : c.vk = (jucCopy t a).vk) :
    (Function.update (jucCopy t) a c j').vk = s.keys j' := by
  by_cases hj : j' = a
  · rw [hj, Function.update_self]
    exact hc.trans (h.keys a)
  · rw [Function.update_of_ne hj]
    exact h.keys j'

/-- The part of a party is kept when the shared functionality and the copy of one session change
outside the party's slots. -/
private theorem JucRel.side_of_restrict {C : Finset (Fin 2)} {s : JucState m} {e e₂ : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) {i' : Fin 2}
    (hres : e₂.toSigSlots.restrict i' = e.toSigSlots.restrict i') (a : Fin m) {c : SigState}
    (hc : c.toSigSlots.restrict i' = (jucCopy t a).toSigSlots.restrict i') :
    SideRel C i' (s.view C e₂ i') e₂ (Function.update (jucCopy t) a c) := by
  have hview : s.view C e₂ i' = s.view C e i' :=
    congrArg (JucSide.collect (s.side i')) (sigPolled_eq_of_restrict C i' hres)
  rw [hview]
  exact ((h.side i').update_copy a c hc).transfer (fun _ => rfl) fun _ =>
    SigSlots.restrict_congr_fun (g := fun p : SigSlots => p.unanswered i')
      (fun p => SigSlots.unanswered_restrict p i') hres

/-- A delivery of a signature to the shared functionality keeps the relation. For an honest
signer the simulator delivers the signature to the copy of the session of the tagged message,
which accepts it: a rejection recorded in the copy is settled in the shared functionality. -/
private theorem JucRel.onDeliverSign {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (sig : List Bool) :
    JucRel C s (fsigOnBackdoor (.deliverSign sig) e).2
      ((jucForward C e (.inr (.deliverSign sig))).elim t fun d =>
        (jucMultiNet C (.inr d) t).2) := by
  by_cases hrej : e.pendingSign = none ∨
      ∃ msg, e.pendingSign = some msg ∧ ¬e.acceptsSig msg sig = true
  · have he : (fsigOnBackdoor (.deliverSign sig) e).2 = e := by
      rcases fsigOnBackdoor_deliverSign sig e with he | ⟨w, hp, ha, -⟩
      · exact he
      · rcases hrej with hn | ⟨msg, hp', ha'⟩
        · exact (Option.some_ne_none w (hp.symm.trans hn)).elim
        · exact absurd ((Option.some.inj (hp'.symm.trans hp)) ▸ ha) ha'
    rw [he, jucForward_deliverSign_of_reject C e sig hrej]
    exact h
  rcases fsigOnBackdoor_deliverSign sig e with he | ⟨w, hp, ha, he⟩
  · cases hp : e.pendingSign with
    | none => exact absurd (Or.inl hp) hrej
    | some w =>
      by_cases ha : e.acceptsSig w sig = true
      · have he' := onBackdoor_deliverSign_of hp ha
        rw [he] at he'
        have hne := congrArg (fun x : SigState => x.pendingSign) he'
        exact (Option.some_ne_none w (hp.symm.trans hne)).elim
      · exact absurd (Or.inr ⟨w, hp, ha⟩) hrej
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [jucForward_deliverSign_of_mem h0]
    have hres : ∀ i, i ∉ C →
        (fsigOnBackdoor (.deliverSign sig) e).2.toSigSlots.restrict i =
          e.toSigSlots.restrict i := by
      rw [he]
      exact fun i hi =>
        restrict_deliver_signature e.toSigSlots sig i fun hc => hi (by rw [hc]; exact h0)
    exact h.of_shared_restrict (h.inv.onBackdoor (.deliverSign sig))
      (fsigOnBackdoor_signerCorrupt _ e)
      (fun j => (h.copy j).shared_onBackdoor h.inv (.deliverSign sig) fun hc =>
        absurd h0 (decide_eq_false_iff_not.mp (h.corrupt.symm.trans hc))) hres
  have hcorF : e.signerCorrupt = false := h.corrupt.trans (decide_eq_false h0)
  have hun : e.unanswered 0 = some (SigInput.sign w) :=
    (congrArg (Option.map SigInput.sign) hp :)
  obtain ⟨a, hact, hb⟩ := (h.side 0).active_of_unanswered h0 hun
  have h2 : some (SigInput.sign w) = Option.map (tagInput a)
      (Option.map SigInput.sign ((s.view C e 0).slots a).pendingSign) := hun.symm.trans hb.2
  obtain ⟨msg, hslot, hw⟩ : ∃ msg, ((s.view C e 0).slots a).pendingSign = some msg ∧
      w = tagSession a msg := by
    cases hps : ((s.view C e 0).slots a).pendingSign with
    | none =>
      rw [hps] at h2
      exact (Option.some_ne_none _ h2).elim
    | some msg =>
      rw [hps] at h2
      exact ⟨msg, rfl, SigInput.sign.inj (Option.some.inj h2)⟩
  subst hw
  obtain ⟨hV, hsact, hs0⟩ := h.side_of_active hact
  have hcps : (jucCopy t a).pendingSign = some msg :=
    (congrArg SigSlots.pendingSign ((h.side 0).slots a) :).trans hslot
  obtain ⟨pkc, hcvk⟩ : ∃ pk, (jucCopy t a).vk = some pk := by
    cases hv : (jucCopy t a).vk with
    | none =>
      exact (Option.some_ne_none msg (hcps.symm.trans ((h.copy a).inv.noKey hv).2)).elim
    | some pk => exact ⟨pk, rfl⟩
  have hcacc : (jucCopy t a).acceptsSig msg sig = true := by
    rw [SigState.acceptsSig_iff]
    refine ⟨pkc, hcvk, fun hl => ?_⟩
    rcases (h.copy a).settled false pkc msg sig (mem_of_lookupVerify hl) with ⟨hft, -⟩ | hl'
    · exact Bool.false_ne_true hft
    · obtain ⟨pk', hvk', hne⟩ := SigState.acceptsSig_iff.mp ha
      rw [(h.copy a).key pkc hcvk] at hvk'
      exact hne ((Option.some.inj hvk') ▸ hl')
  have hc' := onBackdoor_deliverSign_of hcps hcacc
  have hf : jucForward (m := m) C e (.inr (.deliverSign sig)) =
      some ⟨a, .deliverSign sig⟩ :=
    (jucForward_deliverSign_accept h0 hp ha).trans
      ((congrArg (Option.map _) (untagSession_tagSession a msg)).trans rfl)
  have hcopy : jucCopy (jucMultiNet C (.inr ⟨a, .deliverSign sig⟩) t).2 =
      Function.update (jucCopy t) a
        { jucCopy t a with pendingSign := none, sigOut := some sig,
                           signedPairs := (sig, msg) :: (jucCopy t a).signedPairs } := by
    have h1 : jucCopy (jucMultiNet C (.inr ⟨a, .deliverSign sig⟩) t).2 =
        Function.update (jucCopy t) a (fsigOnBackdoor (.deliverSign sig) (jucCopy t a)).2 :=
      jucCopy_update t a _
    rw [h1, hc']
  have hinv := h.inv.onBackdoor (.deliverSign sig)
  have hvk₂ : (fsigOnBackdoor (.deliverSign sig) e).2.vk = e.vk :=
    (congrArg SigState.vk he).trans rfl
  have hpairs₂ : (fsigOnBackdoor (.deliverSign sig) e).2.signedPairs =
      (sig, tagSession a msg) :: e.signedPairs := (congrArg SigState.signedPairs he).trans rfl
  have hso : (fsigOnBackdoor (.deliverSign sig) e).2.sigOut = some sig :=
    (congrArg (fun x : SigState => x.sigOut) he).trans rfl
  have hun0 : (fsigOnBackdoor (.deliverSign sig) e).2.unanswered 0 = none :=
    (congrArg (fun x : SigState => x.unanswered 0) he).trans rfl
  have hres : ∀ i, i ≠ 0 → (fsigOnBackdoor (.deliverSign sig) e).2.toSigSlots.restrict i =
      e.toSigSlots.restrict i := by
    rw [he]
    exact fun i hi => restrict_deliver_signature e.toSigSlots sig i hi
  have hp0 : sigPolled C 0 (fsigOnBackdoor (.deliverSign sig) e).2 =
      some (SigOutput.signature sig) :=
    (sigPolled_zero C _).trans
      ((ite_eq_right h0).trans (congrArg (Option.map SigOutput.signature) hso))
  have hview : s.view C (fsigOnBackdoor (.deliverSign sig) e).2 0 =
      { slots := Function.update (s.side 0).slots a
          (((s.side 0).slots a).deliver (.signature sig)), active := none } :=
    (congrArg (JucSide.collect (s.side 0)) hp0).trans (JucSide.collect_some hsact _)
  rw [hf]
  change JucRel C s _ (jucMultiNet C (.inr ⟨a, .deliverSign sig⟩) t).2
  refine ⟨(fsigOnBackdoor_signerCorrupt _ e).trans h.corrupt, hinv, fun j' => ?_, fun j' => ?_,
    fun i' => ?_⟩
  · rw [hcopy]
    by_cases hj : j' = a
    · rw [hj, Function.update_self]
      refine ⟨hc' ▸ (h.copy a).inv.onBackdoor (.deliverSign sig),
        (h.copy a).corrupt.trans (fsigOnBackdoor_signerCorrupt _ e).symm,
        fun pk hk => hvk₂.trans ((h.copy a).key pk hk), fun σ msg' hm => ?_,
        fun _ σ msg' hm => ?_, fun b pk msg' sig' hm =>
          h.inv.settled_onBackdoor ((h.copy a).settled b pk msg' sig' hm) (.deliverSign sig)⟩
      · rw [hpairs₂]
        rcases List.mem_cons.mp hm with heq | hm'
        · have h3 := Prod.mk.inj heq
          rw [h3.1, h3.2]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((h.copy a).signed σ msg' hm')
      · rw [hpairs₂] at hm
        rcases List.mem_cons.mp hm with heq | hm'
        · have h3 := Prod.mk.inj heq
          rw [h3.1, (tagSession_injective h3.2).2]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((h.copy a).tagged hcorF σ msg' hm')
    · rw [Function.update_of_ne hj]
      refine (h.copy j').shared_onBackdoor h.inv (.deliverSign sig) fun _ σ msg' hm => ?_
      rw [hpairs₂] at hm
      rcases List.mem_cons.mp hm with heq | hm'
      · exact absurd (tagSession_injective (Prod.mk.inj heq).2).1 hj
      · exact (h.copy j').tagged hcorF σ msg' hm'
  · rw [hcopy]
    exact h.keys_update a j' rfl
  · rw [hcopy]
    by_cases hi : i' = 0
    · rw [hi, hview]
      exact hs0.deliver a (.signature sig) _
        (SigSlots.restrict_congr (f := fun p : SigSlots => p.deliver (.signature sig))
          (fun _ => rfl) (hs0.slots a)) hun0
    · exact h.side_of_restrict (hres i' hi) a
        (restrict_deliver_signature (jucCopy t a).toSigSlots sig i' hi)

/-! ### Verdicts -/

private theorem unanswered_one_of (p : SigSlots) {pk msg sig : List Bool}
    (h : p.pendingVerify = some (pk, msg, sig)) :
    p.unanswered 1 = some (SigInput.verify pk msg sig) := by
  obtain ⟨kg, ps, so, pv, vo⟩ := p
  obtain rfl : pv = some (pk, msg, sig) := h
  rfl

private theorem unanswered_one_none (p : SigSlots) (h : p.pendingVerify = none) :
    p.unanswered 1 = none := by
  obtain ⟨kg, ps, so, pv, vo⟩ := p
  obtain rfl : pv = none := h
  rfl

private theorem onBackdoor_deliverVerify_of {s : SigState} {pk msg sig : List Bool}
    (hp : s.pendingVerify = some (pk, msg, sig)) (ok : Bool) :
    (fsigOnBackdoor (.deliverVerify ok) s).2 =
      { s with pendingVerify := none, verifyOut := some (s.verdict pk msg sig ok).1,
               verifyTable := (s.verdict pk msg sig ok).2 } := by
  simp only [fsigOnBackdoor, hp]

private theorem jucForward_deliverVerify_of_mem {C : Finset (Fin 2)} (h1 : (1 : Fin 2) ∈ C)
    (e : SigState) (ok : Bool) :
    jucForward (m := m) C e (.inr (.deliverVerify ok)) = none :=
  ite_eq_left h1

private theorem jucForward_deliverVerify_none (C : Finset (Fin 2)) {e : SigState}
    (hp : e.pendingVerify = none) (ok : Bool) :
    jucForward (m := m) C e (.inr (.deliverVerify ok)) = none := by
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, pairs, table⟩ := e
  obtain rfl : pv = none := hp
  by_cases h1 : (1 : Fin 2) ∈ C
  · exact ite_eq_left h1
  · exact ite_eq_right h1

private theorem jucForward_deliverVerify_some {C : Finset (Fin 2)} {e : SigState}
    {pk w sig : List Bool} (h1 : (1 : Fin 2) ∉ C) (hp : e.pendingVerify = some (pk, w, sig))
    (ok : Bool) :
    jucForward (m := m) C e (.inr (.deliverVerify ok)) =
      (untagSession w).map fun p =>
        (⟨p.1, .deliverVerify (e.verdict pk w sig ok).1⟩ :
          SubSessionBackdoor (Fin m) SigBackQ) := by
  obtain ⟨⟨kg, ps, so, pv, vo⟩, sc, vk, pairs, table⟩ := e
  obtain rfl : pv = some (pk, w, sig) := hp
  exact ite_eq_right h1

/-- The copy of a session answers a verification request with the verdict of the shared
functionality on the tagged message, when that verdict is the proposal. -/
private theorem CopyRel.verdict_eq {j : Fin m} {c e : SigState} (h : CopyRel j c e) (he : e.Inv)
    (pk msg sig : List Bool) (ok : Bool) :
    (c.verdict pk msg sig (e.verdict pk (tagSession j msg) sig ok).1).1 =
      (e.verdict pk (tagSession j msg) sig ok).1 := by
  rcases c.verdict_spec pk msg sig (e.verdict pk (tagSession j msg) sig ok).1 with
    ⟨hvk, hm, hv⟩ | ⟨hvk, hc, hno, hv⟩ | ⟨-, -, ⟨b, hl, hv⟩ | ⟨-, hv⟩⟩
  · rw [hv]
    exact (he.verdict_of_settled (pk := pk) (msg := tagSession j msg) (sig := sig) (b := true)
      (Or.inl ⟨rfl, h.key pk hvk, h.signed sig msg hm⟩) ok).symm
  · rw [hv]
    exact (SigState.verdict_of_unsigned (h.key pk hvk) (h.corrupt.symm.trans hc)
      (fun σ hσ => hno σ (h.tagged (h.corrupt.symm.trans hc) σ msg hσ)) ok).symm
  · rw [hv]
    exact (he.verdict_of_settled (h.settled b pk msg sig (mem_of_lookupVerify hl)) ok).symm
  · rw [hv]

/-- A delivery of a verdict to the shared functionality keeps the relation. For an honest
verifier the simulator delivers the verdict of the shared functionality to the copy of the
session of the tagged message, and the copy answers with the same verdict. -/
private theorem JucRel.onDeliverVerify {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (ok : Bool) :
    JucRel C s (fsigOnBackdoor (.deliverVerify ok) e).2
      ((jucForward C e (.inr (.deliverVerify ok))).elim t fun d =>
        (jucMultiNet C (.inr d) t).2) := by
  rcases fsigOnBackdoor_deliverVerify ok e with ⟨hp, he⟩ | ⟨pk, w, sig, hp, he⟩
  · rw [he, jucForward_deliverVerify_none C hp ok]
    exact h
  have hpairs₂ : (fsigOnBackdoor (.deliverVerify ok) e).2.signedPairs = e.signedPairs :=
    (congrArg SigState.signedPairs he).trans rfl
  have hshared : ∀ j', CopyRel j' (jucCopy t j') (fsigOnBackdoor (.deliverVerify ok) e).2 :=
    fun j' => (h.copy j').shared_onBackdoor h.inv (.deliverVerify ok) fun hc σ msg' hm =>
      (h.copy j').tagged hc σ msg' (hpairs₂ ▸ hm)
  have hinv := h.inv.onBackdoor (.deliverVerify ok)
  by_cases h1 : (1 : Fin 2) ∈ C
  · rw [jucForward_deliverVerify_of_mem h1]
    have hres : ∀ i, i ∉ C →
        (fsigOnBackdoor (.deliverVerify ok) e).2.toSigSlots.restrict i =
          e.toSigSlots.restrict i := by
      rw [he]
      exact fun i hi =>
        restrict_deliver_verified e.toSigSlots _ i fun hc => hi (by rw [hc]; exact h1)
    exact h.of_shared_restrict hinv (fsigOnBackdoor_signerCorrupt _ e) hshared hres
  have hun : e.unanswered 1 = some (SigInput.verify pk w sig) := unanswered_one_of _ hp
  obtain ⟨a, hact, hb⟩ := (h.side 1).active_of_unanswered h1 hun
  obtain ⟨msg, hslot, hw⟩ : ∃ msg,
      ((s.view C e 1).slots a).pendingVerify = some (pk, msg, sig) ∧ w = tagSession a msg := by
    cases hpv : ((s.view C e 1).slots a).pendingVerify with
    | none => exact absurd (unanswered_one_none _ hpv) hb.1
    | some r =>
      obtain ⟨pk', msg, sig'⟩ := r
      have h2 : some (SigInput.verify pk w sig) =
          Option.map (tagInput a) (some (SigInput.verify pk' msg sig')) :=
        hun.symm.trans (hb.2.trans (congrArg (Option.map (tagInput a)) (unanswered_one_of _ hpv)))
      obtain ⟨hpk, hw, hsig⟩ := SigInput.verify.inj (Option.some.inj h2)
      rw [hpk, hsig]
      exact ⟨msg, rfl, hw⟩
  subst hw
  obtain ⟨hV, hsact, hs1⟩ := h.side_of_active hact
  have hcpv : (jucCopy t a).pendingVerify = some (pk, msg, sig) :=
    (congrArg SigSlots.pendingVerify ((h.side 1).slots a) :).trans hslot
  have hverd := (h.copy a).verdict_eq h.inv pk msg sig ok
  have hc' : (fsigOnBackdoor (.deliverVerify (e.verdict pk (tagSession a msg) sig ok).1)
      (jucCopy t a)).2 =
      { jucCopy t a with
        pendingVerify := none, verifyOut := some (e.verdict pk (tagSession a msg) sig ok).1,
        verifyTable := ((jucCopy t a).verdict pk msg sig
          (e.verdict pk (tagSession a msg) sig ok).1).2 } := by
    rw [onBackdoor_deliverVerify_of hcpv, hverd]
  have hf : jucForward (m := m) C e (.inr (.deliverVerify ok)) =
      some ⟨a, .deliverVerify (e.verdict pk (tagSession a msg) sig ok).1⟩ :=
    (jucForward_deliverVerify_some h1 hp ok).trans
      ((congrArg (Option.map _) (untagSession_tagSession a msg)).trans rfl)
  have hcopy : jucCopy (jucMultiNet C
      (.inr ⟨a, .deliverVerify (e.verdict pk (tagSession a msg) sig ok).1⟩) t).2 =
      Function.update (jucCopy t) a _ :=
    (jucCopy_update t a _).trans (congrArg (Function.update (jucCopy t) a) hc')
  have hso : (fsigOnBackdoor (.deliverVerify ok) e).2.verifyOut =
      some (e.verdict pk (tagSession a msg) sig ok).1 :=
    (congrArg (fun x : SigState => x.verifyOut) he).trans rfl
  have hun1 : (fsigOnBackdoor (.deliverVerify ok) e).2.unanswered 1 = none :=
    (congrArg (fun x : SigState => x.unanswered 1) he).trans rfl
  have hres : ∀ i, i ≠ 1 → (fsigOnBackdoor (.deliverVerify ok) e).2.toSigSlots.restrict i =
      e.toSigSlots.restrict i := by
    rw [he]
    exact fun i hi => restrict_deliver_verified e.toSigSlots _ i hi
  have hp1 : sigPolled C 1 (fsigOnBackdoor (.deliverVerify ok) e).2 =
      some (SigOutput.verified (e.verdict pk (tagSession a msg) sig ok).1) :=
    (sigPolled_one C _).trans
      ((ite_eq_right h1).trans (congrArg (Option.map SigOutput.verified) hso))
  have hview : s.view C (fsigOnBackdoor (.deliverVerify ok) e).2 1 =
      { slots := Function.update (s.side 1).slots a (((s.side 1).slots a).deliver
          (.verified (e.verdict pk (tagSession a msg) sig ok).1)), active := none } :=
    (congrArg (JucSide.collect (s.side 1)) hp1).trans (JucSide.collect_some hsact _)
  rw [hf]
  change JucRel C s _ (jucMultiNet C
    (.inr ⟨a, .deliverVerify (e.verdict pk (tagSession a msg) sig ok).1⟩) t).2
  refine ⟨(fsigOnBackdoor_signerCorrupt _ e).trans h.corrupt, hinv, fun j' => ?_, fun j' => ?_,
    fun i' => ?_⟩
  · rw [hcopy]
    by_cases hj : j' = a
    · rw [hj, Function.update_self]
      refine ⟨hc' ▸ (h.copy a).inv.onBackdoor
          (.deliverVerify (e.verdict pk (tagSession a msg) sig ok).1),
        (hshared a).corrupt, (hshared a).key, (hshared a).signed, (hshared a).tagged,
        fun b pk' msg' sig' hm => ?_⟩
      rcases SigState.mem_verdict hm with hold | hnew
      · exact (hshared a).settled b pk' msg' sig' hold
      · simp only [Prod.mk.injEq] at hnew
        obtain ⟨hb', hpk, hmsg, hsig⟩ := hnew
        rw [hb', hpk, hmsg, hsig, hverd]
        exact SigState.settled_deliverVerify hp ok
    · rw [Function.update_of_ne hj]
      exact hshared j'
  · rw [hcopy]
    exact h.keys_update a j' rfl
  · rw [hcopy]
    by_cases hi : i' = 1
    · rw [hi, hview]
      exact hs1.deliver a (.verified (e.verdict pk (tagSession a msg) sig ok).1) _
        (SigSlots.restrict_congr
          (f := fun p : SigSlots => p.deliver
            (.verified (e.verdict pk (tagSession a msg) sig ok).1))
          (fun _ => rfl) (hs1.slots a)) hun1
    · exact h.side_of_restrict (hres i' hi) a
        (restrict_deliver_verified (jucCopy t a).toSigSlots _ i' hi)

/-! ### The step of the simulation -/

/-- A backdoor query to the shared functionality, with the delivery that the simulator forwards
to the copy of a session, keeps the relation. -/
private theorem JucRel.onBackdoor {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (q : SigBackQ) :
    JucRel C s (fsigOnBackdoor q e).2
      ((jucForward C e (.inr q)).elim t fun d => (jucMultiNet C (.inr d) t).2) := by
  cases q with
  | deliverKeyGen pk => exact h.onDeliverKeyGen pk
  | deliverSign sig => exact h.onDeliverSign sig
  | deliverVerify ok => exact h.onDeliverVerify ok
  | _ => exact h

private theorem JucRel.net {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (q : JucRoutedQ m) :
    (jucRealNet C q (s, e)).1 = (jucIdealNet C q (e, t)).1 ∧
      JucSim C (jucRealNet C q (s, e)).2 (jucIdealNet C q (e, t)).2 := by
  rcases q with ⟨i, req⟩ | (j | ⟨i, j⟩) | (⟨i, x⟩ | q)
  · have hdF : ∀ {r : RoutedNetR SigOutput SigBackR × MultiSessionState 2 (Fin m) SigState},
        jucMultiNet C (.inl (i, req)) t = r →
          jucIdealNet C (.inl (i, req)) (e, t) =
            (.inl (Sum.elim id (fun _ => none) r.1), (e, r.2)) := by
      intro r hr
      subst hr
      rfl
    by_cases hi : i ∈ C
    · have hp := h.party i req
      have hr : jucRealNet C (.inl (i, req)) (s, e) =
          (.inl (jucRealParty C i req (s, e)).1, (jucRealParty C i req (s, e)).2) := by
        simp only [jucRealNet, routeNet_inl, hi, ↓reduceIte]
        rfl
      have hm : jucMultiNet C (.inl (i, req)) t =
          (.inl (jucMultiInput i req t).1, (jucMultiInput i req t).2) := by
        simp only [jucMultiNet, routeNet_inl, hi, ↓reduceIte]
        rfl
      rw [hr, hdF hm]
      exact ⟨congrArg Sum.inl hp.1, rfl, hp.2⟩
    · have hr : jucRealNet C (.inl (i, req)) (s, e) = (.inl none, (s, e)) := by
        simp only [jucRealNet, routeNet_inl, hi, ↓reduceIte]
        rfl
      have hm : jucMultiNet C (.inl (i, req)) t = (.inl none, t) := by
        simp only [jucMultiNet, routeNet_inl, hi, ↓reduceIte]
        rfl
      rw [hr, hdF hm]
      exact ⟨rfl, rfl, h⟩
  · exact ⟨rfl, h.onKey j⟩
  · exact ⟨rfl, h.onSubmit i j⟩
  · exact ⟨rfl, rfl, h.onDirect i x⟩
  · exact ⟨rfl, rfl, h.onBackdoor q⟩

/-- Library construction (no cited result): the relation holds between the initial states of
the protocol with the shared functionality and of the simulator with the multi-session
functionality. -/
theorem JucSim.init (C : Finset (Fin 2)) (κ : ℕ) :
    JucSim C (({} : JucState m), { signerCorrupt := decide ((0 : Fin 2) ∈ C) })
      ({ signerCorrupt := decide ((0 : Fin 2) ∈ C) },
        { secParam := κ, corrupted := C, sessions := fun _ => none }) :=
  ⟨rfl, JucRel.init C κ⟩

/-- Library construction (no cited result): an input of a party to a session returns the same
result in the protocol and in the multi-session functionality, and keeps the relation. -/
theorem JucSim.party {C : Finset (Fin 2)} {x : JucState m × SigState}
    {y : SigState × MultiSessionState 2 (Fin m) SigState} (h : JucSim C x y) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) :
    (jucRealParty C i req x).1 = (jucMultiInput i req y.2).1 ∧
      JucSim C (jucRealParty C i req x).2 (y.1, (jucMultiInput i req y.2).2) := by
  obtain ⟨s, e⟩ := x
  obtain ⟨e', t⟩ := y
  have he : e' = e := h.shared
  have hrel : JucRel C s e t := h.rel
  rw [he]
  have hp := hrel.party i req
  exact ⟨hp.1, rfl, hp.2⟩

/-- Library construction (no cited result): a network query returns the same reply from the
protocol with the shared functionality and from the simulator with the multi-session
functionality, and keeps the relation. -/
theorem JucSim.net {C : Finset (Fin 2)} {x : JucState m × SigState}
    {y : SigState × MultiSessionState 2 (Fin m) SigState} (h : JucSim C x y)
    (q : JucRoutedQ m) :
    (jucRealNet C q x).1 = (jucIdealNet C q y).1 ∧
      JucSim C (jucRealNet C q x).2 (jucIdealNet C q y).2 := by
  obtain ⟨s, e⟩ := x
  obtain ⟨e', t⟩ := y
  have he : e' = e := h.shared
  have hrel : JucRel C s e t := h.rel
  rw [he]
  exact hrel.net q

end Cslib.Crypto.Protocols.UC
