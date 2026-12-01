/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Defs

/-!
# The simulation relation of the joint-state signature construction

This module defines the relation `JucSim` between the states of the two executions that
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature.lean` compares: the protocol
`jucSigProtocol` with its shared copy of `fsig`, and the simulator `jucSigSim` with the
multi-session functionality `fsig.multiSession (Fin m)`. It proves that the relation holds
initially and that it is kept by the inputs of the parties, which return equal results, by the
scheduling queries of the network port and by the direct inputs of corrupted parties to the shared
copy. The deliveries of the adversary to the shared copy are treated in
`CslibFrontier/Crypto/Protocols/UC/Constructions/JointStateSignature/Simulation.lean`.

The relation has three layers.

* `CopyRel j c e` relates the copy `c` of session `j` to the shared copy `e`. The copy satisfies
  the ledger invariant `SigState.Inv` and runs for the same signer status; a key of the copy is
  the shared key; a signature in the ledger of the copy is in the shared ledger on the tagged
  message, and conversely when the signer is honest; and a verdict recorded in the copy is settled
  in the shared copy for the tagged message (`SigState.Settled`). The entries of the shared
  ledger for the messages of other sessions are not constrained by the relation with `c`: this is
  how a signature of one session stays useless in another.
* `SideRel C i V e copy` relates the local state `V` that party `i` has after collecting
  (`JucState.view`) to the copies and to the shared copy: every copy holds the party's slots of
  its session (`SigSlots.restrict`), and the shared copy holds an unanswered request of an honest
  party exactly when the party has an active session, whose tagged request it is.
* `JucRel C s e t` states both for every session and every party, with the ledger invariant of
  the shared copy and the keys that the signer fetched; `JucSim C x y` adds that the state of the
  simulator is the shared copy.

The statements are constructions of this library for its execution model and are not results of
the cited papers. Corruption is static, the number of sessions is fixed and messages are pulled
(#8377); the shared functionality is ideal (#6043).

## Main definitions

* `Cslib.Crypto.Protocols.UC.SigSlots.restrict`: the slots of one party.
* `Cslib.Crypto.Protocols.UC.JucState.view`: the local state of a party after collecting.
* `Cslib.Crypto.Protocols.UC.CopyRel`, `Cslib.Crypto.Protocols.UC.SideRel`,
  `Cslib.Crypto.Protocols.UC.JucRel`, `Cslib.Crypto.Protocols.UC.JucSim`: the relation.

## Main results

* `Cslib.Crypto.Protocols.UC.JucRel.init`: the relation holds initially.
* `Cslib.Crypto.Protocols.UC.JucRel.party`: an input of a party returns equal results and keeps
  the relation.
* `Cslib.Crypto.Protocols.UC.JucRel.onKey`, `Cslib.Crypto.Protocols.UC.JucRel.onSubmit`: the
  scheduling queries keep the relation.
* `Cslib.Crypto.Protocols.UC.JucRel.onDirect`: a direct input of a corrupted party to the shared
  copy keeps the relation.

## References

* [R. Canetti and T. Rabin, *Universal Composition with Joint State*][CanettiRabin2003], CRYPTO
  2003, LNCS 2729: the multi-session extension of a functionality and signatures with joint state.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and emulation.
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.UC

variable {m : ℕ}

/-! ### The slots of one party -/

/-- The part of the slots that party `i` writes and reads: the exchanges for key generation and
signing for the signer `0`, the exchange for verification for the verifier `1`. The slots of the
other party are reset. -/
def SigSlots.restrict (p : SigSlots) (i : Fin 2) : SigSlots :=
  if i = 0 then
    { keyGenPending := p.keyGenPending, pendingSign := p.pendingSign, sigOut := p.sigOut }
  else { pendingVerify := p.pendingVerify, verifyOut := p.verifyOut }

/-- A function of the slots that factors through the part of party `i` respects agreement
on that part. -/
theorem SigSlots.restrict_congr {i : Fin 2} {f : SigSlots → SigSlots}
    (hf : ∀ p : SigSlots, (f (p.restrict i)).restrict i = (f p).restrict i) {p q : SigSlots}
    (h : p.restrict i = q.restrict i) : (f p).restrict i = (f q).restrict i := by
  rw [← hf p, h, hf q]

/-- A value computed from the slots that factors through the part of party `i` respects
agreement on that part. -/
theorem SigSlots.restrict_congr_fun {α : Type} {i : Fin 2} {g : SigSlots → α}
    (hg : ∀ p : SigSlots, g (p.restrict i) = g p) {p q : SigSlots}
    (h : p.restrict i = q.restrict i) : g p = g q := by
  rw [← hg p, h, hg q]

/-- An input of party `i` reads and writes the party's part of the slots only. -/
private theorem onInput_restrict (p : SigSlots) (vk : Option (List Bool)) (i : Fin 2)
    (x : SigInput) :
    ((p.restrict i).onInput vk i x).1 = (p.onInput vk i x).1 ∧
      ((p.restrict i).onInput vk i x).2.restrict i = (p.onInput vk i x).2.restrict i := by
  obtain ⟨kg, ps, so, pv, vo⟩ := p
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · cases x with
    | keyGen => cases vk <;> cases kg <;> exact ⟨rfl, rfl⟩
    | sign msg => cases vk <;> cases ps <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  · cases x with
    | verify pk msg sig => cases pv <;> exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩

/-- An input of party `i` leaves the other party's part of the slots unchanged. -/
private theorem restrict_onInput_of_ne (p : SigSlots) (vk : Option (List Bool)) (i i' : Fin 2)
    (h : i' ≠ i) (x : SigInput) : (p.onInput vk i x).2.restrict i' = p.restrict i' := by
  obtain ⟨kg, ps, so, pv, vo⟩ := p
  revert i i'
  refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => ?_⟩,
    Fin.forall_fin_two.2 ⟨fun _ => ?_, fun h => absurd rfl h⟩⟩
  · cases x with
    | keyGen => cases vk <;> cases kg <;> rfl
    | sign msg => cases vk <;> cases ps <;> rfl
    | _ => rfl
  · cases x with
    | verify pk msg sig => cases pv <;> rfl
    | _ => rfl

/-- The unanswered request of party `i` is in the party's part of the slots. -/
theorem SigSlots.unanswered_restrict (p : SigSlots) (i : Fin 2) :
    (p.restrict i).unanswered i = p.unanswered i := by
  revert i
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-- An input does not replace an unanswered request. -/
private theorem unanswered_onInput (p : SigSlots) (vk : Option (List Bool)) (i : Fin 2)
    (x : SigInput) (h : p.unanswered i ≠ none) :
    (p.onInput vk i x).2.unanswered i = p.unanswered i := by
  obtain ⟨kg, ps, so, pv, vo⟩ := p
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩
  · cases x with
    | keyGen => cases vk <;> cases kg <;> rfl
    | sign msg =>
      cases ps with
      | none => exact absurd rfl h
      | some w => cases vk <;> rfl
    | _ => rfl
  · cases x with
    | verify pk msg sig =>
      cases pv with
      | none => exact absurd rfl h
      | some w => rfl
    | _ => rfl

/-! ### Local views and copies -/

/-- The local state of party `i` once it has collected what the shared functionality in the state
`e` holds for it: the state from which the party's next activation proceeds. -/
def JucState.view (s : JucState m) (C : Finset (Fin 2)) (e : SigState) (i : Fin 2) : JucSide m :=
  (s.side i).collect (sigPolled C i e)

/-- A local state with the activity of a collected state is not changed by collecting again. -/
private theorem JucSide.collect_eq_self {d d' : JucSide m} {r : Option SigOutput}
    (h : d'.active = (d.collect r).active) : d'.collect r = d' := by
  obtain ⟨sl, ac⟩ := d
  obtain ⟨sl', ac'⟩ := d'
  cases r with
  | none => rfl
  | some out =>
    cases ac with
    | none =>
      obtain rfl : ac' = none := h
      rfl
    | some a =>
      obtain rfl : ac' = none := h
      rfl

private theorem JucSide.collect_of_idle {d : JucSide m} (h : d.active = none)
    (r : Option SigOutput) : d.collect r = d := by
  obtain ⟨sl, ac⟩ := d
  obtain rfl : ac = none := h
  cases r <;> rfl

/-- The view of the party whose local state was replaced by a state that is collected already. -/
private theorem view_update_self (s : JucState m) (C : Finset (Fin 2)) (e₂ : SigState) (i : Fin 2)
    (d' : JucSide m) (k' : Fin m → Option (List Bool))
    (hd : d'.collect (sigPolled C i e₂) = d') :
    ({ side := Function.update s.side i d', keys := k' } : JucState m).view C e₂ i = d' := by
  simp only [JucState.view, Function.update_self]
  exact hd

/-- The view of a party whose local state was not replaced and that polls the same result. -/
private theorem view_update_of_ne (s : JucState m) (C : Finset (Fin 2)) {e e₂ : SigState}
    {i i' : Fin 2} (hne : i' ≠ i) (d' : JucSide m) (k' : Fin m → Option (List Bool))
    (hp : sigPolled C i' e₂ = sigPolled C i' e) :
    ({ side := Function.update s.side i d', keys := k' } : JucState m).view C e₂ i' =
      s.view C e i' := by
  simp only [JucState.view, Function.update_of_ne hne, hp]

/-- The copies after the copy of session `j` was replaced. -/
theorem jucCopy_update (t : MultiSessionState 2 (Fin m) SigState) (j : Fin m)
    (c : SigState) :
    jucCopy { t with sessions := Function.update t.sessions j (some c) } =
      Function.update (jucCopy t) j c := by
  funext j'
  by_cases h : j' = j <;> simp [jucCopy, h]

/-- The result that the signer polls: the delivered signature, unless the signer is corrupted. -/
theorem sigPolled_zero (C : Finset (Fin 2)) (e : SigState) :
    sigPolled C 0 e = if (0 : Fin 2) ∈ C then none else e.sigOut.map SigOutput.signature := by
  by_cases h : (0 : Fin 2) ∈ C <;> simp only [sigPolled, sigRoutedCall, h, ↓reduceIte]
  rfl

/-- The result that the verifier polls: the verdict, unless the verifier is corrupted. -/
theorem sigPolled_one (C : Finset (Fin 2)) (e : SigState) :
    sigPolled C 1 e = if (1 : Fin 2) ∈ C then none else e.verifyOut.map SigOutput.verified := by
  by_cases h : (1 : Fin 2) ∈ C <;> simp only [sigPolled, sigRoutedCall, h, ↓reduceIte]
  rfl

/-- The result that party `i` polls depends on the party's part of the slots only. -/
theorem sigPolled_eq_of_restrict (C : Finset (Fin 2)) {e e' : SigState} (i : Fin 2)
    (h : e'.toSigSlots.restrict i = e.toSigSlots.restrict i) :
    sigPolled C i e' = sigPolled C i e := by
  revert i
  refine Fin.forall_fin_two.2 ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : e'.sigOut = e.sigOut := (congrArg SigSlots.sigOut h :)
    rw [sigPolled_zero, sigPolled_zero, h0]
  · have h1 : e'.verifyOut = e.verifyOut := (congrArg SigSlots.verifyOut h :)
    rw [sigPolled_one, sigPolled_one, h1]

private theorem sigPolled_of_mem {C : Finset (Fin 2)} {i : Fin 2} (h : i ∈ C) (e : SigState) :
    sigPolled C i e = none := by
  simp only [sigPolled, sigRoutedCall, h, ↓reduceIte]

/-! ### The relation -/

/-- The copy `c` of session `j` and the shared functionality `e` agree on the messages of the
session: the ledger of `c` is the part of the ledger of `e` on the messages tagged with `j`. -/
structure CopyRel (j : Fin m) (c e : SigState) : Prop where
  /-- The copy satisfies the ledger invariant. -/
  inv : c.Inv
  /-- The copy and the shared functionality run for the same signer status. -/
  corrupt : c.signerCorrupt = e.signerCorrupt
  /-- A key registered in the copy is the shared key. -/
  key : ∀ pk, c.vk = some pk → e.vk = some pk
  /-- A signature delivered in the copy was delivered on the tagged message. -/
  signed : ∀ sig msg, (sig, msg) ∈ c.signedPairs → (sig, tagSession j msg) ∈ e.signedPairs
  /-- With an honest signer, a signature delivered on a message tagged with `j` was delivered in
  the copy. -/
  tagged : e.signerCorrupt = false → ∀ sig msg,
    (sig, tagSession j msg) ∈ e.signedPairs → (sig, msg) ∈ c.signedPairs
  /-- A verdict recorded in the copy is settled in the shared functionality. -/
  settled : ∀ b pk msg sig, (b, pk, msg, sig) ∈ c.verifyTable →
    e.Settled pk (tagSession j msg) sig b

/-- Party `i`'s part of the relation, for the collected local state `V` of the party: the copies
hold the party's slots, and the shared functionality is answering for an honest party exactly
the request of the party's active session. -/
structure SideRel (C : Finset (Fin 2)) (i : Fin 2) (V : JucSide m) (e : SigState)
    (copy : Fin m → SigState) : Prop where
  /-- The copy of every session holds the party's slots of the session. -/
  slots : ∀ j, (copy j).toSigSlots.restrict i = (V.slots j).restrict i
  /-- An honest party with no active session has no unanswered request in the shared
  functionality. -/
  idle : i ∉ C → V.active = none → e.unanswered i = none
  /-- The unanswered request of an honest party in the shared functionality is the tagged request
  of the party's active session. -/
  busy : ∀ a, i ∉ C → V.active = some a →
    (V.slots a).unanswered i ≠ none ∧
      e.unanswered i = ((V.slots a).unanswered i).map (tagInput a)

/-- The simulation relation between the state `s` of the joint-state protocol with the shared
functionality `e`, and the simulator, whose state is `e` as well, with the multi-session
functionality `t`. Library construction. -/
structure JucRel (C : Finset (Fin 2)) (s : JucState m) (e : SigState)
    (t : MultiSessionState 2 (Fin m) SigState) : Prop where
  /-- The shared functionality runs for the corruption status of the signer. -/
  corrupt : e.signerCorrupt = decide ((0 : Fin 2) ∈ C)
  /-- The shared functionality satisfies the ledger invariant. -/
  inv : e.Inv
  /-- The copy of every session agrees with the shared functionality on the session. -/
  copy : ∀ j, CopyRel j (jucCopy t j) e
  /-- The copy of a session has the key that the signer fetched for the session. -/
  keys : ∀ j, (jucCopy t j).vk = s.keys j
  /-- The parts of the two parties. -/
  side : ∀ i, SideRel C i (s.view C e i) e (jucCopy t)

/-- The relation between the states of the two machines: the simulator holds the state of the
shared functionality, and `JucRel` relates the protocol state, the shared functionality and the
multi-session functionality. Library construction. -/
structure JucSim (C : Finset (Fin 2)) (x : JucState m × SigState)
    (y : SigState × MultiSessionState 2 (Fin m) SigState) : Prop where
  /-- The simulator's state is the state of the shared functionality. -/
  shared : y.1 = x.2
  /-- The protocol state, the shared functionality and the copies are related. -/
  rel : JucRel C x.1 x.2 y.2

private theorem CopyRel.onInput {j : Fin m} {c e : SigState} (h : CopyRel j c e) (i : Fin 2)
    (x : SigInput) : CopyRel j (fsigOnInput i x c).2 e :=
  ⟨h.inv.onInput i x, h.corrupt, h.key, h.signed, h.tagged, h.settled⟩

private theorem CopyRel.shared_onInput {j : Fin m} {c e : SigState} (h : CopyRel j c e)
    (i : Fin 2) (x : SigInput) : CopyRel j c (fsigOnInput i x e).2 :=
  ⟨h.inv, h.corrupt, h.key, h.signed, h.tagged, h.settled⟩

/-- The part of a party is kept when the copies keep the party's slots and the shared
functionality keeps the unanswered request of the party. -/
theorem SideRel.transfer {C : Finset (Fin 2)} {i : Fin 2} {V : JucSide m}
    {e e₂ : SigState} {copy copy' : Fin m → SigState} (h : SideRel C i V e copy)
    (hc : ∀ j, (copy' j).toSigSlots.restrict i = (copy j).toSigSlots.restrict i)
    (he : i ∉ C → e₂.unanswered i = e.unanswered i) : SideRel C i V e₂ copy' :=
  ⟨fun j => (hc j).trans (h.slots j), fun hi ha => (he hi).trans (h.idle hi ha),
    fun a hi ha => ⟨(h.busy a hi ha).1, (he hi).trans (h.busy a hi ha).2⟩⟩

/-- Library construction (no cited result): the relation holds initially. -/
theorem JucRel.init (C : Finset (Fin 2)) (κ : ℕ) :
    JucRel C ({} : JucState m) { signerCorrupt := decide ((0 : Fin 2) ∈ C) }
      { secParam := κ, corrupted := C, sessions := fun _ => none } := by
  have hV : ∀ i, ({} : JucState m).view C { signerCorrupt := decide ((0 : Fin 2) ∈ C) } i = {} :=
    fun i => JucSide.collect_of_idle rfl _
  refine ⟨rfl, SigState.inv_init _, fun j => ⟨SigState.inv_init _, rfl,
    fun _ h => (Option.some_ne_none _ h.symm).elim, fun _ _ h => (List.not_mem_nil h).elim,
    fun _ _ _ h => (List.not_mem_nil h).elim, fun _ _ _ _ h => (List.not_mem_nil h).elim⟩,
    fun j => rfl, fun i => ?_⟩
  rw [hV i]
  revert i
  refine Fin.forall_fin_two.2 ⟨⟨fun j => rfl, fun _ _ => rfl, fun a _ h => ?_⟩,
    ⟨fun j => rfl, fun _ _ => rfl, fun a _ h => ?_⟩⟩ <;>
  exact (Option.some_ne_none a h.symm).elim

/-- The relation depends on the protocol state through the keys and the views, and on the
multi-session functionality through the copies. -/
private theorem JucRel.congr {C : Finset (Fin 2)} {s s' : JucState m} {e : SigState}
    {t t' : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (hk : s'.keys = s.keys)
    (hv : ∀ i, s'.view C e i = s.view C e i) (ht : jucCopy t' = jucCopy t) : JucRel C s' e t' :=
  ⟨h.corrupt, h.inv, fun j => by rw [ht]; exact h.copy j,
    fun j => by rw [ht, hk]; exact h.keys j, fun i => by rw [hv i, ht]; exact h.side i⟩

/-- A change of the shared functionality that keeps its agreement with the copies, the results
that the honest parties poll and their unanswered requests keeps the relation. -/
theorem JucRel.of_shared {C : Finset (Fin 2)} {s : JucState m} {e e₂ : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (hinv : e₂.Inv)
    (hcor : e₂.signerCorrupt = e.signerCorrupt) (hcopy : ∀ j, CopyRel j (jucCopy t j) e₂)
    (hpoll : ∀ i, i ∉ C → sigPolled C i e₂ = sigPolled C i e)
    (hun : ∀ i, i ∉ C → e₂.unanswered i = e.unanswered i) : JucRel C s e₂ t := by
  refine ⟨hcor.trans h.corrupt, hinv, hcopy, h.keys, fun i => ?_⟩
  have hv : s.view C e₂ i = s.view C e i := by
    by_cases hi : i ∈ C
    · exact congrArg (JucSide.collect (s.side i))
        ((sigPolled_of_mem hi e₂).trans (sigPolled_of_mem hi e).symm)
    · exact congrArg (JucSide.collect (s.side i)) (hpoll i hi)
  rw [hv]
  exact (h.side i).transfer (fun _ => rfl) (hun i)

/-- Replacing the slots of session `j` in the local state of party `i`, and the copy of session
`j`, by slots and a copy that agree on the party's part. -/
private theorem SideRel.update {C : Finset (Fin 2)} {i : Fin 2} {V : JucSide m} {e : SigState}
    {copy : Fin m → SigState} (h : SideRel C i V e copy) (j : Fin m) (v : SigSlots)
    (c : SigState) (hs : c.toSigSlots.restrict i = v.restrict i)
    (hu : i ∉ C → V.active = some j → v.unanswered i = (V.slots j).unanswered i) :
    SideRel C i { V with slots := Function.update V.slots j v } e (Function.update copy j c) := by
  refine ⟨fun j' => ?_, h.idle, fun a hC ha => ?_⟩
  · change (Function.update copy j c j').toSigSlots.restrict i =
      (Function.update V.slots j v j').restrict i
    by_cases hj : j' = j
    · rw [hj, Function.update_self, Function.update_self]
      exact hs
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
      exact h.slots j'
  · have hb := h.busy a hC ha
    have hu' : (Function.update V.slots j v a).unanswered i = (V.slots a).unanswered i := by
      by_cases hj : a = j
      · rw [hj, Function.update_self]
        exact hu hC (hj ▸ ha)
      · rw [Function.update_of_ne hj]
    exact ⟨fun hn => hb.1 (hu'.symm.trans hn),
      hb.2.trans (congrArg (Option.map (tagInput a)) hu'.symm)⟩

/-- Replacing the copy of session `j` by a copy with the same part of party `i`. -/
theorem SideRel.update_copy {C : Finset (Fin 2)} {i : Fin 2} {V : JucSide m}
    {e : SigState} {copy : Fin m → SigState} (h : SideRel C i V e copy) (j : Fin m)
    (c : SigState) (hs : c.toSigSlots.restrict i = (copy j).toSigSlots.restrict i) :
    SideRel C i V e (Function.update copy j c) := by
  refine h.transfer (fun j' => ?_) fun _ => rfl
  by_cases hj : j' = j
  · rw [hj, Function.update_self]
    exact hs
  · rw [Function.update_of_ne hj]

/-! ### Inputs of the parties -/

/-- Library construction (no cited result): an activation of party `i` of the protocol on an
input of a session and the same input to the multi-session functionality return the same
result and keep the relation. This holds for an honest and for a corrupted party. -/
theorem JucRel.party {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (i : Fin 2)
    (req : SubSessionInput (Fin m) SigInput) :
    (s.onParty (sigPolled C i e) i req).1 = (jucMultiInput i req t).1 ∧
      JucRel C (s.onParty (sigPolled C i e) i req).2 e (jucMultiInput i req t).2 := by
  obtain ⟨j, x⟩ := req
  have hk : (jucCopy t j).vk = s.keys j := h.keys j
  have hs := (h.side i).slots j
  have hcopy : jucCopy (jucMultiInput i ⟨j, x⟩ t).2 =
      Function.update (jucCopy t) j (fsigOnInput i x (jucCopy t j)).2 := jucCopy_update t j _
  have hview : (s.onParty (sigPolled C i e) i ⟨j, x⟩).2.view C e i =
      { s.view C e i with
        slots := Function.update (s.view C e i).slots j
          (((s.view C e i).slots j).onInput (s.keys j) i x).2 } :=
    view_update_self s C e i _ s.keys (JucSide.collect_eq_self (d := s.side i) rfl)
  have hview' : ∀ i', i' ≠ i →
      (s.onParty (sigPolled C i e) i ⟨j, x⟩).2.view C e i' = s.view C e i' :=
    fun i' hne => view_update_of_ne s C hne _ s.keys rfl
  refine ⟨?_, h.corrupt, h.inv, fun j' => ?_, fun j' => ?_, fun i' => ?_⟩
  · change (((s.view C e i).slots j).onInput (s.keys j) i x).1 =
      ((jucCopy t j).toSigSlots.onInput (jucCopy t j).vk i x).1
    rw [hk]
    exact (SigSlots.restrict_congr_fun (g := fun p : SigSlots => (p.onInput (s.keys j) i x).1)
      (fun p => (onInput_restrict p _ i x).1) hs).symm
  · rw [hcopy]
    by_cases hj : j' = j
    · rw [hj, Function.update_self]
      exact (h.copy j).onInput i x
    · rw [Function.update_of_ne hj]
      exact h.copy j'
  · rw [hcopy]
    by_cases hj : j' = j
    · rw [hj, Function.update_self]
      exact hk
    · rw [Function.update_of_ne hj]
      exact h.keys j'
  · rw [hcopy]
    by_cases hi : i' = i
    · rw [hi, hview]
      refine (h.side i).update j _ _ ?_ fun hC ha =>
        unanswered_onInput _ _ i x ((h.side i).busy j hC ha).1
      change ((jucCopy t j).toSigSlots.onInput (jucCopy t j).vk i x).2.restrict i = _
      rw [hk]
      exact SigSlots.restrict_congr (f := fun p : SigSlots => (p.onInput (s.keys j) i x).2)
        (fun p => (onInput_restrict p _ i x).2) hs
    · rw [hview' i' hi]
      exact (h.side i').update_copy j _ (restrict_onInput_of_ne _ _ i i' hi x)

/-! ### Scheduling queries: fetching the key -/

private theorem sigRoutedCall_of_mem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (x : SigInput) (e : SigState) : sigRoutedCall C i x e = (none, e) :=
  ite_eq_left hi

private theorem sigRoutedCall_of_notMem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∉ C)
    (x : SigInput) (e : SigState) : sigRoutedCall C i x e = fsigOnInput i x e :=
  ite_eq_right hi

private theorem sigKeyOf_map_key (o : Option (List Bool)) :
    sigKeyOf (o.map SigOutput.key) = o := by
  cases o <;> rfl

/-- The key that the signer fetches from the shared functionality. -/
private theorem sigKeyOf_pollKey (C : Finset (Fin 2)) (e : SigState) :
    sigKeyOf (sigRoutedCall C 0 .pollKey e).1 = if (0 : Fin 2) ∈ C then none else e.vk := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [sigRoutedCall_of_mem h0, ite_eq_left h0]
    rfl
  · rw [sigRoutedCall_of_notMem h0, ite_eq_right h0]
    exact sigKeyOf_map_key e.vk

/-- Storing the collected local state of a party does not change the views. -/
private theorem view_store (s : JucState m) (C : Finset (Fin 2)) (e : SigState) (i : Fin 2)
    (r : Option SigOutput) (hr : r = sigPolled C i e) (i' : Fin 2) :
    ({ s with side := Function.update s.side i ((s.side i).collect r) } : JucState m).view C e
      i' = s.view C e i' := by
  subst hr
  by_cases hi : i' = i
  · rw [hi]
    exact view_update_self s C e i _ s.keys (JucSide.collect_eq_self (d := s.side i) rfl)
  · exact view_update_of_ne s C hi _ s.keys rfl

private theorem restrict_keyGenPending (p : SigSlots) (b : Bool) (i : Fin 2) (hi : i ≠ 0) :
    ({ p with keyGenPending := b } : SigSlots).restrict i = p.restrict i := by
  revert i
  exact Fin.forall_fin_two.2 ⟨fun h => absurd rfl h, fun _ => rfl⟩

/-- A key-generation request changes at most the slot of the request. -/
private theorem onInput_keyGen (p : SigSlots) (vk : Option (List Bool)) :
    ∃ b, (p.onInput vk 0 .keyGen).2 = { p with keyGenPending := b } := by
  obtain ⟨kg, ps, so, pv, vo⟩ := p
  cases vk <;> cases kg <;> exact ⟨_, rfl⟩

/-- The result that a party polls and its unanswered request depend on four slots only. -/
theorem sigPolled_unanswered_of_fields (C : Finset (Fin 2)) {e e₂ : SigState}
    (h0 : e₂.sigOut = e.sigOut) (h1 : e₂.verifyOut = e.verifyOut)
    (h2 : e₂.pendingSign = e.pendingSign) (h3 : e₂.pendingVerify = e.pendingVerify) (i : Fin 2) :
    sigPolled C i e₂ = sigPolled C i e ∧ e₂.unanswered i = e.unanswered i := by
  revert i
  refine Fin.forall_fin_two.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [sigPolled_zero, sigPolled_zero, h0]
  · exact congrArg (Option.map SigInput.sign) h2
  · rw [sigPolled_one, sigPolled_one, h1]
  · exact congrArg (Option.map _) h3

/-- The signer's call for key generation keeps the relation, the results that the parties poll
and the shared key. -/
private theorem JucRel.keyGenCall {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) :
    JucRel C s (sigRoutedCall C 0 .keyGen e).2 t ∧
      (∀ i, sigPolled C i (sigRoutedCall C 0 .keyGen e).2 = sigPolled C i e) ∧
      (sigRoutedCall C 0 .keyGen e).2.vk = e.vk := by
  by_cases h0 : (0 : Fin 2) ∈ C
  · rw [sigRoutedCall_of_mem h0]
    exact ⟨h, fun _ => rfl, rfl⟩
  · rw [sigRoutedCall_of_notMem h0]
    obtain ⟨b, hb⟩ := onInput_keyGen e.toSigSlots e.vk
    have he₁ : (fsigOnInput 0 .keyGen e).2 = { e with keyGenPending := b } :=
      (congrArg (fun p => ({ e with toSigSlots := p } : SigState)) hb :)
    have hx : ∀ i, sigPolled C i (fsigOnInput 0 .keyGen e).2 = sigPolled C i e ∧
        (fsigOnInput 0 .keyGen e).2.unanswered i = e.unanswered i := by
      rw [he₁]
      exact fun i => sigPolled_unanswered_of_fields C (e := e) (e₂ := { e with keyGenPending := b })
        rfl rfl rfl rfl i
    exact ⟨h.of_shared (h.inv.onInput 0 .keyGen) rfl
      (fun j => (h.copy j).shared_onInput 0 .keyGen) (fun i _ => (hx i).1) (fun i _ => (hx i).2),
      fun i => (hx i).1, rfl⟩

/-- The signer records the shared key for session `j` and the simulator delivers the key to the
copy of the session: the copy accepts the key, because it has no key and no accepted verdict
under the shared key. -/
private theorem JucRel.registerKey {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (h0 : (0 : Fin 2) ∉ C)
    (j : Fin m) (pk : List Bool) (hvk : e.vk = some pk)
    (hkg : ((s.view C e 0).slots j).keyGenPending = true) (r : Option SigOutput)
    (hr : r = sigPolled C 0 e) (t₁ : MultiSessionState 2 (Fin m) SigState)
    (ht₁ : jucCopy t₁ = jucCopy t) :
    JucRel C (s.fetchKey r j (some pk)) e
      (jucMultiNet C (.inr ⟨j, .deliverKeyGen pk⟩) t₁).2 := by
  subst hr
  have hcorF : e.signerCorrupt = false := h.corrupt.trans (decide_eq_false h0)
  have hckg : (jucCopy t j).keyGenPending = true :=
    (congrArg SigSlots.keyGenPending ((h.side 0).slots j) :).trans hkg
  have hcvk : (jucCopy t j).vk = none := (h.copy j).inv.keyGen hckg
  have hno : ∀ sig msg, (sig, tagSession j msg) ∉ e.signedPairs := fun sig msg hm => by
    have hm' := (h.copy j).tagged hcorF sig msg hm
    rw [((h.copy j).inv.noKey hcvk).1] at hm'
    exact List.not_mem_nil hm'
  have hacc : (jucCopy t j).acceptsKey pk = true := by
    have hna : hasAcceptedPk (jucCopy t j).verifyTable pk = false := by
      cases hh : hasAcceptedPk (jucCopy t j).verifyTable pk with
      | false => rfl
      | true =>
        obtain ⟨msg, sig, hm⟩ := hasAcceptedPk_iff.mp hh
        rcases (h.copy j).settled true pk msg sig hm with ⟨-, -, hp⟩ | hl
        · exact (hno sig msg hp).elim
        · obtain ⟨sig', hp⟩ := h.inv.accepted pk _ sig hcorF hvk hl
          exact (hno sig' msg hp).elim
    simp [SigState.acceptsKey, hcvk, hna]
  have hc' : (fsigOnBackdoor (.deliverKeyGen pk) (jucCopy t j)).2 =
      { jucCopy t j with keyGenPending := false, vk := some pk } :=
    ite_eq_left (by simp [hckg, hacc])
  have hcopy : jucCopy (jucMultiNet C (.inr ⟨j, .deliverKeyGen pk⟩) t₁).2 =
      Function.update (jucCopy t) j
        { jucCopy t j with keyGenPending := false, vk := some pk } := by
    have h1 : jucCopy (jucMultiNet C (.inr ⟨j, .deliverKeyGen pk⟩) t₁).2 =
        Function.update (jucCopy t₁) j (fsigOnBackdoor (.deliverKeyGen pk) (jucCopy t₁ j)).2 :=
      jucCopy_update t₁ j _
    rw [h1, ht₁, hc']
  have hview : (s.fetchKey (sigPolled C 0 e) j (some pk)).view C e 0 =
      { s.view C e 0 with
        slots := Function.update (s.view C e 0).slots j
          { (s.view C e 0).slots j with keyGenPending := false } } :=
    view_update_self s C e 0 _ _ (JucSide.collect_eq_self (d := s.side 0) rfl)
  have hview' : ∀ i', i' ≠ 0 →
      (s.fetchKey (sigPolled C 0 e) j (some pk)).view C e i' = s.view C e i' :=
    fun i' hne => view_update_of_ne s C hne _ _ rfl
  refine ⟨h.corrupt, h.inv, fun j' => ?_, fun j' => ?_, fun i' => ?_⟩
  · rw [hcopy]
    by_cases hj : j' = j
    · rw [hj, Function.update_self]
      exact ⟨hc' ▸ (h.copy j).inv.onBackdoor (.deliverKeyGen pk), (h.copy j).corrupt,
        fun pk' hk' => (Option.some.inj hk') ▸ hvk, (h.copy j).signed, (h.copy j).tagged,
        (h.copy j).settled⟩
    · rw [Function.update_of_ne hj]
      exact h.copy j'
  · rw [hcopy]
    by_cases hj : j' = j
    · rw [hj, Function.update_self]
      change some pk = Function.update s.keys j (some pk) j
      rw [Function.update_self]
    · rw [Function.update_of_ne hj]
      change _ = Function.update s.keys j (some pk) j'
      rw [Function.update_of_ne hj]
      exact h.keys j'
  · rw [hcopy]
    by_cases hi : i' = 0
    · rw [hi, hview]
      exact (h.side 0).update j _ _
        (SigSlots.restrict_congr (f := fun p : SigSlots => { p with keyGenPending := false })
          (fun _ => rfl) ((h.side 0).slots j)) fun _ _ => rfl
    · rw [hview' i' hi]
      exact (h.side i').update_copy j _ (restrict_keyGenPending _ false i' hi)

/-- The scheduling query `JucNetQ.key j` keeps the relation. -/
theorem JucRel.onKey {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (j : Fin m) :
    JucSim C (jucRealNet C (.inr (.inl (.key j))) (s, e)).2
      (jucIdealNet C (.inr (.inl (.key j))) (e, t)).2 := by
  have hkc : (jucCopy t j).keyGenPending = ((s.view C e 0).slots j).keyGenPending :=
    (congrArg SigSlots.keyGenPending ((h.side 0).slots j) :)
  have ht₁ : jucCopy (jucMultiNet C (.inr ⟨j, .pollKeyGen⟩) t).2 = jucCopy t :=
    (jucCopy_update t j _).trans (Function.update_eq_self j (jucCopy t))
  by_cases hkg : ((s.view C e 0).slots j).keyGenPending = true
  · have hc : (jucMultiNet C (.inr ⟨j, .pollKeyGen⟩) t).1 =
        (.inr (.keyGenPending true) : RoutedNetR SigOutput SigBackR) :=
      congrArg (fun b => (Sum.inr (SigBackR.keyGenPending b) : RoutedNetR SigOutput SigBackR))
        (hkc.trans hkg)
    have hr : (jucRealNet C (.inr (.inl (.key j))) (s, e)).2 = _ := ite_eq_left hkg
    have hd : (jucIdealNet C (.inr (.inl (.key j))) (e, t)).2 = _ := ite_eq_left hc
    rw [hr, hd]
    dsimp only
    obtain ⟨hrel₁, hpoll₁, hvk₁⟩ := h.keyGenCall
    have hk := sigKeyOf_pollKey C (sigRoutedCall C 0 .keyGen e).2
    by_cases h0 : (0 : Fin 2) ∈ C
    · rw [ite_eq_left h0] at hk
      rw [hk]
      exact ⟨rfl, hrel₁.congr rfl (view_store s C _ 0 _ (hpoll₁ 0).symm) ht₁⟩
    · rw [ite_eq_right h0, hvk₁] at hk
      cases hv : e.vk with
      | none =>
        rw [hv] at hk
        rw [hk]
        exact ⟨rfl, hrel₁.congr rfl (view_store s C _ 0 _ (hpoll₁ 0).symm) ht₁⟩
      | some pk =>
        rw [hv] at hk
        rw [hk]
        exact ⟨rfl, hrel₁.registerKey h0 j pk (hvk₁.trans hv)
          ((congrArg (fun r => (((s.side 0).collect r).slots j).keyGenPending)
            (hpoll₁ 0)).trans hkg) _ (hpoll₁ 0).symm _ ht₁⟩
  · have hc : ¬(jucMultiNet C (.inr ⟨j, .pollKeyGen⟩) t).1 =
        (.inr (.keyGenPending true) : RoutedNetR SigOutput SigBackR) :=
      fun hc => hkg (hkc.symm.trans (SigBackR.keyGenPending.inj (Sum.inr.inj hc)))
    have hr : (jucRealNet C (.inr (.inl (.key j))) (s, e)).2 = _ := ite_eq_right hkg
    have hd : (jucIdealNet C (.inr (.inl (.key j))) (e, t)).2 = _ := ite_eq_right hc
    rw [hr, hd]
    exact ⟨rfl, h.congr rfl (view_store s C e 0 _ rfl) ht₁⟩

/-! ### Scheduling queries: passing a request on -/

private theorem elim_of_none {α β : Type} {o : Option α} (h : o = none) (a : β) (f : α → β) :
    o.elim a f = a := by
  subst h
  rfl

private theorem elim_of_some {α β : Type} {o : Option α} {x : α} (h : o = some x) (a : β)
    (f : α → β) : o.elim a f = f x := by
  subst h
  rfl

private theorem elim_routedCall_of_mem {C : Finset (Fin 2)} {i : Fin 2} (hi : i ∈ C)
    (o : Option SigInput) (e : SigState) :
    (o.elim e fun x => (sigRoutedCall C i x e).2) = e := by
  cases o with
  | none => rfl
  | some x => exact (congrArg Prod.snd (sigRoutedCall_of_mem hi x e) :)

/-- A backdoor poll for the unanswered request of party `i` reports the request and does not
change the state. -/
private theorem onBackdoor_sigBackPoll (i : Fin 2) (c : SigState) :
    (fsigOnBackdoor (sigBackPoll i) c).2 = c ∧
      jucReported (.inr (fsigOnBackdoor (sigBackPoll i) c).1) = c.unanswered i := by
  revert i
  exact Fin.forall_fin_two.2 ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- A request of slots `q`, tagged and passed on to slots `p` with no unanswered request (and,
for the signer, with a key), is recorded as the unanswered request, and the result is reset. -/
private theorem onInput_request (p q : SigSlots) (vk vk' : Option (List Bool)) (i : Fin 2)
    (j : Fin m) (x : SigInput) (hx : q.unanswered i = some x) (hp : p.unanswered i = none)
    (hvk : i = 0 → vk.isSome = true) :
    (p.onInput vk i (tagInput j x)).2.unanswered i = some (tagInput j x) ∧
      ((p.onInput vk i (tagInput j x)).2.onInput vk' i (sigPoll i)).1 = none := by
  obtain ⟨kg, ps, so, pv, vo⟩ := p
  obtain ⟨kg', ps', so', pv', vo'⟩ := q
  revert i
  refine Fin.forall_fin_two.2 ⟨fun hvk hp hx => ?_, fun _ hp hx => ?_⟩
  · cases ps' with
    | none => exact (Option.some_ne_none x hx.symm).elim
    | some msg =>
      obtain rfl : SigInput.sign msg = x := Option.some.inj hx
      cases ps with
      | some w => exact (Option.some_ne_none _ hp).elim
      | none =>
        cases vk with
        | none => exact (Bool.false_ne_true (hvk rfl)).elim
        | some pk => exact ⟨rfl, rfl⟩
  · cases pv' with
    | none => exact (Option.some_ne_none x hx.symm).elim
    | some r =>
      obtain ⟨pk, msg, sig⟩ := r
      obtain rfl : SigInput.verify pk msg sig = x := Option.some.inj hx
      cases pv with
      | some w => exact (Option.some_ne_none _ hp).elim
      | none => exact ⟨rfl, rfl⟩

/-- An honest party passes the unanswered request of session `j` on to the shared functionality,
which records it: the session becomes the party's active session. -/
private theorem JucRel.submit {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) {i : Fin 2} (hi : i ∉ C)
    (j : Fin m) (x : SigInput) (hact : (s.view C e i).active = none)
    (hx : ((s.view C e i).slots j).unanswered i = some x) :
    JucRel C { s with side := Function.update s.side i { s.view C e i with active := some j } }
      (sigRoutedCall C i (tagInput j x) e).2 t := by
  rw [sigRoutedCall_of_notMem hi]
  have hvk : i = 0 → e.vk.isSome = true := by
    intro h0
    subst h0
    have hcs : (jucCopy t j).pendingSign = ((s.view C e 0).slots j).pendingSign :=
      (congrArg SigSlots.pendingSign ((h.side 0).slots j) :)
    cases hv : (jucCopy t j).vk with
    | none =>
      have hn := ((h.copy j).inv.noKey hv).2
      rw [hcs] at hn
      have hu : ((s.view C e 0).slots j).unanswered 0 = none :=
        (congrArg (Option.map SigInput.sign) hn :)
      exact (Option.some_ne_none x (hx.symm.trans hu)).elim
    | some pk => exact (congrArg Option.isSome ((h.copy j).key pk hv)).trans rfl
  have hreq := onInput_request e.toSigSlots ((s.view C e i).slots j) e.vk e.vk i j x hx
    ((h.side i).idle hi hact) hvk
  have hpoll : sigPolled C i (fsigOnInput i (tagInput j x) e).2 = none :=
    (congrArg Prod.fst (sigRoutedCall_of_notMem hi (sigPoll i) _)).trans hreq.2
  have hview : ({ s with
      side := Function.update s.side i { s.view C e i with active := some j } } :
        JucState m).view C (fsigOnInput i (tagInput j x) e).2 i =
      { s.view C e i with active := some j } :=
    view_update_self s C _ i _ s.keys ((congrArg (JucSide.collect _) hpoll).trans rfl)
  refine ⟨h.corrupt, h.inv.onInput i _, fun j' => (h.copy j').shared_onInput i _, h.keys,
    fun i' => ?_⟩
  by_cases hi' : i' = i
  · rw [hi', hview]
    refine ⟨(h.side i).slots, fun _ ha => (Option.some_ne_none j ha).elim, fun a _ ha => ?_⟩
    have hja : j = a := Option.some.inj ha
    rw [← hja]
    exact ⟨fun hn => Option.some_ne_none x (hx.symm.trans hn),
      hreq.1.trans (congrArg (Option.map (tagInput j)) hx).symm⟩
  · have hres : (fsigOnInput i (tagInput j x) e).2.toSigSlots.restrict i' =
        e.toSigSlots.restrict i' := restrict_onInput_of_ne _ _ i i' hi' _
    rw [view_update_of_ne s C hi' _ s.keys (sigPolled_eq_of_restrict C i' hres)]
    exact (h.side i').transfer (fun _ => rfl) fun _ =>
      SigSlots.restrict_congr_fun (g := fun p : SigSlots => p.unanswered i')
        (fun p => SigSlots.unanswered_restrict p i') hres

/-- Replacing the local state of a corrupted party by a state with the same slots keeps the
relation: the party collects nothing, and its requests are not served. -/
private theorem JucRel.of_corrupt {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) {i : Fin 2} (hi : i ∈ C)
    (d' : JucSide m) (hd : d'.slots = (s.view C e i).slots) :
    JucRel C { s with side := Function.update s.side i d' } e t := by
  have hv : ({ s with side := Function.update s.side i d' } : JucState m).view C e i = d' :=
    view_update_self s C e i d' s.keys
      ((congrArg (JucSide.collect d') (sigPolled_of_mem hi e)).trans rfl)
  refine ⟨h.corrupt, h.inv, h.copy, h.keys, fun i' => ?_⟩
  by_cases hi' : i' = i
  · rw [hi', hv]
    exact ⟨fun j => by rw [hd]; exact (h.side i).slots j, fun hn => absurd hi hn,
      fun _ hn => absurd hi hn⟩
  · rw [view_update_of_ne s C hi' d' s.keys rfl]
    exact h.side i'

/-- A poll of the copy of a session for its unanswered request changes no copy. -/
private theorem jucCopy_sigBackPoll (C : Finset (Fin 2)) (i : Fin 2) (j : Fin m)
    (t : MultiSessionState 2 (Fin m) SigState) :
    jucCopy (jucMultiNet C (.inr ⟨j, sigBackPoll i⟩) t).2 = jucCopy t := by
  have h1 : jucCopy (jucMultiNet C (.inr ⟨j, sigBackPoll i⟩) t).2 =
      Function.update (jucCopy t) j (fsigOnBackdoor (sigBackPoll i) (jucCopy t j)).2 :=
    jucCopy_update t j _
  rw [h1, (onBackdoor_sigBackPoll i (jucCopy t j)).1, Function.update_eq_self]

private theorem JucRel.onSubmit_of_mem {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) {i : Fin 2} (hi : i ∈ C)
    (j : Fin m) :
    JucSim C (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2
      (jucIdealNet C (.inr (.inl (.submit i j))) (e, t)).2 := by
  have hreal : ∃ d' : JucSide m, d'.slots = (s.view C e i).slots ∧
      (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2 =
        ({ s with side := Function.update s.side i d' }, e) := by
    cases hn : (s.view C e i).next i j with
    | none => exact ⟨s.view C e i, rfl, elim_of_none hn _ _⟩
    | some x =>
      exact ⟨{ s.view C e i with active := some j }, rfl, (elim_of_some hn _ _).trans
        (congrArg (Prod.mk _) (congrArg Prod.snd (sigRoutedCall_of_mem hi x e)))⟩
  have ht₁ := jucCopy_sigBackPoll C i j t
  have hideal : ∃ t', jucCopy t' = jucCopy t ∧
      (jucIdealNet C (.inr (.inl (.submit i j))) (e, t)).2 = (e, t') := by
    by_cases hu : (e.unanswered i).isSome = true
    · exact ⟨t, rfl, ite_eq_left hu⟩
    · exact ⟨_, ht₁, (ite_eq_right hu).trans
        (congrArg (fun e' => (e', _)) (elim_routedCall_of_mem hi _ e))⟩
  obtain ⟨d', hd', hr⟩ := hreal
  obtain ⟨t', ht', hd⟩ := hideal
  rw [hr, hd]
  exact ⟨rfl, (h.of_corrupt hi d' hd').congr rfl (fun _ => rfl) ht'⟩

private theorem JucRel.onSubmit_of_notMem {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) {i : Fin 2} (hi : i ∉ C)
    (j : Fin m) :
    JucSim C (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2
      (jucIdealNet C (.inr (.inl (.submit i j))) (e, t)).2 := by
  have hpoll := onBackdoor_sigBackPoll i (jucCopy t j)
  have ht₁ := jucCopy_sigBackPoll C i j t
  have hrep : jucReported (jucMultiNet C (.inr ⟨j, sigBackPoll i⟩) t).1 =
      ((s.view C e i).slots j).unanswered i :=
    hpoll.2.trans (SigSlots.restrict_congr_fun (g := fun p : SigSlots => p.unanswered i)
      (fun p => SigSlots.unanswered_restrict p i) ((h.side i).slots j))
  cases hact : (s.view C e i).active with
  | some a =>
    have hb := (h.side i).busy a hi hact
    have hn : (s.view C e i).next i j = none := by simp [JucSide.next, hact]
    have hu : (e.unanswered i).isSome = true := by
      rw [hb.2]
      cases hx : ((s.view C e i).slots a).unanswered i with
      | none => exact absurd hx hb.1
      | some x => rfl
    have hr : (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2 = _ := elim_of_none hn _ _
    have hd : (jucIdealNet C (.inr (.inl (.submit i j))) (e, t)).2 = _ := ite_eq_left hu
    rw [hr, hd]
    exact ⟨rfl, h.congr rfl (view_store s C e i _ rfl) rfl⟩
  | none =>
    have hu : ¬(e.unanswered i).isSome = true := by simp [(h.side i).idle hi hact]
    have hd : (jucIdealNet C (.inr (.inl (.submit i j))) (e, t)).2 = _ := ite_eq_right hu
    cases hx : ((s.view C e i).slots j).unanswered i with
    | none =>
      have hn : (s.view C e i).next i j = none := by simp [JucSide.next, hact, hx]
      have hr : (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2 = _ := elim_of_none hn _ _
      rw [hr, hd]
      dsimp only
      rw [hrep, hx]
      exact ⟨rfl, h.congr rfl (view_store s C e i _ rfl) ht₁⟩
    | some x =>
      have hn : (s.view C e i).next i j = some (tagInput j x) := by
        simp [JucSide.next, hact, hx]
      have hr : (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2 = _ := elim_of_some hn _ _
      rw [hr, hd]
      dsimp only
      rw [hrep, hx]
      exact ⟨rfl, (h.submit hi j x hact hx).congr rfl (fun _ => rfl) ht₁⟩

/-- A direct input of a corrupted party to the shared functionality keeps the relation. -/
theorem JucRel.onDirect {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (i : Fin 2) (x : SigInput) :
    JucRel C s (sigRoutedNet C (.inl (i, x)) e).2 t := by
  by_cases hi : i ∈ C
  · have h1 : (sigRoutedNet C (.inl (i, x)) e).2 = (fsigOnInput i x e).2 := by
      simp only [sigRoutedNet, routeNet_inl, hi, ↓reduceIte]
      rfl
    rw [h1]
    have hres : ∀ i', i' ∉ C →
        (fsigOnInput i x e).2.toSigSlots.restrict i' = e.toSigSlots.restrict i' :=
      fun i' hi' => restrict_onInput_of_ne _ _ i i' (fun hc => hi' (by rw [hc]; exact hi)) x
    exact h.of_shared (h.inv.onInput i x) rfl (fun j => (h.copy j).shared_onInput i x)
      (fun i' hi' => sigPolled_eq_of_restrict C i' (hres i' hi')) fun i' hi' =>
      SigSlots.restrict_congr_fun (g := fun p : SigSlots => p.unanswered i')
        (fun p => SigSlots.unanswered_restrict p i') (hres i' hi')
  · have h1 : (sigRoutedNet C (.inl (i, x)) e).2 = e := by
      simp only [sigRoutedNet, routeNet_inl, hi, ↓reduceIte]
      rfl
    rw [h1]
    exact h

/-- Library construction (no cited result): the scheduling query `JucNetQ.submit i j` keeps the
relation, for an honest and for a corrupted party `i`. -/
theorem JucRel.onSubmit {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (i : Fin 2) (j : Fin m) :
    JucSim C (jucRealNet C (.inr (.inl (.submit i j))) (s, e)).2
      (jucIdealNet C (.inr (.inl (.submit i j))) (e, t)).2 := by
  by_cases hi : i ∈ C
  · exact h.onSubmit_of_mem hi j
  · exact h.onSubmit_of_notMem hi j

end Cslib.Crypto.Protocols.UC
