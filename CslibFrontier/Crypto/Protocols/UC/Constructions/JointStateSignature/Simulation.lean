/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.JointStateSignature.Invariant
import CslibFrontier.Tactic.UpdateSimp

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
    fun pk hk => (fsigOnBackdoor_vk_eq_or q e).elim (fun hv => hv.trans (h.key pk hk))
      (fun ⟨_, hnone, _⟩ => absurd ((h.key pk hk).symm.trans hnone) (Option.some_ne_none pk)),
    fun sig msg hm => mem_signedPairs_onBackdoor q (h.signed sig msg hm),
    fun hc => ht ((fsigOnBackdoor_signerCorrupt q e).symm.trans hc),
    fun b pk msg sig hm => he.settled_onBackdoor (h.settled b pk msg sig hm) q⟩

/-! ### Deliveries to the parties -/

/-- A collected local state with an active session collected nothing. -/
private theorem JucSide.collect_none_of_active {d : JucSide m} {r : Option SigOutput} {a : Fin m}
    (h : (d.collect r).active = some a) : r = none := by
  cases r with
  | none => rfl
  | some out => simp at h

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
  by_cases hj : j' = a
  · subst hj; simpa only [Function.update_self] using hs
  · update_simp using h.slots j'

private theorem restrict_deliver_signature (p : SigSlots) (sig : List Bool) (i : Fin 2)
    (hi : i ≠ 0) : (p.deliver (.signature sig)).restrict i = p.restrict i := by
  fin_cases i <;> simp_all

private theorem restrict_deliver_verified (p : SigSlots) (ok : Bool) (i : Fin 2) (hi : i ≠ 1) :
    (p.deliver (.verified ok)).restrict i = p.restrict i := by
  fin_cases i <;> simp_all

private theorem onBackdoor_deliverSign_of {s : SigState} {msg sig : List Bool}
    (hp : s.pendingSign = some msg) (ha : s.acceptsSig msg sig = true) :
    (fsigOnBackdoor (.deliverSign sig) s).2 =
      { s with pendingSign := none, sigOut := some sig,
               signedPairs := (sig, msg) :: s.signedPairs } := by
  simp only [fsigOnBackdoor, hp, ha, ↓reduceIte]

/-- A backdoor query to the shared functionality that keeps its agreement with the copies and
the slots of the honest parties keeps the relation. -/
private theorem JucRel.onBackdoor_of_restrict {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (q : SigBackQ)
    (hcopy : ∀ j, CopyRel j (jucCopy t j) (fsigOnBackdoor q e).2)
    (hres : ∀ i, i ∉ C →
      (fsigOnBackdoor q e).2.toSigSlots.restrict i = e.toSigSlots.restrict i) :
    JucRel C s (fsigOnBackdoor q e).2 t :=
  h.of_shared (h.inv.onBackdoor q) (fsigOnBackdoor_signerCorrupt q e) hcopy
    (fun i hi => sigPolled_eq_of_restrict C i (hres i hi)) fun i hi =>
      SigSlots.restrict_congr_fun (g := fun p : SigSlots => p.unanswered i)
        (fun p => SigSlots.unanswered_restrict p i) (hres i hi)

/-- An honest party whose request the shared functionality has not answered has an active
session whose copy holds the untagged request. -/
private theorem SideRel.active_of_unanswered {C : Finset (Fin 2)} {i : Fin 2} {V : JucSide m}
    {e : SigState} {copy : Fin m → SigState} (h : SideRel C i V e copy) (hi : i ∉ C)
    {x : SigInput} (hun : e.unanswered i = some x) :
    ∃ a y, V.active = some a ∧ (copy a).unanswered i = some y ∧ x = tagInput a y := by
  cases hact : V.active with
  | none => exact (Option.some_ne_none _ (hun.symm.trans (h.idle hi hact))).elim
  | some a =>
    have hca : (copy a).unanswered i = (V.slots a).unanswered i :=
      SigSlots.restrict_congr_fun (g := fun p : SigSlots => p.unanswered i)
        (fun p => SigSlots.unanswered_restrict p i) (h.slots a)
    have hmap := hun.symm.trans
      ((h.busy a hi hact).2.trans (congrArg (Option.map (tagInput a)) hca.symm))
    obtain ⟨y, hy, hxy⟩ := Option.map_eq_some_iff.mp hmap.symm
    exact ⟨a, y, rfl, hy, hxy.symm⟩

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
  · update_simp using h.keys j'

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

/-- An honest-party delivery on `side`: when the shared backdoor query `q` delivers `out` (a
signature for the signer `0` or a verdict for the verifier `1`) to the shared slots while session
`a` is active, and the forwarded backdoor query `bq` delivers `out` to the slots of copy `a`, the
relation is preserved if the copy relation holds for `a` and every other session. -/
private theorem JucRel.onDeliver_honest {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t)
    {side : Fin 2} {a : Fin m} {q bq : SigBackQ} (out : SigOutput)
    (hside : side ∉ C)
    (hact : (s.view C e side).active = some a)
    (hside_out : (side = 0 ∧ ∃ sig, out = .signature sig) ∨
      (side = 1 ∧ ∃ ok, out = .verified ok))
    (he_slots : (fsigOnBackdoor q e).2.toSigSlots = e.toSigSlots.deliver out)
    (hc_slots : (fsigOnBackdoor bq (jucCopy t a)).2.toSigSlots =
      (jucCopy t a).toSigSlots.deliver out)
    (hcopy_a : CopyRel a (fsigOnBackdoor bq (jucCopy t a)).2 (fsigOnBackdoor q e).2)
    (hcopy_ne : ∀ j', j' ≠ a → CopyRel j' (jucCopy t j') (fsigOnBackdoor q e).2) :
    JucRel C s (fsigOnBackdoor q e).2 (jucMultiNet C (.inr ⟨a, bq⟩) t).2 := by
  have hcopy : jucCopy (jucMultiNet C (.inr ⟨a, bq⟩) t).2 =
      Function.update (jucCopy t) a (fsigOnBackdoor bq (jucCopy t a)).2 :=
    jucCopy_update t a _
  have hp0 : sigPolled C side e = none := JucSide.collect_none_of_active hact
  have hV : s.view C e side = s.side side := congrArg (JucSide.collect (s.side side)) hp0
  have hsact : (s.side side).active = some a := hV ▸ hact
  have hs : SideRel C side (s.side side) e (jucCopy t) := hV ▸ h.side side
  have hdel : sigPolled C side (fsigOnBackdoor q e).2 = some out ∧
      (∀ p : SigSlots, (p.deliver out).unanswered side = none ∧
        (p.deliver out).keyGenPending = p.keyGenPending ∧
        ((p.restrict side).deliver out).restrict side = (p.deliver out).restrict side) ∧
      ∀ (p : SigSlots) (i : Fin 2), i ≠ side → (p.deliver out).restrict i = p.restrict i := by
    rcases hside_out with ⟨rfl, sig, rfl⟩ | ⟨rfl, ok, rfl⟩
    · refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩, fun p => restrict_deliver_signature p sig⟩
      simp only [sigPolled_zero, hside, ↓reduceIte,
        show (fsigOnBackdoor q e).2.sigOut = some sig from congrArg SigSlots.sigOut he_slots,
        Option.map_some]
    · refine ⟨?_, fun _ => ⟨rfl, rfl, rfl⟩, fun p => restrict_deliver_verified p ok⟩
      simp only [sigPolled_one, hside, ↓reduceIte,
        show (fsigOnBackdoor q e).2.verifyOut = some ok from congrArg SigSlots.verifyOut he_slots,
        Option.map_some]
  have hview : s.view C (fsigOnBackdoor q e).2 side =
      { slots := Function.update (s.side side).slots a
          (((s.side side).slots a).deliver out), active := none } :=
    (congrArg (JucSide.collect (s.side side)) hdel.1).trans (JucSide.collect_some hsact _)
  have hkg : (fsigOnBackdoor bq (jucCopy t a)).2.keyGenPending = (jucCopy t a).keyGenPending :=
    (congrArg SigSlots.keyGenPending hc_slots).trans (hdel.2.1 _).2.1
  have hvk : (fsigOnBackdoor bq (jucCopy t a)).2.vk = (jucCopy t a).vk :=
    (fsigOnBackdoor_vk_eq_or bq (jucCopy t a)).elim id fun ⟨h1, _, h2⟩ =>
      absurd (h2.symm.trans (hkg.trans h1)) Bool.false_ne_true
  refine ⟨(fsigOnBackdoor_signerCorrupt q e).trans h.corrupt, h.inv.onBackdoor q,
    fun j' => ?_, fun j' => ?_, fun i' => ?_⟩
  · rw [hcopy]
    by_cases hj : j' = a
    · rw [hj, Function.update_self]
      exact hcopy_a
    · update_simp using hcopy_ne j' hj
  · rw [hcopy]
    exact h.keys_update a j' hvk
  · rw [hcopy]
    by_cases hi : i' = side
    · rw [hi, hview]
      exact hs.deliver a out _
        ((congrArg (fun p : SigSlots => p.restrict side) hc_slots).trans
          (SigSlots.restrict_congr (f := fun p : SigSlots => p.deliver out)
            (fun p => (hdel.2.1 p).2.2) (hs.slots a)))
        ((congrArg (fun p : SigSlots => p.unanswered side) he_slots).trans (hdel.2.1 _).1)
    · exact h.side_of_restrict
        ((congrArg (fun p : SigSlots => p.restrict i') he_slots).trans (hdel.2.2 _ i' hi)) a
        ((congrArg (fun p : SigSlots => p.restrict i') hc_slots).trans (hdel.2.2 _ i' hi))

/-- A delivery of a signature to the shared functionality keeps the relation. For an honest
signer the simulator delivers the signature to the copy of the session of the tagged message,
which accepts it: a rejection recorded in the copy is settled in the shared functionality. -/
private theorem JucRel.onDeliverSign {C : Finset (Fin 2)} {s : JucState m} {e : SigState}
    {t : MultiSessionState 2 (Fin m) SigState} (h : JucRel C s e t) (sig : List Bool) :
    JucRel C s (fsigOnBackdoor (.deliverSign sig) e).2
      ((jucForward C e (.inr (.deliverSign sig))).elim t fun d =>
        (jucMultiNet C (.inr d) t).2) := by
  cases hp : e.pendingSign with
  | none =>
    simp only [fsigOnBackdoor, hp, jucForward, ite_self, Option.elim_none]
    exact h
  | some w =>
    by_cases ha : e.acceptsSig w sig = true
    · have he := onBackdoor_deliverSign_of hp ha
      by_cases h0 : (0 : Fin 2) ∈ C
      · simp only [jucForward, h0, ↓reduceIte, Option.elim_none]
        exact h.onBackdoor_of_restrict (.deliverSign sig)
          (fun j => (h.copy j).shared_onBackdoor h.inv (.deliverSign sig) fun hc =>
            absurd h0 (decide_eq_false_iff_not.mp (h.corrupt.symm.trans hc)))
          fun i hi => by
            rw [he]
            exact restrict_deliver_signature e.toSigSlots sig i fun hc => hi (hc ▸ h0)
      · have hcorF : e.signerCorrupt = false := h.corrupt.trans (decide_eq_false h0)
        obtain ⟨a, y, hact, hcy, hxy⟩ :=
          (h.side 0).active_of_unanswered h0 (congrArg (Option.map SigInput.sign) hp)
        obtain ⟨msg, hcps, rfl⟩ := Option.map_eq_some_iff.mp hcy
        obtain rfl : w = tagSession a msg := SigInput.sign.inj hxy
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
            some ⟨a, .deliverSign sig⟩ := by
          simp only [jucForward, h0, hp, ha, ↓reduceIte, untagSession_tagSession, Option.map_some]
        rw [hf]
        refine h.onDeliver_honest (.signature sig) h0 hact (Or.inl ⟨rfl, sig, rfl⟩)
          (congrArg SigState.toSigSlots he) (congrArg SigState.toSigSlots hc') ?_ fun j' hj => ?_
        · rw [hc']
          refine ⟨hc' ▸ (h.copy a).inv.onBackdoor (.deliverSign sig),
            (h.copy a).corrupt.trans (fsigOnBackdoor_signerCorrupt _ e).symm,
            fun pk hk => (congrArg SigState.vk he).trans ((h.copy a).key pk hk),
            fun σ msg' hm => ?_, fun _ σ msg' hm => ?_, fun b pk msg' sig' hm =>
              h.inv.settled_onBackdoor ((h.copy a).settled b pk msg' sig' hm) (.deliverSign sig)⟩
          · rw [he]
            rcases List.mem_cons.mp hm with heq | hm'
            · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((h.copy a).signed σ msg' hm')
          · rw [he] at hm
            rcases List.mem_cons.mp hm with heq | hm'
            · obtain ⟨rfl, hmsg⟩ := Prod.mk.inj heq
              rw [(tagSession_injective hmsg).2]
              exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ ((h.copy a).tagged hcorF σ msg' hm')
        · refine (h.copy j').shared_onBackdoor h.inv (.deliverSign sig) fun _ σ msg' hm => ?_
          rw [he] at hm
          rcases List.mem_cons.mp hm with heq | hm'
          · exact absurd (tagSession_injective (Prod.mk.inj heq).2).1 hj
          · exact (h.copy j').tagged hcorF σ msg' hm'
    · simp only [fsigOnBackdoor, hp, ha, Bool.false_eq_true, ↓reduceIte, jucForward, ite_self,
        Option.elim_none]
      exact h

/-! ### Verdicts -/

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
  · simp only [he, jucForward, hp, ite_self, Option.elim_none]
    exact h
  have hshared : ∀ j', CopyRel j' (jucCopy t j') (fsigOnBackdoor (.deliverVerify ok) e).2 :=
    fun j' => (h.copy j').shared_onBackdoor h.inv (.deliverVerify ok) fun hc σ msg' hm =>
      (h.copy j').tagged hc σ msg' (congrArg SigState.signedPairs he ▸ hm)
  by_cases h1 : (1 : Fin 2) ∈ C
  · simp only [jucForward, h1, ↓reduceIte, Option.elim_none]
    exact h.onBackdoor_of_restrict (.deliverVerify ok) hshared
      fun i hi => by
        rw [he]
        exact restrict_deliver_verified e.toSigSlots _ i fun hc => hi (hc ▸ h1)
  obtain ⟨a, y, hact, hcy, hxy⟩ :=
    (h.side 1).active_of_unanswered h1 (congrArg (Option.map _) hp)
  obtain ⟨⟨pk', msg, sig'⟩, hcpv, rfl⟩ := Option.map_eq_some_iff.mp hcy
  obtain ⟨rfl, rfl, rfl⟩ := SigInput.verify.inj hxy
  have hverd := (h.copy a).verdict_eq h.inv pk msg sig ok
  have hc' : (fsigOnBackdoor (.deliverVerify (e.verdict pk (tagSession a msg) sig ok).1)
      (jucCopy t a)).2 =
      { jucCopy t a with
        pendingVerify := none, verifyOut := some (e.verdict pk (tagSession a msg) sig ok).1,
        verifyTable := ((jucCopy t a).verdict pk msg sig
          (e.verdict pk (tagSession a msg) sig ok).1).2 } := by
    simp only [fsigOnBackdoor, hcpv, hverd]
  have hf : jucForward (m := m) C e (.inr (.deliverVerify ok)) =
      some ⟨a, .deliverVerify (e.verdict pk (tagSession a msg) sig ok).1⟩ := by
    simp only [jucForward, h1, hp, ↓reduceIte, untagSession_tagSession, Option.map_some]
  rw [hf]
  refine h.onDeliver_honest (.verified (e.verdict pk (tagSession a msg) sig ok).1) h1 hact
    (Or.inr ⟨rfl, _, rfl⟩) (congrArg SigState.toSigSlots he) (congrArg SigState.toSigSlots hc')
    ?_ fun j' _ => hshared j'
  rw [hc']
  refine ⟨hc' ▸ (h.copy a).inv.onBackdoor _, (hshared a).corrupt, (hshared a).key,
    (hshared a).signed, (hshared a).tagged, fun b pk' msg' sig' hm => ?_⟩
  rcases SigState.mem_verdict hm with hold | hnew
  · exact (hshared a).settled b pk' msg' sig' hold
  · simp only [Prod.mk.injEq] at hnew
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hnew
    rw [hverd]
    exact SigState.settled_deliverVerify hp ok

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
  · by_cases hi : i ∈ C
    · have hp := h.party i req
      simp only [jucRealNet_inl, jucIdealNet, jucMultiNet_inl, hi, ↓reduceIte, Sum.elim_inl, id_eq]
      exact ⟨congrArg Sum.inl hp.1, rfl, hp.2⟩
    · simp only [jucRealNet_inl, jucIdealNet, jucMultiNet_inl, hi, ↓reduceIte, Sum.elim_inl, id_eq]
      exact ⟨trivial, rfl, h⟩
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
  obtain rfl : e' = e := h.shared
  have hp := h.rel.party i req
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
  obtain rfl : e' = e := h.shared
  exact h.rel.net q

end Cslib.Crypto.Protocols.UC
