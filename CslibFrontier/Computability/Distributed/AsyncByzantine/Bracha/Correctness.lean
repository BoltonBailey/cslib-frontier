/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.AsyncByzantine.Bracha.Protocol
import CslibFrontier.Computability.Distributed.AsyncByzantine.Impossibility
import CslibFrontier.Tactic.FinsetCard

/-!
# Correctness and Sharp Threshold for Bracha's Reliable Broadcast (`n > 3t`)

Global inductive invariant (kept private), safety and liveness proof
(`solvesReliableBroadcast_bracha`, [Bracha1987]), and sharp solvability threshold
(`exists_solvesReliableBroadcast_iff`, combining `brachaProtocol`, `directProtocol`, and
`Protocol.not_solvesReliableBroadcast`, [BrachaToueg1985]; [Bracha1987]).

## Main results

* `Cslib.Distributed.AsyncByzantine.solvesReliableBroadcast_bracha`: correctness of
  `brachaProtocol` for `3 * t < Fintype.card P`.
* `Cslib.Distributed.AsyncByzantine.exists_solvesReliableBroadcast_iff`: sharp threshold
  `Fintype.card P ≤ 2 ∨ 3 * t < Fintype.card P` for any nonempty `V`.

## References

* [G. Bracha, *Asynchronous Byzantine agreement protocols*][Bracha1987]
* [G. Bracha, S. Toueg, *Asynchronous consensus and broadcast protocols*][BrachaToueg1985]
-/

public section

namespace Cslib.Distributed.AsyncByzantine

open Cslib

/-! ### Global inductive invariant -/

/-- Authenticity predicate on a message payload `(src, body)` relative to global state `s`. -/
private def msgAuthProp {P V : Type*} (dealer : P) (input : Option V)
    (s : State P (BrachaState P V) (BrachaMsg V) V) (src : P) : BrachaMsg V → Prop
  | .initial v => src = dealer ∧ input = some v
  | .echo v => (s.proc src).state.sentEcho = some v
  | .ready v => (s.proc src).state.sentReady = some v

/-- Global inductive invariant tracking authenticity, quorum witnesses, threshold triggers, and
in-flight liveness records for `brachaProtocol`. -/
private structure BrachaInv {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    (dealer : P) (t : ℕ) (F : Finset P) (input : Option V)
    (s : State P (BrachaState P V) (BrachaMsg V) V) : Prop where
  msgAuth : ∀ e ∈ s.msgs, msgAuthProp dealer input s e.src e.body
  echoDealer : dealer ∉ F → ∀ p ∉ F, ∀ v, (s.proc p).state.sentEcho = some v → input = some v
  phaseSound : ∀ b, ∀ p ∉ F, ∀ j ∉ F, ∀ v,
    (s.proc p).state.recvFromPhase b j = some v → (s.proc j).state.sentPhase b = some v
  readyWitness : ∀ p ∉ F, ∀ v, (s.proc p).state.sentReady = some v →
    ∃ S : Finset P, echoThreshold (Fintype.card P) t ≤ S.card ∧
      ∀ j ∈ S, j ∉ F → (s.proc j).state.sentEcho = some v
  outSound : ∀ p ∉ F, ∀ v, s.ProcDecided p v →
    2 * t + 1 ≤ (readySenders (s.proc p).state v).card
  phaseSat : ∀ b, ∀ p ∉ F, ∀ v,
    phaseReadyThreshold (Fintype.card P) t b ≤ (phaseSenders b (s.proc p).state v).card →
    (s.proc p).state.sentReady = some v
  outSat : ∀ p ∉ F, ∀ v, 2 * t + 1 ≤ (readySenders (s.proc p).state v).card → s.ProcDecided p v
  initLive : dealer ∉ F → ∀ v, input = some v → ∀ q ∉ F,
    ⟨dealer, q, .initial v⟩ ∈ s.msgs ∨ (s.proc q).state.sentEcho = some v
  phaseLive : ∀ b, ∀ p ∉ F, ∀ v, (s.proc p).state.sentPhase b = some v → ∀ q ∉ F,
    ⟨p, q, .ofPhase b v⟩ ∈ s.msgs ∨ (s.proc q).state.recvFromPhase b p = some v

@[local simp]
private lemma recvCore_proc_self {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} {t : ℕ} {s : State P (BrachaState P V) (BrachaMsg V) V}
    {src dest : P} {body : BrachaMsg V} {mb : Multiset (Envelope P (BrachaMsg V))} :
    ((brachaProtocol P V dealer t).recvCore src dest body mb s).proc dest =
      ⟨(brachaStep dealer t (s.proc dest).state src body).nextState,
        if (s.proc dest).out.isNone then
          (brachaStep dealer t (s.proc dest).state src body).delivered
        else (s.proc dest).out⟩ := by
  simp [Protocol.recvCore, Protocol.updateProc, brachaProtocol]

@[local simp]
private lemma recvCore_proc_ne {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} {t : ℕ} {s : State P (BrachaState P V) (BrachaMsg V) V}
    {src dest p : P} {body : BrachaMsg V} {mb : Multiset (Envelope P (BrachaMsg V))}
    (h : p ≠ dest) :
    ((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p = s.proc p := by
  simp [Protocol.recvCore, h]

@[local simp]
private lemma mem_phaseSenders {P V : Type*} [Fintype P] [DecidableEq V]
    {b : Bool} {st : BrachaState P V} {v : V} {j : P} :
    j ∈ phaseSenders b st v ↔ st.recvFromPhase b j = some v := by
  simp [phaseSenders]

@[local simp]
private lemma mem_readySenders {P V : Type*} [Fintype P] [DecidableEq V]
    {st : BrachaState P V} {v : V} {j : P} :
    j ∈ readySenders st v ↔ st.readyFrom j = some v := by
  simp [readySenders]

section BrachaInvariant

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {dealer : P} {t : ℕ} {F : Finset P} {input : Option V}

private lemma BrachaInv.witness_unique {s : State P (BrachaState P V) (BrachaMsg V) V}
    (hinv : BrachaInv dealer t F input s) (hF : F.card ≤ t)
    {S : Finset P} {u v : V} (hS : echoThreshold (Fintype.card P) t ≤ S.card)
    (hw : ∀ j ∈ S, j ∉ F → (s.proc j).state.sentEcho = some v)
    {p : P} (hp : p ∉ F) (hrp : (s.proc p).state.sentReady = some u) : v = u := by
  obtain ⟨S', hS', hw'⟩ := hinv.readyWitness p hp u hrp
  obtain ⟨k, hki, hkF⟩ := echo_quorum_inter_notMem hF hS hS'
  exact Option.some.inj ((hw k (Finset.mem_inter.mp hki).1 hkF).symm.trans
    (hw' k (Finset.mem_inter.mp hki).2 hkF))

private lemma BrachaInv.out_has_honest_ready {s : State P (BrachaState P V) (BrachaMsg V) V}
    (hinv : BrachaInv dealer t F input s) (hF : F.card ≤ t)
    {p : P} (hp : p ∉ F) {v : V} (hv : s.ProcDecided p v) :
    ∃ k ∉ F, (s.proc k).state.sentReady = some v := by
  have := hinv.outSound p hp v hv
  obtain ⟨k, hkS, hkF⟩ : ∃ k ∈ readySenders (s.proc p).state v, k ∉ F := by finset_card
  exact ⟨k, hkF, hinv.phaseSound true p hp k hkF v (mem_readySenders.mp hkS)⟩

private lemma brachaInv_start (F : Finset P) (input : Option V) :
    BrachaInv dealer t F input ((brachaProtocol P V dealer t).start F input) := by
  constructor
  case msgAuth =>
    intro e he
    obtain ⟨p, -, hp⟩ := Multiset.mem_bind.mp he
    obtain ⟨v, h1, _, rfl⟩ : ∃ v, input = some v ∧ ∃ q, ⟨dealer, q, .initial v⟩ = e := by
      cases input <;> simp only [Protocol.initSend, brachaProtocol] at hp <;>
        split_ifs at hp <;> simp_all [broadcastAll, tagSender]
    exact ⟨rfl, h1⟩
  case initLive =>
    exact fun hd v hinp q _ => Or.inl (Multiset.mem_bind.mpr ⟨dealer, Finset.mem_univ _, by
      simpa [hd, hinp, Protocol.initSend, brachaProtocol] using
        mem_broadcastAll_tag dealer q (BrachaMsg.initial v)⟩)
  all_goals simp [Bool.forall_bool, Protocol.start, Protocol.initState, State.ProcDecided,
    brachaProtocol, brachaInit, BrachaState.recvFromPhase, BrachaState.sentPhase,
    phaseSenders, readySenders, phaseReadyThreshold, echoThreshold]

section RecvCore

variable {s : State P (BrachaState P V) (BrachaMsg V) V} {src dest : P} {body : BrachaMsg V}
  {mb : Multiset (Envelope P (BrachaMsg V))}

private lemma recvCore_state_mono {Q : BrachaState P V → Prop} {p : P}
    (hQ : ∀ st, Q st → Q (brachaStep dealer t st src body).nextState)
    (h : Q (s.proc p).state) :
    Q (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p).state :=
  if hp : p = dest then by simpa [hp] using hQ _ (hp ▸ h) else by simpa [hp] using h

private lemma recvCore_sentPhase_mono (b : Bool) {p : P} {v : V}
    (h : (s.proc p).state.sentPhase b = some v) :
    (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p).state.sentPhase b =
      some v :=
  recvCore_state_mono (Q := fun st => st.sentPhase b = some v)
    (fun _ => brachaStep_sentPhase_mono b) h

private lemma recvCore_phase_witness (hF : F.card ≤ t) (hinv : BrachaInv dealer t F input s)
    (hPhase_pre : ∀ b, ∀ j ∉ F, ∀ v,
      (brachaStep dealer t (s.proc dest).state src body).nextState.recvFromPhase b j = some v →
        (s.proc j).state.sentPhase b = some v)
    (b : Bool) {v : V}
    (hcnt : phaseReadyThreshold (Fintype.card P) t b ≤
      (phaseSenders b (brachaStep dealer t (s.proc dest).state src body).nextState v).card) :
    ∃ S : Finset P, echoThreshold (Fintype.card P) t ≤ S.card ∧
      ∀ j ∈ S, j ∉ F → (s.proc j).state.sentEcho = some v :=
  match b with
  | false => ⟨_, hcnt, fun j hj hjF => hPhase_pre false j hjF v (mem_phaseSenders.mp hj)⟩
  | true => by
    simp only [phaseReadyThreshold] at hcnt
    obtain ⟨k, hkS, hkF⟩ :
        ∃ k ∈ phaseSenders true (brachaStep dealer t (s.proc dest).state src body).nextState v,
          k ∉ F := by finset_card
    exact hinv.readyWitness k hkF v (hPhase_pre true k hkF v (mem_phaseSenders.mp hkS))

private lemma recvCore_live_keep {p q : P} {msg : BrachaMsg V} {v : V}
    {fld : BrachaState P V → Option V}
    (hprev : ⟨p, q, msg⟩ ∈ s.msgs ∨ fld (s.proc q).state = some v)
    (hdrop : ∀ e ∈ s.msgs, e ∉ mb → e = ⟨src, dest, body⟩)
    (hmono : ∀ st s₀ m, fld st = some v → fld (brachaStep dealer t st s₀ m).nextState = some v)
    (hnone : fld (s.proc q).state = none →
      fld (brachaStep dealer t (s.proc q).state p msg).nextState = some v)
    (hsome : ∀ u, fld (s.proc q).state = some u → u = v) :
    ⟨p, q, msg⟩ ∈ ((brachaProtocol P V dealer t).recvCore src dest body mb s).msgs ∨
      fld (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc q).state = some v :=
  hprev.elim
    (fun hmem => if hbase : ⟨p, q, msg⟩ ∈ mb then Or.inl (Multiset.mem_add.mpr (.inl hbase))
      else by
        obtain ⟨rfl, rfl, rfl⟩ := Envelope.mk.inj (hdrop _ hmem hbase)
        cases hf : fld (s.proc q).state with
        | none => exact Or.inr (by simpa using hnone hf)
        | some u => exact Or.inr (by simpa using hmono _ _ _ (hsome u hf ▸ hf)))
    (fun hdone => Or.inr (recvCore_state_mono (Q := fun st => fld st = some v)
      (fun _ => hmono _ _ _) hdone))

private lemma recvCore_readyWitness (hF : F.card ≤ t) (hinv : BrachaInv dealer t F input s)
    (hdest : dest ∉ F)
    (hPhase_pre : ∀ b, ∀ j ∉ F, ∀ v,
      (brachaStep dealer t (s.proc dest).state src body).nextState.recvFromPhase b j = some v →
        (s.proc j).state.sentPhase b = some v) :
    let s' := (brachaProtocol P V dealer t).recvCore src dest body mb s
    ∀ p ∉ F, ∀ v, (s'.proc p).state.sentReady = some v →
      ∃ S : Finset P, echoThreshold (Fintype.card P) t ≤ S.card ∧
        ∀ j ∈ S, j ∉ F → (s'.proc j).state.sentEcho = some v := by
  intro s' p hp v hv
  suffices ∃ S : Finset P, echoThreshold (Fintype.card P) t ≤ S.card ∧
      ∀ j ∈ S, j ∉ F → (s.proc j).state.sentEcho = some v from
    this.imp fun _ ⟨hS, hw⟩ => ⟨hS, fun j hj hjF => recvCore_sentPhase_mono false (hw j hj hjF)⟩
  rcases eq_or_ne p dest with rfl | hpd
  · rcases brachaStep_sentReady_eq_some (by simpa [s'] using hv) with h0 | hcnt | hcnt
    exacts [hinv.readyWitness p hdest v h0, recvCore_phase_witness hF hinv hPhase_pre false hcnt,
      recvCore_phase_witness hF hinv hPhase_pre true hcnt]
  · exact hinv.readyWitness p hp v (by simpa [s', hpd] using hv)

private lemma recvCore_outSound (hinv : BrachaInv dealer t F input s) :
    let s' := (brachaProtocol P V dealer t).recvCore src dest body mb s
    ∀ p ∉ F, ∀ v, s'.ProcDecided p v → 2 * t + 1 ≤ (readySenders (s'.proc p).state v).card := by
  intro s' p hp v hv
  rcases eq_or_ne p dest with rfl | hpd
  · cases hprev : (s.proc p).out with
    | some u => exact (by simpa [s', State.ProcDecided, hprev] using hv : u = v) ▸
        (hinv.outSound p hp u hprev).trans (Finset.card_le_card fun j hj => by
          simpa [s', BrachaState.recvFromPhase] using
            brachaStep_recvFromPhase_mono true (mem_readySenders.mp hj))
    | none =>
      cases body <;> simp only [s', State.ProcDecided, recvCore_proc_self, hprev,
        Option.isNone_none, ↓reduceIte, brachaStep] at hv ⊢ <;> split_ifs at hv ⊢ <;>
        cases hv <;> assumption
  · simpa [s', hpd] using hinv.outSound p hp v (by simpa [s', State.ProcDecided, hpd] using hv)

private lemma recvCore_sat (hF : F.card ≤ t) (hinv : BrachaInv dealer t F input s)
    (hPhase_pre : ∀ b, ∀ j ∉ F, ∀ v,
      (brachaStep dealer t (s.proc dest).state src body).nextState.recvFromPhase b j = some v →
        (s.proc j).state.sentPhase b = some v)
    {b : Bool} {thr : ℕ} (hthr : phaseReadyThreshold (Fintype.card P) t b ≤ thr)
    {Q : ProcState (BrachaState P V) V → Option V}
    (hsat : ∀ p ∉ F, ∀ v, thr ≤ (phaseSenders b (s.proc p).state v).card → Q (s.proc p) = some v)
    (hmono : ∀ p v, Q (s.proc p) = some v →
      Q (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc p) = some v)
    (huniq : ∀ u, Q (s.proc dest) = some u → ∃ k ∉ F, (s.proc k).state.sentReady = some u)
    (hstep : ∀ v, Q (s.proc dest) = none → body = .ofPhase b v →
      thr ≤ (phaseSenders b (brachaStep dealer t (s.proc dest).state src body).nextState v).card →
      thr ≤ (phaseSenders b (s.proc dest).state v).card ∨
        Q (((brachaProtocol P V dealer t).recvCore src dest body mb s).proc dest) = some v) :
    let s' := (brachaProtocol P V dealer t).recvCore src dest body mb s
    ∀ p ∉ F, ∀ v, thr ≤ (phaseSenders b (s'.proc p).state v).card → Q (s'.proc p) = some v := by
  intro s' p hp v hcnt
  rcases eq_or_ne p dest with rfl | hpd
  · simp only [s', recvCore_proc_self] at hcnt
    cases hprev : Q (s.proc p) with
    | some u =>
      obtain ⟨k, hk, hrk⟩ := huniq u hprev
      obtain ⟨S, hS, hw⟩ := recvCore_phase_witness hF hinv hPhase_pre b (hthr.trans hcnt)
      exact hinv.witness_unique hF hS hw hk hrk ▸ hmono p u hprev
    | none => exact if hbm : body = .ofPhase b v then
        (hstep v hprev hbm hcnt).elim (hmono p v ∘ hsat p hp v) id
      else hmono p v (hsat p hp v (hcnt.trans_eq (brachaStep_phaseSenders_card_eq b hbm)))
  · simpa [s', hpd] using hsat p hp v (by simpa [s', hpd] using hcnt)

end RecvCore

private lemma brachaInv_recvCore (hF : F.card ≤ t)
    {s : State P (BrachaState P V) (BrachaMsg V) V} (hinv : BrachaInv dealer t F input s)
    {src dest : P} (hdest : dest ∉ F) {body : BrachaMsg V}
    {msgsBase : Multiset (Envelope P (BrachaMsg V))}
    (hle : msgsBase ≤ s.msgs)
    (hdrop : ∀ e ∈ s.msgs, e ∉ msgsBase → e = ⟨src, dest, body⟩)
    (hauth : src ∉ F → msgAuthProp dealer input s src body) :
    BrachaInv dealer t F input
      ((brachaProtocol P V dealer t).recvCore src dest body msgsBase s) := by
  have hPhase_pre : ∀ b, ∀ j ∉ F, ∀ v,
      (brachaStep dealer t (s.proc dest).state src body).nextState.recvFromPhase b j = some v →
        (s.proc j).state.sentPhase b = some v := fun b j hj v hv =>
    (brachaStep_recvFromPhase_eq_some b hv).elim (hinv.phaseSound b dest hdest j hj v)
      fun ⟨hjs, hbody⟩ => by
        subst hjs hbody
        cases b <;> exact hauth hj
  have hspec := brachaStep_outgoing_spec (dealer := dealer) (t := t) (st := (s.proc dest).state)
    (src := src) (body := body)
  exact
    { msgAuth := fun e he => (Multiset.mem_add.mp he).elim
        (fun he => by
          have hm := hinv.msgAuth e (Multiset.mem_of_le hle he)
          cases hb : e.body <;> simp only [hb, msgAuthProp] at hm ⊢
          exacts [hm, recvCore_sentPhase_mono false hm, recvCore_sentPhase_mono true hm])
        (fun he => hspec.elim (fun ⟨h0, _⟩ => by simp [brachaProtocol, h0] at he)
          fun ⟨b, v, ho, _, hs, _⟩ => by
            obtain ⟨_, rfl⟩ : ∃ q, ⟨dest, q, .ofPhase b v⟩ = e := by
              simpa [brachaProtocol, ho, broadcastAll, tagSender] using he
            cases b <;> simp_all [msgAuthProp, BrachaMsg.ofPhase, BrachaState.sentPhase])
      echoDealer := fun hd p hp v hv => if hpd : p = dest then by
          simp only [hpd, recvCore_proc_self] at hv
          cases body <;> simp only [brachaStep] at hv <;> split_ifs at hv with h1
          · exact Option.some.inj hv ▸ (hauth (h1.1 ▸ hd)).2
          all_goals exact hinv.echoDealer hd dest hdest v hv
        else hinv.echoDealer hd p hp v (by simpa [hpd] using hv)
      phaseSound := fun b p hp j hj v hv => recvCore_sentPhase_mono b <|
        if hpd : p = dest then hPhase_pre b j hj v (by simpa [hpd] using hv)
        else hinv.phaseSound b p hp j hj v (by simpa [hpd] using hv)
      readyWitness := recvCore_readyWitness hF hinv hdest hPhase_pre
      outSound := recvCore_outSound hinv
      phaseSat := fun b => recvCore_sat hF hinv hPhase_pre le_rfl (Q := (·.state.sentReady))
        (hinv.phaseSat b) (fun _ _ => recvCore_sentPhase_mono true) (fun _ hu => ⟨dest, hdest, hu⟩)
        fun v hsr hbm hcnt => by simpa [hbm] using brachaStep_phase_sat_none b hsr (hbm ▸ hcnt)
      outSat := recvCore_sat hF hinv hPhase_pre (b := true) (show t + 1 ≤ 2 * t + 1 by omega)
        (Q := ProcState.out) hinv.outSat
        (fun p v hv => if hp : p = dest then by simp [hp, hp ▸ hv] else by simpa [hp] using hv)
        (fun _ => hinv.out_has_honest_ready hF hdest) fun v hprev hbm hcnt =>
          (brachaStep_deliver_sat (hbm ▸ hcnt)).imp_right fun hdel => by
            simp [hprev, hbm, BrachaMsg.ofPhase, hdel]
      initLive := fun hd v hinp q hq =>
        recvCore_live_keep (fld := BrachaState.sentEcho) (hinv.initLive hd v hinp q hq) hdrop
          (fun _ _ _ => brachaStep_sentPhase_mono false) (fun hse => by simp [brachaStep, hse])
          (fun u hse => Option.some.inj ((hinv.echoDealer hd q hq u hse).symm.trans hinp))
      phaseLive := fun b p hp v hv q hq =>
        if hold : (s.proc p).state.sentPhase b = some v then
          recvCore_live_keep (fld := fun st => st.recvFromPhase b p)
            (hinv.phaseLive b p hp v hold q hq) hdrop
            (fun _ _ _ => brachaStep_recvFromPhase_mono b) (brachaStep_recvFromPhase_of_none b)
            (fun u hu => Option.some.inj ((hinv.phaseSound b q hq p hp u hu).symm.trans hold))
        else by
          obtain rfl : p = dest := by_contra fun hc => hold (by simpa [hc] using hv)
          simp only [recvCore_proc_self] at hv
          exact hspec.elim (fun ⟨_, hsame⟩ => absurd ((hsame b).symm.trans hv) hold)
            fun ⟨b', _, ho, _, hs, hother⟩ => by
              cases b <;> cases b' <;>
                simp_all [Protocol.recvCore, brachaProtocol, broadcastAll, tagSender] }

private lemma brachaInv_reachable (hF : F.card ≤ t)
    {s : State P (BrachaState P V) (BrachaMsg V) V}
    (hr : (brachaProtocol P V dealer t).Reachable F input s) :
    BrachaInv dealer t F input s :=
  let ⟨_, hxl⟩ := hr
  LTS.mtrInv_of_trInv (fun s a _ htr hinv => match a with
    | .deliver e => htr.2.2 ▸ brachaInv_recvCore hF hinv htr.2.1 (Multiset.erase_le e s.msgs)
        (fun _ hm hne => by_contra fun hneq => hne ((Multiset.mem_erase_of_ne hneq).mpr hm))
        (fun _ => hinv.msgAuth e htr.1)
    | .byzRecv _ _ _ => htr.2.2 ▸ brachaInv_recvCore hF hinv htr.2.1 le_rfl (fun _ => absurd)
        (absurd htr.1)
    | .stutter => htr ▸ hinv) _ _ _ hxl (brachaInv_start F input)

private lemma brachaInv_run (hF : F.card ≤ t)
    {ss : ωSequence (State P (BrachaState P V) (BrachaMsg V) V)}
    {xs : ωSequence (Action P (BrachaMsg V))}
    (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs) (k : ℕ) :
    BrachaInv dealer t F input (ss k) :=
  brachaInv_reachable hF ((brachaProtocol P V dealer t).admissibleRun_reachable ha k)

end BrachaInvariant

/-! ### Liveness helpers and uniform stabilization -/

section Liveness

variable {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
  {dealer : P} {t : ℕ} {F : Finset P} {input : Option V}
  {ss : ωSequence (State P (BrachaState P V) (BrachaMsg V) V)}
  {xs : ωSequence (Action P (BrachaMsg V))}

private lemma bracha_omega_proc_mono
    (hexec : ((brachaProtocol P V dealer t).lts F).OmegaExecution ss xs)
    (Q : BrachaState P V → Prop)
    (hQ : ∀ st src m, Q st → Q (brachaStep dealer t st src m).nextState)
    {k j : ℕ} (hkj : k ≤ j) {p : P} (h : Q ((ss k).proc p).state) :
    Q ((ss j).proc p).state :=
  omega_persist_of_not_serves (Q := fun st => Q (st.proc p).state) (Done := fun _ => False)
    (fun {_ a _} htr ih _ => by
      cases a <;>
        first | exact htr ▸ ih | exact htr.2.2 ▸ recvCore_state_mono (fun _ => hQ _ _ _) ih)
    hexec hkj h fun _ _ _ => id

/-- Shared fairness-step helper: if either `e ∈ (ss k).msgs` or `fld (ss k) = some v` already
holds, and delivering `e` at step `j ≥ k` writes `some v` when `none` (while preserving `some v`
and ensuring uniqueness), then `fld (ss j) = some v` holds at some step `j`. -/
private lemma eventual_field_of_mem_or
    (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs)
    {e : Envelope P (BrachaMsg V)} (hdest : e.dest ∉ F) {k : ℕ} {v : V}
    {fld : BrachaState P V → Option V}
    (hor : e ∈ (ss k).msgs ∨ fld ((ss k).proc e.dest).state = some v)
    (hnone : ∀ st, fld st = none → fld (brachaStep dealer t st e.src e.body).nextState = some v)
    (hmono : ∀ st, fld st = some v → fld (brachaStep dealer t st e.src e.body).nextState = some v)
    (hsome : ∀ j, k ≤ j → BrachaInv dealer t F input (ss j) → ∀ u,
      fld ((ss j).proc e.dest).state = some u → u = v)
    (hF : F.card ≤ t) :
    ∃ j, fld ((ss j).proc e.dest).state = some v :=
  hor.elim (fun hmem =>
    let ⟨j, hkj, hj⟩ := ha.2.2 e hdest k hmem
    ⟨j + 1, by
      simpa [(hj ▸ ha.2.1 j).2.2, Protocol.recvHonest] using
        match hf : fld ((ss j).proc e.dest).state with
        | none => hnone _ hf
        | some u => hmono _ (hsome j hkj (brachaInv_run hF ha j) u hf ▸ hf)⟩)
    fun hdone => ⟨k, hdone⟩

/-- Collect a uniform time `K` at which `p` has received phase-`b` message `v` from every honest
sender `r ∈ R`. -/
private lemma eventual_phaseSenders (b : Bool) (hF : F.card ≤ t)
    (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs)
    {R : Finset P} {v : V}
    (hR : ∀ r ∈ R, r ∉ F ∧ ∃ k, ((ss k).proc r).state.sentPhase b = some v)
    {p : P} (hp : p ∉ F) :
    ∃ K, R.card ≤ (phaseSenders b ((ss K).proc p).state v).card := by
  have hev : ∀ r ∈ R, ∃ k, ((ss k).proc p).state.recvFromPhase b r = some v := fun r hr =>
    let ⟨hrF, k, hk⟩ := hR r hr
    eventual_field_of_mem_or (fld := fun st => st.recvFromPhase b r) ha hp
      ((brachaInv_run hF ha k).phaseLive b r hrF v hk p hp)
      (fun _ => brachaStep_recvFromPhase_of_none b) (fun _ => brachaStep_recvFromPhase_mono b)
      (fun j hkj hinvj u hrf => Option.some.inj ((hinvj.phaseSound b p hp r hrF u hrf).symm.trans
        (bracha_omega_proc_mono ha.2.1 (fun st => st.sentPhase b = some v)
          (fun _ _ _ => brachaStep_sentPhase_mono b) hkj hk))) hF
  let pick : R → ℕ := fun r => Classical.choose (hev r.val r.property)
  exact ⟨R.attach.sup pick, Finset.card_le_card fun r hr => by
    simpa using bracha_omega_proc_mono ha.2.1 (fun st => st.recvFromPhase b r = some v)
      (fun _ _ _ => brachaStep_recvFromPhase_mono b)
      (Finset.le_sup (f := pick) (Finset.mem_attach R ⟨r, hr⟩)) (Classical.choose_spec (hev r hr))⟩

private lemma eventual_deliver_of_phase (b : Bool) (hnt : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    (ha : (brachaProtocol P V dealer t).AdmissibleRun F input ss xs)
    {R : Finset P} {v : V} (hcard : phaseReadyThreshold (Fintype.card P) t b ≤ R.card)
    (hR : ∀ r ∈ R, r ∉ F ∧ ∃ k, ((ss k).proc r).state.sentPhase b = some v)
    {q : P} (hq : q ∉ F) :
    ∃ k, (ss k).ProcDecided q v := by
  have hall : ∀ p ∉ F, ∃ k, ((ss k).proc p).state.sentReady = some v := fun p hp =>
    let ⟨K, hK⟩ := eventual_phaseSenders b hF ha hR hp
    ⟨K, (brachaInv_run hF ha K).phaseSat b p hp v (hcard.trans hK)⟩
  obtain ⟨K, hK⟩ := eventual_phaseSenders true hF ha (R := Finset.univ \ F)
    (fun p hp => ⟨(Finset.mem_sdiff.mp hp).2, hall p (Finset.mem_sdiff.mp hp).2⟩) hq
  exact ⟨K, (brachaInv_run hF ha K).outSat q hq v ((by finset_card : 2 * t + 1 ≤ _).trans hK)⟩

end Liveness

/-! ### Correctness theorem (`n > 3t`) -/

/-- **Bracha's reliable broadcast correctness theorem** ([Bracha1987]). For any finite `P` with
`3 * t < Fintype.card P`, arbitrary value type `V` (no finiteness assumption on `V`), and any
broadcaster `dealer : P`, the streamlined three-phase protocol `brachaProtocol P V dealer t`
solves asynchronous Byzantine reliable broadcast against `t` static Byzantine faults. -/
theorem solvesReliableBroadcast_bracha {P V : Type*} [Fintype P] [DecidableEq P] [DecidableEq V]
    {dealer : P} {t : ℕ} (hnt : 3 * t < Fintype.card P) :
    (brachaProtocol P V dealer t).SolvesReliableBroadcast t where
  consistency F hF input s hr i hi j hj v₁ v₂ h₁ h₂ := by
    obtain ⟨k₁, hk₁, hr₁⟩ := (brachaInv_reachable hF hr).out_has_honest_ready hF hi h₁
    obtain ⟨k₂, hk₂, hr₂⟩ := (brachaInv_reachable hF hr).out_has_honest_ready hF hj h₂
    obtain ⟨_, hS, hw⟩ := (brachaInv_reachable hF hr).readyWitness k₁ hk₁ v₁ hr₁
    exact (brachaInv_reachable hF hr).witness_unique hF hS hw hk₂ hr₂
  noSpurious F hF hd input s hr i hi v hv := by
    obtain ⟨k, hk, hrk⟩ := (brachaInv_reachable hF hr).out_has_honest_ready hF hi hv
    obtain ⟨S, hS, hw⟩ := (brachaInv_reachable hF hr).readyWitness k hk v hrk
    obtain ⟨j, hjS, hjF⟩ : ∃ j ∈ S, j ∉ F := by finset_card [echoThreshold]
    exact (brachaInv_reachable hF hr).echoDealer hd j hjF v (hw j hjS hjF)
  validity F hF hd v ss xs ha q hq :=
    eventual_deliver_of_phase false hnt hF ha (R := Finset.univ \ F)
      (show echoThreshold (Fintype.card P) t ≤ _ by finset_card [echoThreshold])
      (fun r hr => let hrF := (Finset.mem_sdiff.mp hr).2
        ⟨hrF, eventual_field_of_mem_or (fld := BrachaState.sentEcho) ha hrF
          ((brachaInv_run hF ha 0).initLive hd v rfl r hrF) (fun _ hse => by simp [brachaStep, hse])
          (fun _ => brachaStep_sentPhase_mono false)
          (fun _ _ hinvj u hse => (Option.some.inj (hinvj.echoDealer hd r hrF u hse)).symm) hF⟩) hq
  totality F hF input ss xs ha i hi k v hv q hq := by
    have := (brachaInv_run hF ha k).outSound i hi v hv
    exact eventual_deliver_of_phase true hnt hF ha (R := readySenders ((ss k).proc i).state v \ F)
      (show t + 1 ≤ _ by finset_card)
      (fun r hr => let ⟨h1, h2⟩ := Finset.mem_sdiff.mp hr
        ⟨h2, k, (brachaInv_run hF ha k).phaseSound true i hi r h2 v (mem_readySenders.mp h1)⟩) hq

/-! ### Exact threshold characterization -/

/-- **Exact solvability threshold for asynchronous Byzantine reliable broadcast.**
For any finite process type `P` with distinguished broadcaster `dealer : P` and any **nonempty**
value domain `V` in the same universe (including a singleton such as `Unit`), a deterministic
asynchronous protocol solving reliable broadcast against `t` static Byzantine faults exists
**if and only if** `Fintype.card P ≤ 2` or `3 * t < Fintype.card P`.

- `3 * t < Fintype.card P`: witnessed by `brachaProtocol` (`solvesReliableBroadcast_bracha`,
  [Bracha1987]).
- `3 ≤ Fintype.card P ≤ 3 * t`: refuted by `Protocol.not_solvesReliableBroadcast`
  ([BrachaToueg1985]; [Bracha1987]).
- `Fintype.card P ≤ 2`: degenerate case where a faulty `dealer` leaves at most one correct
  process, witnessed by `directProtocol` (`solvesReliableBroadcast_direct_of_card_le_two`). -/
theorem exists_solvesReliableBroadcast_iff.{u} (P V : Type u) [Fintype P] [DecidableEq P]
    [Nonempty V] (dealer : P) (t : ℕ) :
    (∃ (S M : Type u) (_ : DecidableEq M) (π : Protocol P S M V dealer),
      π.SolvesReliableBroadcast t) ↔
      Fintype.card P ≤ 2 ∨ 3 * t < Fintype.card P := by
  classical
  exact ⟨fun ⟨_, _, _, π, hsol⟩ => by_contra fun h =>
      π.not_solvesReliableBroadcast (by omega) (by omega) hsol,
    Or.rec
      (fun h2 => ⟨PUnit.{u + 1}, V, inferInstance, directProtocol P V dealer,
        solvesReliableBroadcast_direct_of_card_le_two dealer h2 t⟩)
      (fun h3t => ⟨BrachaState P V, BrachaMsg V, inferInstance, brachaProtocol P V dealer t,
        solvesReliableBroadcast_bracha h3t⟩)⟩

end Cslib.Distributed.AsyncByzantine
