/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.ApproxAgreement.Model
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Fixed-Horizon Single-Hop Asynchronous Approximate Byzantine Agreement (`5 * t < |P|`)

This module constructs the fixed-horizon (`R`-round) single-hop round-tagged asynchronous
approximate Byzantine agreement protocol `asyncApproxProtocol` (a milestone step toward `#7116` and
`#3261`, after Algorithm $A_0$ in Section 4, Lemma 8, p. 509 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]) and proves fair-delivery
termination (`asyncApproxProtocol_terminates`), arbitrary-interval convex-hull validity
(`asyncApproxProtocol_mem_Icc`), `(hi - lo) / 2 ^ R` contraction
(`asyncApproxProtocol_abs_sub_le`), and unit-interval solvability
(`exists_solvesUnitAsyncApproxAgreement`) for `5 * t < Fintype.card P`.

## Main definitions

* `Cslib.Distributed.ApproxAgreement.RoundMsg`,
  `Cslib.Distributed.ApproxAgreement.AsyncApproxState`,
  `Cslib.Distributed.ApproxAgreement.roundSenders`,
  `Cslib.Distributed.ApproxAgreement.roundValues`,
  `Cslib.Distributed.ApproxAgreement.recordHeard`,
  `Cslib.Distributed.ApproxAgreement.AsyncApproxStepResult`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxInit`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxAdvance`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxStep`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol`: fixed-horizon (`R`-round) single-hop
  round-tagged asynchronous approximate agreement protocol (`5 * t < Fintype.card P`).

## Main results

* `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_terminates`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_mem_Icc`,
  `Cslib.Distributed.ApproxAgreement.asyncApproxProtocol_abs_sub_le`,
  `Cslib.Distributed.ApproxAgreement.solvesUnitAsyncApproxAgreement_asyncApprox`: fair-delivery
  termination, arbitrary-interval convex-hull validity, `(hi - lo) / 2 ^ R` contraction, and
  unit-interval solvability of `asyncApproxProtocol` for `5 * t < Fintype.card P`.
* `Cslib.Distributed.ApproxAgreement.exists_solvesUnitAsyncApproxAgreement`: solvability of
  `SolvesUnitAsyncApproxAgreement t ε` for `0 < ε` and
  `Fintype.card P ≤ 1 ∨ 5 * t < Fintype.card P`.

## References

* [D. Dolev, N. A. Lynch, S. S. Pinter, E. W. Stark, W. E. Weihl, *Reaching approximate agreement
  in the presence of faults*][DolevLynchPinterStarkWeihl1986]
-/

public section

namespace Cslib.Distributed.ApproxAgreement

open Cslib Cslib.ωSequence Cslib.Distributed.AsyncByzantine

/-! ### Fixed-horizon single-hop round-tagged asynchronous protocol (`5 * t < |P|`) -/

/-- Round-tagged payload exchanged by `asyncApproxProtocol`. -/
@[ext]
structure RoundMsg (K : Type*) where
  /-- Asynchronous round tag `0 ≤ round < R`. -/
  round : ℕ
  /-- Proposed value for `round`. -/
  val : K
  deriving @[expose] DecidableEq

/-- Local state of a process running `asyncApproxProtocol`. Retaining only the first message per
`(round, src)` deduplicates Byzantine replays and equivocations, while buffering messages for all
current and future rounds `st.round ≤ r < R` handles out-of-order asynchronous arrival and ignores
stale messages from already-completed rounds. -/
structure AsyncApproxState (P K : Type*) where
  /-- Current active round (`0 ≤ round ≤ R`); reaches `R` when all `R` rounds finish. -/
  round : ℕ
  /-- Current estimate (`x p` at round `0`, updated by `multisetMidTrim` at each round). -/
  est : K
  /-- First round-`r` value received from each sender `src : P`: `heard r src`. -/
  heard : ℕ → P → Option K

/-- Distinct senders recorded so far by `st` for round `r`. -/
@[expose] def roundSenders {P K : Type*} [Fintype P]
    (st : AsyncApproxState P K) (r : ℕ) : Finset P :=
  Finset.univ.filter fun j => (st.heard r j).isSome

/-- Multiset of values recorded so far by `st` for round `r`. -/
@[expose] def roundValues {P K : Type*} [Fintype P] [Zero K]
    (st : AsyncApproxState P K) (r : ℕ) : Multiset K :=
  (roundSenders st r).val.map fun j => (st.heard r j).getD 0

/-- Record `val` as the round-`r` value heard from `src` in `st`. -/
@[expose] def recordHeard {P K : Type*} [DecidableEq P]
    (st : AsyncApproxState P K) (r : ℕ) (src : P) (val : K) : AsyncApproxState P K :=
  { st with
    heard := Function.update st.heard r (Function.update (st.heard r) src (some val)) }

/-- Output record of a local step of `asyncApproxProtocol`. -/
structure AsyncApproxStepResult (P K : Type*) where
  /-- Updated local internal state. -/
  nextState : AsyncApproxState P K
  /-- Outgoing `(dest, msg)` multiset emitted in this step. -/
  outgoing : Multiset (P × RoundMsg K)
  /-- Value delivered (`some v`) upon completing round `R`. -/
  delivered : Option K

/-- Initial local state of process `p` with input `v` in `asyncApproxProtocol`. -/
@[expose] def asyncApproxInit (P : Type*) {K : Type*} (v : K) : AsyncApproxState P K where
  round := 0
  est := v
  heard _ _ := none

/-- Bounded cascade advancing `st` through consecutive rounds while `st.round < R` and at least
`Fintype.card P - t` distinct senders are buffered for `st.round`. Accumulates outgoing broadcasts
for every intermediate round `< R` entered during the cascade. -/
@[expose] def asyncApproxAdvance {P K : Type*} [Fintype P] [Field K] [LinearOrder K]
    (t R : ℕ) : ℕ → AsyncApproxState P K → AsyncApproxStepResult P K
  | 0, st => ⟨st, 0, if st.round = R then some st.est else none⟩
  | fuel + 1, st =>
    if st.round < R ∧ Fintype.card P - t ≤ (roundSenders st st.round).card then
      let est' := multisetMidTrim t (roundValues st st.round)
      let r' := st.round + 1
      let st' : AsyncApproxState P K := { st with round := r', est := est' }
      let outThis : Multiset (P × RoundMsg K) :=
        if r' < R then broadcastAll P ⟨r', est'⟩ else 0
      let tail := asyncApproxAdvance t R fuel st'
      ⟨tail.nextState, outThis + tail.outgoing, tail.delivered⟩
    else
      ⟨st, 0, if st.round = R then some st.est else none⟩

/-- Local transition handler for `asyncApproxProtocol`. When `R = 0`, the first received message
delivers `st.est` immediately; when `R > 0`, a fresh `(msg.round, src)` with
`st.round ≤ msg.round < R` is buffered and triggers `asyncApproxAdvance` (stale messages with
`msg.round < st.round` or after `st.round = R` are ignored). -/
@[expose] def asyncApproxStep {P K : Type*} [Fintype P] [DecidableEq P]
    [Field K] [LinearOrder K]
    (t R : ℕ) (st : AsyncApproxState P K) (src : P) (msg : RoundMsg K) :
    AsyncApproxStepResult P K :=
  if R = 0 then
    ⟨st, 0, some st.est⟩
  else if st.round ≤ msg.round ∧ msg.round < R ∧ (st.heard msg.round src).isNone then
    let st₁ := recordHeard st msg.round src msg.val
    asyncApproxAdvance t R (R - st₁.round) st₁
  else
    ⟨st, 0, none⟩

/-- **Fixed-horizon single-hop asynchronous approximate agreement protocol** (step after the
nonterminating Algorithm $A_0$ in Section 4, p. 509 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], using `multisetMidTrim t`
in place of `f_{2t, t}` and halting after a caller-chosen round horizon `R` rather than Algorithm
$A$'s round-0 `reduce^{2t}` spread estimation and `(v, halted)` tags): at start every process
broadcasts `⟨0, x p⟩`; in each round `r < R`, upon collecting `|P| - t` distinct round-`r` senders,
a process updates its estimate via `multisetMidTrim t`, broadcasts `⟨r + 1, est'⟩` if `r + 1 < R`,
and delivers `est'` once `round = R`. -/
@[expose] def asyncApproxProtocol (P K : Type*) [Fintype P] [DecidableEq P]
    [Field K] [LinearOrder K] (t R : ℕ) :
    AsyncProtocol P K (AsyncApproxState P K) (RoundMsg K) where
  init _ v := asyncApproxInit P v
  initMsgs _ v := broadcastAll P ⟨0, v⟩
  next _ st src m := (asyncApproxStep t R st.state src m).nextState
  send _ st src m := (asyncApproxStep t R st.state src m).outgoing
  out _ st src m := (asyncApproxStep t R st.state src m).delivered

/-! ### Private invariant & liveness proofs for `asyncApproxProtocol` -/

section AsyncProofs

variable {P K : Type*} [Fintype P] [DecidableEq P] [Field K] [LinearOrder K]

/-- Ghost proposal reconstructed from `x_p`, `st.round`, and the frozen past buffers `st.heard r`
(`r < st.round`). -/
private def localProposal (t : ℕ) (x_p : K) (st : AsyncApproxState P K) : ℕ → Option K
  | 0 => some x_p
  | r + 1 =>
    if r + 1 ≤ st.round then some (multisetMidTrim t (roundValues st r)) else none

omit [Fintype P] [Field K] [LinearOrder K] in
@[local simp]
private lemma recordHeard_heard (st : AsyncApproxState P K) (r : ℕ) (src : P) (val : K)
    (u : ℕ) (j : P) :
    (recordHeard st r src val).heard u j = if u = r ∧ j = src then some val else st.heard u j := by
  by_cases hu : u = r <;> by_cases hj : j = src <;> simp [recordHeard, hu, hj]

@[local simp]
private lemma recvCore_proc_self {t R : ℕ} {src dest : P} {body : RoundMsg K}
    {base : Multiset (Envelope P (RoundMsg K))}
    {s : State P (AsyncApproxState P K) (RoundMsg K) K} :
    ((asyncApproxProtocol P K t R).recvCore src dest body base s).proc dest =
      ⟨(asyncApproxStep t R (s.proc dest).state src body).nextState,
        if (s.proc dest).out.isNone then
          (asyncApproxStep t R (s.proc dest).state src body).delivered
        else (s.proc dest).out⟩ := by
  simp [AsyncProtocol.recvCore, AsyncProtocol.updateProc, asyncApproxProtocol]

@[local simp]
private lemma recvCore_proc_ne {t R : ℕ} {src dest p : P} {body : RoundMsg K}
    {base : Multiset (Envelope P (RoundMsg K))}
    {s : State P (AsyncApproxState P K) (RoundMsg K) K} (h : p ≠ dest) :
    ((asyncApproxProtocol P K t R).recvCore src dest body base s).proc p = s.proc p := by
  simp [AsyncProtocol.recvCore, h]

omit [DecidableEq P] in
private lemma localProposal_mono {t : ℕ} {x_p : K} {st₁ st₂ : AsyncApproxState P K} {v : K} :
    ∀ {r : ℕ}, localProposal t x_p st₁ r = some v → st₁.round ≤ st₂.round →
      (∀ u < st₁.round, st₂.heard u = st₁.heard u) → localProposal t x_p st₂ r = some v
  | 0, hv, _, _ => hv
  | u + 1, hv, hle, hheard => by
    simp only [localProposal] at hv ⊢
    split_ifs at hv with h1
    simpa only [ite_eq_left (h1.trans hle), roundValues, roundSenders, hheard u h1] using hv

/-- Well-formedness of a single process's local state in `asyncApproxProtocol`. -/
private structure WellFormedLocal (t R : ℕ) (x_p : K) (st : AsyncApproxState P K) : Prop where
  round_le : st.round ≤ R
  prop_round : localProposal t x_p st st.round = some st.est
  past_senders : ∀ r < st.round, Fintype.card P - t ≤ (roundSenders st r).card

/-- Local invariants satisfied by a single `asyncApproxStep` transition. -/
private structure AsyncStepSpec (t R : ℕ) (x_p : K) (st : AsyncApproxState P K)
    (src : P) (msg : RoundMsg K) (res : AsyncApproxStepResult P K) : Prop where
  wf : WellFormedLocal t R x_p res.nextState
  round_mono : st.round ≤ res.nextState.round
  prop_mono : ∀ r v, localProposal t x_p st r = some v →
    localProposal t x_p res.nextState r = some v
  heard_isSome_mono : ∀ r j, (st.heard r j).isSome → (res.nextState.heard r j).isSome
  heard_from : ∀ r j v, res.nextState.heard r j = some v →
    st.heard r j = some v ∨ (r = msg.round ∧ j = src ∧ v = msg.val)
  out_emitted : ∀ r, st.round < r → r ≤ res.nextState.round → r < R →
    ∀ q : P, ∃ v, (q, ⟨r, v⟩) ∈ res.outgoing
  out_prop : ∀ q m, (q, m) ∈ res.outgoing →
    localProposal t x_p res.nextState m.round = some m.val
  stop : res.nextState = st ∨ res.nextState.round = R ∨
    (roundSenders res.nextState res.nextState.round).card < Fintype.card P - t
  del_prop : ∀ v, res.delivered = some v → localProposal t x_p res.nextState R = some v
  del_round : 0 < R → (res.nextState.round = R ↔ st.round = R ∨ res.delivered.isSome)
  round_gt_or_heard : msg.round < R →
    msg.round < res.nextState.round ∨ (res.nextState.heard msg.round src).isSome

omit [DecidableEq P] in
private lemma advance_spec {t R : ℕ} :
    ∀ (fuel : ℕ) (st : AsyncApproxState P K) {x_p : K},
      WellFormedLocal t R x_p st →
      R - st.round ≤ fuel →
      let res := asyncApproxAdvance t R fuel st
      WellFormedLocal t R x_p res.nextState ∧
      st.round ≤ res.nextState.round ∧
      res.nextState.heard = st.heard ∧
      (∀ r, st.round < r → r ≤ res.nextState.round → r < R →
        ∀ q : P, ∃ v, (q, ⟨r, v⟩) ∈ res.outgoing) ∧
      (∀ q m, (q, m) ∈ res.outgoing →
        localProposal t x_p res.nextState m.round = some m.val) ∧
      (res.nextState.round = R ∨
        (roundSenders res.nextState res.nextState.round).card < Fintype.card P - t) ∧
      res.delivered =
        if res.nextState.round = R then some res.nextState.est else none
  | 0, st, _, hwf, hfuel =>
    ⟨hwf, le_rfl, rfl, fun _ _ _ _ => by grind [asyncApproxAdvance], by simp [asyncApproxAdvance],
      Or.inl (by grind [asyncApproxAdvance, hwf.round_le]), rfl⟩
  | fuel + 1, st, x_p, hwf, hfuel => by
    by_cases hcond : st.round < R ∧ Fintype.card P - t ≤ (roundSenders st st.round).card
    · simp only [asyncApproxAdvance, hcond, and_self, ↓reduceIte]
      set st' : AsyncApproxState P K :=
        { st with round := st.round + 1, est := multisetMidTrim t (roundValues st st.round) }
      have hwf' : WellFormedLocal t R x_p st' := ⟨by grind,
        by simp [localProposal, roundValues, roundSenders, st'], fun u hu =>
          if h : u = st.round then h ▸ hcond.2 else hwf.past_senders u (by grind)⟩
      obtain ⟨hwf_t, hle_t, hheard_t, hstep_t, hout_t, hstop_t, hdel_t⟩ :=
        advance_spec fuel st' hwf' (by grind)
      exact ⟨hwf_t, by grind, hheard_t,
        fun r hr1 hr2 hrlt q => match eq_or_lt_of_le (Nat.succ_le_of_lt hr1) with
          | .inl rfl => ⟨st'.est, Multiset.mem_add.mpr (.inl (by simp [hrlt, broadcastAll, st']))⟩
          | .inr h =>
            (hstep_t r (by grind) hr2 hrlt q).imp fun _ => (Multiset.mem_add.mpr <| .inr ·),
        fun q m hm => (Multiset.mem_add.mp hm).elim (fun hm => by
          obtain rfl : ⟨st.round + 1, st'.est⟩ = m := by
            split_ifs at hm <;> simp_all [broadcastAll, st']
          rw [localProposal, ite_eq_left hle_t, roundValues, roundSenders, hheard_t]
          rfl) (hout_t q m),
        hstop_t, hdel_t⟩
    · simp only [asyncApproxAdvance, hcond, ↓reduceIte]
      exact ⟨hwf, le_rfl, trivial, fun _ _ _ _ => by omega, by simp,
        by grind [hwf.round_le], trivial⟩

private lemma asyncApproxStep_spec {t R : ℕ} {st : AsyncApproxState P K} {x_p : K}
    (hwf : WellFormedLocal t R x_p st) (src : P) (msg : RoundMsg K) :
    AsyncStepSpec t R x_p st src msg (asyncApproxStep t R st src msg) := by
  by_cases hfresh : st.round ≤ msg.round ∧ msg.round < R ∧ (st.heard msg.round src).isNone
  · set st₁ := recordHeard st msg.round src msg.val
    have hpast : ∀ u < st.round, st₁.heard u = st.heard u :=
      fun u hu => funext fun j => by simp [st₁, (hu.trans_le hfresh.1).ne]
    have hwf₁ : WellFormedLocal t R x_p st₁ :=
      ⟨hwf.round_le, localProposal_mono hwf.prop_round le_rfl hpast,
        fun u hu => by simpa only [roundSenders, hpast u hu] using hwf.past_senders u hu⟩
    simp only [asyncApproxStep, show R ≠ 0 by omega, hfresh, and_self, ↓reduceIte]
    obtain ⟨hwf_n, hle, hheard_eq, hstep_n, hout_n, hstop_n, hdel_n⟩ :=
      advance_spec (R - st₁.round) st₁ hwf₁ le_rfl
    exact ⟨hwf_n, hle, fun r v hv => localProposal_mono hv hle fun u hu => hheard_eq ▸ hpast u hu,
      fun r j h => by by_cases h1 : r = msg.round ∧ j = src <;> simp [hheard_eq, st₁, h1, h],
      fun r j v hv => by by_cases h1 : r = msg.round ∧ j = src <;> simp_all [st₁],
      hstep_n, hout_n, Or.inr hstop_n, fun v hv => by grind [hwf_n.prop_round],
      fun _ => by grind, fun _ => Or.inr (by simp [hheard_eq, st₁])⟩
  · rw [show asyncApproxStep t R st src msg = ⟨st, 0, if R = 0 then some st.est else none⟩ by
      by_cases hR : R = 0 <;> simp only [asyncApproxStep, hR, hfresh, ↓reduceIte]]
    exact ⟨hwf, le_rfl, fun _ _ h => h, fun _ _ h => h, fun _ _ _ => Or.inl,
      fun _ _ _ _ => by grind, by simp, Or.inl rfl,
      fun v hv => by grind [hwf.round_le, hwf.prop_round], fun _ => by grind,
      fun _ => by grind [Option.isNone_iff_eq_none, Option.isSome_iff_ne_none]⟩

/-- Global reachable-state invariant of `asyncApproxProtocol`. -/
private structure AsyncInv (F : Finset P) (t R : ℕ) (x : P → K)
    (s : State P (AsyncApproxState P K) (RoundMsg K) K) : Prop where
  wf : ∀ p ∉ F, WellFormedLocal t R (x p) (s.proc p).state
  msgs_auth : ∀ e ∈ s.msgs, e.src ∉ F ∧
    localProposal t (x e.src) (s.proc e.src).state e.body.round = some e.body.val
  heard_auth : ∀ p ∉ F, ∀ j ∉ F, ∀ r v,
    (s.proc p).state.heard r j = some v →
      localProposal t (x j) (s.proc j).state r = some v
  stop_cond : 1 ≤ Fintype.card P - t → ∀ p ∉ F,
    (s.proc p).state.round = R ∨
      (roundSenders (s.proc p).state (s.proc p).state.round).card < Fintype.card P - t
  dec_prop : ∀ p ∉ F, ∀ v, s.ProcDecided p v → localProposal t (x p) (s.proc p).state R = some v
  round_iff_dec : 0 < R → ∀ p ∉ F, (s.proc p).state.round = R ↔ (s.proc p).out.isSome

/-- Single-message reception helper preserving `AsyncInv` across both `deliver` and `byzRecv`. -/
private lemma asyncInv_recvCore {F : Finset P} {t R : ℕ} {x : P → K}
    {s : State P (AsyncApproxState P K) (RoundMsg K) K} (hinv : AsyncInv F t R x s)
    {src dest : P} {body : RoundMsg K} {msgsBase : Multiset (Envelope P (RoundMsg K))}
    (hdest : dest ∉ F)
    (hbase : ∀ e ∈ msgsBase, e ∈ s.msgs)
    (hsrc_auth : src ∉ F →
      localProposal t (x src) (s.proc src).state body.round = some body.val) :
    AsyncInv F t R x
      ((asyncApproxProtocol P K t R).recvCore src dest body msgsBase s) := by
  have hs := asyncApproxStep_spec (hinv.wf dest hdest) src body
  have hprop_mono {q r v} (hv : localProposal t (x q) (s.proc q).state r = some v) :
      localProposal t (x q)
        (((asyncApproxProtocol P K t R).recvCore src dest body msgsBase s).proc q).state r =
        some v :=
    if hq : q = dest then by simpa [hq] using hs.prop_mono r v (hq ▸ hv) else by simpa [hq] using hv
  exact
    { wf := fun p hpF =>
        if h : p = dest then by simpa [h] using hs.wf else by simpa [h] using hinv.wf p hpF
      msgs_auth := fun e he => (Multiset.mem_add.mp he).elim
        (fun he => (hinv.msgs_auth e (hbase e he)).imp_right hprop_mono)
        (fun he => let ⟨⟨q, m⟩, hqm, h⟩ := Multiset.mem_map.mp he
          h ▸ ⟨hdest, by simpa using hs.out_prop q m hqm⟩)
      heard_auth := fun p hpF j hjF r v hv => hprop_mono <|
        if hpd : p = dest then (hs.heard_from r j v (by simpa [hpd] using hv)).elim
          (hinv.heard_auth dest hdest j hjF r v)
          (fun ⟨h1, h2, h3⟩ => h1 ▸ h2 ▸ h3 ▸ hsrc_auth (h2 ▸ hjF))
        else hinv.heard_auth p hpF j hjF r v (by simpa [hpd] using hv)
      stop_cond := fun h1 p hpF => if h : p = dest then by
          simpa [h] using hs.stop.elim (·.symm ▸ hinv.stop_cond h1 dest hdest) id
        else by simpa [h] using hinv.stop_cond h1 p hpF
      dec_prop := fun p hpF v hv => by
        rcases eq_or_ne p dest with rfl | hpd
        · cases hso : (s.proc p).out with
          | none => simpa using hs.del_prop v (by simpa [State.ProcDecided, hso] using hv)
          | some v₀ => simpa [(by simpa [State.ProcDecided, hso] using hv : v₀ = v)] using
              hs.prop_mono R v₀ (hinv.dec_prop p hdest v₀ hso)
        · simpa [hpd] using hinv.dec_prop p hpF v (by simpa [State.ProcDecided, hpd] using hv)
      round_iff_dec := fun hR p hpF => if hpd : p = dest then by
          cases hso : (s.proc dest).out <;>
            simp [hpd, hs.del_round hR, hinv.round_iff_dec hR dest hdest, hso]
        else by simpa [hpd] using hinv.round_iff_dec hR p hpF }

private lemma asyncInv_reachable {F : Finset P} {t R : ℕ} {x : P → K}
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s) :
    AsyncInv F t R x s :=
  let ⟨_, hxl⟩ := hr
  LTS.mtrInv_of_trInv (fun _ a _ hstep hinv => match a with
    | .deliver e => hstep.2.2 ▸ asyncInv_recvCore hinv hstep.2.1
        (fun _ => Multiset.mem_of_mem_erase) fun _ => (hinv.msgs_auth e hstep.1).2
    | .byzRecv _ _ _ => hstep.2.2 ▸ asyncInv_recvCore hinv hstep.2.1 (fun _ => id) (absurd hstep.1)
    | .stutter => hstep ▸ hinv) _ _ _ hxl
    ⟨fun _ _ => ⟨Nat.zero_le R, rfl, fun _ hr => absurd hr (Nat.not_lt_zero _)⟩,
      fun e he => by
        obtain ⟨p, -, hp⟩ := Multiset.mem_bind.mp he
        obtain ⟨hpF, _, rfl⟩ : p ∉ F ∧ ∃ q, ⟨p, q, ⟨0, x p⟩⟩ = e := by
          split_ifs at hp <;> simp_all [asyncApproxProtocol, broadcastAll, tagSender]
        exact ⟨hpF, rfl⟩,
      by rintro _ _ _ _ _ _ ⟨⟩,
      fun h1 _ _ => Or.inr (by simpa [AsyncProtocol.start, asyncApproxProtocol, asyncApproxInit,
        roundSenders] using Nat.lt_of_sub_pos h1),
      by simp [State.ProcDecided, AsyncProtocol.start],
      fun hR _ _ => by simp [AsyncProtocol.start, asyncApproxProtocol, asyncApproxInit, hR.ne]⟩

private lemma asyncInv_run {F : Finset P} {t R : ℕ} {x : P → K}
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs) (k : ℕ) :
    AsyncInv F t R x (ss k) :=
  asyncInv_reachable ((asyncApproxProtocol P K t R).admissibleRun_reachable ha k)

/-! ### Monotonicity and round-by-round liveness helpers along `AdmissibleRun` -/

private lemma omega_state_mono {F : Finset P} {t R : ℕ} {x : P → K}
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs)
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) {p : P} (hpF : p ∉ F) :
    ((ss k₁).proc p).state.round ≤ ((ss k₂).proc p).state.round ∧
    (∀ r j, (((ss k₁).proc p).state.heard r j).isSome →
      (((ss k₂).proc p).state.heard r j).isSome) := by
  induction k₂, hle using Nat.le_induction with
  | base => exact ⟨le_rfl, fun _ _ h => h⟩
  | succ k _ ih =>
    exact (AsyncProtocol.tr_eq_or_recvCore _ (ha.2.1 k)).elim (· ▸ ih)
      fun ⟨src, dest, body, _, hnext⟩ => if hpd : p = dest then by
        subst hpd
        have hs := asyncApproxStep_spec ((asyncInv_run ha k).wf p hpF) src body
        simpa [hnext] using
          ⟨ih.1.trans hs.round_mono, fun r j => hs.heard_isSome_mono r j ∘ ih.2 r j⟩
      else by simpa [hnext, hpd] using ih

private lemma mem_start_msgs {F : Finset P} {t R : ℕ} {x : P → K} {q : P} (hqF : q ∉ F)
    (p : P) :
    (⟨q, p, ⟨0, x q⟩⟩ : Envelope P (RoundMsg K)) ∈
      ((asyncApproxProtocol P K t R).start F x).msgs :=
  Multiset.mem_bind.mpr ⟨q, Finset.mem_univ _, by
    simpa [hqF, asyncApproxProtocol] using mem_broadcastAll_tag q p (RoundMsg.mk 0 (x q))⟩

/-- Whenever honest `q ∉ F` has reached round `r < R` by step `m`, `q` emitted a round-`r`
envelope to `p` into `(ss k₀).msgs` at some step `k₀`. -/
private lemma exists_round_msg_emitted {F : Finset P} {t R : ℕ} {x : P → K}
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs)
    {r : ℕ} (hrR : r < R) {q : P} (hqF : q ∉ F) (p : P) :
    ∀ m, r ≤ ((ss m).proc q).state.round →
      ∃ k₀ v, (⟨q, p, ⟨r, v⟩⟩ : Envelope P (RoundMsg K)) ∈ (ss k₀).msgs
  | 0, hr0 => by
    obtain rfl : r = 0 := Nat.eq_zero_of_le_zero
      (by simpa [ha.1, AsyncProtocol.start, asyncApproxProtocol, asyncApproxInit] using hr0)
    exact ⟨0, x q, ha.1 ▸ mem_start_msgs hqF p⟩
  | m + 1, hrm =>
    if hprev : r ≤ ((ss m).proc q).state.round then exists_round_msg_emitted ha hrR hqF p m hprev
    else by
      rcases AsyncProtocol.tr_eq_or_recvCore _ (ha.2.1 m) with hnext | ⟨src, dest, body, _, hnext⟩
      · exact absurd (hnext ▸ hrm) hprev
      obtain rfl : q = dest := by_contra fun hqd => hprev (by simpa [hnext, hqd] using hrm)
      obtain ⟨v, hv⟩ := (asyncApproxStep_spec ((asyncInv_run ha m).wf q hqF) src body).out_emitted
        r (Nat.lt_of_not_le hprev) (by simpa [hnext] using hrm) hrR p
      exact ⟨m + 1, v, hnext ▸ Multiset.mem_add.mpr (.inr (Multiset.mem_map.mpr ⟨_, hv, rfl⟩))⟩

/-! ### Public correctness theorems for `asyncApproxProtocol` -/

/-- **Asynchronous fair-delivery termination:** when `F.card ≤ t` and `t < Fintype.card P` (so in
particular whenever `5 * t < Fintype.card P`), in every admissible (fair) execution of
`asyncApproxProtocol P K t R` every correct process `i ∉ F` eventually outputs a value. -/
theorem asyncApproxProtocol_terminates {t R : ℕ} (ht : t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) (x : P → K)
    {ss : ωSequence (State P (AsyncApproxState P K) (RoundMsg K) K)}
    {xs : ωSequence (Action P (RoundMsg K))}
    (ha : (asyncApproxProtocol P K t R).AdmissibleRun F x ss xs)
    {i : P} (hiF : i ∉ F) :
    ∃ n v, (ss n).ProcDecided i v := by
  by_cases hR0 : R = 0
  · subst hR0
    obtain ⟨j, _, hj⟩ := ha.2.2 ⟨i, i, ⟨0, x i⟩⟩ hiF 0 (ha.1 ▸ mem_start_msgs hiF i)
    exact match hout : ((ss j).proc i).out with
      | some v => ⟨j, v, hout⟩
      | none => ⟨j + 1, ((ss j).proc i).state.est, by
          simp [State.ProcDecided, (hj ▸ ha.2.1 j).2.2, AsyncProtocol.recvHonest,
            asyncApproxStep, hout]⟩
  have hreach (r : ℕ) (hr : r ≤ R) : ∀ p ∉ F, ∃ k, r ≤ ((ss k).proc p).state.round := by
    induction r with
    | zero => exact fun _ _ => ⟨0, Nat.zero_le _⟩
    | succ r ih =>
      intro p hpF
      obtain ⟨kp, hkp⟩ := ih (by omega) p hpF
      have hq q (hq : q ∈ Finset.univ \ F) : ∃ J,
          r < ((ss J).proc p).state.round ∨ (((ss J).proc p).state.heard r q).isSome := by
        obtain ⟨m, hm⟩ := ih (by omega) q (Finset.mem_sdiff.mp hq).2
        obtain ⟨k₀, v, he⟩ := exists_round_msg_emitted ha hr (Finset.mem_sdiff.mp hq).2 p m hm
        obtain ⟨j, _, hj⟩ := ha.2.2 ⟨q, p, ⟨r, v⟩⟩ hpF k₀ he
        exact ⟨j + 1, by simpa [(hj ▸ ha.2.1 j).2.2, AsyncProtocol.recvHonest] using
          (asyncApproxStep_spec ((asyncInv_run ha j).wf p hpF) q ⟨r, v⟩).round_gt_or_heard hr⟩
      let pick (q : {q // q ∈ Finset.univ \ F}) := Classical.choose (hq q.val q.property)
      set kS := (Finset.univ \ F).attach.sup pick
      refine ⟨max kp kS, by_contra fun hlt => ?_⟩
      have hge := hkp.trans (omega_state_mono ha (le_max_left kp kS) hpF).1
      have hsub : Finset.univ \ F ⊆ roundSenders ((ss (max kp kS)).proc p).state r :=
        fun q hqM => by
          obtain ⟨hrm, hhm⟩ := omega_state_mono ha
            ((Finset.le_sup (f := pick) (Finset.mem_attach _ ⟨q, hqM⟩)).trans (le_max_right kp kS))
            hpF
          exact (Classical.choose_spec (hq q hqM)).elim (by grind) fun hs => by
            simpa [roundSenders] using hhm r q hs
      have := (Finset.card_univ_sdiff F).symm.trans_le (Finset.card_le_card hsub)
      have := (asyncInv_run ha (max kp kS)).stop_cond (by omega) p hpF
      grind
  obtain ⟨kR, hkR⟩ := hreach R le_rfl i hiF
  exact ⟨kR, Option.isSome_iff_exists.mp
    (((asyncInv_run ha kR).round_iff_dec (Nat.pos_of_ne_zero hR0) i hiF).mp
      (le_antisymm ((asyncInv_run ha kR).wf i hiF).round_le hkR))⟩

section AsyncOrderedField

variable [IsStrictOrderedRing K]

private lemma asyncApprox_exists_Icc {t R : ℕ} (h5t : 5 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) {x : P → K}
    {lo hi : K} (hlh : lo ≤ hi) (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi)
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s) :
    ∃ lo_R hi_R : K,
      lo ≤ lo_R ∧ lo_R ≤ hi_R ∧ hi_R ≤ hi ∧
      hi_R - lo_R ≤ (hi - lo) / 2 ^ R ∧
      ∀ i ∉ F, ∀ v, s.ProcDecided i v → v ∈ Set.Icc lo_R hi_R := by
  have hinv := asyncInv_reachable hr
  obtain ⟨lo_R, hi_R, hlo, hlh_R, hhi, hw, hmem⟩ :=
    exists_Icc_of_roundMidTrim (m := Fintype.card P - t) hF (by omega)
      (prop := fun r p => localProposal t (x p) (s.proc p).state r) hlh
      (fun p hpF v hv => (Option.some.inj hv).symm ▸ hx p hpF)
      (fun r p hpF w hw => by
        simp only [localProposal] at hw
        split_ifs at hw with hr_le
        exact ⟨roundSenders (s.proc p).state r, fun q => ((s.proc p).state.heard r q).getD 0,
          (hinv.wf p hpF).past_senders r hr_le, (Option.some.inj hw).symm, fun q hqS hqF =>
            let ⟨v, hv⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hqS).2
            ⟨v, hinv.heard_auth p hpF q hqF r v hv, by simp [hv]⟩⟩) R
  exact ⟨lo_R, hi_R, hlo, hlh_R, hhi, hw, fun i hiF v hdec =>
    hmem i hiF v (hinv.dec_prop i hiF v hdec)⟩

/-- **Asynchronous convex-hull validity:** when `5 * t < Fintype.card P`, in every reachable state
`s` of `asyncApproxProtocol P K t R`, if all correct inputs lie in `[lo, hi]`, then any value `v`
decided by a correct process `i ∉ F` lies in `[lo, hi]`. -/
theorem asyncApproxProtocol_mem_Icc {t R : ℕ} (h5t : 5 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) {x : P → K}
    {lo hi : K} (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi)
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s)
    {i : P} (hiF : i ∉ F) {v : K} (hdec : s.ProcDecided i v) :
    v ∈ Set.Icc lo hi := by
  obtain ⟨lo_R, hi_R, hlo, _, hhi, _, hmem⟩ :=
    asyncApprox_exists_Icc h5t hF ((hx i hiF).1.trans (hx i hiF).2) hx hr
  exact ⟨hlo.trans (hmem i hiF v hdec).1, (hmem i hiF v hdec).2.trans hhi⟩

/-- **Asynchronous multi-round contraction:** when `5 * t < Fintype.card P`, in every reachable
state `s` of `asyncApproxProtocol P K t R`, if all correct inputs lie in `[lo, hi]`, then any two
values `v₁, v₂` decided by correct processes `i, j ∉ F` satisfy `|v₁ - v₂| ≤ (hi - lo) / 2 ^ R`. -/
theorem asyncApproxProtocol_abs_sub_le {t R : ℕ} (h5t : 5 * t < Fintype.card P)
    {F : Finset P} (hF : F.card ≤ t) {x : P → K}
    {lo hi : K} (hx : ∀ k ∉ F, x k ∈ Set.Icc lo hi)
    {s : State P (AsyncApproxState P K) (RoundMsg K) K}
    (hr : (asyncApproxProtocol P K t R).Reachable F x s)
    {i j : P} (hiF : i ∉ F) (hjF : j ∉ F)
    {v₁ v₂ : K} (h₁ : s.ProcDecided i v₁) (h₂ : s.ProcDecided j v₂) :
    |v₁ - v₂| ≤ (hi - lo) / 2 ^ R := by
  obtain ⟨lo_R, hi_R, _, _, _, hw, hmem⟩ :=
    asyncApprox_exists_Icc h5t hF ((hx i hiF).1.trans (hx i hiF).2) hx hr
  exact abs_sub_le_iff.mpr
    ⟨(sub_le_sub (hmem i hiF v₁ h₁).2 (hmem j hjF v₂ h₂).1).trans hw,
      (sub_le_sub (hmem j hjF v₂ h₂).2 (hmem i hiF v₁ h₁).1).trans hw⟩

/-- Unit-interval, fixed-horizon step toward `#7116` and `#3261` (after Algorithm $A_0$ in Section 4
of [Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986]): when
`5 * t < Fintype.card P` and `(1 : K) / 2 ^ R ≤ ε`, `asyncApproxProtocol P K t R` achieves
`SolvesUnitAsyncApproxAgreement t ε`. -/
theorem solvesUnitAsyncApproxAgreement_asyncApprox {t R : ℕ} {ε : K}
    (h5t : 5 * t < Fintype.card P) (hR : (1 : K) / 2 ^ R ≤ ε) :
    (asyncApproxProtocol P K t R).SolvesUnitAsyncApproxAgreement t ε where
  termination _ hF x _ _ _ ha _ hiF := asyncApproxProtocol_terminates (by omega) hF x ha hiF
  validity _ hF _ _ _ _ hIcc _ hr _ hiF _ hv := asyncApproxProtocol_mem_Icc h5t hF hIcc hr hiF hv
  agreement _ hF _ hx _ hr _ hiF _ hjF _ _ h₁ h₂ := le_trans (by
    simpa only [sub_zero] using asyncApproxProtocol_abs_sub_le h5t hF hx hr hiF hjF h₁ h₂) hR

end AsyncOrderedField

end AsyncProofs

/-- **Unit-interval fixed-horizon asynchronous approximate Byzantine agreement** (milestone step
toward `#7116` and `#3261` after Algorithm $A_0$ in Section 4, p. 509 of
[Dolev, Lynch, Pinter, Stark and Weihl][DolevLynchPinterStarkWeihl1986], rather than that paper's
unbounded-input, dynamically halting Algorithm $A$ / Theorem 2): over any Archimedean linearly
ordered field `K`, for every `0 < ε` and `Fintype.card P ≤ 1 ∨ 5 * t < Fintype.card P`, there
exists a deterministic asynchronous protocol solving `SolvesUnitAsyncApproxAgreement t ε`
(`AsyncProtocol.ownInput` for `|P| ≤ 1`, and fixed-horizon `asyncApproxProtocol P K t R` with
`(1 : K) / 2 ^ R ≤ ε` for `5 * t < |P|`), contrasting with exact consensus impossibility
(`Cslib.FLP`) even on `[0, 1]` inputs. -/
theorem exists_solvesUnitAsyncApproxAgreement.{u, v} (P : Type u) (K : Type v)
    [Fintype P] [DecidableEq P]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K]
    (t : ℕ) {ε : K} (hε : 0 < ε) (hn : Fintype.card P ≤ 1 ∨ 5 * t < Fintype.card P) :
    ∃ (S : Type (max u v)) (M : Type v) (_ : DecidableEq M) (π : AsyncProtocol P K S M),
      π.SolvesUnitAsyncApproxAgreement t ε := by
  rcases hn with h1 | h5t
  · have : Subsingleton P := Fintype.card_le_one_iff_subsingleton.mp h1
    exact ⟨ULift.{u} K, PUnit.{v + 1}, inferInstance, AsyncProtocol.ownInput P K,
      AsyncProtocol.solvesUnitAsyncApproxAgreement_ownInput t hε.le⟩
  · obtain ⟨R, hR⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : K) < 1)
    exact ⟨AsyncApproxState P K, RoundMsg K, inferInstance, asyncApproxProtocol P K t R,
      solvesUnitAsyncApproxAgreement_asyncApprox h5t (one_div_pow (2 : K) R ▸ hR.le)⟩

end Cslib.Distributed.ApproxAgreement
