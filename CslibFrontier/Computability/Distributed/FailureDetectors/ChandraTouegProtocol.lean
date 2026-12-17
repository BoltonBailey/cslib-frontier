/-
Copyright (c) 2026 Phillipp Schoppmann, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.FailureDetectors.AsyncRound
public import CslibFrontier.Computability.Distributed.FailureDetectors.Reduction
public import CslibFrontier.Computability.Distributed.RoundRobin
import CslibFrontier.Foundations.Data.List.Finset
import CslibFrontier.Tactic.FinsetCard

/-!
# The 4-Stage Chandra–Toueg `◇S` Rotating-Coordinator Round Protocol

Formalizes the `t`-oblivious 4-stage rotating-coordinator `◇S` consensus protocol
`ctRoundProtocol` after [Chandra and Toueg, §6.2, Figure 6, Lemmas 6.2.1–6.2.2, Theorem 6.2.3,
and Corollary 6.2.4, pp. 242–247][ChandraToueg1996] (part of #7503):

* **Unconditional safety** (`ctRoundProtocol_irrevocable`, `ctRoundProtocol_validity`,
  `ctRoundProtocol_lock_preservation`, `ctRoundProtocol_uniform_agreement`): holds without any
  fault-count assumption across all `P`, all failure patterns `F`, all detector histories `H`,
  all clock maps `tick`, and all delivery tables `deliver`.
* **Conditional termination under `◇S` and gossip-boosted `◇W`** (`2 * t < Fintype.card P`,
  `ctRoundProtocol_decides_in_good_round`, `ctRoundProtocol_terminates_of_isEventuallyStrong`,
  `solvesFDAsyncRoundConsensus_ctRoundProtocol`,
  `ctRoundProtocol_terminates_of_isEventuallyWeak_gossip`).

## Main definitions

* `Cslib.Distributed.FailureDetectors.selectMaxTs`: deterministic maximum-timestamp selector.
* `Cslib.Distributed.FailureDetectors.CTState`, `CTMsg`, `extractPhase1`, `isRoundAck`,
  `extractDecide`, `ctSend`, `ctUpdate`, `ctRoundProtocol`: `t`-oblivious 4-subround
  rotating-coordinator `◇S` consensus protocol after Figure 6.
* `Cslib.Distributed.FailureDetectors.LockedInRound`: round-`r` strict-majority quorum-locking
  invariant on `(r, v)`.

## Main results

* `Cslib.Distributed.FailureDetectors.ctRoundProtocol_irrevocable`,
  `Cslib.Distributed.FailureDetectors.ctRoundProtocol_validity`,
  `Cslib.Distributed.FailureDetectors.ctRoundProtocol_lock_preservation`,
  `Cslib.Distributed.FailureDetectors.ctRoundProtocol_uniform_agreement`: unconditional safety of
  `ctRoundProtocol`.
* `Cslib.Distributed.FailureDetectors.ctRoundProtocol_decides_in_good_round`,
  `Cslib.Distributed.FailureDetectors.ctRoundProtocol_terminates_of_isEventuallyStrong`,
  `Cslib.Distributed.FailureDetectors.solvesFDAsyncRoundConsensus_ctRoundProtocol`,
  `Cslib.Distributed.FailureDetectors.ctRoundProtocol_terminates_of_isEventuallyWeak_gossip`:
  termination under `◇S` and gossip-boosted `◇W` for `2 * t < Fintype.card P`.

## References

* [T. D. Chandra and S. Toueg, *Unreliable Failure Detectors for Reliable Distributed
  Systems*][ChandraToueg1996]
-/

public section

namespace Cslib.Distributed.FailureDetectors

open Finset

/-! ### Maximum-timestamp selector -/

/-- Deterministic selector returning an `(estimate, timestamp)` pair maximizing the timestamp in a
nonempty list ([Chandra and Toueg, §6.2, Figure 6, Phase 2, p. 243][ChandraToueg1996]). -/
@[expose] def selectMaxTs {V : Type*} : List (V × ℕ) → Option (V × ℕ)
  | [] => none
  | [vt] => some vt
  | vt :: rest =>
    match selectMaxTs rest with
    | none => some vt
    | some best => if best.2 ≤ vt.2 then some vt else some best

private theorem selectMaxTs_isSome_of_ne_nil {V : Type*} :
    ∀ {l : List (V × ℕ)}, l ≠ [] → (selectMaxTs l).isSome = true
  | [], h => absurd rfl h
  | [_], _ => rfl
  | vt :: b :: rest, _ => by
    cases h : selectMaxTs (b :: rest) <;> simp only [selectMaxTs, h] <;> (try split_ifs) <;> rfl

private theorem selectMaxTs_mem_and_max {V : Type*} :
    ∀ {l : List (V × ℕ)} {v : V} {ts : ℕ},
      selectMaxTs l = some (v, ts) → (v, ts) ∈ l ∧ ∀ w ts', (w, ts') ∈ l → ts' ≤ ts
  | [], _, _, h => by nomatch h
  | [vt], v, ts, h => by
    obtain rfl : vt = (v, ts) := Option.some.inj h
    exact ⟨List.mem_singleton_self _, fun _ _ hm => (Prod.mk.inj (List.mem_singleton.mp hm)).2.le⟩
  | vt :: b :: rest, v, ts, h => by
    simp only [selectMaxTs] at h
    cases hrest : selectMaxTs (b :: rest) with
    | none =>
      exact absurd (Option.isSome_none ▸ hrest ▸
        selectMaxTs_isSome_of_ne_nil (List.cons_ne_nil b rest)) Bool.false_ne_true
    | some best =>
      simp only [hrest] at h
      obtain ⟨hb_mem, hb_max⟩ := selectMaxTs_mem_and_max hrest
      split_ifs at h with hle <;> cases h
      · refine ⟨List.mem_cons_self, ?_⟩
        rintro w ts' (⟨⟩ | ⟨_, htail⟩)
        · exact le_rfl
        · exact (hb_max w ts' htail).trans hle
      · refine ⟨List.mem_cons_of_mem vt hb_mem, ?_⟩
        rintro w ts' (⟨⟩ | ⟨_, htail⟩)
        · omega
        · exact hb_max w ts' htail

/-! ### The 4-stage Chandra–Toueg `◇S` rotating-coordinator round protocol -/

/-- Local process state for `ctRoundProtocol`
(after [Chandra and Toueg, §6.2, Figure 6, p. 243][ChandraToueg1996]). -/
structure CTState (V : Type*) where
  /-- Current estimate of the decision value (`estimate_p`, initially `input_p`). -/
  est : V
  /-- Round number (`r + 1`) in which `est` was last adopted (`ts_p`, initially `0`). -/
  ts : ℕ
  /-- Round-tagged coordinator proposal `(r, v)` selected in Subround `0` of round `r`. -/
  proposal : Option (ℕ × V)
  /-- Round-tagged Phase-3 reply `(r, true)` (`ack`) or `(r, false)` (`nack`). -/
  reply : Option (ℕ × Bool)
  /-- Write-once Consensus decision (`none` while undecided). -/
  decided : Option V
  deriving @[expose] DecidableEq

/-- Subround messages of `ctRoundProtocol` across the four stages of round `r = k / 4`. -/
inductive CTMsg (V : Type*) where
  /-- Subround `0` (Phase 1): process sends `(est, ts)` to coordinator `c`. -/
  | phase1 (est : V) (ts : ℕ)
  /-- Subround `1` (Phase 2): coordinator broadcasts round-tagged `proposal`. -/
  | phase2 (proposal : Option (ℕ × V))
  /-- Subround `2` (Phase 3): process sends round-tagged `ack`/`nack` reply to `c`. -/
  | phase3 (reply : Option (ℕ × Bool))
  /-- Subround `3` (Phase 4): processes broadcast any latched `decided` value. -/
  | phase4 (decided : Option V)
  deriving @[expose] DecidableEq

/-- Extracts `(est, ts)` from a Subround-`0` `.phase1` message. -/
@[expose] def extractPhase1 {V : Type*} : Option (CTMsg V) → Option (V × ℕ)
  | some (.phase1 v ts) => some (v, ts)
  | _ => none

/-- Checks whether `m j` is a Subround-`2` `ack` (`true`) for round `r`. -/
@[expose] def isRoundAck {V : Type*} (r : ℕ) : Option (CTMsg V) → Bool
  | some (.phase3 (some (r', true))) => decide (r' = r)
  | _ => false

/-- Extracts a latched decision from a Subround-`3` `.phase4` message. -/
@[expose] def extractDecide {V : Type*} : Option (CTMsg V) → Option V
  | some (.phase4 (some d)) => some d
  | _ => none

/-- Outgoing subround message of `ctRoundProtocol`. -/
@[expose] def ctSend {P V : Type*} (k : ℕ) (_p : P) (s : CTState V) (_dst : P) : CTMsg V :=
  match k % 4 with
  | 0 => .phase1 s.est s.ts
  | 1 => .phase2 s.proposal
  | 2 => .phase3 s.reply
  | _ => .phase4 s.decided

/-- State transition of `ctRoundProtocol` in subround `k` (`r = k / 4`, phase `k % 4`), using the
`t`-oblivious strict-majority quorum threshold `Fintype.card P / 2 + 1`. -/
@[expose] def ctUpdate {P V : Type*} [Fintype P] [DecidableEq P]
    (procs : List P) (fallback : P) (k : ℕ) (p : P) (s : CTState V)
    (suspected : Finset P) (m : P → Option (CTMsg V)) : CTState V :=
  let r := k / 4
  let c := rotatingCoordinator procs fallback r
  let qSize := Fintype.card P / 2 + 1
  if k % 4 = 0 then
    if p = c then
      let pairs := procs.dedup.filterMap fun j => extractPhase1 (m j)
      if qSize ≤ pairs.length then
        match selectMaxTs pairs with
        | some (v, _) => { s with proposal := some (r, v), reply := none }
        | none => { s with proposal := none, reply := none }
      else { s with proposal := none, reply := none }
    else { s with proposal := none, reply := none }
  else if k % 4 = 1 then
    match m c with
    | some (.phase2 (some (r', v))) =>
      if r' = r then { s with est := v, ts := r + 1, reply := some (r, true) }
      else if c ∈ suspected then { s with reply := some (r, false) }
      else { s with reply := none }
    | _ =>
      if c ∈ suspected then { s with reply := some (r, false) }
      else { s with reply := none }
  else if k % 4 = 2 then
    if p = c then
      match s.proposal with
      | some (r', v) =>
        if r' = r ∧ qSize ≤ (procs.dedup.filter fun j => isRoundAck r (m j)).length then
          { s with decided := s.decided.or (some v) }
        else s
      | none => s
    else s
  else
    let inc := procs.dedup.findSome? fun j => extractDecide (m j)
    { s with decided := s.decided.or inc }

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, §6.2, Figure 6, p. 243, and remark on p. 244][ChandraToueg1996]):
`t`-oblivious 4-subround rotating-coordinator `◇S` consensus protocol waiting for strict-majority
quorums of size `Fintype.card P / 2 + 1`. Relative to Figure 6, this asynchronous-round realization
uses `0`-indexed rounds `r = k / 4` storing updated timestamps `ts := r + 1` (so `0` remains the
unupdated initial timestamp) and lockstep global subrounds `k` with a Subround-`3` (`k % 4 = 3`)
`.phase4 s.decided` broadcast by all decided processes in place of skewed-round execution and
Figure 4's asynchronous diffusion `R-broadcast`. -/
@[expose] def ctRoundProtocol (P V : Type*) [Fintype P] [DecidableEq P]
    (procs : List P) (fallback : P) : FDAsyncRoundProtocol P V (CTState V) (CTMsg V) where
  init _ v := ⟨v, 0, none, none, none⟩
  send := ctSend
  update := ctUpdate procs fallback
  output _ s := s.decided

/-! ### Unconditional safety of `ctRoundProtocol` -/

/-- Round-`r` strict-majority quorum-locking predicate for `ctRoundProtocol`: coordinator `c_r`
proposed `(r, v)` at the end of Subround `0`, and at least `Fintype.card P / 2 + 1` processes
recorded `ack` (`some (r, true)`) at the end of Subround `1`. -/
@[expose] def LockedInRound {P V : Type*} [Fintype P] [DecidableEq P]
    (procs : List P) (fallback : P)
    (F : FailurePattern P) (H : DetectorHistory P)
    (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool) (x : P → V) (r : ℕ) (v : V) : Prop :=
  let st := (ctRoundProtocol P V procs fallback).state F H tick deliver x
  (st (4 * r + 1) (rotatingCoordinator procs fallback r)).proposal = some (r, v) ∧
    ∃ Q : Finset P, Fintype.card P / 2 + 1 ≤ Q.card ∧
      ∀ j ∈ Q, (st (4 * r + 2) j).reply = some (r, true)

section Safety

variable {P V : Type*} [Fintype P] [DecidableEq P]
  {procs : List P} {fallback : P}
  (F : FailurePattern P) (H : DetectorHistory P)
  (tick : ℕ → ℕ) (deliver : ℕ → P → P → Bool) (x : P → V)

private abbrev ctSt (procs : List P) (fallback : P) :=
  (ctRoundProtocol P V procs fallback).state F H tick deliver x

/-- Messages delivered to `p` in subround `k` of `ctRoundProtocol`. -/
private abbrev ctIn (procs : List P) (fallback : P) (k : ℕ) (p : P) : P → Option (CTMsg V) :=
  (ctRoundProtocol P V procs fallback).incoming F tick deliver
    (ctSt F H tick deliver x procs fallback k) k p

private theorem ctSt_zero (p : P) :
    ctSt F H tick deliver x procs fallback 0 p = ⟨x p, 0, none, none, none⟩ :=
  rfl

private theorem ctSt_succ (k : ℕ) (p : P) :
    ctSt F H tick deliver x procs fallback (k + 1) p =
      if p ∈ F (tick k) then ctSt F H tick deliver x procs fallback k p
      else ctUpdate procs fallback k p (ctSt F H tick deliver x procs fallback k p)
        (H p (tick k)) (ctIn F H tick deliver x procs fallback k p) :=
  rfl

/-- A message delivered to `p` from `q` in subround `k` is `q`'s `ctSend`. -/
private theorem ctIn_eq_some {k : ℕ} {p q : P} {msg : CTMsg V}
    (h : ctIn F H tick deliver x procs fallback k p q = some msg) :
    msg = ctSend k q (ctSt F H tick deliver x procs fallback k q) p := by
  unfold ctIn FDAsyncRoundProtocol.incoming at h
  split_ifs at h
  exact (Option.some.inj h).symm

/-- Unified single-step field-evolution invariants of `ctUpdate` across all four subround phases
(`k % 4 ∈ {0, 1, 2, 3}`), shared by irrevocability and all provenance invariants. -/
private structure CTStepSpec {P V : Type*} [Fintype P] [DecidableEq P]
    (procs : List P) (fallback : P) (k : ℕ) (p : P)
    (s s' : CTState V) (m : P → Option (CTMsg V)) : Prop where
  decided_mono : ∀ {v}, s.decided = some v → s'.decided = some v
  est_ts : (s'.est = s.est ∧ s'.ts = s.ts) ∨
    k % 4 = 1 ∧ s'.ts = k / 4 + 1 ∧
      m (rotatingCoordinator procs fallback (k / 4)) = some (.phase2 (some (k / 4, s'.est)))
  proposal : ∀ {r v}, s'.proposal = some (r, v) →
    s.proposal = some (r, v) ∨
      k % 4 = 0 ∧ p = rotatingCoordinator procs fallback (k / 4) ∧ r = k / 4
  reply_ack : ∀ {r}, s'.reply = some (r, true) →
    s.reply = some (r, true) ∨ k % 4 = 1 ∧ r = k / 4 ∧ s'.ts = r + 1
  decided_origin : ∀ {d}, s'.decided = some d →
    s.decided = some d ∨
      k % 4 = 2 ∧ p = rotatingCoordinator procs fallback (k / 4) ∧ s.proposal = some (k / 4, d) ∧
        Fintype.card P / 2 + 1 ≤ (procs.dedup.filter fun j => isRoundAck (k / 4) (m j)).length ∨
      k % 4 = 3 ∧ procs.dedup.findSome? (fun j => extractDecide (m j)) = some d

private theorem ctSt_succ_spec (k : ℕ) (p : P) :
    CTStepSpec procs fallback k p
      (ctSt F H tick deliver x procs fallback k p)
      (ctSt F H tick deliver x procs fallback (k + 1) p)
      (ctIn F H tick deliver x procs fallback k p) := by
  rw [ctSt_succ]
  generalize ctIn F H tick deliver x procs fallback k p = m
  split_ifs
  · exact ⟨id, Or.inl ⟨rfl, rfl⟩, Or.inl, Or.inl, Or.inl⟩
  · rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h4 | h4 | h4 | h4 <;>
      simp only [ctUpdate, h4, Nat.reduceEqDiff, ↓reduceIte] <;>
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> grind [Option.or_eq_some_iff]

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, §6.2, Figure 6, p. 243][ChandraToueg1996]): once `decided = some v` at any
process `p` (correct or faulty) in `ctRoundProtocol`, `decided` remains `some v` at all subsequent
subrounds under arbitrary `F, H, tick, deliver`. -/
theorem ctRoundProtocol_irrevocable {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : P) (v : V)
    (hdec : (ctRoundProtocol P V procs fallback).decision F H tick deliver x k₁ p = some v) :
    (ctRoundProtocol P V procs fallback).decision F H tick deliver x k₂ p = some v := by
  induction hk with
  | refl => exact hdec
  | @step m _ ih => exact (ctSt_succ_spec F H tick deliver x m p).decided_mono ih

/-- Upper bound `(state k p).ts ≤ (k + 2) / 4` (so `(state (4 * r) p).ts ≤ r`). -/
private theorem ctSt_ts_le :
    ∀ (k : ℕ) (p : P), (ctSt F H tick deliver x procs fallback k p).ts ≤ (k + 2) / 4
  | 0, _ => Nat.zero_le _
  | k + 1, p => by
    have : (ctSt F H tick deliver x procs fallback k p).ts ≤ (k + 2) / 4 := ctSt_ts_le k p
    rcases (ctSt_succ_spec F H tick deliver x (procs := procs) (fallback := fallback) k p).est_ts
      with h | ⟨h1, h2, -⟩ <;> omega

/-- Step-wise monotonicity of local timestamps `ts` in `ctRoundProtocol`. -/
private theorem ctSt_ts_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (p : P) :
    (ctSt F H tick deliver x procs fallback k₁ p).ts ≤
      (ctSt F H tick deliver x procs fallback k₂ p).ts := by
  induction hk with
  | refl => exact le_rfl
  | @step m _ ih =>
    dsimp only [Nat.succ_eq_add_one]
    have := ctSt_ts_le F H tick deliver x (procs := procs) (fallback := fallback) m p
    rcases (ctSt_succ_spec F H tick deliver x (procs := procs) (fallback := fallback) m p).est_ts
      with h | ⟨h1, h2, -⟩ <;> omega

/-- Any `proposal = some (r, v)` stored at `(k, p)` was created at `k = 4 * r + 1` on
`p = rotatingCoordinator procs fallback r`. -/
private theorem ctSt_proposal_inv :
    ∀ (k : ℕ) (p : P) (r : ℕ) (v : V),
      (ctSt F H tick deliver x procs fallback k p).proposal = some (r, v) →
      p = rotatingCoordinator procs fallback r ∧ 4 * r + 1 ≤ k ∧
        (ctSt F H tick deliver x procs fallback (4 * r + 1) p).proposal = some (r, v)
  | 0, _, _, _, h => by rw [ctSt_zero] at h; nomatch h
  | k + 1, p, r, v, h => by
    rcases (ctSt_succ_spec F H tick deliver x k p).proposal h with h' | ⟨h0, rfl, rfl⟩
    · obtain ⟨hp_eq, hk_le, hprop⟩ := ctSt_proposal_inv k p r v h'
      exact ⟨hp_eq, by omega, hprop⟩
    · exact ⟨rfl, by omega, by rwa [show 4 * (k / 4) + 1 = k + 1 by omega]⟩

/-- Unpacks the Phase-2 maximum-timestamp selection witnessing
`(state (4 * r + 1) (coordinator r)).proposal = some (r, v)`. -/
private theorem ctSt_roundProposal_quorum {r : ℕ} {v : V}
    (hprop : (ctSt F H tick deliver x procs fallback (4 * r + 1)
      (rotatingCoordinator procs fallback r)).proposal = some (r, v)) :
    ∃ (Q_est : Finset P) (ts_max : ℕ) (j₀ : P),
      Fintype.card P / 2 + 1 ≤ Q_est.card ∧
      j₀ ∈ Q_est ∧
      (ctSt F H tick deliver x procs fallback (4 * r) j₀).est = v ∧
      (ctSt F H tick deliver x procs fallback (4 * r) j₀).ts = ts_max ∧
      ∀ j ∈ Q_est, (ctSt F H tick deliver x procs fallback (4 * r) j).ts ≤ ts_max := by
  generalize hc : rotatingCoordinator procs fallback r = c at hprop
  have hm0 : 4 * r % 4 = 0 := by omega
  set m₀ := ctIn F H tick deliver x procs fallback (4 * r) c with hm₀
  -- The coordinator was alive and selected `(v, ts_max)` from a quorum of Phase-1 pairs.
  obtain ⟨hq, ts_max, hsel⟩ :
      Fintype.card P / 2 + 1 ≤ (procs.dedup.filterMap fun j => extractPhase1 (m₀ j)).length ∧
        ∃ ts_max, selectMaxTs (procs.dedup.filterMap fun j => extractPhase1 (m₀ j)) =
          some (v, ts_max) := by
    rw [ctSt_succ] at hprop
    split_ifs at hprop with hc_dead
    · have := ctSt_proposal_inv F H tick deliver x (4 * r) c r v hprop
      omega
    · rw [← hm₀] at hprop
      generalize m₀ = m' at hprop ⊢
      simp only [ctUpdate, hm0, Nat.mul_div_cancel_left r (Nat.succ_pos 3), hc, ↓reduceIte] at hprop
      grind
  obtain ⟨hmem, hmax⟩ := selectMaxTs_mem_and_max hsel
  have hextract : ∀ j w ts', extractPhase1 (m₀ j) = some (w, ts') →
      (ctSt F H tick deliver x procs fallback (4 * r) j).est = w ∧
        (ctSt F H tick deliver x procs fallback (4 * r) j).ts = ts' := by
    intro j w ts' hex
    cases hm : m₀ j with
    | none => simp [hm, extractPhase1] at hex
    | some msg =>
      rw [hm, ctIn_eq_some F H tick deliver x hm] at hex
      simpa [ctSend, hm0, extractPhase1] using hex
  let Q_est : Finset P := procs.dedup.toFinset.filter fun j => (extractPhase1 (m₀ j)).isSome
  obtain ⟨j₀, hj₀_dedup, hj₀_ex⟩ := List.mem_filterMap.mp hmem
  obtain ⟨hj₀_est, hj₀_ts⟩ := hextract j₀ v ts_max hj₀_ex
  refine ⟨Q_est, ts_max, j₀, ?_, ?_, hj₀_est, hj₀_ts, fun j hj => ?_⟩
  · simpa only [Q_est, procs.nodup_dedup.card_eq_countP, Bool.decide_eq_true,
      ← List.length_filterMap_eq_countP] using hq
  · exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj₀_dedup, by simp [hj₀_ex]⟩
  · obtain ⟨hj_dedup, ⟨w, ts'⟩, hw⟩ := by
      simpa only [Q_est, Finset.mem_filter, List.mem_toFinset, Option.isSome_iff_exists] using hj
    exact (hextract j w ts' hw).2 ▸ hmax w ts' (List.mem_filterMap.mpr ⟨j, hj_dedup, hw⟩)

/-- Simultaneous provenance of `(state k p).est` (every estimate is an initial input `x q`) and
positive timestamps `(state k p).ts = r₀ + 1` (witnessed by `coordinator r₀`'s round-`r₀`
proposal). -/
private theorem ctSt_est_ts_origin (k : ℕ) :
    ∀ p : P,
      (∃ q, x q = (ctSt F H tick deliver x procs fallback k p).est) ∧
      (∀ r₀, (ctSt F H tick deliver x procs fallback k p).ts = r₀ + 1 →
        (ctSt F H tick deliver x procs fallback (4 * r₀ + 1)
          (rotatingCoordinator procs fallback r₀)).proposal =
          some (r₀, (ctSt F H tick deliver x procs fallback k p).est)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => exact fun p => ⟨⟨p, rfl⟩, fun _ h => by nomatch h⟩
    | succ k =>
      intro p
      rcases (ctSt_succ_spec F H tick deliver x k p).est_ts with ⟨hest, hts⟩ | ⟨h1, hts, hm⟩
      · rw [hest, hts]
        exact ih k (Nat.lt_succ_self k) p
      · -- `p` adopted the round-`k / 4` coordinator's proposal.
        have hc_prop : (ctSt F H tick deliver x procs fallback (4 * (k / 4) + 1)
            (rotatingCoordinator procs fallback (k / 4))).proposal =
              some (k / 4, (ctSt F H tick deliver x procs fallback (k + 1) p).est) := by
          have hk4 : 4 * (k / 4) + 1 = k := by omega
          simpa [hk4, ctSend, h1] using (ctIn_eq_some F H tick deliver x hm).symm
        obtain ⟨_, _, j₀, _, _, hj₀_est, _, _⟩ :=
          ctSt_roundProposal_quorum F H tick deliver x hc_prop
        obtain ⟨⟨q, hq⟩, _⟩ := ih (4 * (k / 4)) (by omega) j₀
        refine ⟨⟨q, hq.trans hj₀_est⟩, fun r₀ hr₀ => ?_⟩
        exact (by omega : r₀ = k / 4) ▸ hc_prop

/-- Any `(state k p).reply = some (r, true)` was recorded at `k = 4 * r + 2` alongside
`(state (4 * r + 2) p).ts = r + 1`. -/
private theorem ctSt_reply_origin :
    ∀ (k : ℕ) (p : P) (r : ℕ),
      (ctSt F H tick deliver x procs fallback k p).reply = some (r, true) →
      (ctSt F H tick deliver x procs fallback (4 * r + 2) p).ts = r + 1
  | 0, _, _, h => by rw [ctSt_zero] at h; nomatch h
  | k + 1, p, r, h => by
    rcases (ctSt_succ_spec F H tick deliver x k p).reply_ack h with h' | ⟨h1, rfl, hts⟩
    · exact ctSt_reply_origin k p r h'
    · rwa [show 4 * (k / 4) + 2 = k + 1 by omega]

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Lemma 6.2.1, pp. 244–245][ChandraToueg1996]): once `LockedInRound` holds for
`(r, v)`, every coordinator proposal `(r', w)` in any later round `r' > r` satisfies `w = v`,
unconditionally across all `P, F, H, tick, deliver`. -/
theorem ctRoundProtocol_lock_preservation {r : ℕ} {v : V}
    (hlock : LockedInRound procs fallback F H tick deliver x r v) :
    ∀ {r' : ℕ}, r < r' → ∀ {w : V},
      ((ctRoundProtocol P V procs fallback).state F H tick deliver x (4 * r' + 1)
        (rotatingCoordinator procs fallback r')).proposal = some (r', w) → w = v := by
  obtain ⟨hprop_r, Q_ack, hQ_ack_card, hQ_ack⟩ := hlock
  intro r'
  induction r' using Nat.strongRecOn with
  | ind r' ih =>
    intro hlt w hprop_r'
    obtain ⟨Q_est, ts_max, j₀, hQ_est_card, hj₀_mem, hj₀_est, hj₀_ts, hQ_est_max⟩ :=
      ctSt_roundProposal_quorum F H tick deliver x hprop_r'
    -- Strict-majority quorum intersection: `|Q_ack| ≥ |P|/2 + 1` and `|Q_est| ≥ |P|/2 + 1`.
    obtain ⟨jStar, hjStar⟩ : (Q_ack ∩ Q_est).Nonempty := by finset_card
    obtain ⟨hj_ack, hj_est⟩ := mem_inter.mp hjStar
    have hts_jStar := ctSt_reply_origin F H tick deliver x (4 * r + 2) jStar r
      (hQ_ack jStar hj_ack)
    have hts_mono := ctSt_ts_mono F H tick deliver x (procs := procs) (fallback := fallback)
      (by omega : 4 * r + 2 ≤ 4 * r') jStar
    have hmax := hQ_est_max jStar hj_est
    have hle := ctSt_ts_le F H tick deliver x (procs := procs) (fallback := fallback) (4 * r') j₀
    obtain ⟨r₀, hr₀_eq⟩ : ∃ r₀, ts_max = r₀ + 1 := ⟨ts_max - 1, by omega⟩
    have hprop_r₀ := hj₀_est ▸ (ctSt_est_ts_origin F H tick deliver x (4 * r') j₀).2 r₀
      (hj₀_ts.trans hr₀_eq)
    rcases eq_or_lt_of_le (by omega : r ≤ r₀) with rfl | hr_lt_r₀
    · simpa [hprop_r] using hprop_r₀.symm
    · exact ih r₀ (by omega) hr_lt_r₀ hprop_r₀

/-- Every decided value in `ctRoundProtocol` originates from a `LockedInRound` event. -/
private theorem ctSt_decided_locked :
    ∀ (k : ℕ) (p : P) (d : V),
      (ctSt F H tick deliver x procs fallback k p).decided = some d →
      ∃ r, LockedInRound procs fallback F H tick deliver x r d
  | 0, _, _, h => by rw [ctSt_zero] at h; nomatch h
  | k + 1, p, d, h => by
    set m := ctIn F H tick deliver x procs fallback k p with hm
    rcases (ctSt_succ_spec F H tick deliver x k p).decided_origin h with
      h' | ⟨h2, rfl, hprop, hq⟩ | ⟨h3, hfind⟩
    · exact ctSt_decided_locked k p d h'
    · -- The coordinator decided on a quorum of round-`k / 4` acks.
      rw [← hm] at hq
      obtain ⟨_, _, hprop_round⟩ := ctSt_proposal_inv F H tick deliver x k _ (k / 4) d hprop
      refine ⟨k / 4, hprop_round, (procs.dedup.filter fun j => isRoundAck (k / 4) (m j)).toFinset,
        by rwa [List.toFinset_card_of_nodup (procs.nodup_dedup.filter _)], fun j hj => ?_⟩
      simp only [List.mem_toFinset, List.mem_filter] at hj
      cases hmj : m j with
      | none => simp [hmj, isRoundAck] at hj
      | some msg =>
        have hk4 : 4 * (k / 4) + 2 = k := by omega
        rw [hmj, ctIn_eq_some F H tick deliver x hmj] at hj
        rw [hk4]
        simp only [ctSend, h2, isRoundAck] at hj; grind
    · -- `p` adopted a decision broadcast in Subround `3`.
      rw [← hm] at hfind
      obtain ⟨j, _, hj⟩ := List.exists_of_findSome?_eq_some hfind
      cases hmj : m j with
      | none => simp [hmj, extractDecide] at hj
      | some msg =>
        rw [hmj, ctIn_eq_some F H tick deliver x hmj] at hj
        simp only [ctSend, h3, extractDecide] at hj
        exact ctSt_decided_locked k j d (by grind)

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Theorem 6.2.3, p. 246][ChandraToueg1996]): any value decided by any process in
`ctRoundProtocol` under any `(F, H, tick, deliver)` was proposed as some process's initial input
`x q`. -/
theorem ctRoundProtocol_validity {k : ℕ} {p : P} {v : V}
    (hdec : (ctRoundProtocol P V procs fallback).decision F H tick deliver x k p = some v) :
    ∃ q, x q = v := by
  obtain ⟨r, hprop_r, _⟩ := ctSt_decided_locked F H tick deliver x k p v hdec
  obtain ⟨_, _, j₀, _, _, hj₀_est, _, _⟩ := ctSt_roundProposal_quorum F H tick deliver x hprop_r
  obtain ⟨⟨q, hq⟩, _⟩ := ctSt_est_ts_origin F H tick deliver x (4 * r) j₀
  exact ⟨q, hq.trans hj₀_est⟩

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Lemma 6.2.1, pp. 244–245][ChandraToueg1996]): no two processes (correct or
faulty) ever decide distinct values in `ctRoundProtocol` under any `(F, H, tick, deliver)` (even if
any number of processes crash or `H` is an arbitrarily lying failure detector). -/
theorem ctRoundProtocol_uniform_agreement
    {k₁ k₂ : ℕ} {p₁ p₂ : P} {v₁ v₂ : V}
    (h₁ : (ctRoundProtocol P V procs fallback).decision F H tick deliver x k₁ p₁ = some v₁)
    (h₂ : (ctRoundProtocol P V procs fallback).decision F H tick deliver x k₂ p₂ = some v₂) :
    v₁ = v₂ := by
  obtain ⟨r₁, hlock₁⟩ := ctSt_decided_locked F H tick deliver x k₁ p₁ v₁ h₁
  obtain ⟨r₂, hlock₂⟩ := ctSt_decided_locked F H tick deliver x k₂ p₂ v₂ h₂
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (ctRoundProtocol_lock_preservation F H tick deliver x hlock₁ hlt hlock₂.1).symm
  · simpa [hlock₁.1] using hlock₂.1
  · exact ctRoundProtocol_lock_preservation F H tick deliver x hlock₂ hgt hlock₁.1

end Safety

/-! ### Conditional termination under `◇S` (`IsEventuallyStrong`) and `◇W` (`IsEventuallyWeak`) -/

section Liveness

variable {P V : Type*} [Fintype P] [DecidableEq P]

/-- Under `2 * t < |P|` and an `AdmissibleFDNetwork`, any predicate `pred` that holds on all
non-crashed senders delivering to `qStar ∈ F.Correct` at subround `k` holds on a strict majority
of `procs.dedup`. -/
private theorem quorum_filter_length_ge {procs : List P} (hprocs : ∀ p : P, p ∈ procs)
    {t : ℕ} (ht : 2 * t < Fintype.card P)
    {F : FailurePattern P} {H : DetectorHistory P}
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F H t tick deliver)
    (k : ℕ) {qStar : P} (hqStar : qStar ∈ F.Correct) (pred : P → Bool)
    (hpred : ∀ j, j ∉ F (tick k) → deliver k j qStar = true → pred j = true) :
    Fintype.card P / 2 + 1 ≤ (procs.dedup.filter pred).length := by
  refine (show Fintype.card P / 2 + 1 ≤ Fintype.card P - t by omega).trans
    ((hadm.quorum_delivery k qStar hqStar).trans
      (Finset.card_le_length_of_subset fun j hj => List.mem_filter.mpr ?_))
  simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq] at hj
  exact ⟨List.mem_dedup.mpr (hprocs j), hpred j hj.1 hj.2⟩

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Lemma 6.2.2, pp. 245–246][ChandraToueg1996]): under `2 * t < Fintype.card P`, if
`rStar` is coordinated by `qStar ∈ F.Correct`, all faulty processes have crashed by
`tick (4 * rStar)`, and no correct process suspects `qStar` from `tick (4 * rStar)` onward, then
every `p ∈ F.Correct` has decided in `ctRoundProtocol` by subround `4 * (rStar + 1)`. -/
theorem ctRoundProtocol_decides_in_good_round
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {t : ℕ} (ht : 2 * t < Fintype.card P)
    {F : FailurePattern P} {H : DetectorHistory P}
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F H t tick deliver) (x : P → V)
    {rStar : ℕ} {qStar : P} (hqStar : qStar ∈ F.Correct)
    (hcoord : rotatingCoordinator procs fallback rStar = qStar)
    (hstab : ∀ k, 4 * rStar ≤ k → ∀ j, j ∉ F (tick k) → j ∈ F.Correct)
    (hunsusp : ∀ k, 4 * rStar ≤ k → ∀ p ∈ F.Correct, qStar ∉ H p (tick k)) :
    ∀ p ∈ F.Correct,
      ((ctRoundProtocol P V procs fallback).decision F H tick deliver x
        (4 * (rStar + 1)) p).isSome = true := by
  let π := ctRoundProtocol P V procs fallback
  let st := π.state F H tick deliver x
  have hstate_succ (k : ℕ) (p : P) :
      st (k + 1) p =
        if p ∈ F (tick k) then st k p
        else ctUpdate procs fallback k p (st k p) (H p (tick k))
          (π.incoming F tick deliver (st k) k p) := rfl
  have hsend (k : ℕ) (q : P) (s : CTState V) (p : P) : π.send k q s p = ctSend k q s p := rfl
  -- Subround `0` (`4 * rStar`): `qStar` gathers `≥ |P|/2 + 1` estimates and sets `proposal`.
  obtain ⟨vStar, hvStar⟩ : ∃ vStar, (st (4 * rStar + 1) qStar).proposal = some (rStar, vStar) := by
    have hm0 : (4 * rStar) % 4 = 0 := by omega
    have hd0 : (4 * rStar) / 4 = rStar := by omega
    let m₀ := π.incoming F tick deliver (st (4 * rStar)) (4 * rStar) qStar
    let pairs := procs.dedup.filterMap fun j => extractPhase1 (m₀ j)
    have hpairs_len : Fintype.card P / 2 + 1 ≤ pairs.length := by
      rw [List.length_filterMap_eq_countP, List.countP_eq_length_filter]
      exact quorum_filter_length_ge hprocs ht hadm (4 * rStar) hqStar _ fun j hja hdel => by
        simp only [m₀, FDAsyncRoundProtocol.incoming, hja, hdel, not_false_eq_true, and_self,
          ↓reduceIte, hsend, ctSend, hm0, extractPhase1, Option.isSome_some]
    obtain ⟨⟨vStar, ts_max⟩, hsel⟩ := Option.isSome_iff_exists.mp
      (selectMaxTs_isSome_of_ne_nil (List.ne_nil_of_length_pos (by omega) : pairs ≠ []))
    refine ⟨vStar, ?_⟩
    rw [hstate_succ]
    simp only [pairs, m₀] at hpairs_len hsel
    simp only [hqStar (tick (4 * rStar)), ↓reduceIte, ctUpdate, hm0, hd0, hcoord, hpairs_len, hsel]
  -- Subround `1` (`4 * rStar + 1`): `qStar` keeps `proposal` and every `j ∈ F.Correct` `ack`s.
  have hm1 : (4 * rStar + 1) % 4 = 1 := by omega
  have hd1 : (4 * rStar + 1) / 4 = rStar := by omega
  have hprop_2 : (st (4 * rStar + 2) qStar).proposal = some (rStar, vStar) := by
    rw [hstate_succ (4 * rStar + 1)]
    simp only [hqStar (tick (4 * rStar + 1)), ↓reduceIte, ctUpdate, hm1, hd1, Nat.reduceEqDiff]
    split <;> split_ifs <;> exact hvStar
  have hack_all : ∀ j ∈ F.Correct, (st (4 * rStar + 2) j).reply = some (rStar, true) := by
    intro j hj
    have hdel : deliver (4 * rStar + 1) qStar j = true :=
      hadm.deliver_of_notMem hj (hunsusp (4 * rStar + 1) (by omega) j hj)
    have hinc1 : π.incoming F tick deliver (st (4 * rStar + 1)) (4 * rStar + 1) j qStar =
        some (.phase2 (some (rStar, vStar))) := by
      simp only [FDAsyncRoundProtocol.incoming, hqStar (tick (4 * rStar + 1)), not_false_eq_true,
        hdel, and_self, ↓reduceIte, hsend, ctSend, hm1, hvStar]
    rw [hstate_succ (4 * rStar + 1)]
    simp only [hj (tick (4 * rStar + 1)), ↓reduceIte, ctUpdate, hm1, hd1, hcoord, hinc1,
      Nat.reduceEqDiff]
  -- Subround `2` (`4 * rStar + 2`): `qStar` gathers `≥ |P|/2 + 1` `ack`s and decides.
  have hm2 : (4 * rStar + 2) % 4 = 2 := by omega
  have hd2 : (4 * rStar + 2) / 4 = rStar := by omega
  have hq_dec : (st (4 * rStar + 3) qStar).decided.isSome = true := by
    have hacks_len := quorum_filter_length_ge hprocs ht hadm (4 * rStar + 2) hqStar
      (fun j => isRoundAck rStar (π.incoming F tick deliver (st (4 * rStar + 2)) (4 * rStar + 2)
        qStar j)) fun j hja hdel => by
      have hj_corr : j ∈ F.Correct := hstab (4 * rStar + 2) (by omega) j hja
      simp only [FDAsyncRoundProtocol.incoming, hja, hdel, not_false_eq_true, and_self, ↓reduceIte,
        hsend, ctSend, hm2, hack_all j hj_corr, isRoundAck, decide_true]
    simp only [hstate_succ (4 * rStar + 2), hqStar (tick (4 * rStar + 2)), ↓reduceIte, ctUpdate,
      hm2, hd2, hcoord, hprop_2, hacks_len, and_self, Nat.reduceEqDiff, Option.isSome_or,
      Option.isSome_some, Bool.or_true]
  -- Subround `3` (`4 * rStar + 3`): `qStar` broadcasts `decided` to every `p ∈ F.Correct`.
  obtain ⟨dStar, hdStar⟩ := Option.isSome_iff_exists.mp hq_dec
  have hm3 : (4 * rStar + 3) % 4 = 3 := by omega
  intro p hp
  have hdel : deliver (4 * rStar + 3) qStar p = true :=
    hadm.deliver_of_notMem hp (hunsusp (4 * rStar + 3) (by omega) p hp)
  have hinc_some : (procs.dedup.findSome? fun j => extractDecide
      (π.incoming F tick deliver (st (4 * rStar + 3)) (4 * rStar + 3) p j)).isSome = true :=
    List.findSome?_isSome_iff.mpr ⟨qStar, List.mem_dedup.mpr (hprocs qStar), by
      simp only [FDAsyncRoundProtocol.incoming, hqStar (tick (4 * rStar + 3)), not_false_eq_true,
        hdel, and_self, ↓reduceIte, hsend, ctSend, hm3, hdStar, extractDecide, Option.isSome_some]⟩
  have hk4 : 4 * (rStar + 1) = (4 * rStar + 3) + 1 := by omega
  change (st (4 * (rStar + 1)) p).decided.isSome = true
  simp only [hk4, hstate_succ, hp (tick (4 * rStar + 3)), ↓reduceIte, ctUpdate, hm3,
    Nat.reduceEqDiff, Option.isSome_or, hinc_some, Bool.or_true]

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Lemma 6.2.2, pp. 245–246][ChandraToueg1996]): under `2 * t < Fintype.card P` and
`IsEventuallyStrong F H` (`◇S`), every correct process eventually decides in `ctRoundProtocol`. -/
theorem ctRoundProtocol_terminates_of_isEventuallyStrong
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {t : ℕ} (ht : 2 * t < Fintype.card P)
    {F : FailurePattern P} {H : DetectorHistory P}
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F H t tick deliver) (hES : IsEventuallyStrong F H)
    (x : P → V) :
    ∃ kStar, ∀ p ∈ F.Correct,
      ((ctRoundProtocol P V procs fallback).decision F H tick deliver x kStar p).isSome =
        true := by
  obtain ⟨t_stab, hstab⟩ := F.exists_stabilize
  obtain ⟨t_ewa, qStar, hqStar, h_unsusp⟩ := hES.2
  obtain ⟨rStar, hr₀_le, _, hcoord⟩ :=
    exists_rotatingCoordinator_eq hprocs fallback qStar (max t_stab t_ewa)
  refine ⟨4 * (rStar + 1), ctRoundProtocol_decides_in_good_round hprocs fallback ht hadm x hqStar
    hcoord (fun k hk j hj => ?_) (fun k hk p hp => ?_)⟩
  · exact (hstab (tick k) ((by omega : _ ≤ k).trans (hadm.le_tick k))).2 j |>.mp hj
  · exact h_unsusp (tick k) ((by omega : _ ≤ k).trans (hadm.le_tick k)) p hp

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Theorem 6.2.3, p. 246][ChandraToueg1996]): the `t`-oblivious protocol
`ctRoundProtocol P V procs fallback` solves `t`-resilient consensus under `IsEventuallyStrong`
(`◇S`) for every `t` with `2 * t < Fintype.card P`. -/
theorem solvesFDAsyncRoundConsensus_ctRoundProtocol
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {t : ℕ} (ht : 2 * t < Fintype.card P) :
    (ctRoundProtocol P V procs fallback).SolvesFDAsyncRoundConsensus t IsEventuallyStrong where
  realizable _ hF _ _ hES := exists_admissibleFDNetwork_of_strongCompleteness hF hES.1
  irrevocable F _ H tick deliver x _ _ _ _ hk p _ v hdec :=
    ctRoundProtocol_irrevocable F H tick deliver x hk p v hdec
  agreement F _ H tick deliver x _ _ _ _ _ _ _ _ _ _ h₁ h₂ :=
    ctRoundProtocol_uniform_agreement F H tick deliver x h₁ h₂
  validity F _ H tick deliver x _ _ _ _ _ hdec :=
    ctRoundProtocol_validity F H tick deliver x hdec
  termination _ _ _ _ _ x hadm hES p hp :=
    (ctRoundProtocol_terminates_of_isEventuallyStrong hprocs fallback ht hadm hES x).imp
      fun _ hkStar => hkStar p hp

/-- Asynchronous-round step for #7503 (after
[Chandra and Toueg, Corollary 6.2.4, pp. 246–247][ChandraToueg1996]): given any `◇W` history `H`
(`IsEventuallyWeak F H`) and `AdmissibleGossipSchedule F gSched`, running `ctRoundProtocol` over the
gossip-boosted history `gossipHistory H gSched` terminates across all `F.Correct` under any
`AdmissibleFDNetwork` (which exists by `exists_admissibleFDNetwork_of_strongCompleteness`) whenever
`2 * t < Fintype.card P`. -/
theorem ctRoundProtocol_terminates_of_isEventuallyWeak_gossip
    {procs : List P} (hprocs : ∀ p : P, p ∈ procs) (fallback : P)
    {t : ℕ} (ht : 2 * t < Fintype.card P)
    {F : FailurePattern P} {H : DetectorHistory P} (hEW : IsEventuallyWeak F H)
    {gSched : P → ℕ → List (GossipPacket P)} (hgossip : AdmissibleGossipSchedule F gSched)
    {tick : ℕ → ℕ} {deliver : ℕ → P → P → Bool}
    (hadm : AdmissibleFDNetwork F (gossipHistory H gSched) t tick deliver) (x : P → V) :
    ∃ kStar, ∀ p ∈ F.Correct,
      ((ctRoundProtocol P V procs fallback).decision F (gossipHistory H gSched) tick deliver x
        kStar p).isSome = true :=
  ctRoundProtocol_terminates_of_isEventuallyStrong hprocs fallback ht hadm
    (gossipHistory_isEventuallyStrong_of_isEventuallyWeak hgossip hEW) x

end Liveness

end Cslib.Distributed.FailureDetectors
