/-
Copyright (c) 2026 Samuel Schlesinger, Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineProtocol
import CslibFrontier.Tactic.FinsetCard

/-!
# Unconditional Pre-GST Safety of `byzQuorumProtocol` (`3 * t < |P|`)

Unconditional safety proofs (holding for every delivery schedule `deliver`, even without `GST`)
for the six-subround unauthenticated Byzantine quorum-locking protocol defined in
`CslibFrontier.Computability.Distributed.PartialSynchrony.ByzantineProtocol`.

## Main results

* `Cslib.Distributed.PartialSynchrony.voterCerts_sound`: unforgeability of unauthenticated view
  certificates (`|F| ≤ t`).
* `Cslib.Distributed.PartialSynchrony.byzState_locked_witness`: every lock is backed by at least
  `n - 2 * t` correct Stage-2 voters.
* `Cslib.Distributed.PartialSynchrony.byzQuorum_lock_preservation`: once `val₀` is decided in view
  `v₀`, at least `n - 2 * t` correct processes hold locks on `val₀` at views `≥ v₀` across all
  higher views and no correct process ever Stage-2 votes for `val ≠ val₀`.
* `Cslib.Distributed.PartialSynchrony.byzQuorum_irrevocable`, `byzQuorum_agreement`,
  `byzQuorum_validity`: unconditional pre-GST irrevocability, global agreement, and strong
  correct-input validity.

## References

* [C. Dwork, N. Lynch, L. Stockmeyer, *Consensus in the presence of partial
  synchrony*][DworkLynchStockmeyer1988]
-/

public section

namespace Cslib.Distributed.PartialSynchrony

open Finset

/-! ### Unconditional pre-GST safety of `byzQuorumProtocol` -/

section ByzSafety

variable {P V : Type*} [DecidableEq P] [DecidableEq V]
variable {procs : List P} (leader : ℕ → P) {t : ℕ}

omit [DecidableEq V] in
@[local simp]
private theorem extractCertStatus_byzSend {v : ℕ} {h : P} {st : ByzViewState V} :
    extractCertStatus (some (byzSend leader (6 * v + 1) h st)) =
      some (st.properReport, st.certPairs) := by
  simp [byzSend, extractCertStatus]

omit [DecidableEq V] in
@[local simp]
private theorem extractEcho_byzSend {v : ℕ} {h : P} {st : ByzViewState V} :
    extractEcho v (some (byzSend leader (6 * v + 3) h st)) = st.myEcho := by
  cases hme : st.myEcho <;>
    simp [byzSend, Nat.mul_add_div (by decide : 0 < 6), extractEcho, hme]

/-- `input` is invariant across all rounds of `byzQuorumProtocol`. -/
theorem byzState_input_eq (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) :
    ∀ r i, ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).input = x i
  | 0, _ => rfl
  | r + 1, i => by
    simp only [byzQuorum_state_succ, byzUpdate]
    split <;> (try split) <;> exact byzState_input_eq F deliver adv x r i

/-- Decisions of `byzQuorumProtocol` are write-once across all rounds. -/
theorem byzQuorum_irrevocable (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (i : P) (val : V)
    (hdec : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₁ i =
      some val) :
    (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₂ i = some val := by
  let st := (byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x
  change (st r₁ i).decided = some val at hdec
  change (st r₂ i).decided = some val
  induction hr with
  | refl => exact hdec
  | @step m _ ih =>
    simp only [st, byzQuorum_state_succ, byzUpdate]
    split <;> (try split) <;> simp [st, ih]

/-- `votedViews` is monotone (append-only) across rounds of `byzQuorumProtocol`. -/
private theorem byzState_votedViews_mono (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (i : P) {lk : ViewLock V}
    (hlk : lk ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₁ i).votedViews) :
    lk ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₂ i).votedViews := by
  induction hr with
  | refl => exact hlk
  | @step m _ ih =>
    simp only [byzQuorum_state_succ, byzUpdate]
    split <;> (try split) <;> (try split_ifs) <;> simp [ih]

/-- `locked` is unchanged outside Subround 4 (`r % 6 ≠ 4`). -/
theorem byzState_locked_unchanged_of_ne_four (F : Finset P)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V)
    (r : ℕ) (h : r % 6 ≠ 4) (i : P) :
    ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (r + 1) i).locked =
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked := by
  simp only [byzQuorum_state_succ, byzUpdate]
  split <;> (try split) <;> first | rfl | omega

/-- `locked` is unchanged during Subrounds 0–3 of each view. -/
private theorem byzState_locked_eq_view_start (F : Finset P) (deliver : ℕ → P → P → Bool)
    (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V) {v : ℕ} :
    ∀ {k : ℕ}, k ≤ 4 → ∀ i : P,
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (6 * v + k) i).locked =
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x (6 * v) i).locked
  | 0, _, _ => rfl
  | k + 1, hk, i => (byzState_locked_unchanged_of_ne_four leader F deliver adv x (6 * v + k)
      (by omega) i).trans (byzState_locked_eq_view_start F deliver adv x (by omega) i)

/-- Every entry `lk ∈ st.votedViews` at round `r` was added in Subround 3 (`6 * lk.view + 3 < r`)
from a quorum of `n - t` `.echo lk.view lk.val` messages. -/
private theorem votedViews_origin [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) :
    ∀ r i {lk : ViewLock V},
      lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).votedViews →
      6 * lk.view + 3 < r ∧
        Fintype.card P - t ≤
          (Finset.univ.filter fun j =>
            extractEcho lk.view
              (byzIncoming procs leader t F deliver adv x (6 * lk.view + 3) i j) =
                some lk.val).card
  | 0, _, _, hlk => by simp [PartialSyncProtocol.byzantineState, byzQuorumProtocol, byzInit] at hlk
  | r + 1, i, lk, hlk => by
    simp only [byzQuorum_state_succ, byzUpdate] at hlk
    split at hlk <;> (try split at hlk) <;>
      try exact (votedViews_origin hprocs hn r i hlk).imp_left Nat.lt_succ_of_lt
    split_ifs at hlk <;> try exact (votedViews_origin hprocs hn r i hlk).imp_left Nat.lt_succ_of_lt
    rcases List.mem_cons.1 hlk with rfl | hold
    · exact ⟨show 6 * (r / 6) + 3 < r + 1 by omega, by
        simpa only [show 6 * (r / 6) + 3 = r by omega] using
          (findQuorumVal_eq_some_iff hprocs (by omega) _ _).1 (dedup_length_eq_card hprocs ▸ ‹_›)⟩
    · exact (votedViews_origin hprocs hn r i hold).imp_left Nat.lt_succ_of_lt

private theorem byzIncoming_honest_deliver {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    {r : ℕ} {i h : P} (hhF : h ∉ F) {g : Option (ByzViewMsg V) → Option V}
    (hnone : g none = none) {w : V}
    (hg : g (byzIncoming procs leader t F deliver adv x r i h) = some w) :
    g (some (byzSend leader r h
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r h))) = some w := by
  simp only [byzIncoming, hhF, ↓reduceIte] at hg
  split_ifs at hg <;> first | exact hg | simp [hnone] at hg

/-- At most one value can ever appear in `votedViews` at a given view `u` across all processes
(even across distinct processes and arbitrary rounds). -/
private theorem votedViews_unique_in_view [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {r₁ r₂ : ℕ} {i₁ i₂ : P} {u : ℕ} {v₁ v₂ : V}
    (h₁ : ⟨u, v₁⟩ ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₁ i₁).votedViews)
    (h₂ : ⟨u, v₂⟩ ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r₂ i₂).votedViews) :
    v₁ = v₂ :=
  prevoteQuorum_unique hn hF
    (fun _ hhF _ hw => by simpa using byzIncoming_honest_deliver leader hhF rfl hw)
    (fun _ hhF _ hw => by simpa using byzIncoming_honest_deliver leader hhF rfl hw)
    (votedViews_origin leader hprocs hn r₁ i₁ h₁).2 (votedViews_origin leader hprocs hn r₂ i₂ h₂).2

omit [DecidableEq P] in
/-- A duplicate-free list of more than `t ≥ F.card` processes contains a correct one. -/
private theorem exists_mem_notMem_of_lt_length {F : Finset P} (hF : F.card ≤ t) {l : List P}
    (hl : l.Nodup) (h : t < l.length) : ∃ j ∈ l, j ∉ F := by
  classical
  obtain ⟨j, hj, hjF⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (hF.trans_lt (List.toFinset_card_of_nodup hl ▸ h))
  exact ⟨j, List.mem_toFinset.1 hj, hjF⟩

/-- At least `t + 1` incoming messages satisfying a `none`-false predicate `p` include a message
from a correct sender. -/
private theorem exists_honest_of_lt_filter {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hF : F.card ≤ t) {r : ℕ} {i : P} (p : Option (ByzViewMsg V) → Bool)
    (hnone : p none = false)
    (hcnt : t + 1 ≤
      (procs.dedup.filter fun j => p (byzIncoming procs leader t F deliver adv x r i j)).length) :
    ∃ h ∉ F, p (some (byzSend leader r h
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r h))) = true := by
  obtain ⟨h, hh, hhF⟩ := exists_mem_notMem_of_lt_length hF ((List.nodup_dedup procs).filter _) hcnt
  simp only [List.mem_filter, byzIncoming, hhF, ↓reduceIte] at hh
  split_ifs at hh <;> first | exact ⟨h, hhF, hh.2⟩ | simp [hnone] at hh

/-- A quorum of `n - t` senders carrying `some val` contains at least `n - 2 * t` correct senders
satisfying any consequence `Q` of `f h = some val`. -/
private theorem quorum_honest_card [Fintype P] {F : Finset P}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {f : P → Option V} {val : V} {Q : P → Prop} [DecidablePred Q]
    (hfq : findQuorumVal procs (procs.dedup.length - t) f = some val)
    (hQ : ∀ h ∉ F, f h = some val → Q h) :
    Fintype.card P - 2 * t ≤ ((Finset.univ \ F).filter Q).card := by
  have := (findQuorumVal_eq_some_iff hprocs (by omega) f val).1 (dedup_length_eq_card hprocs ▸ hfq)
  have : ((univ.filter fun j => f j = some val) \ F).card ≤ ((univ \ F).filter Q).card :=
    card_le_card fun h hh => by grind
  finset_card

/-- Soundness of Subround-0 `certPairs`: if `lk ∈ certPairs` after Subround 0 of view `v`,
then `lk.view < v` and some correct process `h ∉ F` already held `lk ∈ votedViews` at `6 * v`. -/
private theorem certPairs_sound {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hF : F.card ≤ t) (v : ℕ) (i : P) {lk : ViewLock V}
    (hlk : lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v + 1) i).certPairs) :
    lk.view < v ∧ ∃ h ∉ F, lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v) h).votedViews := by
  simp only [byzQuorum_state_succ, byzUpdate, Nat.mul_mod_right, show 6 * v / 6 = v by omega,
    computeCertPairs, List.mem_filter, decide_eq_true_eq, rawVoteCount] at hlk
  split_ifs at hlk with hlt <;> try omega
  obtain ⟨h, hhF, hh⟩ :=
    exists_honest_of_lt_filter leader hF (fun m => decide (lk ∈ extractRawVotes m)) rfl hlk.2
  exact ⟨hlt, h, hhF, by simpa [byzSend, extractRawVotes] using hh⟩

/-- **Unforgeability of unauthenticated view certificates (`voterCerts_sound`):** if `lk` is in
`voterCerts` at the end of Subround 1 of view `v` (`6 * v + 2`), then `lk.view < v` and some
correct process `h ∉ F` held `lk ∈ votedViews` at round `6 * v`. -/
theorem voterCerts_sound {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hF : F.card ≤ t) (v : ℕ) (i : P) {lk : ViewLock V}
    (hlk : lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v + 2) i).voterCerts) :
    lk.view < v ∧ ∃ h ∉ F, lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * v) h).votedViews := by
  rw [show 6 * v + 2 = (6 * v + 1) + 1 from rfl, byzQuorum_state_succ] at hlk
  simp only [byzUpdate, show (6 * v + 1) % 6 = 1 by omega, show (6 * v + 1) / 6 = v by omega,
    List.mem_filter, decide_eq_true_eq, certSupportCount] at hlk
  split_ifs at hlk with hlt <;> try omega
  obtain ⟨r, hrF, hr⟩ := exists_honest_of_lt_filter leader hF
    (fun m => match extractCertStatus m with | some (_, cp) => decide (lk ∈ cp) | none => false)
    rfl hlk.2
  exact certPairs_sound leader hF v r (by simpa using hr)

/-- Every lock `locked = some lk` held at round `r` satisfies `6 * lk.view + 4 < r` and is backed
by at least `n - 2 * t` correct processes `h ∉ F` holding `lk ∈ votedViews` at round `r`. -/
theorem byzState_locked_witness [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t) :
    ∀ r i {lk : ViewLock V},
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked =
        some lk →
      6 * lk.view + 4 < r ∧
        Fintype.card P - 2 * t ≤
          ((Finset.univ \ F).filter fun h =>
            lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
              F deliver adv x r h).votedViews).card
  | 0, _, _, hlk => by simp [PartialSyncProtocol.byzantineState, byzQuorumProtocol, byzInit] at hlk
  | r + 1, i, lk, hlk =>
    have hmono := card_le_card (monotone_filter_right (univ \ F) fun h _ =>
      byzState_votedViews_mono (procs := procs) leader (t := t) F deliver adv x r.le_succ h
        (lk := lk))
    if hkeep :
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked = some lk
    then (byzState_locked_witness hprocs hn hF r i hkeep).imp (by omega) (·.trans hmono)
    else by
      have hr4 : r % 6 = 4 := by_contra fun hr4 =>
        hkeep (by rwa [byzState_locked_unchanged_of_ne_four leader F deliver adv x r hr4 i] at hlk)
      obtain ⟨v, rfl⟩ : ∃ v, r = 6 * v + 4 := ⟨r / 6, by omega⟩
      rw [byzQuorum_state_succ] at hlk
      simp only [byzUpdate, hr4, show (6 * v + 4) / 6 = v by omega] at hlk
      split at hlk <;> try exact absurd hlk hkeep
      rename_i val hfq
      cases hlk
      refine ⟨Nat.lt_succ_self _, (quorum_honest_card hprocs hn hF hfq fun h hhF hv => ?_).trans
        hmono⟩
      have h1 := byzIncoming_honest_deliver leader hhF rfl hv
      rw [show 6 * v + 4 = (6 * v + 3) + 1 from rfl, byzQuorum_state_succ] at h1 ⊢
      simp only [byzUpdate, show (6 * v + 3) % 6 = 3 by omega,
        show (6 * v + 3) / 6 = v by omega] at h1 ⊢
      split <;> simp_all only [byzSend, show (6 * v + 4) / 6 = v by omega, extractVote,
        ↓reduceIte, Option.some.injEq, reduceCtorEq]
      split_ifs <;> simp [*]

/-- A lock held by any process is backed by a correct process's Stage-2 vote. -/
private theorem byzState_locked_voter [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t) {r : ℕ} {i : P}
    {lk : ViewLock V}
    (hlk : ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r i).locked =
      some lk) :
    ∃ h ∉ F, lk ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x r h).votedViews := by
  obtain ⟨_, hwit⟩ := byzState_locked_witness leader hprocs hn hF r i hlk
  obtain ⟨h, hh⟩ := card_pos.1 (lt_of_lt_of_le (by omega) hwit)
  exact ⟨h, by simpa using hh⟩

/-- Every decision `some val₀` first occurs in Subround 5 of some view `v`, yielding at least
`n - 2 * t` correct processes locked on `⟨v, val₀⟩` and a correct Stage-2 voter at `6 * (v + 1)`. -/
private theorem decision_locks [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {r : ℕ} {i : P} {val₀ : V}
    (hdec : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r i =
      some val₀) :
    ∃ v, Fintype.card P - 2 * t ≤
        ((Finset.univ \ F).filter fun q =>
          ((byzQuorumProtocol P V procs leader t).byzantineState
            F deliver adv x (6 * (v + 1)) q).locked = some ⟨v, val₀⟩).card ∧
      ∃ h ∉ F, ⟨v, val₀⟩ ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
        F deliver adv x (6 * (v + 1)) h).votedViews := by
  obtain ⟨m, -, hnone, hsome⟩ := exists_first_some
    (f := fun k => ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x k i).decided)
    rfl (fun k w hk => byzQuorum_irrevocable leader F deliver adv x k.le_succ i w hk) hdec
  simp only [byzQuorum_state_succ, byzUpdate] at hsome
  split at hsome <;> (try cases hnone.symm.trans hsome) <;>
    split at hsome <;> try cases hnone.symm.trans hsome
  rename_i w hfq
  simp only [hnone, Option.none_or, Option.some.injEq] at hsome
  subst hsome
  obtain ⟨v, rfl⟩ : ∃ v, m = 6 * v + 5 := ⟨m / 6, by grind⟩
  have hL := quorum_honest_card hprocs hn hF
    (by simpa [show (6 * v + 5) / 6 = v by omega] using hfq)
    (Q := fun q => ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * (v + 1)) q).locked = some ⟨v, w⟩) fun q hqF hc => by
      rw [show 6 * (v + 1) = (6 * v + 5) + 1 by omega,
        byzState_locked_unchanged_of_ne_four leader F deliver adv x _ (by omega) q]
      have h1 := byzIncoming_honest_deliver leader hqF rfl hc
      rw [show 6 * v + 5 = (6 * v + 4) + 1 from rfl, byzQuorum_state_succ] at h1 ⊢
      simp only [byzUpdate, show (6 * v + 4) % 6 = 4 by omega,
        show (6 * v + 4) / 6 = v by omega] at h1 ⊢
      split <;> simp_all only [byzSend, show (6 * v + 5) % 6 = 5 by omega,
        show (6 * v + 5) / 6 = v by omega, extractCommit, ↓reduceIte, Option.some.injEq,
        reduceCtorEq]
  obtain ⟨q, hq⟩ := card_pos.1 (lt_of_lt_of_le (by omega) hL)
  exact ⟨v, hL, byzState_locked_voter leader hprocs hn hF (mem_filter.1 hq).2⟩

/-- Every Stage-2 vote `⟨u, val⟩ ∈ votedViews` is backed by an accepted proposal `prop` with
`prop.val = val` at some correct process `q ∈ S` from any honest subset `S` of size
`≥ n - 2 * t`. -/
private theorem votedViews_accepted [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P)
    {S : Finset P} (hS_sub : S ⊆ Finset.univ \ F) (hS_card : Fintype.card P - 2 * t ≤ S.card)
    {r u : ℕ} {p : P} {val : V}
    (hmem : ⟨u, val⟩ ∈ ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x r p).votedViews) :
    ∃ q ∈ S, ∃ prop : Proposal V, prop.val = val ∧
      acceptsProposal t ((byzQuorumProtocol P V procs leader t).byzantineState
        F deliver adv x (6 * u + 2) q) prop = true := by
  obtain ⟨_, hq_echo⟩ := votedViews_origin leader hprocs hn r p hmem
  obtain ⟨q, hq⟩ : ((univ.filter fun j =>
      extractEcho u (byzIncoming procs leader t F deliver adv x (6 * u + 3) p j) = some val) ∩
      S).Nonempty := by finset_card
  simp only [mem_inter, mem_filter, mem_univ, true_and] at hq
  have hme := byzIncoming_honest_deliver leader (mem_sdiff.1 (hS_sub hq.2)).2 rfl hq.1
  rw [extractEcho_byzSend, show 6 * u + 3 = (6 * u + 2) + 1 from rfl, byzQuorum_state_succ] at hme
  simp only [byzUpdate, show (6 * u + 2) % 6 = 2 by omega, show (6 * u + 2) / 6 = u by omega] at hme
  split at hme <;> try cases hme
  split_ifs at hme with hacc
  exact ⟨q, hq.2, _, Option.some.inj hme, hacc.2⟩

/-- **Cross-view lock preservation (`byzQuorum_lock_preservation`):** suppose
`3 * t < Fintype.card P`, `F.card ≤ t`, and a set `L₀ ⊆ Finset.univ \ F` of at least `n - 2 * t`
correct processes holds `locked = some ⟨v₀, val₀⟩` at the end of view `v₀` (`6 * (v₀ + 1)`). Then
across all views `v ≥ v₀` and all rounds `r`:
1. Every Stage-2 vote `⟨v, val⟩ ∈ votedViews` with `v₀ ≤ v` has `val = val₀`.
2. At the end of every view `v ≥ v₀` (`6 * (v + 1)`), every `q ∈ L₀` holds `locked = some lk` with
   `v₀ ≤ lk.view` and `lk.val = val₀`. -/
theorem byzQuorum_lock_preservation [Fintype P] {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V}
    (hprocs : ∀ p : P, p ∈ procs) (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    {v₀ : ℕ} {val₀ : V} {L₀ : Finset P}
    (hL₀_sub : L₀ ⊆ Finset.univ \ F) (hL₀_card : Fintype.card P - 2 * t ≤ L₀.card)
    (hL₀_lock : ∀ q ∈ L₀, ((byzQuorumProtocol P V procs leader t).byzantineState
      F deliver adv x (6 * (v₀ + 1)) q).locked = some ⟨v₀, val₀⟩) :
    ∀ d : ℕ,
      (∀ r p val, ⟨v₀ + d, val⟩ ∈
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r p).votedViews →
        val = val₀) ∧
      (∀ q ∈ L₀, ∃ u_q, v₀ ≤ u_q ∧
        ((byzQuorumProtocol P V procs leader t).byzantineState
          F deliver adv x (6 * (v₀ + d + 1)) q).locked = some ⟨u_q, val₀⟩) := by
  refine fun d => Nat.strongRecOn d fun d ih => ?_
  cases d with
  | zero =>
    refine ⟨fun r p val hmem => ?_, fun q hq => ⟨v₀, le_rfl, hL₀_lock q hq⟩⟩
    obtain ⟨q₀, hq₀⟩ := card_pos.1 (by omega : 0 < L₀.card)
    obtain ⟨h₀, -, hh₀⟩ := byzState_locked_voter leader hprocs hn hF (hL₀_lock q₀ hq₀)
    exact votedViews_unique_in_view leader hprocs hn hF hmem hh₀
  | succ d =>
    have hv_vote : ∀ r p val, ⟨v₀ + (d + 1), val⟩ ∈
        ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r p).votedViews →
        val = val₀ := fun r p val hmem => by_contra fun hne => by
      obtain ⟨q, hq, prop, rfl, hacc⟩ :=
        votedViews_accepted leader hprocs hn hL₀_sub hL₀_card hmem
      obtain ⟨u_q, hu_ge, hqlk0⟩ := (ih d (Nat.lt_succ_self d)).2 q hq
      rw [acceptsProposal,
        byzState_locked_eq_view_start leader F deliver adv x (k := 2) (by omega),
        ← Nat.add_assoc, hqlk0] at hacc
      rcases hcv : prop.certView with _ | u_cert
      · simp [hcv] at hacc
      simp only [hcv, Bool.and_eq_true, decide_eq_true_eq] at hacc
      obtain ⟨hu_lt, h', -, hh'mem⟩ := voterCerts_sound leader hF (v₀ + (d + 1)) q hacc.1
      exact hne ((ih (u_cert - v₀) (by grind)).1 _ h' _
        (by rwa [show v₀ + (u_cert - v₀) = u_cert by grind]))
    refine ⟨hv_vote, fun q hq => ?_⟩
    obtain ⟨u_prev, hu_prev, hlk_prev⟩ := (ih d (Nat.lt_succ_self d)).2 q hq
    set v := v₀ + (d + 1)
    have hlk5 := byzState_locked_unchanged_of_ne_four (procs := procs) leader (t := t)
      F deliver adv x (6 * v + 5) (by omega) q
    rw [show (6 * v + 5) + 1 = 6 * (v + 1) by omega,
      show 6 * v + 5 = (6 * v + 4) + 1 from rfl, byzQuorum_state_succ] at hlk5
    simp only [byzUpdate, show (6 * v + 4) % 6 = 4 by omega,
      show (6 * v + 4) / 6 = v by omega] at hlk5
    split at hlk5
    · obtain ⟨h, -, hh⟩ := byzState_locked_voter leader hprocs hn hF hlk5
      exact ⟨v, by omega, hv_vote _ h _ hh ▸ hlk5⟩
    · exact ⟨u_prev, hu_prev, hlk5.trans
        ((byzState_locked_eq_view_start leader F deliver adv x (k := 4) (by omega) q).trans
          (by simpa only [v, ← Nat.add_assoc] using hlk_prev))⟩

/-- **Unconditional pre-GST global agreement (`byzQuorum_agreement`):** for `3 * t < Fintype.card P`
and `F.card ≤ t`, no two processes ever decide distinct values in `byzQuorumProtocol` (even under
arbitrary pre-GST message loss and without `GST` ever holding). -/
theorem byzQuorum_agreement [Fintype P] {F : Finset P} (hprocs : ∀ p : P, p ∈ procs)
    (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V)) (x : P → V)
    {r₁ r₂ : ℕ} {i j : P} {v₁ v₂ : V}
    (h₁ : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₁ i = some v₁)
    (h₂ : (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r₂ j = some v₂) :
    v₁ = v₂ := by
  obtain ⟨u₁, hL₁, h₁', -, hh₁'⟩ := decision_locks leader hprocs hn hF h₁
  obtain ⟨u₂, hL₂, h₂', -, hh₂'⟩ := decision_locks leader hprocs hn hF h₂
  rcases le_total u₁ u₂ with hle | hle
  · exact ((byzQuorum_lock_preservation leader hprocs hn hF (filter_subset _ _) hL₁
      (fun _ hq => (mem_filter.1 hq).2) (u₂ - u₁)).1 _ h₂' v₂
      (by rwa [Nat.add_sub_of_le hle])).symm
  · exact (byzQuorum_lock_preservation leader hprocs hn hF (filter_subset _ _) hL₂
      (fun _ hq => (mem_filter.1 hq).2) (u₁ - u₂)).1 _ h₁' v₁
      (by rwa [Nat.add_sub_of_le hle])

/-- When all correct processes start with `val₀` (`∀ h ∉ F, x h = val₀`) and `F.card ≤ t`, any
value vouched for by a process's Subround-0 `properReport` (`allProper` or `∈ freqVals`) equals
`val₀`. -/
private theorem properReport_unanimous {F : Finset P} {deliver : ℕ → P → P → Bool}
    {adv : ℕ → P → P → Option (ByzViewMsg V)} {x : P → V} {val₀ : V}
    (hF : F.card ≤ t) (hx : ∀ h ∉ F, x h = val₀) (v : ℕ) (i : P) {w : V}
    (hw : let rep := ((byzQuorumProtocol P V procs leader t).byzantineState
        F deliver adv x (6 * v + 1) i).properReport
      rep.allProper = true ∨ w ∈ rep.freqVals) : w = val₀ := by
  simp only [byzQuorum_state_succ, byzUpdate, Nat.mul_mod_right, computeProperReport] at hw
  have hhon {h} (hhF : h ∉ F) {u}
      (hu : extractRawInit (byzIncoming procs leader t F deliver adv x (6 * v) i h) = some u) :
      u = val₀ := by
    simpa [byzSend, extractRawInit, byzState_input_eq, hx h hhF] using
      (byzIncoming_honest_deliver (g := extractRawInit) leader hhF rfl hu).symm
  have hnd := List.nodup_dedup procs
  rcases hw with hall | hw
  · obtain ⟨hrep_len, hall⟩ := of_decide_eq_true hall
    obtain ⟨h₀, hh₀, hh₀F⟩ :=
      exists_mem_notMem_of_lt_length hF (hnd.filter _) (Nat.lt_of_lt_of_le (by omega) hrep_len)
    obtain ⟨w₀, hw₀⟩ := Option.isSome_iff_exists.1 (List.mem_filter.1 hh₀).2
    obtain ⟨k, hk, hkF⟩ := exists_mem_notMem_of_lt_length hF ((hnd.filter _).filter _) (hall h₀ hh₀)
    simp only [List.mem_filter, decide_eq_true_eq] at hk
    obtain ⟨wk, hwk⟩ := Option.isSome_iff_exists.1 hk.1.2
    exact absurd (by rw [hwk, hw₀, hhon hkF hwk, hhon hh₀F hw₀]) hk.2
  · rw [List.mem_filter, decide_eq_true_eq, countVal] at hw
    obtain ⟨h, hh, hhF⟩ := exists_mem_notMem_of_lt_length hF (hnd.filter _) hw.2
    exact hhon hhF (by simpa using (List.mem_filter.1 hh).2)

/-- **Unconditional strong validity (`byzQuorum_validity`):** when `3 * t < Fintype.card P`,
`F.card ≤ t`, and every correct process starts with `val₀` (`∀ h ∉ F, x h = val₀`), no process ever
decides any value `w ≠ val₀` in `byzQuorumProtocol` (even without `GST`). -/
theorem byzQuorum_validity [Fintype P] {F : Finset P} (hprocs : ∀ p : P, p ∈ procs)
    (hn : 3 * t < Fintype.card P) (hF : F.card ≤ t)
    (deliver : ℕ → P → P → Bool) (adv : ℕ → P → P → Option (ByzViewMsg V))
    {x : P → V} {val₀ : V} (hx : ∀ h ∉ F, x h = val₀) :
    ∀ r i {w : V},
      (byzQuorumProtocol P V procs leader t).byzantineDecision F deliver adv x r i = some w →
      w = val₀ := by
  intro r i w hdec
  obtain ⟨v, -, h, -, hh⟩ := decision_locks leader hprocs hn hF hdec
  suffices ∀ u r p w, ⟨u, w⟩ ∈
      ((byzQuorumProtocol P V procs leader t).byzantineState F deliver adv x r p).votedViews →
      w = val₀ from this v _ h w hh
  refine fun u => Nat.strongRecOn u fun u ih r p w hmem => ?_
  obtain ⟨h, -, prop, rfl, hacc⟩ :=
    votedViews_accepted leader hprocs hn Subset.rfl (by finset_card) hmem
  cases hcv : prop.certView with
  | none =>
    simp only [acceptsProposal, hcv, Bool.and_eq_true, decide_eq_true_eq] at hacc
    rcases hacc with ⟨-, hcnt⟩
    rw [show 6 * u + 2 = (6 * u + 1) + 1 from rfl, byzQuorum_state_succ] at hcnt
    simp only [byzUpdate, show (6 * u + 1) % 6 = 1 by omega, properSupportCount,
      filterMap_fst_filter_length] at hcnt
    obtain ⟨r', -, hr'⟩ := exists_honest_of_lt_filter leader hF
      (fun m => match extractCertStatus m with
        | some (rep, _) => rep.allProper || decide (prop.val ∈ rep.freqVals)
        | none => false) rfl hcnt
    exact properReport_unanimous (procs := procs) leader (deliver := deliver) (adv := adv)
      hF hx u r' (by simpa using hr')
  | some u_cert =>
    simp only [acceptsProposal, hcv, Bool.and_eq_true, decide_eq_true_eq] at hacc
    obtain ⟨hu_lt, h', -, hh'mem⟩ := voterCerts_sound leader hF u h hacc.1
    exact ih u_cert hu_lt (6 * u) h' prop.val hh'mem

end ByzSafety

end Cslib.Distributed.PartialSynchrony
