/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Distributed.ByzantineQuorum.QuorumSystems
import CslibFrontier.Computability.Distributed.ByzantineQuorum.PBFT
import CslibFrontier.Computability.Distributed.ByzantineQuorum.RecoveryCapacity

/-! Uniform `b`-threshold Malkhi–Reiter Byzantine quorum systems and ideal-authentication
checkpoint-free multi-slot `PBFT` state-machine replication steps (checked as a `module` client
with ordinary imports): threshold `decide` witnesses and impossibility boundaries across
`Fin 3`..`Fin 7` for dissemination (`3 * b < |P|`), masking (`4 * b < |P|`), and strong-opaque
(`5 * b < |P|`) quorum systems; unauthenticated `maskingRead` resilience against forged higher
timestamps on `Fin 5` (`b = 1`) contrasted with `Fin 4` ambiguity without signatures; concrete
normal-case and adversarial multi-slot `PBFT` executions on `Fin 4` (`f = 1`, `F = {3}`) where
`computeOset` preserves committed slot `0`, fills unprepared slot `1` with `none` (`null` no-op),
and carries prepared slot `2` despite Byzantine history-erasure attempts; non-minimal `Fin 5`
(`f = 1`, `pbftQuorumSize = 4`) liveness and agreement; and the `|P| = 3 * f` (`Fin 3, f = 1`)
split-brain view-change counterexample. -/
set_option linter.privateModule false

namespace CslibFrontierTests.Distributed.ByzantineQuorum

open Cslib Cslib.Distributed.ByzantineQuorum

/-! ### 1. Malkhi–Reiter threshold quorum systems: concrete thresholds, hierarchy, and boundaries -/

example : ({0, 1, 2} : Finset (Fin 4)) ∈ (disseminationThresholdQuorums (Fin 4) 1).quorums := by
  decide

example : ({0, 1} : Finset (Fin 4)) ∉ (disseminationThresholdQuorums (Fin 4) 1).quorums := by
  decide

example : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ (maskingThresholdQuorums (Fin 5) 1).quorums := by
  decide

example : ({0, 1, 2} : Finset (Fin 5)) ∉ (maskingThresholdQuorums (Fin 5) 1).quorums := by
  decide

example :
    ({0, 1, 2, 3, 4} : Finset (Fin 6)) ∈ (strongOpaqueThresholdQuorums (Fin 6) 1).quorums := by
  decide

example : ({0, 1, 2, 3} : Finset (Fin 6)) ∉ (strongOpaqueThresholdQuorums (Fin 6) 1).quorums := by
  decide

/-! ### Recovery capacity boundary witnesses -/

section RecoveryCapacity

open Finset

private def spreadHistory : Fin 4 → RecoveryHistory (Fin 3)
  | 0 => ⟨{0, 1, 2}, []⟩
  | 1 => ⟨{0}, [{1}]⟩
  | 2 => ⟨{1}, [{2}]⟩
  | 3 => ⟨{2}, [{0}]⟩

-- Byzantine identity 0 signs all three values in one incarnation. Each correct identity
-- recovers exactly once, and all three values have three distinct signers.
example :
    (∀ p : Fin 4, p ∉ ({0} : Finset (Fin 4)) →
      (spreadHistory p).IncarnationClean ∧ (spreadHistory p).recoveredVotes.length = 1) ∧
    (spreadHistory 0).recoveredVotes.length = 0 ∧
    (∀ v : Fin 3, (certificateSigners spreadHistory v).card = 3) := by
  unfold RecoveryHistory.IncarnationClean certificateSigners RecoveryHistory.signedValues
  decide

-- The same total budget, concentrated on identity 1, cannot form three certificates.
example : ¬ ∃ h : Fin 4 → RecoveryHistory (Fin 3),
    (∀ p ∉ ({0} : Finset (Fin 4)),
      (h p).IncarnationClean ∧ (h p).recoveredVotes.length ≤ if p = 1 then 3 else 0) ∧
    ∀ v, 3 ≤ (certificateSigners h v).card := by
  rw [exists_certified_histories_iff]
  decide

-- Empty epochs and repeated votes do not create additional distinct signer-value incidences.
example :
    (⟨{0}, [∅, {0}]⟩ : RecoveryHistory (Fin 2)).IncarnationClean ∧
    (⟨{0}, [∅, {0}]⟩ : RecoveryHistory (Fin 2)).signedValues = {0} ∧
    ¬ (⟨{0, 1}, []⟩ : RecoveryHistory (Fin 2)).IncarnationClean := by
  unfold RecoveryHistory.IncarnationClean RecoveryHistory.signedValues
  decide

end RecoveryCapacity

/-! ### 2. Unauthenticated masking register: forged-timestamp filtering vs `Fin 4` ambiguity -/

/-- Honest write history on `Q_w = {0, 1, 2, 3} ⊆ Fin 5`: older write `⟨5, 7⟩` followed by
completed write `⟨10, 42⟩`, while server `4 ∈ F` is Byzantine and forges a future timestamp
`⟨999, 666⟩`. -/
def maskingDeliveredFin5 : Fin 5 → List (TimestampedVal ℕ ℕ)
  | 0 => [⟨10, 42⟩, ⟨5, 7⟩]
  | 1 => [⟨5, 7⟩, ⟨10, 42⟩]
  | 2 => [⟨10, 42⟩]
  | 3 => [⟨5, 7⟩, ⟨10, 42⟩]
  | 4 => []

def forgedByzRespFin5 : Fin 5 → TimestampedVal ℕ ℕ
  | 4 => ⟨999, 666⟩
  | u => applyWrites ⟨0, 0⟩ (maskingDeliveredFin5 u)

/-- Reading from `Q_r = {1, 2, 3, 4}` filters out server `4`'s forged `⟨999, 666⟩` (count `1 < 2`)
and uniquely recovers `some 42`. -/
theorem forgedByzRespFin5_candidates_and_read :
    maskingCandidates 1 ({1, 2, 3, 4} : Finset (Fin 5)) forgedByzRespFin5 = {⟨10, 42⟩} ∧
      maskingRead 1 ({1, 2, 3, 4} : Finset (Fin 5)) forgedByzRespFin5 = some 42 := by
  decide

/-- Quantified read-after-write safety on `Fin 5` (`b = 1`, `F = {4}`) against *arbitrary*
Byzantine response payloads from server `4`. -/
theorem maskingRead_fin5_arbitrary_byzantine
    (byzEntry : TimestampedVal ℕ ℕ)
    {Q_r : Finset (Fin 5)} (hQr : Q_r ∈ (maskingThresholdQuorums (Fin 5) 1).quorums) :
    maskingRead 1 Q_r
      (fun u => if u = 4 then byzEntry else applyWrites ⟨0, 0⟩ (maskingDeliveredFin5 u)) =
      some 42 := by
  have hqs :=
    isThresholdMaskingQuorumSystem_maskingThresholdQuorums (P := Fin 5) (b := 1) (by decide)
  have hQw : ({0, 1, 2, 3} : Finset (Fin 5)) ∈ (maskingThresholdQuorums (Fin 5) 1).quorums := by
    decide
  have hF : ({4} : Finset (Fin 5)).card ≤ 1 := by decide
  refine threshold_maskingRead_eq_some_latest_write hqs hF hQw hQr
    (init := ⟨0, 0⟩) (latest := ⟨10, 42⟩) (delivered := maskingDeliveredFin5) (by decide) ?_ ?_ ?_
  · decide
  · decide
  · intro u huF
    have hne : u ≠ 4 := Finset.notMem_singleton.mp huF
    simp only [hne, ↓reduceIte]

/-- Contrast on `Fin 4` (`b = 1`, quorum size `3`): if write `⟨10, 42⟩` reached `Q_w = {1, 2, 3}`
where `1` is Byzantine (`F = {1}`), a read from `Q_r = {0, 1, 2}` sees stale `⟨0, 0⟩` from `0`,
honest `⟨10, 42⟩` from `2`, and forged `⟨10, 99⟩` from Byzantine `1`, leaving zero `≥ 2`-vote
support for `⟨10, 42⟩` without self-verifying signatures. -/
theorem fin4_unauthenticated_read_fails_threshold :
    let resp : Fin 4 → TimestampedVal ℕ ℕ
      | 0 => ⟨0, 0⟩
      | 1 => ⟨10, 99⟩
      | 2 => ⟨10, 42⟩
      | 3 => ⟨10, 42⟩
    maskingCandidates 1 ({0, 1, 2} : Finset (Fin 4)) resp = ∅ ∧
      maskingRead 1 ({0, 1, 2} : Finset (Fin 4)) resp = none := by
  decide

/-! ### 3. Multi-slot `PBFT` normal-case, view-change `null` gap filling, and SMR execution -/

/-- Round-robin primary schedule on `Fin 4`. -/
def fin4Primary (v : ℕ) : Fin 4 :=
  ⟨v % 4, Nat.mod_lt v (by decide)⟩

/-- Concrete 9-step normal-case 3-phase trace on `Fin 4` (`f = 1`, `F = {3}`): all honest replicas
`{0, 1, 2}` locally commit `(0, 0, some 1)`. -/
def normalCaseTraceFin4 : List (PBFTAction (Fin 4) ℕ) :=
  let cert : PreparedCert (Fin 4) ℕ := ⟨0, 0, some 1, {1, 2}⟩
  [ .propose 0 0 (some 1)
  , .acceptPrePrepare 1 0 0 (some 1)
  , .acceptPrePrepare 2 0 0 (some 1)
  , .completePrepare 0 cert
  , .completePrepare 1 cert
  , .completePrepare 2 cert
  , .completeCommit 0 cert {0, 1, 2}
  , .completeCommit 1 cert {0, 1, 2}
  , .completeCommit 2 cert {0, 1, 2} ]

def normalCaseStateFin4 : PBFTState (Fin 4) ℕ :=
  normalCaseTraceFin4.foldl (pbftStep fin4Primary 1 ({3} : Finset (Fin 4)))
    (initPBFTState (Fin 4) ℕ)

theorem normalCaseStateFin4_all_honest_commit :
    CommittedLocal normalCaseStateFin4 0 0 0 (some 1) ∧
      CommittedLocal normalCaseStateFin4 1 0 0 (some 1) ∧
      CommittedLocal normalCaseStateFin4 2 0 0 (some 1) := by
  decide

/-- Certificate prepared in view `0` at slot `0` (`some 1`) over backups `{1, 3}`. -/
def certSlot0View0 : PreparedCert (Fin 4) ℕ :=
  ⟨0, 0, some 1, {1, 3}⟩

/-- Certificate prepared in view `0` at slot `2` (`some 2`) over backups `{2, 3}` (while slot `1`
was never proposed in view `0`). -/
def certSlot2View0 : PreparedCert (Fin 4) ℕ :=
  ⟨0, 2, some 2, {2, 3}⟩

/-- Adversarial multi-slot view-change execution on `Fin 4` (`f = 1`, Byzantine `F = {3}`), running
the `Fin 3` history-erasure attack against `n = 4 > 3 * f`:
1. View `0`: replica `0` (`primary 0`) commits slot `0` (`some 1`) via `{0, 1, 3}`, while replica
   `2` prepares slot `2` (`some 2`) via `{0, 2, 3}` (leaving slot `1` unprepared).
2. View change to view `1` (`fin4Primary 1 = 1`): committed replica `0` is slow, and Byzantine `3`
   equivocates at slot `0` and sends an empty `VIEW-CHANGE ⟨1, 3, ∅⟩` attempting to erase slot `0`;
   quorum `{1, 2, 3}` intersects `{0, 1, 3}` at honest `1`, so `computeOset` preserves committed
   slot `0` (`some 1`), fills the gap at slot `1` with `none` (`null` no-op), and carries prepared
   slot `2` (`some 2`). -/
def vc1View1 : ViewChangeMsg (Fin 4) ℕ := ⟨1, 1, {certSlot0View0}⟩
def vc2View1 : ViewChangeMsg (Fin 4) ℕ := ⟨1, 2, {certSlot2View0}⟩
def vc3ByzView1 : ViewChangeMsg (Fin 4) ℕ := ⟨1, 3, ∅⟩

def vsetView1 : Finset (ViewChangeMsg (Fin 4) ℕ) :=
  {vc1View1, vc2View1, vc3ByzView1}

def expectedOsetView1 : Finset (SlotProposal ℕ) :=
  {⟨0, some 1⟩, ⟨1, none⟩, ⟨2, some 2⟩}

theorem computeOset_vsetView1_eq :
    computeOset vsetView1 = some expectedOsetView1 := by
  decide

def multiSlotTraceFin4 : List (PBFTAction (Fin 4) ℕ) :=
  [ .propose 0 0 (some 1)
  , .acceptPrePrepare 1 0 0 (some 1)
  , .byzSend (.prepare 0 0 (some 1) 3)
  , .completePrepare 0 certSlot0View0
  , .completePrepare 1 certSlot0View0
  , .byzSend (.commit 0 0 (some 1) 3)
  , .completeCommit 0 certSlot0View0 {0, 1, 3}
  , .propose 0 2 (some 2)
  , .acceptPrePrepare 2 0 2 (some 2)
  , .byzSend (.prepare 0 2 (some 2) 3)
  , .completePrepare 2 certSlot2View0
  , .byzSend (.prepare 0 0 (some 9) 3)
  , .startViewChange 1 1
  , .startViewChange 2 1
  , .byzSend (.viewChange vc3ByzView1)
  , .formNewView 1 vsetView1
  , .enterNewView 2 1 vsetView1 expectedOsetView1 ]

def multiSlotEndStateFin4 : PBFTState (Fin 4) ℕ :=
  multiSlotTraceFin4.foldl (pbftStep fin4Primary 1 ({3} : Finset (Fin 4)))
    (initPBFTState (Fin 4) ℕ)

theorem multiSlotEndStateFin4_reachable :
    PBFTReachable fin4Primary 1 ({3} : Finset (Fin 4)) multiSlotEndStateFin4 :=
  PBFTReachable.init.foldl_steps multiSlotTraceFin4

/-- Committed command schedule across slots `0..2`: `some 1`, `none` (`null` no-op), `some 2`. -/
def expectedCmdsFin4 : ℕ → Option ℕ
  | 0 => some 1
  | 1 => none
  | 2 => some 2
  | _ => none

theorem multiSlotEndStateFin4_preserves_and_fills_gap :
    CommittedLocal multiSlotEndStateFin4 0 0 0 (some 1) ∧
      PBFTMsg.newView 1 vsetView1 expectedOsetView1 ∈ multiSlotEndStateFin4.network ∧
      (⟨1, 0, some 1⟩ : SlotEntry ℕ) ∈ (multiSlotEndStateFin4.replicas 2).accepted ∧
      (⟨1, 1, none⟩ : SlotEntry ℕ) ∈ (multiSlotEndStateFin4.replicas 2).accepted ∧
      (⟨1, 2, some 2⟩ : SlotEntry ℕ) ∈ (multiSlotEndStateFin4.replicas 2).accepted ∧
      executeSlotLog 0 (· + ·) expectedCmdsFin4 3 = 3 := by
  decide

/-- Instantiating `pbft_smr_state_agreement_idealAuth` on `multiSlotEndStateFin4`: any two honest
replicas executing any committed prefix `k` on any deterministic state machine `(S, smInit, smStep)`
produce the exact same post-state. -/
theorem multiSlotEndStateFin4_smr_agreement {S : Type*} (smInit : S) (smStep : S → ℕ → S)
    {i₁ i₂ : Fin 4} (hi₁ : i₁ ∉ ({3} : Finset (Fin 4))) (hi₂ : i₂ ∉ ({3} : Finset (Fin 4)))
    {views₁ views₂ : ℕ → ℕ} {cmds₁ cmds₂ : ℕ → Option ℕ} {k : ℕ}
    (h₁ : ∀ s < k, CommittedLocal multiSlotEndStateFin4 i₁ (views₁ s) s (cmds₁ s))
    (h₂ : ∀ s < k, CommittedLocal multiSlotEndStateFin4 i₂ (views₂ s) s (cmds₂ s)) :
    executeSlotLog smInit smStep cmds₁ k = executeSlotLog smInit smStep cmds₂ k :=
  pbft_smr_state_agreement_idealAuth (P := Fin 4) (f := 1) (F := {3})
    (by decide) (by decide) multiSlotEndStateFin4_reachable hi₁ hi₂ smInit smStep h₁ h₂

/-! ### 4. Non-minimal `3 * f < |P|` (`Fin 5, f = 1`, quorum size `4`) and `Fin 3` split-brain -/

def fin5Primary (v : ℕ) : Fin 5 :=
  ⟨v % 5, Nat.mod_lt v (by decide)⟩

/-- Verifying that `pbftQuorumSize (Fin 5) 1 = 4` (`|P| = 5 > 3 * 1`, strictly larger than
`3 * f + 1 = 4`) satisfies honest-only 3-phase normal-case reachability
(`∀ a ∈ acts, a.IsHonestNormalCase {4} 0 0`) and cross-view commit agreement. -/
theorem fin5_nonMinimal_quorum_liveness_and_safety :
    pbftQuorumSize (Fin 5) 1 = 4 ∧
      ∃ acts : List (PBFTAction (Fin 5) Bool),
        (∀ a ∈ acts, a.IsHonestNormalCase ({4} : Finset (Fin 5)) 0 0) ∧
        let st' := acts.foldl (pbftStep fin5Primary 1 ({4} : Finset (Fin 5)))
          (initPBFTState (Fin 5) Bool)
        PBFTReachable fin5Primary 1 ({4} : Finset (Fin 5)) st' ∧
        (∀ i : Fin 5, i ∉ ({4} : Finset (Fin 5)) → CommittedLocal st' i 0 0 (some true)) ∧
        ∀ v₂ val₂, CommittedLocal st' 0 v₂ 0 val₂ → val₂ = some true := by
  refine ⟨by decide, ?_⟩
  obtain ⟨acts, hhonest, hreach, hcom⟩ :=
    pbft_honest_primary_three_phase_liveness_idealAuth (P := Fin 5) (V := Bool)
      (primary := fin5Primary) (f := 1) (F := {4}) (by decide) (by decide) PBFTReachable.init
      (v := 0) (s := 0) (some true) (by decide)
      (fun _ _ => ⟨rfl, rfl⟩)
      (fun _ _ _ he => absurd he (Finset.notMem_empty _))
  refine ⟨acts, hhonest, hreach, hcom, fun v₂ val₂ hcom₂ => ?_⟩
  exact (pbft_commit_agreement_idealAuth (P := Fin 5) (f := 1) (F := {4})
    (by decide) (by decide) hreach
    (i₁ := 1) (i₂ := 0) (by decide) (by decide) (hcom 1 (by decide)) hcom₂).symm

/-- Schedule on `Fin 4` at `f = 0`, `F = {1, 2, 3}` (`F.card = 3 > f`) that reaches a commit at
sole honest replica `0` only by enlisting `byzSend` votes from `{1, 2, 3}`. -/
def byzAssistedCommitTraceFin4 : List (PBFTAction (Fin 4) Bool) :=
  let cert : PreparedCert (Fin 4) Bool := ⟨0, 0, some true, {1, 2, 3}⟩
  [ .propose 0 0 (some true)
  , .byzSend (.prepare 0 0 (some true) 1)
  , .byzSend (.prepare 0 0 (some true) 2)
  , .byzSend (.prepare 0 0 (some true) 3)
  , .completePrepare 0 cert
  , .byzSend (.commit 0 0 (some true) 1)
  , .byzSend (.commit 0 0 (some true) 2)
  , .byzSend (.commit 0 0 (some true) 3)
  , .completeCommit 0 cert {0, 1, 2, 3} ]

/-- Negative boundary witness for `IsHonestNormalCase` (`Fin 4`, `Bool`, `f = 0`, `F = {1, 2, 3}`):
without `F.card ≤ f`, a trace using `byzSend` commits `(0, 0, some true)` at honest replica `0`,
whereas **no** `byzSend`-free trace (and hence no `IsHonestNormalCase` trace) from
`initPBFTState (Fin 4) Bool` can ever commit at any replica. -/
theorem fin4_no_byzSendFree_commit_of_three_faults :
    let F : Finset (Fin 4) := {1, 2, 3}
    let stByz := byzAssistedCommitTraceFin4.foldl (pbftStep fin4Primary 0 F)
      (initPBFTState (Fin 4) Bool)
    PBFTReachable fin4Primary 0 F stByz ∧
      CommittedLocal stByz 0 0 0 (some true) ∧
      ∀ (primary : ℕ → Fin 4) (acts : List (PBFTAction (Fin 4) Bool)),
        (∀ a ∈ acts, ∀ m, a ≠ .byzSend m) →
        ∀ (i : Fin 4) (v s : ℕ) (val : Option Bool),
          ¬ CommittedLocal
            (acts.foldl (pbftStep primary 0 F) (initPBFTState (Fin 4) Bool)) i v s val := by
  refine ⟨PBFTReachable.init.foldl_steps byzAssistedCommitTraceFin4, by decide, ?_⟩
  intro primary acts hnoByz i v s val
  let F : Finset (Fin 4) := {1, 2, 3}
  have hrep {st : PBFTState (Fin 4) Bool} (hcom : ∀ j, (st.replicas j).committed = ∅)
      (k : Fin 4) (r : ReplicaState (Fin 4) Bool) (hr : r.committed = ∅) (j : Fin 4) :
      (Function.update st.replicas k r j).committed = ∅ := by
    rcases eq_or_ne j k with rfl | hjk
    · simpa only [Function.update_self] using hr
    · simpa only [Function.update_of_ne hjk] using hcom j
  have hfold : ∀ (l : List (PBFTAction (Fin 4) Bool)) (st : PBFTState (Fin 4) Bool),
      (∀ a ∈ l, ∀ m, a ≠ .byzSend m) →
      (∀ m ∈ st.network, m.signer primary ∉ F) →
      (∀ j, (st.replicas j).committed = ∅) →
      let st' := l.foldl (pbftStep primary 0 F) st
      (∀ m ∈ st'.network, m.signer primary ∉ F) ∧ (∀ j, (st'.replicas j).committed = ∅) := by
    intro l
    induction l with
    | nil =>
      intro st _ hnet hcom
      exact ⟨hnet, hcom⟩
    | cons a as ih =>
      intro st hl hnet hcom
      have hstep : let st' := pbftStep primary 0 F st a
          (∀ m ∈ st'.network, m.signer primary ∉ F) ∧ (∀ j, (st'.replicas j).committed = ∅) := by
        cases a with
        | completeCommit k c committers =>
          dsimp only [pbftStep]
          split_ifs with hg
          · have hsub : committers ⊆ ({0} : Finset (Fin 4)) := fun q hq =>
              (by decide : ∀ x : Fin 4, x ∉ F → x ∈ ({0} : Finset (Fin 4)))
                q (hnet _ (hg.2.2.2.2.2 q hq))
            have hle : committers.card ≤ 1 := (Finset.card_le_card hsub).trans (by decide)
            have hq : 4 ≤ 0 + committers.card := hg.2.2.2.2.1.2
            omega
          · exact ⟨hnet, hcom⟩
        | formNewView _ vset =>
          dsimp only [pbftStep]
          cases computeOset vset with
          | none => exact ⟨hnet, hcom⟩
          | some oset =>
            dsimp only []
            split_ifs with hg
            · refine ⟨fun m hm => (Finset.mem_insert.mp hm).elim (fun h => h ▸ hg.1) fun hm =>
                (Finset.mem_union.mp hm).elim (hnet m) fun hm => ?_, hrep hcom _ _ (hcom _)⟩
              obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm
              exact hg.1
            · exact ⟨hnet, hcom⟩
        | enterNewView _ _ _ _ =>
          dsimp only [pbftStep]
          split_ifs with hg
          · refine ⟨fun m hm => (Finset.mem_union.mp hm).elim (hnet m) fun hm => ?_,
              hrep hcom _ _ (hcom _)⟩
            obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hm
            exact hg.1
          · exact ⟨hnet, hcom⟩
        | byzSend m => exact absurd rfl (hl _ List.mem_cons_self m)
        | propose _ _ _ | acceptPrePrepare _ _ _ _ | completePrepare _ _ | startViewChange _ _ =>
          dsimp only [pbftStep]
          split_ifs with hg
          · exact ⟨fun m hm => (Finset.mem_insert.mp hm).elim (fun h => h ▸ hg.1) (hnet m),
              hrep hcom _ _ (hcom _)⟩
          · exact ⟨hnet, hcom⟩
      exact ih _ (fun b hb => hl b (.tail _ hb)) hstep.1 hstep.2
  have hempty : ((acts.foldl (pbftStep primary 0 F) (initPBFTState (Fin 4) Bool)).replicas
      i).committed = ∅ :=
    (hfold acts (initPBFTState (Fin 4) Bool) hnoByz
      (fun _ hm => absurd hm (Finset.notMem_empty _)) (fun _ => rfl)).2 i
  intro hmem
  change ⟨v, s, val⟩ ∈ ((acts.foldl (pbftStep primary 0 F)
    (initPBFTState (Fin 4) Bool)).replicas i).committed at hmem
  rw [hempty] at hmem
  exact Finset.notMem_empty _ hmem

/-- Exercising `exists_pbft_splitBrain_fin3` at `|P| = 3 * f` (`Fin 3, f = 1`): honest replicas
`0 ∉ {2}` and `1 ∉ {2}` reach conflicting SMR service states (`!false = true ≠ false = !true`)
after executing slot `0`. -/
theorem fin3_splitBrain_divergent_smr_states :
    ∃ (F : Finset (Fin 3)) (primary : ℕ → Fin 3) (st : PBFTState (Fin 3) Bool),
      F.card ≤ 1 ∧ (0 : Fin 3) ∉ F ∧ (1 : Fin 3) ∉ F ∧
      PBFTReachable primary 1 F st ∧
      CommittedLocal st 0 0 0 (some false) ∧
      CommittedLocal st 1 1 0 (some true) ∧
      executeSlotLog false (fun _ b => !b) (fun _ => some false) 1 ≠
        executeSlotLog false (fun _ b => !b) (fun _ => some true) 1 := by
  obtain ⟨hcard, h0, h1, primary, st, hreach, hc0, hc1⟩ := exists_pbft_splitBrain_fin3
  exact ⟨{2}, primary, st, hcard, h0, h1, hreach, hc0, hc1, by decide⟩

/-! ### 5. Quorum-truncation and zero-Byzantine split-brain regression witnesses -/

/-- Positive quorum witness on `Fin 4, f = 1`: `{0, 1, 2}` satisfies `IsPBFTQuorum 1`, agrees with
`pbftQuorumSize (Fin 4) 1 = 3`, and is nonempty. -/
theorem fin4_valid_pbftQuorum_positive :
    let Q : Finset (Fin 4) := {0, 1, 2}
    IsPBFTQuorum 1 Q ∧ pbftQuorumSize (Fin 4) 1 = 3 ∧
      pbftQuorumSize (Fin 4) 1 ≤ Q.card ∧ Q.Nonempty := by
  have hq : IsPBFTQuorum 1 ({0, 1, 2} : Finset (Fin 4)) := by decide
  exact ⟨hq, by decide,
    (isPBFTQuorum_iff_pbftQuorumSize_le (P := Fin 4) (f := 1) (by decide)).mp hq,
    hq.nonempty⟩

/-- Negative regression witness (`Fin 4, f = 4, F = ∅`): `pbftQuorumSize (Fin 4) 4 = 5` never
truncates to `0`, empty backup prepare sets and empty `NEW-VIEW` sets are rejected, and the
`7`-step zero-Byzantine split-brain trace produces no local commits. -/
theorem fin4_f4_zero_byzantine_splitBrain_rejected :
    let certTrue : PreparedCert (Fin 4) Bool := ⟨0, 0, some true, ∅⟩
    let certFalse : PreparedCert (Fin 4) Bool := ⟨1, 0, some false, ∅⟩
    let trace : List (PBFTAction (Fin 4) Bool) :=
      [ .propose 0 0 (some true)
      , .completePrepare 0 certTrue
      , .completeCommit 0 certTrue ∅
      , .formNewView 1 ∅
      , .propose 1 0 (some false)
      , .completePrepare 1 certFalse
      , .completeCommit 1 certFalse ∅ ]
    let st := trace.foldl (pbftStep fin4Primary 4 ∅) (initPBFTState (Fin 4) Bool)
    pbftQuorumSize (Fin 4) 4 = 5 ∧
      ¬ IsPBFTQuorum 4 (∅ : Finset (Fin 4)) ∧
      ¬ certTrue.ValidIn fin4Primary 4 st.network ∧
      ¬ NewViewValidIn fin4Primary 4 st.network 1 ∅ ∅ ∧
      ¬ CommittedLocal st 0 0 0 (some true) ∧
      ¬ CommittedLocal st 1 1 0 (some false) := by
  decide

/-- Negative regression witnesses on `Fin 4` for non-intersecting fault parameters (`f = 2, 3`)
together with unconditional zero-Byzantine (`F = ∅`) commit agreement across all `f : ℕ`. -/
theorem fin4_nonIntersecting_quorums_rejected_and_zeroByz_safe :
    ¬ IsPBFTQuorum 3 ({0} : Finset (Fin 4)) ∧
      ¬ IsPBFTQuorum 2 ({0, 2} : Finset (Fin 4)) ∧
      ∀ (f : ℕ) (primary : ℕ → Fin 4) (st : PBFTState (Fin 4) Bool)
        (i₁ i₂ : Fin 4) (v₁ v₂ s : ℕ) (val₁ val₂ : Option Bool),
        PBFTReachable primary f ∅ st →
        CommittedLocal st i₁ v₁ s val₁ →
        CommittedLocal st i₂ v₂ s val₂ →
        val₁ = val₂ :=
  ⟨by decide, by decide, fun _ _ _ _ _ _ _ _ _ _ hst h₁ h₂ =>
    pbft_commit_agreement_zero_byzantine hst h₁ h₂⟩

end CslibFrontierTests.Distributed.ByzantineQuorum
