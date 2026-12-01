/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.AnonymousToken.DraftROBridge
public import CslibFrontier.Crypto.Protocols.AnonymousToken.ACTMQ
import CslibFrontier.Crypto.Game.Order

/-!
# Composed unextracted-ROM VOLE-ACT-MQ credit conservation

Composes the straight-line `leaf_hash::shake` VOLEitH extraction reduction for the draft-style
anonymous-token issuer (`DraftROBridge.romUnextractedDraftConservationExperiment`) with the
`(V4)`-range-bounded structured one-more claw-freeness and `G`-collision reduction for
VOLE-ACT-MQ (`ACTMQ.actMQConservation_succProbability_le`) via `IssuerBridge.bridgeAdversary`.

Because `acceptDraftIssue` and `acceptDraftSpendPre` (together with `acceptedSpendRefund`) already
enforce `ACTMQ.requestInRange bound` on every forwarded issuance or spend request, `bridgeAdversary`
is invariant under `ACTMQ.rangeBoundedAdversary bound` (`rangeBoundedAdversary_bridgeAdversary_eq`).
Composing `DraftROBridge.unextractedDraftConservationExperiment_succProbability_le_extracted`,
`IssuerBridge.eval_extractedDraftConservationExperiment_eq`, and
`ACTMQ.actMQConservation_succProbability_le` transfers any overspending attack in the unextracted
classical-ROM draft game to `ACTMQ.clawExperiment`, `ACTMQ.gCollisionExperiment`,
`ACTMQ.invalidReplyExperiment` (vanishing under `Signature.Scheme.Correct`), and `voleithKSBound`.

## Scope and model boundaries

* **Single-repetition flat `2^d`-leaf VOLEitH model**: inherited from `VOLE.ROExtractor` and
  `DraftROBridge`, soundness (`VOLEITHSoundnessError`) applies to a single repetition over a flat
  `2^d`-leaf commitment rather than `τ`-fold parallel repetitions.
* **Encoding-conditional (`hSound`) and `Set.InjOn`-conditional (`hembed`)**: all bounds take an
  arbitrary verification check `checkRel` satisfying `VOLEITHSoundnessError` for
  `romDraftConservationRel` (`hSound`) and a finite-domain injective embedding
  `Set.InjOn (actEmbed encodeState refundEmbed) {note | NoteInRange bound note}` (`hembed`).
  Constructing a concrete QuickSilver/VOLE-ACT arithmetic circuit and proving `hSound` or `hembed`
  for a deployed parameter set are external to this module.
* **Concrete query-bounded ROM reductions (#7068)**: all inequalities relate explicit finite
  `ProbComp`/`ProbOracleComp` games with query budgets (`m_proof` verified `.issue`/`.spend`
  requests or total `DraftQuery` count `m_all`, `Q_leaf`, `Q_FS`), without QROM reductions or
  PPT/`TimeM` runtime certificates on `bridgeAdversary`, `extractedDraftAdversaryOfROM`,
  `clawReduction`, or `gCollisionReduction`.
* **VOLE-ACT-MQ instantiation only**: this module instantiates the unextracted-ROM draft issuer
  conservation bound with the structured `ACTMQ` (`UOV.structuredTarget`) reduction from `ACTMQ`;
  it does not assume or depend on hash-and-sign `UOV` composition.

## Main results

* `requestInRange_of_acceptDraftIssue`, `requestInRange_of_acceptDraftSpendPre`: every request
  forwarded by `acceptDraftIssue` or `acceptDraftSpendPre` satisfies `ACTMQ.requestInRange bound`.
* `rangeBoundedAdversary_bridgeAdversary_eq`: `ACTMQ.rangeBoundedAdversary bound` is a no-op on
  `IssuerBridge.bridgeAdversary`.
* `eval_extractedDraftConservationExperiment_eq_actMQ`: exact law equality between
  `IssuerBridge.extractedDraftConservationExperiment` and `ACTMQ.actMQConservationExperiment` on
  `IssuerBridge.bridgeAdversary`.
* `unextractedDraftACTMQConservation_verifyQueryBound`,
  `unextractedDraftACTMQConservation_queryBound`: composed `ACTMQ.clawReduction` query bounds
  preserving sharp verification count `m_proof` and total `DraftQuery` count `m_all`.
* `unextractedDraftACTMQConservation_succProbability_le`,
  `unextractedDraftACTMQConservation_succProbability_le_of_correct`: composed unextracted-ROM
  VOLE-ACT-MQ credit-conservation bounds via `bridgeAdversary`.

## References

* [*VOLE-ACT*][VOLEACT2026], Protocol Specification (`#issuance`, `#spending`), Instantiations /
  VOLE-ACT-MQ (`#mq-commitment`), and Proof status (`#proof-status`).
* [Baum et al., *PoMFRIT*, USENIX prepublication, Definition 3.1][PoMFRIT2026].
* [C. Baum et al., *Publicly Verifiable Zero-Knowledge and Post-Quantum Signatures from
  VOLE-in-the-Head* (full version, ePrint 2023/996)][BaumBMRS2023Eprint], Section 4.
-/

public section

namespace Cslib.Crypto.AnonymousToken

open Cslib Cslib.Probability Cslib.OracleComp Cslib.Crypto.Protocols.VOLE
open ACTMQ IssuerBridge
open scoped ENNReal NNReal

section

variable {PolicyState Nullifier Context Opening Commitment PK SK Sig Target Seed IV PreMsg Chal
  IssueHint Message Tail : Type}

/-- Every `Conservation.Request` emitted by `acceptDraftIssue` satisfies `ACTMQ.requestInRange`.
Note `1 ≤ agreed.amount ∧ agreed.amount < bound` ensures `0 < bound` automatically. -/
theorem requestInRange_of_acceptDraftIssue [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment) (bound : ℕ)
    (req : DraftIssueRequest Nullifier Opening Commitment)
    (st : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    {creq : Conservation.Request Nullifier Context Opening Commitment Sig}
    (h : acceptDraftIssue com bound req st = some creq) :
    ACTMQ.requestInRange bound creq = true := by
  simp only [acceptDraftIssue] at h
  cases hpen : st.pending[req.ticket]? with
  | none => simp [hpen] at h
  | some agreed =>
      simp only [hpen] at h
      split_ifs at h with hcond
      obtain rfl := Option.some.inj h
      simp only [ACTMQ.requestInRange, decide_eq_true_eq]
      omega

/-- Every `Conservation.Request.spend` emitted by `acceptDraftSpendPre` with `refund < bound`
satisfies `ACTMQ.requestInRange`. -/
theorem requestInRange_of_acceptDraftSpendPre
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig) (bound : ℕ) (pk : PK)
    (st : IssuerState Nullifier Context Opening Commitment Sig PolicyState)
    (req : DraftSpendRequest Nullifier Context Opening Commitment Sig) (refund : ℕ)
    (hpre : acceptDraftSpendPre com tag S bound pk st req = true) (href : refund < bound) :
    ACTMQ.requestInRange bound (.spend (req.toSpendRequest refund)) = true := by
  have hwin := (Bool.and_eq_true_iff.mp hpre).1
  simp only [DraftSpendRequest.withinRange, decide_eq_true_eq] at hwin
  simp only [ACTMQ.requestInRange, DraftSpendRequest.toSpendRequest]
  exact decide_eq_true (by omega)

/-- Enforcing `ACTMQ.requestInRange bound` on `IssuerBridge.bridgeAdversary` is an exact no-op
because `acceptDraftIssue` and `acceptDraftSpendPre` + `acceptedSpendRefund` already enforce all
`< bound` range checks before forwarding a request. -/
theorem rangeBoundedAdversary_bridgeAdversary_eq
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (A : DraftAdversary Nullifier Context Opening Commitment PK Sig IssueHint) :
    ACTMQ.rangeBoundedAdversary bound (bridgeAdversary com tag S policy bound A) =
      bridgeAdversary com tag S policy bound A := by
  funext pk
  exact simulate_bridgeAdversary_eq_of_forall com tag S policy bound A pk
    (ACTMQ.requestInRange bound)
    (fun req st _ hacc => requestInRange_of_acceptDraftIssue com bound req st hacc)
    (fun req st refund hpre href =>
      requestInRange_of_acceptDraftSpendPre com tag S bound pk st req refund hpre href)

/-- Exact zero-loss law equality between `IssuerBridge.extractedDraftConservationExperiment` and
`ACTMQ.actMQConservationExperiment` on `bridgeAdversary`. -/
theorem eval_extractedDraftConservationExperiment_eq_actMQ
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Commitment]
    (com : Nullifier → Context → ℕ → Opening → Commitment)
    (tag : Commitment → ℕ → Target)
    (S : Signature.Scheme PK SK Target Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier Commitment IssueHint)
    (bound : ℕ)
    (A : DraftAdversary Nullifier Context Opening Commitment PK Sig IssueHint) :
    ProbComp.eval (extractedDraftConservationExperiment com tag S policy bound A) =
      ProbComp.eval
        (ACTMQ.actMQConservationExperiment bound com tag S
          (bridgeAdversary com tag S policy bound A)) := by
  rw [eval_extractedDraftConservationExperiment_eq com tag S policy bound A]
  simp only [ACTMQ.actMQConservationExperiment, rangeBoundedAdversary_bridgeAdversary_eq]

private theorem unextractedDraftACTMQConservation_queryBound_of_bridge
    {d sdLen comLen rowLen : ℕ}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Message] [DecidableEq Tail]
    [AddCommGroup Message]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context (Message × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (F : Opening → Message) (G : Opening → Tail)
    (encodeState : Nullifier → Context → ℕ → Message) (refundEmbed : ℕ → Message)
    (S : Signature.Scheme PK SK (Message × Tail) Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier (Message × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context (Message × Tail) →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context (Message × Tail)
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    (pk : PK) {q : ℕ}
    (hBridge : (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S policy
      bound (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)
      pk).IsQueryBounded q) :
    (ACTMQ.clawReduction S (UOV.structuredTarget F G) (ACTMQ.actEmbed encodeState refundEmbed)
      (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
        (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S policy bound
          (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)))
      pk).IsQueryBounded q := by
  have hred := ACTMQ.actMQClawReduction_queryBound bound F G encodeState refundEmbed S
    (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S policy bound
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))
    pk hBridge
  rwa [rangeBoundedAdversary_bridgeAdversary_eq] at hred

/-- Sharp verification-query budget preservation for the composed `ACTMQ.clawReduction`
adversary: `m_proof` proof-carrying `.issue`/`.spend` calls (ignoring `.agreeIssue` and RO
queries) map to at most `m_proof` signing claims in `clawExperiment`. -/
theorem unextractedDraftACTMQConservation_verifyQueryBound {d sdLen comLen rowLen : ℕ}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Message] [DecidableEq Tail]
    [AddCommGroup Message]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context (Message × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (F : Opening → Message) (G : Opening → Tail)
    (encodeState : Nullifier → Context → ℕ → Message) (refundEmbed : ℕ → Message)
    (S : Signature.Scheme PK SK (Message × Tail) Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier (Message × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context (Message × Tail) →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context (Message × Tail)
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (pk : PK) :
    (ACTMQ.clawReduction S (UOV.structuredTarget F G) (ACTMQ.actEmbed encodeState refundEmbed)
      (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
        (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S policy bound
          (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)))
      pk).IsQueryBounded m_proof :=
  unextractedDraftACTMQConservation_queryBound_of_bridge expand decWit chalToIdx F G encodeState
    refundEmbed S policy checkRel bound A pk
    (bridgeAdversary_verifyCostBounded (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed)
      S policy bound _ pk
      (extractedDraftAdversaryOfROM_verifyCostBounded expand decWit chalToIdx checkRel bound A hm
        pk))

/-- Total `DraftQuery` budget preservation (`m_all`, including `.agreeIssue`) for the composed
`ACTMQ.clawReduction` adversary. -/
theorem unextractedDraftACTMQConservation_queryBound {d sdLen comLen rowLen : ℕ}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Message] [DecidableEq Tail]
    [AddCommGroup Message]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context (Message × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (F : Opening → Message) (G : Opening → Tail)
    (encodeState : Nullifier → Context → ℕ → Message) (refundEmbed : ℕ → Message)
    (S : Signature.Scheme PK SK (Message × Tail) Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier (Message × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context (Message × Tail) →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (bound : ℕ)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context (Message × Tail)
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_all : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftAllQueryCost (fun _ => 0))) (A pk) m_all)
    (pk : PK) :
    (ACTMQ.clawReduction S (UOV.structuredTarget F G) (ACTMQ.actEmbed encodeState refundEmbed)
      (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
        (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S policy bound
          (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)))
      pk).IsQueryBounded m_all :=
  unextractedDraftACTMQConservation_queryBound_of_bridge expand decWit chalToIdx F G encodeState
    refundEmbed S policy checkRel bound A pk
    (bridgeAdversary_queryBound (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed)
      S policy bound _ pk
      (extractedDraftAdversaryOfROM_isQueryBounded expand decWit chalToIdx checkRel bound A hm pk))

/-- Composed unextracted classical-ROM VOLE-ACT-MQ credit conservation bound (original to this
library): transfers overspending in `romUnextractedDraftConservationExperiment` over `actCom` and
`actTag` to `ACTMQ.clawExperiment`, `ACTMQ.gCollisionExperiment`, `ACTMQ.invalidReplyExperiment`,
and `voleithKSBound`, via `bridgeAdversary` and `extractedDraftAdversaryOfROM`, conditional on a
sound verification predicate `hSound` (`VOLEITHSoundnessError`) and range-restricted injectivity
`hembed`. -/
theorem unextractedDraftACTMQConservation_succProbability_le {d sdLen comLen rowLen bound : ℕ}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Message] [DecidableEq Tail]
    [DecidableEq Opening] [AddCommGroup Message]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context (Message × Tail)) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context (Message × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (F : Opening → Message) (G : Opening → Tail)
    (encodeState : Nullifier → Context → ℕ → Message) (refundEmbed : ℕ → Message)
    (hembed : Set.InjOn (ACTMQ.actEmbed encodeState refundEmbed)
      {note : Credit.Note Nullifier Context | ACTMQ.NoteInRange bound note})
    (S : Signature.Scheme PK SK (Message × Tail) Sig)
    (policy : IssuerPolicy PolicyState Context Nullifier (Message × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context (Message × Tail) →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S bound)
      checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context (Message × Tail)
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    Experiment.succProbability
        (romUnextractedDraftConservationExperiment expand chalToIdx (ACTMQ.actTag refundEmbed)
          checkRel S policy bound A) ≤
      Experiment.succProbability
          (ACTMQ.clawExperiment S (UOV.structuredTarget F G)
            (ACTMQ.clawReduction S (UOV.structuredTarget F G)
              (ACTMQ.actEmbed encodeState refundEmbed)
              (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                  policy bound
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))))) +
        Experiment.succProbability
          (ACTMQ.gCollisionExperiment G
            (ACTMQ.gCollisionReduction S
              (Credit.target (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed))
              (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                  policy bound
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))))) +
        Experiment.succProbability
          (ACTMQ.invalidReplyExperiment S
            (Credit.target (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed))
            (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
              (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                policy bound
                (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)))) +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel := by
  refine (unextractedDraftConservationExperiment_succProbability_le_extracted expand decWit
    chalToIdx (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S policy checkRel hSound A
    hm hleaf hfs).trans ?_
  have heq :
      Experiment.succProbability
          (extractedDraftConservationExperiment (ACTMQ.actCom F G encodeState)
            (ACTMQ.actTag refundEmbed) S policy bound
            (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A)) =
        Experiment.succProbability
          (ACTMQ.actMQConservationExperiment bound (ACTMQ.actCom F G encodeState)
            (ACTMQ.actTag refundEmbed) S
            (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
              policy bound
              (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))) := by
    simp only [Game.succProbability, Experiment.succProbability,
      eval_extractedDraftConservationExperiment_eq_actMQ]
  rw [heq]
  have hact := ACTMQ.actMQConservation_succProbability_le bound F G encodeState refundEmbed hembed S
    (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S policy bound
      (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))
  simp only [rangeBoundedAdversary_bridgeAdversary_eq] at hact
  exact add_le_add_left hact _

/-- Specialization of `unextractedDraftACTMQConservation_succProbability_le` when `S.Correct`
holds, eliminating `ACTMQ.invalidReplyExperiment`. -/
theorem unextractedDraftACTMQConservation_succProbability_le_of_correct
    {d sdLen comLen rowLen bound : ℕ}
    [DecidableEq Nullifier] [DecidableEq Context] [DecidableEq Message] [DecidableEq Tail]
    [DecidableEq Opening] [AddCommGroup Message]
    [Inhabited Nullifier] [Inhabited Context] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery d Seed IV)] [LawfulBEq (LeafQuery d Seed IV)]
    [BEq (FSQuery d comLen rowLen (ROMDraftStmt PK Nullifier Context (Message × Tail)) IV PreMsg)]
    [LawfulBEq (FSQuery d comLen rowLen
      (ROMDraftStmt PK Nullifier Context (Message × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness Nullifier Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ d))
    (F : Opening → Message) (G : Opening → Tail)
    (encodeState : Nullifier → Context → ℕ → Message) (refundEmbed : ℕ → Message)
    (hembed : Set.InjOn (ACTMQ.actEmbed encodeState refundEmbed)
      {note : Credit.Note Nullifier Context | ACTMQ.NoteInRange bound note})
    (S : Signature.Scheme PK SK (Message × Tail) Sig) (hS : S.Correct)
    (policy : IssuerPolicy PolicyState Context Nullifier (Message × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK Nullifier Context (Message × Tail) →
      (Fin d → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S bound)
      checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec Nullifier Context (Message × Tail)
      d sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint) Context)
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    Experiment.succProbability
        (romUnextractedDraftConservationExperiment expand chalToIdx (ACTMQ.actTag refundEmbed)
          checkRel S policy bound A) ≤
      Experiment.succProbability
          (ACTMQ.clawExperiment S (UOV.structuredTarget F G)
            (ACTMQ.clawReduction S (UOV.structuredTarget F G)
              (ACTMQ.actEmbed encodeState refundEmbed)
              (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                  policy bound
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))))) +
        Experiment.succProbability
          (ACTMQ.gCollisionExperiment G
            (ACTMQ.gCollisionReduction S
              (Credit.target (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed))
              (Conservation.noteForger (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                (bridgeAdversary (ACTMQ.actCom F G encodeState) (ACTMQ.actTag refundEmbed) S
                  policy bound
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel bound A))))) +
        voleithKSBound d comLen (Q_leaf + m_proof * (2 ^ d - 1)) (Q_FS + m_proof) ε_rel := by
  have hmain := unextractedDraftACTMQConservation_succProbability_le expand decWit chalToIdx F G
    encodeState refundEmbed hembed S policy checkRel hSound A hm hleaf hfs
  rwa [ACTMQ.invalidReplyExperiment_eq_zero_of_correct hS, add_zero] at hmain

end

end Cslib.Crypto.AnonymousToken
