/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module

import CslibFrontier.Crypto.Protocols.AnonymousToken.ComposedVOLEACT
import CslibFrontier.Crypto.Protocols.FAEST.Conversion
import CslibFrontier.Languages.Probabilistic.QueryCount.Sum
import CslibFrontier.Probability.PMF.Support
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum

/-!
# Clients and non-vacuity regressions for composed unextracted-ROM VOLE-ACT-MQ conservation

Exercises `Cslib.Crypto.AnonymousToken` (`ComposedVOLEACT`, `DraftROBridge`, `ACTMQ`,
`IssuerBridge`) through ordinary `module` imports:
* finite-field `Fin 4 → ZMod 257` instantiation under `NoteInRange 256`, instantiating
  `eval_extractedDraftConservationExperiment_eq_actMQ`,
  `unextractedDraftACTMQConservation_verifyQueryBound`,
  `unextractedDraftACTMQConservation_queryBound`,
  `unextractedDraftACTMQConservation_succProbability_le`, and
  `unextractedDraftACTMQConservation_succProbability_le_of_correct`;
* non-rejecting `draftMacCheckRel` soundness (`VOLEITHSoundnessError` at `1 / 2 ^ d`) for
  `romDraftConservationRel`, driving
  `unextractedDraftACTMQConservation_succProbability_le_of_correct` and
  `unextractedDraftConservationExperiment_succProbability_le_prod_mk` (with a concrete
  `Crypto.Commitment.Scheme` and `hverify` discharged) alongside `< 1` `voleithKSBound` checks;
* positive honest stateful run (`.agreeIssue 1 10` → `.issue` → `.spend` with change credit `6`,
  satisfying `10 + 0 = 6 + 4`, and policy refund `1` in the tag, `succProbability = 0`), positive
  game-winnability witness (under a trivially true `checkRel`, `succProbability = 1`), and `(V4)`
  boundary rejections at `bound = 16` (`T = 16` in `.issue` and `debit = 16` in `.spend`, returning
  `none` and leaving `acceptedQueries` unchanged).
-/

-- This regression module checks ordinary imports and exports no test fixtures.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenComposedVOLEACT

open Cslib Cslib.Crypto Cslib.Crypto.AnonymousToken Cslib.Crypto.AnonymousToken.ACTMQ
open Cslib.Crypto.AnonymousToken.IssuerBridge Cslib.Crypto.Protocols.VOLE
open Cslib.Probability Cslib.OracleComp
open scoped ENNReal NNReal

/-! ### 1. Disjoint-slot `Fin 4 → ZMod 257` composed instantiation and query bounds -/

private def isRefundFin4 (i : Fin 4) : Bool := decide (i = 3)

private def encodeStateZMod (nf ctx : ZMod 257) (t : ℕ) : Fin 4 → ZMod 257 :=
  ![nf, ctx, (t : ZMod 257), 0]

private def refundEmbedZMod (x : ℕ) : Fin 4 → ZMod 257 :=
  ![0, 0, 0, (x : ZMod 257)]

private theorem zmod257_natCast_inj {a b : ℕ} (ha : a < 256) (hb : b < 256)
    (heq : (a : ZMod 257) = (b : ZMod 257)) : a = b := by
  have hval := congrArg ZMod.val heq
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega)] at hval
  exact hval

private theorem actEmbed_fin4_zmod257_injOn :
    Set.InjOn (actEmbed encodeStateZMod refundEmbedZMod)
      {note : Credit.Note (ZMod 257) (ZMod 257) | NoteInRange 256 note} := by
  refine actEmbed_injOn_of_disjoint 256 isRefundFin4 encodeStateZMod refundEmbedZMod ?_ ?_ ?_ ?_
  · intro nf ctx t i hi
    simp only [isRefundFin4, decide_eq_true_eq] at hi
    subst hi
    rfl
  · intro x i hi
    simp only [isRefundFin4, decide_eq_false_iff_not] at hi
    rcases i with ⟨i, _⟩
    match i with
    | 0 | 1 | 2 => rfl
    | 3 => exact absurd rfl hi
  · intro nf₁ nf₂ ctx₁ ctx₂ t₁ t₂ ht₁ ht₂ h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [encodeStateZMod, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at h0 h1 h2
    exact ⟨h0, h1, zmod257_natCast_inj ht₁ ht₂ h2⟩
  · intro x₁ hx₁ x₂ hx₂ h
    have h3 := congrFun h 3
    simp only [refundEmbedZMod, Matrix.cons_val] at h3
    exact zmod257_natCast_inj hx₁ hx₂ h3

-- Direct `eval_extractedDraftConservationExperiment_eq_actMQ` simulation check over `ZMod 257`.
example {Opening PK SK Sig PolicyState IssueHint Tail : Type} [DecidableEq Tail]
    (F : Opening → Fin 4 → ZMod 257) (G : Opening → Tail)
    (S : Signature.Scheme PK SK ((Fin 4 → ZMod 257) × Tail) Sig)
    (policy : IssuerPolicy PolicyState (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail) IssueHint)
    (bound : ℕ)
    (A : DraftAdversary (ZMod 257) (ZMod 257) Opening ((Fin 4 → ZMod 257) × Tail) PK Sig
      IssueHint) :
    ProbComp.eval
        (extractedDraftConservationExperiment (actCom F G encodeStateZMod)
          (actTag refundEmbedZMod) S policy bound A) =
      ProbComp.eval
        (ACTMQ.actMQConservationExperiment bound (actCom F G encodeStateZMod)
          (actTag refundEmbedZMod) S
          (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy bound
            A)) :=
  eval_extractedDraftConservationExperiment_eq_actMQ (actCom F G encodeStateZMod)
    (actTag refundEmbedZMod) S policy bound A

-- General (non-`Correct`) composed bound with explicit `invalidReplyExperiment` term.
example {sdLen comLen rowLen : ℕ} {Opening PK SK Sig Seed IV PreMsg Chal PolicyState
    IssueHint Tail : Type}
    [DecidableEq Tail] [DecidableEq Opening] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery 3 Seed IV)] [LawfulBEq (LeafQuery 3 Seed IV)]
    [BEq (FSQuery 3 comLen rowLen
      (ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail)) IV PreMsg)]
    [LawfulBEq (FSQuery 3 comLen rowLen
      (ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness (ZMod 257) Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ 3))
    (F : Opening → Fin 4 → ZMod 257) (G : Opening → Tail)
    (S : Signature.Scheme PK SK ((Fin 4 → ZMod 257) × Tail) Sig)
    (policy : IssuerPolicy PolicyState (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail) →
      (Fin 3 → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S 256)
      checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec (ZMod 257) (ZMod 257)
      ((Fin 4 → ZMod 257) × Tail) 3 sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint)
      (ZMod 257))
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    Experiment.succProbability
        (romUnextractedDraftConservationExperiment expand chalToIdx (actTag refundEmbedZMod)
          checkRel S policy 256 A) ≤
      Experiment.succProbability
          (clawExperiment S (UOV.structuredTarget F G)
            (clawReduction S (UOV.structuredTarget F G) (actEmbed encodeStateZMod refundEmbedZMod)
              (Conservation.noteForger (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S
                (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy 256
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel 256 A))))) +
        Experiment.succProbability
          (gCollisionExperiment G
            (gCollisionReduction S
              (Credit.target (actCom F G encodeStateZMod) (actTag refundEmbedZMod))
              (Conservation.noteForger (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S
                (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy 256
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel 256 A))))) +
        Experiment.succProbability
          (invalidReplyExperiment S
            (Credit.target (actCom F G encodeStateZMod) (actTag refundEmbedZMod))
            (Conservation.noteForger (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S
              (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy 256
                (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel 256 A)))) +
        voleithKSBound 3 comLen (Q_leaf + m_proof * (2 ^ 3 - 1)) (Q_FS + m_proof) ε_rel :=
  unextractedDraftACTMQConservation_succProbability_le expand decWit chalToIdx F G
    encodeStateZMod refundEmbedZMod actEmbed_fin4_zmod257_injOn S policy checkRel hSound A hm
    hleaf hfs

-- `S.Correct` composed unextracted-ROM VOLE-ACT-MQ credit conservation over `Fin 4 → ZMod 257`.
example {sdLen comLen rowLen : ℕ} {Opening PK SK Sig Seed IV PreMsg Chal PolicyState
    IssueHint Tail : Type}
    [DecidableEq Tail] [DecidableEq Opening] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery 3 Seed IV)] [LawfulBEq (LeafQuery 3 Seed IV)]
    [BEq (FSQuery 3 comLen rowLen
      (ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail)) IV PreMsg)]
    [LawfulBEq (FSQuery 3 comLen rowLen
      (ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness (ZMod 257) Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ 3))
    (F : Opening → Fin 4 → ZMod 257) (G : Opening → Tail)
    (S : Signature.Scheme PK SK ((Fin 4 → ZMod 257) × Tail) Sig) (hS : S.Correct)
    (policy : IssuerPolicy PolicyState (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail) →
      (Fin 3 → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    {ε_rel : ℝ≥0}
    (hSound : VOLEITHSoundnessError decWit chalToIdx
      (romDraftConservationRel (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S 256)
      checkRel ε_rel)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec (ZMod 257) (ZMod 257)
      ((Fin 4 → ZMod 257) × Tail) 3 sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint)
      (ZMod 257))
    {m_proof Q_leaf Q_FS : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hleaf : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithLeafCost)) (A pk) Q_leaf)
    (hfs : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim (fun _ => 0) voleithFSCost)) (A pk) Q_FS) :
    Experiment.succProbability
        (romUnextractedDraftConservationExperiment expand chalToIdx (actTag refundEmbedZMod)
          checkRel S policy 256 A) ≤
      Experiment.succProbability
          (clawExperiment S (UOV.structuredTarget F G)
            (clawReduction S (UOV.structuredTarget F G) (actEmbed encodeStateZMod refundEmbedZMod)
              (Conservation.noteForger (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S
                (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy 256
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel 256 A))))) +
        Experiment.succProbability
          (gCollisionExperiment G
            (gCollisionReduction S
              (Credit.target (actCom F G encodeStateZMod) (actTag refundEmbedZMod))
              (Conservation.noteForger (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S
                (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy 256
                  (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel 256 A))))) +
        voleithKSBound 3 comLen (Q_leaf + m_proof * (2 ^ 3 - 1)) (Q_FS + m_proof) ε_rel :=
  unextractedDraftACTMQConservation_succProbability_le_of_correct expand decWit chalToIdx F G
    encodeStateZMod refundEmbedZMod actEmbed_fin4_zmod257_injOn S hS policy checkRel hSound A hm
    hleaf hfs

-- Composed sharp verification-query budget (`m_proof`) and total `DraftQuery` budget (`m_all`).
example {sdLen comLen rowLen : ℕ} {Opening PK SK Sig Seed IV PreMsg Chal PolicyState
    IssueHint Tail : Type}
    [DecidableEq Tail] [Inhabited Opening] [Inhabited Sig]
    [BEq (LeafQuery 3 Seed IV)]
    [BEq (FSQuery 3 comLen rowLen
      (ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail)) IV PreMsg)]
    [DecidableEq IV] [Fintype Chal] [Nonempty Chal]
    (expand : BitString sdLen → BitString rowLen)
    (decWit : BitString rowLen → ROMConservationWitness (ZMod 257) Opening Sig)
    (chalToIdx : Chal → Fin (2 ^ 3))
    (F : Opening → Fin 4 → ZMod 257) (G : Opening → Tail)
    (S : Signature.Scheme PK SK ((Fin 4 → ZMod 257) × Tail) Sig)
    (policy : IssuerPolicy PolicyState (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail) IssueHint)
    (checkRel : ROMDraftStmt PK (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Tail) →
      (Fin 3 → BitString rowLen) → BitString rowLen → PreMsg → Chal → Bool)
    (A : PK → ProbOracleComp (ROMDraftConservationSpec (ZMod 257) (ZMod 257)
      ((Fin 4 → ZMod 257) × Tail) 3 sdLen comLen rowLen PK Seed IV PreMsg Chal Sig IssueHint)
      (ZMod 257))
    {m_proof m_all : ℕ}
    (hm : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftVerifyCost (fun _ => 0))) (A pk) m_proof)
    (hall : ∀ pk, IsCostBounded (Sum.elim (fun _ => 0)
      (Sum.elim romDraftAllQueryCost (fun _ => 0))) (A pk) m_all)
    (pk : PK) :
    (clawReduction S (UOV.structuredTarget F G) (actEmbed encodeStateZMod refundEmbedZMod)
      (Conservation.noteForger (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S
        (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy 256
          (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel 256 A)))
      pk).IsQueryBounded m_proof ∧
    (clawReduction S (UOV.structuredTarget F G) (actEmbed encodeStateZMod refundEmbedZMod)
      (Conservation.noteForger (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S
        (bridgeAdversary (actCom F G encodeStateZMod) (actTag refundEmbedZMod) S policy 256
          (extractedDraftAdversaryOfROM expand decWit chalToIdx checkRel 256 A)))
      pk).IsQueryBounded m_all :=
  ⟨unextractedDraftACTMQConservation_verifyQueryBound expand decWit chalToIdx F G encodeStateZMod
      refundEmbedZMod S policy checkRel 256 A hm pk,
   unextractedDraftACTMQConservation_queryBound expand decWit chalToIdx F G encodeStateZMod
      refundEmbedZMod S policy checkRel 256 A hall pk⟩

private abbrev draftMacPreMsg (d rowLen : ℕ) :=
  (Fin d → BitString rowLen) × BitString rowLen

private def draftMacCheckRel {d rowLen : ℕ} {Stmt Wit : Type}
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool)
    (stmt : Stmt) (qCols : Fin d → BitString rowLen) (dCorr : BitString rowLen)
    (preMsg : draftMacPreMsg d rowLen) (delta : Fin (2 ^ d)) : Bool :=
  Rel stmt (decWit preMsg.2) &&
    decide (∀ (j : Fin d) (k : Fin rowLen),
      xor (qCols j k) ((BitString.equivFin d).symm delta j && dCorr k) =
        xor (preMsg.1 j k) ((BitString.equivFin d).symm delta j && preMsg.2 k))

private theorem xor_mac_bit_eq_of_ne {p q b u d0 s : Bool}
    (hne : xor d0 u ≠ s) (heq : xor (xor q (b && u)) (b && d0) = xor p (b && s)) :
    b = xor p q := by
  cases p <;> cases q <;> cases b <;> cases u <;> cases d0 <;> cases s <;> simp_all

private theorem draftMacCheckRel_subset_singleton {d rowLen : ℕ} {Stmt Wit : Type}
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool)
    (stmt : Stmt) (rows : Fin (2 ^ d) → BitString rowLen)
    (dCorr : BitString rowLen) (preMsg : draftMacPreMsg d rowLen)
    (hfalse : Rel stmt (decWit (dCorr + (FAEST.convertExpandedRows d rows).u)) = false)
    (hclaim : Rel stmt (decWit preMsg.2) = true) :
    ∃ delta₀ : Fin (2 ^ d),
      {delta : Fin (2 ^ d) |
        draftMacCheckRel decWit Rel stmt
          (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns
          dCorr preMsg delta = true} ⊆ {delta₀} := by
  let pCols := (FAEST.convertExpandedRows d rows).columns
  let u := (FAEST.convertExpandedRows d rows).u
  have hk : ∃ k : Fin rowLen, xor (dCorr k) (u k) ≠ preMsg.2 k := by
    by_contra hall
    have heq : dCorr + u = preMsg.2 := funext fun k => by
      by_contra hnk
      exact hall ⟨k, by simpa [Pi.add_apply, Bool.add_eq_xor] using hnk⟩
    exact absurd (heq ▸ hfalse) (by simp [hclaim])
  obtain ⟨k₀, hk₀⟩ := hk
  refine ⟨BitString.equivFin d fun j => xor (preMsg.1 j k₀) (pCols j k₀), fun delta hmem => ?_⟩
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff] at hmem ⊢
  simp only [draftMacCheckRel, Bool.and_eq_true, decide_eq_true_eq] at hmem
  apply (BitString.equivFin d).symm.injective
  funext j
  have hcorr := congrFun (FAEST.convertExpandedRows_correlation rows delta j) k₀
  have hjk₀ : (FAEST.convertExpandedRows d (FAEST.verifierRows rows delta)).columns j k₀ =
      xor (pCols j k₀) ((BitString.equivFin d).symm delta j && u k₀) := by
    simpa [pCols, u, Pi.add_apply, Bool.add_eq_xor, Bool.mul_eq_and] using hcorr
  have hbit := xor_mac_bit_eq_of_ne hk₀ (hjk₀ ▸ hmem.2 j k₀)
  change (BitString.equivFin d).symm delta j =
    (BitString.equivFin d).symm (BitString.equivFin d fun j =>
      xor (preMsg.1 j k₀) (pCols j k₀)) j
  rw [Equiv.symm_apply_apply]
  exact hbit

private theorem draftMacCheckRel_sound_error {d rowLen : ℕ} {Stmt Wit : Type}
    (decWit : BitString rowLen → Wit) (Rel : Stmt → Wit → Bool) :
    VOLEITHSoundnessError (d := d) (rowLen := rowLen) decWit id Rel
      (draftMacCheckRel decWit Rel) ((1 : ℝ≥0) / (2 ^ d : ℝ≥0)) := by
  intro stmt rows dCorr preMsg hfalse
  by_cases hclaim : Rel stmt (decWit preMsg.2) = false
  · have hemp :
        {delta : Fin (2 ^ d) |
          draftMacCheckRel decWit Rel stmt
            (FAEST.convertExpandedRows d (FAEST.verifierRows rows (id delta))).columns
            dCorr preMsg delta = true} = ∅ := by
      ext delta
      simp [draftMacCheckRel, hclaim]
    rw [hemp]
    simp
  · obtain ⟨delta₀, hsub⟩ := draftMacCheckRel_subset_singleton decWit Rel stmt rows dCorr preMsg
      hfalse (Bool.eq_true_of_not_eq_false hclaim)
    refine (MeasureTheory.OuterMeasure.mono _ hsub).trans_eq ?_
    simp [PMF.uniformOfFintype_apply, Fintype.card_fin]

private def zmodTestF : Unit → Fin 4 → ZMod 257 := fun _ => 0

private def zmodTestG : Unit → Unit := fun _ => ()

private def zmodTestSig :
    Signature.Scheme Unit Unit ((Fin 4 → ZMod 257) × Unit) Unit where
  keyGen := pure ((), ())
  sign _ _ := pure ()
  verify _ _ _ := true

private theorem zmodTestSig_correct : zmodTestSig.Correct := by
  simp [Signature.Scheme.Correct, zmodTestSig]

private def zmodTestPolicy :
    IssuerPolicy Unit (ZMod 257) (ZMod 257) ((Fin 4 → ZMod 257) × Unit) Unit where
  init := pure ()
  agreeIssue _ _ st := pure (none, st)
  chooseRefund _ _ _ _ st := pure (none, st)

private def zmodTestDecWit : BitString 2 → ROMConservationWitness (ZMod 257) Unit Unit :=
  fun _ => .issue ⟨0, ()⟩

private noncomputable def zmodZeroAdv :
    Unit → ProbOracleComp (ROMDraftConservationSpec (ZMod 257) (ZMod 257)
      ((Fin 4 → ZMod 257) × Unit) 3 2 128 2 Unit (Fin (2 ^ 3)) ℕ (draftMacPreMsg 3 2)
      (Fin (2 ^ 3)) Unit Unit) (ZMod 257) :=
  fun _ => pure 0

-- Concrete `S.Correct` composed bound closed by
-- `unextractedDraftACTMQConservation_succProbability_le_of_correct` with non-rejecting
-- `draftMacCheckRel` soundness discharged via `draftMacCheckRel_sound_error`, alongside strict
-- `< 1` `voleithKSBound` non-vacuity and zero-query `succProbability = 0`.
example :
    (voleithKSBound 3 128 (16 + 2 * (2 ^ 3 - 1)) (2 + 2) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) : ℝ≥0∞) <
        1 ∧
      Experiment.succProbability
          (romUnextractedDraftConservationExperiment (sdLen := 2) (comLen := 128)
            (Nullifier := ZMod 257) (Context := ZMod 257)
            (Commitment := (Fin 4 → ZMod 257) × Unit) (Seed := Fin (2 ^ 3)) (IV := ℕ)
            (id : BitString 2 → BitString 2) (id : Fin (2 ^ 3) → Fin (2 ^ 3))
            (actTag refundEmbedZMod)
            (draftMacCheckRel (d := 3) zmodTestDecWit
              (romDraftConservationRel (actCom zmodTestF zmodTestG encodeStateZMod)
                (actTag refundEmbedZMod) zmodTestSig 256))
            zmodTestSig zmodTestPolicy 256 zmodZeroAdv) ≤
        Experiment.succProbability
            (clawExperiment zmodTestSig (UOV.structuredTarget zmodTestF zmodTestG)
              (clawReduction zmodTestSig (UOV.structuredTarget zmodTestF zmodTestG)
                (actEmbed encodeStateZMod refundEmbedZMod)
                (Conservation.noteForger (actCom zmodTestF zmodTestG encodeStateZMod)
                  (actTag refundEmbedZMod) zmodTestSig
                  (bridgeAdversary (actCom zmodTestF zmodTestG encodeStateZMod)
                    (actTag refundEmbedZMod) zmodTestSig zmodTestPolicy 256
                    (extractedDraftAdversaryOfROM (sdLen := 2) (comLen := 128)
                      (Nullifier := ZMod 257) (Context := ZMod 257)
                      (Seed := Fin (2 ^ 3)) (IV := ℕ)
                      (id : BitString 2 → BitString 2) zmodTestDecWit
                      (id : Fin (2 ^ 3) → Fin (2 ^ 3))
                      (draftMacCheckRel (d := 3) zmodTestDecWit
                        (romDraftConservationRel (actCom zmodTestF zmodTestG encodeStateZMod)
                          (actTag refundEmbedZMod) zmodTestSig 256))
                      256 zmodZeroAdv))))) +
          Experiment.succProbability
            (gCollisionExperiment zmodTestG
              (gCollisionReduction zmodTestSig
                (Credit.target (actCom zmodTestF zmodTestG encodeStateZMod)
                  (actTag refundEmbedZMod))
                (Conservation.noteForger (actCom zmodTestF zmodTestG encodeStateZMod)
                  (actTag refundEmbedZMod) zmodTestSig
                  (bridgeAdversary (actCom zmodTestF zmodTestG encodeStateZMod)
                    (actTag refundEmbedZMod) zmodTestSig zmodTestPolicy 256
                    (extractedDraftAdversaryOfROM (sdLen := 2) (comLen := 128)
                      (Nullifier := ZMod 257) (Context := ZMod 257)
                      (Seed := Fin (2 ^ 3)) (IV := ℕ)
                      (id : BitString 2 → BitString 2) zmodTestDecWit
                      (id : Fin (2 ^ 3) → Fin (2 ^ 3))
                      (draftMacCheckRel (d := 3) zmodTestDecWit
                        (romDraftConservationRel (actCom zmodTestF zmodTestG encodeStateZMod)
                          (actTag refundEmbedZMod) zmodTestSig 256))
                      256 zmodZeroAdv))))) +
          voleithKSBound 3 128 (16 + 2 * (2 ^ 3 - 1)) (2 + 2)
            ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) := by
  refine ⟨?_, unextractedDraftACTMQConservation_succProbability_le_of_correct
    (comLen := 128) (Seed := Fin (2 ^ 3)) (IV := ℕ)
    (id : BitString 2 → BitString 2) zmodTestDecWit (id : Fin (2 ^ 3) → Fin (2 ^ 3))
    zmodTestF zmodTestG encodeStateZMod refundEmbedZMod
    actEmbed_fin4_zmod257_injOn zmodTestSig zmodTestSig_correct zmodTestPolicy
    (draftMacCheckRel (d := 3) zmodTestDecWit
      (romDraftConservationRel (actCom zmodTestF zmodTestG encodeStateZMod)
        (actTag refundEmbedZMod) zmodTestSig 256))
    (draftMacCheckRel_sound_error (d := 3) zmodTestDecWit _)
    zmodZeroAdv (m_proof := 2) (Q_leaf := 16) (Q_FS := 2)
    (fun _ => OracleComp.IsCostBounded.pure _ 2)
    (fun _ => OracleComp.IsCostBounded.pure _ 16)
    (fun _ => OracleComp.IsCostBounded.pure _ 2)⟩
  rw [ENNReal.coe_lt_one_iff]
  unfold voleithKSBound
  norm_num

example :
    Experiment.succProbability
        (romUnextractedDraftConservationExperiment (sdLen := 2) (comLen := 128)
          (Nullifier := ZMod 257) (Context := ZMod 257)
          (Commitment := (Fin 4 → ZMod 257) × Unit) (Seed := Fin (2 ^ 3)) (IV := ℕ)
          (id : BitString 2 → BitString 2) (id : Fin (2 ^ 3) → Fin (2 ^ 3))
          (actTag refundEmbedZMod)
          (draftMacCheckRel (d := 3) zmodTestDecWit
            (romDraftConservationRel (actCom zmodTestF zmodTestG encodeStateZMod)
              (actTag refundEmbedZMod) zmodTestSig 256))
          zmodTestSig zmodTestPolicy 256 zmodZeroAdv) = 0 := by
  simp [Experiment.succProbability, Game.succProbability, zmodZeroAdv,
    romUnextractedDraftConservationExperiment, runROMUnextractedDraftConservation,
    romConservationAccept, romSpentDebit, romIssuedAmount, romGrantedRefund,
    ProbComp.eval_bind]

private def draftProdCom (nf ctx : Bool) (amt : ℕ) (_op : Bool) : Bool × Bool × ℕ :=
  (nf, ctx, amt)

private def draftProdComScheme :
    Crypto.Commitment.Scheme Unit (Bool × Bool × ℕ) (Bool × Bool × ℕ) Bool where
  keyGen := pure ()
  commit _ := fun ⟨nf, ctx, t⟩ => pure (draftProdCom nf ctx t false, false)
  verify _ := fun ⟨nf, ctx, t⟩ c o => decide (draftProdCom nf ctx t o = c)

private def draftProdSig :
    Signature.Scheme Unit Unit ((Bool × Bool × ℕ) × ℕ) Bool where
  keyGen := pure ((), ())
  sign _ _ := pure true
  verify _ _ _ := true

private def draftProdPolicy :
    IssuerPolicy Unit Bool Bool (Bool × Bool × ℕ) Unit where
  init := pure ()
  agreeIssue _ _ st := pure (none, st)
  chooseRefund _ _ _ _ st := pure (none, st)

private def draftProdDecWit : BitString 2 → ROMConservationWitness Bool Bool Bool :=
  fun _ => .issue ⟨false, false⟩

private noncomputable def draftProdZeroAdv :
    Unit → ProbOracleComp (ROMDraftConservationSpec Bool Bool (Bool × Bool × ℕ)
      3 2 128 2 Unit (Fin (2 ^ 3)) ℕ (draftMacPreMsg 3 2) (Fin (2 ^ 3)) Bool Unit) Bool :=
  fun _ => pure false

-- Direct client of `unextractedDraftConservationExperiment_succProbability_le_prod_mk` with a
-- concrete `Crypto.Commitment.Scheme` (`hverify` discharged) and proved `draftMacCheckRel` error.
example :
    (romUnextractedDraftConservationExperiment (sdLen := 2) (comLen := 128)
        (Nullifier := Bool) (Context := Bool) (Commitment := Bool × Bool × ℕ)
        (Seed := Fin (2 ^ 3)) (IV := ℕ) (id : BitString 2 → BitString 2)
        (id : Fin (2 ^ 3) → Fin (2 ^ 3)) Prod.mk
        (draftMacCheckRel (d := 3) draftProdDecWit
          (romDraftConservationRel draftProdCom Prod.mk draftProdSig 16))
        draftProdSig draftProdPolicy 16 draftProdZeroAdv).succProbability ≤
      (draftProdSig.eufCmaExperiment
          (targetForger (Credit.target draftProdCom Prod.mk)
            (Conservation.noteForger draftProdCom Prod.mk draftProdSig
              (bridgeAdversary draftProdCom Prod.mk draftProdSig draftProdPolicy 16
                (extractedDraftAdversaryOfROM (sdLen := 2) (comLen := 128)
                  (Nullifier := Bool) (Context := Bool)
                  (Seed := Fin (2 ^ 3)) (IV := ℕ)
                  (id : BitString 2 → BitString 2) draftProdDecWit
                  (id : Fin (2 ^ 3) → Fin (2 ^ 3))
                  (draftMacCheckRel (d := 3) draftProdDecWit
                    (romDraftConservationRel draftProdCom Prod.mk draftProdSig 16))
                  16 draftProdZeroAdv))))).succProbability +
        (draftProdComScheme.bindingExperiment
          (Conservation.commitmentBindingReduction draftProdCom draftProdSig
            (bridgeAdversary draftProdCom Prod.mk draftProdSig draftProdPolicy 16
              (extractedDraftAdversaryOfROM (sdLen := 2) (comLen := 128)
                (Nullifier := Bool) (Context := Bool)
                (Seed := Fin (2 ^ 3)) (IV := ℕ)
                (id : BitString 2 → BitString 2) draftProdDecWit
                (id : Fin (2 ^ 3) → Fin (2 ^ 3))
                (draftMacCheckRel (d := 3) draftProdDecWit
                  (romDraftConservationRel draftProdCom Prod.mk draftProdSig 16))
                16 draftProdZeroAdv)))).succProbability +
        voleithKSBound 3 128 (16 + 2 * (2 ^ 3 - 1)) (2 + 2) ((1 : ℝ≥0) / (2 ^ 3 : ℝ≥0)) :=
  unextractedDraftConservationExperiment_succProbability_le_prod_mk
    (id : BitString 2 → BitString 2) draftProdDecWit (id : Fin (2 ^ 3) → Fin (2 ^ 3))
    draftProdCom draftProdComScheme (fun _ _ _ _ _ _ => rfl) draftProdSig draftProdPolicy
    (draftMacCheckRel (d := 3) draftProdDecWit
      (romDraftConservationRel draftProdCom Prod.mk draftProdSig 16))
    (draftMacCheckRel_sound_error (d := 3) draftProdDecWit _)
    draftProdZeroAdv (m_proof := 2) (Q_leaf := 16) (Q_FS := 2)
    (fun _ => OracleComp.IsCostBounded.pure _ 2)
    (fun _ => OracleComp.IsCostBounded.pure _ 16)
    (fun _ => OracleComp.IsCostBounded.pure _ 2)

/-! ### 2. Concrete positive honest, winning, and `(V4)` boundary execution witnesses -/

private def zeroF : ℕ → Fin 4 → ℤ := fun _ => 0

private def unitG : ℕ → Unit := fun _ => ()

private def encodeStateFin4 (nf ctx t : ℕ) : Fin 4 → ℤ :=
  ![(nf : ℤ), (ctx : ℤ), (t : ℤ), 0]

private def refundEmbedFin4 (x : ℕ) : Fin 4 → ℤ :=
  ![0, 0, 0, (x : ℤ)]

private def actSelfSig :
    Signature.Scheme Unit Unit ((Fin 4 → ℤ) × Unit) ((Fin 4 → ℤ) × Unit) where
  keyGen := pure ((), ())
  sign _ target := pure target
  verify _ target σ := decide (target = σ)

private def actOnePolicy : IssuerPolicy Unit ℕ ℕ ((Fin 4 → ℤ) × Unit) ℕ where
  init := pure ()
  agreeIssue _ hint := fun st => pure (some hint, st)
  chooseRefund _ _ _ _ := fun st => pure (some 1, st)

private def trivCheckRel {PK Nullifier Context Commitment : Type}
    (_stmt : ROMDraftStmt PK Nullifier Context Commitment)
    (_qCols : Fin 3 → BitString 2) (_dCorr : BitString 2) (_preMsg : Unit)
    (_chal : Fin (2 ^ 3)) : Bool := true

private noncomputable def proveTriv {PK Nullifier Context Commitment : Type} (iv : ℕ)
    (stmt : ROMDraftStmt PK Nullifier Context Commitment) :
    OracleComp (VOLEITHROSpec 3 2 128 2 (ROMDraftStmt PK Nullifier Context Commitment)
      (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)))
      (VOLEITHProof 3 128 2 (Fin (2 ^ 3)) ℕ Unit) :=
  voleithProveLeafFS (id : BitString 2 → BitString 2) id id (fun _ _ _ => ()) 0 iv (fun _ => 0)
    stmt (fun _ => false)

private def liftDraftQuery {PK Nullifier Context Commitment IssueHint : Type}
    (q : ROMDraftQuery Nullifier Context Commitment 3 128 2 (Fin (2 ^ 3)) ℕ Unit IssueHint) :
    ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment 3 2 128 2 PK
      (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)) ((Fin 4 → ℤ) × Unit) IssueHint)
      (romDraftReply ((Fin 4 → ℤ) × Unit) q) :=
  OracleComp.liftRight (spec₁ := unifSpec) (OracleComp.liftLeft (OracleComp.query q))

private noncomputable def liftROProve {PK Nullifier Context Commitment IssueHint : Type} (iv : ℕ)
    (stmt : ROMDraftStmt PK Nullifier Context Commitment) :
    ProbOracleComp (ROMDraftConservationSpec Nullifier Context Commitment 3 2 128 2 PK
      (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)) ((Fin 4 → ℤ) × Unit) IssueHint)
      (VOLEITHProof 3 128 2 (Fin (2 ^ 3)) ℕ Unit) :=
  OracleComp.liftRight (spec₁ := unifSpec) (OracleComp.liftRight (proveTriv iv stmt))

private theorem eval_romDraftOracleProg_inr
    (qRO : LeafQuery 3 (Fin (2 ^ 3)) ℕ ⊕
      FSQuery 3 128 2 (ROMDraftStmt Unit ℕ ℕ ((Fin 4 → ℤ) × Unit)) ℕ Unit)
    (roSt : VOLEITHTraceState 3 2 128 2 (ROMDraftStmt Unit ℕ ℕ ((Fin 4 → ℤ) × Unit))
      (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)))
    (srv : ROMDraftServerState ℕ ℕ ((Fin 4 → ℤ) × Unit) Unit) :
    ProbComp.eval
        (romDraftOracleProg (id : BitString 2 → BitString 2) id (actTag refundEmbedFin4)
          actSelfSig actOnePolicy trivCheckRel 16 ((), ()) (.inr qRO) (roSt, srv)) =
      (voleithMemoize qRO roSt).map fun (ans, roSt') => (ans, (roSt', srv)) := by
  simp only [romDraftOracleProg, romDraftServerStep, ProbComp.eval_map, ProbComp.eval_bind,
    ProbComp.eval_pure]
  erw [eval_voleithMemoizeProg]
  simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, Prod.map, id_eq]

private theorem runWith_romDraftOracleProg_liftRight {α : Type}
    (prog : OracleComp (VOLEITHROSpec 3 2 128 2 (ROMDraftStmt Unit ℕ ℕ ((Fin 4 → ℤ) × Unit))
      (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3))) α)
    (roSt : VOLEITHTraceState 3 2 128 2 (ROMDraftStmt Unit ℕ ℕ ((Fin 4 → ℤ) × Unit))
      (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)))
    (srv : ROMDraftServerState ℕ ℕ ((Fin 4 → ℤ) × Unit) Unit) :
    ProbOracleComp.runWith
        (fun q st => ProbComp.eval
          (romDraftOracleProg (id : BitString 2 → BitString 2) id (actTag refundEmbedFin4)
            actSelfSig actOnePolicy trivCheckRel 16 ((), ()) q st))
        (OracleComp.liftRight (spec₁ := unifSpec) (OracleComp.liftRight prog)) (roSt, srv) =
      ((OracleComp.interpret voleithMemoize prog).run roSt).map fun (a, roSt') =>
        (a, (roSt', srv)) := by
  rw [ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
    OracleComp.runWith_eq_run_interpret]
  induction prog using OracleComp.induction generalizing roSt with
  | pure a =>
    simp [OracleComp.liftRight_pure, PMF.monad_pure_eq_pure, PMF.pure_map]
  | query_bind q cont ih =>
    rw [PFunctor.FreeM.bind_eq_bind, OracleComp.liftRight_bind, OracleComp.liftRight_query,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      OracleComp.run_interpret_bind, OracleComp.run_interpret_query,
      eval_romDraftOracleProg_inr]
    simp only [PMF.monad_bind_eq_bind, PMF.bind_map, PMF.map_bind, Function.comp_def]
    congr 1
    funext ⟨ans, roSt'⟩
    exact ih ans roSt'

private def honestCom10 := actCom zeroF unitG encodeStateFin4 1 1 10 0

private def honestCom6 := actCom zeroF unitG encodeStateFin4 2 1 6 0

private def forgeCom0 := actCom zeroF unitG encodeStateFin4 2 1 0 0

private def boundCom16 := actCom zeroF unitG encodeStateFin4 1 1 16 0

private noncomputable def honestDraftROMAdversary :
    Unit → ProbOracleComp (ROMDraftConservationSpec ℕ ℕ ((Fin 4 → ℤ) × Unit)
      3 2 128 2 Unit (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)) ((Fin 4 → ℤ) × Unit) ℕ) ℕ := fun _ => do
  let _ ← liftDraftQuery (PK := Unit) (.agreeIssue 1 10)
  let prfI ← liftROProve 1 ⟨(), .issue ⟨1, 10, honestCom10⟩⟩
  let _ ← liftDraftQuery (PK := Unit) (.issue ⟨0, honestCom10, prfI⟩)
  let prfS ← liftROProve 2 ⟨(), .spend ⟨1, 1, 4, honestCom6⟩⟩
  let _ ← liftDraftQuery (PK := Unit) (.spend ⟨1, 1, 4, honestCom6, prfS⟩)
  return 1

-- Check that `(oldCredit = 10, oldRefund = 0) → (newCredit = 6, debit = 4)` satisfies
-- `romDraftConservationRel` (the policy refund `1` lives in the tag, not in `honestCom6`).
example :
    romDraftConservationRel (actCom zeroF unitG encodeStateFin4) (actTag refundEmbedFin4)
      actSelfSig 16 ⟨(), .spend ⟨1, 1, 4, honestCom6⟩⟩
      (.spend ⟨10, 0, 0, actTag refundEmbedFin4 honestCom10 0, 2, 6, 0⟩) = true := by
  decide

-- Positive honest stateful transcript: `.agreeIssue 1 10` → `.issue` → `.spend` (refund `1`)
-- succeeds in `romDraftOracleProg`, records `[.issue, .spend]`, and satisfies conservation (`= 0`).
example :
    (ProbComp.eval (runROMUnextractedDraftConservation (id : BitString 2 → BitString 2) id
        (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
        honestDraftROMAdversary)).map (fun r => r.acceptedQueries) =
      PMF.pure
        [.issue ⟨1, 10, honestCom10⟩, .spend ⟨1, 1, 4, 1, honestCom6⟩] ∧
      Experiment.succProbability
          (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
            (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
            honestDraftROMAdversary) = 0 := by
  have hacc :
      ∀ run ∈ (ProbComp.eval (runROMUnextractedDraftConservation
          (id : BitString 2 → BitString 2) id (actTag refundEmbedFin4) trivCheckRel
          actSelfSig actOnePolicy 16 honestDraftROMAdversary)).support,
        run.targetCtx = 1 ∧
          run.acceptedQueries = [.issue ⟨1, 10, honestCom10⟩, .spend ⟨1, 1, 4, 1, honestCom6⟩] := by
    intro run hrun
    simp only [runROMUnextractedDraftConservation, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ProbOracleComp.eval_runState, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff,
      show ProbComp.eval actSelfSig.keyGen = PMF.pure ((), ()) from by simp [actSelfSig],
      show ProbComp.eval actOnePolicy.init = PMF.pure () from by simp [actOnePolicy]] at hrun
    obtain ⟨⟨ctx_out, roEnd, srvEnd⟩, hmem, hmk⟩ := hrun
    cases hmk
    unfold honestDraftROMAdversary at hmem
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨_, ro0, srv0⟩, hagree, hmem1⟩ := hmem
    rw [liftDraftQuery, ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
      OracleComp.runWith_eq_run_interpret, OracleComp.liftLeft_query,
      OracleComp.run_interpret_query] at hagree
    simp only [romDraftOracleProg, romDraftServerStep, actOnePolicy, StateT.run, Prod.map, id_eq,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map,
      Function.comp_def, PMF.mem_support_pure_iff, Prod.mk.injEq] at hagree
    obtain ⟨_, rfl, rfl⟩ := hagree
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem1
    obtain ⟨⟨prfI, ro1, srv1⟩, hproveI, hmem2⟩ := hmem1
    rw [liftROProve, runWith_romDraftOracleProg_liftRight, PMF.mem_support_map_iff] at hproveI
    obtain ⟨⟨prfI', ro1'⟩, hproveI', hpairI⟩ := hproveI
    simp only [Prod.mk.injEq] at hpairI
    obtain ⟨rfl, rfl, rfl⟩ := hpairI
    obtain ⟨hverI, hivI1, hivI2⟩ := voleithProveLeafFS_verify_of_fresh
      (id : BitString 2 → BitString 2) id id (fun _ _ _ => ()) trivCheckRel 0 (1 : ℕ)
      (fun _ => 0) ⟨(), .issue ⟨1, 10, honestCom10⟩⟩ (fun _ => false)
      (fun _ _ _ => rfl) ([], []) (by simp) (by simp) hproveI'
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem2
    obtain ⟨⟨_, ro2, srv2⟩, hissue, hmem3⟩ := hmem2
    rw [liftDraftQuery, ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
      OracleComp.runWith_eq_run_interpret, OracleComp.liftLeft_query,
      OracleComp.run_interpret_query] at hissue
    have hpreI : ((1 : ℕ) ≤ 10 ∧ (10 : ℕ) < 16) := by decide
    simp only [romDraftOracleProg, romDraftServerStep, List.nil_append, List.getElem?_cons_zero,
      List.mem_nil_iff, not_false_eq_true, hpreI, true_and] at hissue
    simp only [↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind, ProbOracleComp.eval_runState,
      eval_voleithMemoizeProg] at hissue
    erw [hverI] at hissue
    simp only [actSelfSig, ProbComp.eval_pure, PMF.map, Function.comp_def, Prod.map, id_eq,
      PMF.pure_bind] at hissue
    simp only [↓reduceIte] at hissue
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hissue
    obtain ⟨_, rfl, rfl⟩ := hissue
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem3
    obtain ⟨⟨prfS, ro3, srv3⟩, hproveS, hmem4⟩ := hmem3
    rw [liftROProve, runWith_romDraftOracleProg_liftRight, PMF.mem_support_map_iff] at hproveS
    obtain ⟨⟨prfS', ro3'⟩, hproveS', hpairS⟩ := hproveS
    simp only [Prod.mk.injEq] at hpairS
    obtain ⟨rfl, rfl, rfl⟩ := hpairS
    have hivS1 : ∀ e ∈ ro2.1, e.1.iv ≠ (2 : ℕ) := fun e he => by
      rcases hivI1 e he with h | h
      · rw [h]; decide
      · simp only [List.not_mem_nil] at h
    have hivS2 : ∀ e ∈ ro2.2, e.1.iv ≠ (2 : ℕ) := fun e he => by
      rcases hivI2 e he with h | h
      · rw [h]; decide
      · simp only [List.not_mem_nil] at h
    obtain ⟨hverS, _, _⟩ := voleithProveLeafFS_verify_of_fresh
      (id : BitString 2 → BitString 2) id id (fun _ _ _ => ()) trivCheckRel 0 (2 : ℕ)
      (fun _ => 0) ⟨(), .spend ⟨1, 1, 4, honestCom6⟩⟩ (fun _ => false)
      (fun _ _ _ => rfl) ro2 hivS1 hivS2 hproveS'
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem4
    obtain ⟨⟨_, ro4, srv4⟩, hspend, hpure⟩ := hmem4
    rw [liftDraftQuery, ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
      OracleComp.runWith_eq_run_interpret, OracleComp.liftLeft_query,
      OracleComp.run_interpret_query] at hspend
    have hlt4 : (4 : ℕ) < 16 := by decide
    have hlt1 : (1 : ℕ) < 16 := by decide
    simp only [romDraftOracleProg, romDraftServerStep, romHasSpentNullifier, List.any_cons,
      List.any_nil, Bool.or_false, hlt4, decide_true, Bool.not_false, Bool.true_and] at hspend
    simp only [↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind, ProbOracleComp.eval_runState,
      eval_voleithMemoizeProg] at hspend
    erw [hverS] at hspend
    simp only [actOnePolicy, actSelfSig, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ↓reduceIte, hlt1, PMF.map, Function.comp_def, Prod.map, id_eq,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hspend
    obtain ⟨_, rfl, rfl⟩ := hspend
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl, rfl⟩ := hpure
    exact ⟨rfl, rfl⟩
  refine ⟨PMF.map_eq_pure_iff.mpr fun r hr => (hacc r hr).2, ?_⟩
  have hfalse :
      ProbComp.eval
          (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
            (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
            honestDraftROMAdversary) =
        PMF.pure false := by
    rw [romUnextractedDraftConservationExperiment, ProbComp.eval_map, PMF.map_eq_pure_iff]
    intro r hr
    obtain ⟨hctx, hqs⟩ := hacc r hr
    simp [romConservationAccept, hctx, hqs, romSpentDebit, romIssuedAmount, romGrantedRefund]
  simp [Experiment.succProbability, Game.succProbability, hfalse]

private noncomputable def forgingDraftROMAdversary :
    Unit → ProbOracleComp (ROMDraftConservationSpec ℕ ℕ ((Fin 4 → ℤ) × Unit)
      3 2 128 2 Unit (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)) ((Fin 4 → ℤ) × Unit) ℕ) ℕ := fun _ => do
  let prfS ← liftROProve 1 ⟨(), .spend ⟨1, 1, 5, forgeCom0⟩⟩
  let _ ← liftDraftQuery (PK := Unit) (.spend ⟨1, 1, 5, forgeCom0, prfS⟩)
  return 1

-- Game winnability witness (`= 1`): under the trivially true relation `trivCheckRel`, a spend of
-- `debit = 5` with `0` prior issuance is accepted (`grantedRefund = 1`, `0 + 1 < 5`).
example :
    Experiment.succProbability
        (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
          (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
          forgingDraftROMAdversary) = 1 := by
  have htrue :
      ProbComp.eval
          (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
            (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
            forgingDraftROMAdversary) =
        PMF.pure true := by
    simp only [romUnextractedDraftConservationExperiment, runROMUnextractedDraftConservation,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      ProbOracleComp.eval_runState,
      show ProbComp.eval actSelfSig.keyGen = PMF.pure ((), ()) from by simp [actSelfSig],
      show ProbComp.eval actOnePolicy.init = PMF.pure () from by simp [actOnePolicy]]
    rw [PMF.map_eq_pure_iff]
    rintro run hrun
    rw [PMF.mem_support_bind_iff] at hrun
    obtain ⟨⟨ctx_out, roEnd, srvEnd⟩, hmem, hmk⟩ := hrun
    rw [PMF.mem_support_pure_iff] at hmk
    subst hmk
    unfold forgingDraftROMAdversary at hmem
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨prfS, ro1, srv1⟩, hprove, hrest⟩ := hmem
    rw [liftROProve, runWith_romDraftOracleProg_liftRight, PMF.mem_support_map_iff] at hprove
    obtain ⟨⟨prfS', ro1'⟩, hprove', hpair⟩ := hprove
    simp only [Prod.mk.injEq] at hpair
    obtain ⟨rfl, rfl, rfl⟩ := hpair
    obtain ⟨hver, _, _⟩ := voleithProveLeafFS_verify_of_fresh
      (id : BitString 2 → BitString 2) id id (fun _ _ _ => ()) trivCheckRel 0 (1 : ℕ)
      (fun _ => 0) ⟨(), .spend ⟨1, 1, 5, forgeCom0⟩⟩ (fun _ => false)
      (fun _ _ _ => rfl) ([], []) (by simp) (by simp) hprove'
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hrest
    obtain ⟨⟨_, ro2, srv2⟩, hspend, hpure⟩ := hrest
    rw [liftDraftQuery, ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
      OracleComp.runWith_eq_run_interpret, OracleComp.liftLeft_query,
      OracleComp.run_interpret_query] at hspend
    have hlt5 : (5 : ℕ) < 16 := by decide
    have hlt1 : (1 : ℕ) < 16 := by decide
    simp only [romDraftOracleProg, romDraftServerStep, romHasSpentNullifier, List.any_nil, hlt5,
      decide_true, Bool.not_false, Bool.true_and] at hspend
    simp only [↓reduceIte, ProbComp.eval_map, ProbComp.eval_bind, ProbOracleComp.eval_runState,
      eval_voleithMemoizeProg] at hspend
    erw [hver] at hspend
    simp only [actOnePolicy, actSelfSig, StateT.run, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ↓reduceIte, hlt1, PMF.map, Function.comp_def, Prod.map, id_eq,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hspend
    obtain ⟨_, rfl, rfl⟩ := hspend
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl, rfl⟩ := hpure
    simp [romConservationAccept, romSpentDebit, romIssuedAmount, romGrantedRefund]
  simp [Experiment.succProbability, Game.succProbability, htrue]

private noncomputable def boundIssueROMAdversary :
    Unit → ProbOracleComp (ROMDraftConservationSpec ℕ ℕ ((Fin 4 → ℤ) × Unit)
      3 2 128 2 Unit (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)) ((Fin 4 → ℤ) × Unit) ℕ) ℕ := fun _ => do
  let _ ← liftDraftQuery (PK := Unit) (.agreeIssue 1 16)
  let prfI ← liftROProve 1 ⟨(), .issue ⟨1, 16, boundCom16⟩⟩
  let _ ← liftDraftQuery (PK := Unit) (.issue ⟨0, boundCom16, prfI⟩)
  return 1

private noncomputable def boundSpendROMAdversary :
    Unit → ProbOracleComp (ROMDraftConservationSpec ℕ ℕ ((Fin 4 → ℤ) × Unit)
      3 2 128 2 Unit (Fin (2 ^ 3)) ℕ Unit (Fin (2 ^ 3)) ((Fin 4 → ℤ) × Unit) ℕ) ℕ := fun _ => do
  let prfS ← liftROProve 1 ⟨(), .spend ⟨1, 1, 16, forgeCom0⟩⟩
  let _ ← liftDraftQuery (PK := Unit) (.spend ⟨1, 1, 16, forgeCom0, prfS⟩)
  return 1

-- `(V4)` boundary regressions at `bound = 16`: `T = 16` in `.issue` and `debit = 16` in `.spend`
-- are rejected before signature issuance, leaving `acceptedQueries = []` and `succProbability = 0`.
example :
    (ProbComp.eval (runROMUnextractedDraftConservation (id : BitString 2 → BitString 2) id
        (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
        boundIssueROMAdversary)).map (fun r => r.acceptedQueries) = PMF.pure [] ∧
      Experiment.succProbability
          (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
            (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
            boundIssueROMAdversary) = 0 ∧
      (ProbComp.eval (runROMUnextractedDraftConservation (id : BitString 2 → BitString 2) id
          (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
          boundSpendROMAdversary)).map (fun r => r.acceptedQueries) = PMF.pure [] ∧
      Experiment.succProbability
          (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
            (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
            boundSpendROMAdversary) = 0 := by
  have hIssue :
      ∀ run ∈ (ProbComp.eval (runROMUnextractedDraftConservation
          (id : BitString 2 → BitString 2) id (actTag refundEmbedFin4) trivCheckRel
          actSelfSig actOnePolicy 16 boundIssueROMAdversary)).support,
        run.acceptedQueries = [] := by
    intro run hrun
    simp only [runROMUnextractedDraftConservation, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ProbOracleComp.eval_runState, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff,
      show ProbComp.eval actSelfSig.keyGen = PMF.pure ((), ()) from by simp [actSelfSig],
      show ProbComp.eval actOnePolicy.init = PMF.pure () from by simp [actOnePolicy]] at hrun
    obtain ⟨⟨_, roEnd, srvEnd⟩, hmem, hmk⟩ := hrun
    cases hmk
    unfold boundIssueROMAdversary at hmem
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨_, ro0, srv0⟩, hagree, hmem1⟩ := hmem
    rw [liftDraftQuery, ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
      OracleComp.runWith_eq_run_interpret, OracleComp.liftLeft_query,
      OracleComp.run_interpret_query] at hagree
    simp only [romDraftOracleProg, romDraftServerStep, actOnePolicy, StateT.run, Prod.map, id_eq,
      ProbComp.eval_map, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind, PMF.map,
      Function.comp_def, PMF.mem_support_pure_iff, Prod.mk.injEq] at hagree
    obtain ⟨_, rfl, rfl⟩ := hagree
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem1
    obtain ⟨⟨prfI, ro1, srv1⟩, hproveI, hmem2⟩ := hmem1
    rw [liftROProve, runWith_romDraftOracleProg_liftRight, PMF.mem_support_map_iff] at hproveI
    obtain ⟨⟨prfI', ro1'⟩, _, hpairI⟩ := hproveI
    simp only [Prod.mk.injEq] at hpairI
    obtain ⟨rfl, rfl, rfl⟩ := hpairI
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem2
    obtain ⟨⟨_, ro2, srv2⟩, hissue, hpure⟩ := hmem2
    rw [liftDraftQuery, ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
      OracleComp.runWith_eq_run_interpret, OracleComp.liftLeft_query,
      OracleComp.run_interpret_query] at hissue
    simp only [romDraftOracleProg, romDraftServerStep, List.nil_append, List.getElem?_cons_zero,
      List.mem_nil_iff, not_false_eq_true, true_and,
      show ¬ ((1 : ℕ) ≤ 16 ∧ (16 : ℕ) < 16) from by decide] at hissue
    simp only [↓reduceIte, Prod.map, id_eq, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
      Function.comp_def, PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hissue
    obtain ⟨_, rfl, rfl⟩ := hissue
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl, rfl⟩ := hpure
    rfl
  have hSpend :
      ∀ run ∈ (ProbComp.eval (runROMUnextractedDraftConservation
          (id : BitString 2 → BitString 2) id (actTag refundEmbedFin4) trivCheckRel
          actSelfSig actOnePolicy 16 boundSpendROMAdversary)).support,
        run.acceptedQueries = [] := by
    intro run hrun
    simp only [runROMUnextractedDraftConservation, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, ProbOracleComp.eval_runState, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff,
      show ProbComp.eval actSelfSig.keyGen = PMF.pure ((), ()) from by simp [actSelfSig],
      show ProbComp.eval actOnePolicy.init = PMF.pure () from by simp [actOnePolicy]] at hrun
    obtain ⟨⟨_, roEnd, srvEnd⟩, hmem, hmk⟩ := hrun
    cases hmk
    unfold boundSpendROMAdversary at hmem
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem
    obtain ⟨⟨prfS, ro1, srv1⟩, hproveS, hmem1⟩ := hmem
    rw [liftROProve, runWith_romDraftOracleProg_liftRight, PMF.mem_support_map_iff] at hproveS
    obtain ⟨⟨prfS', ro1'⟩, _, hpairS⟩ := hproveS
    simp only [Prod.mk.injEq] at hpairS
    obtain ⟨rfl, rfl, rfl⟩ := hpairS
    rw [ProbOracleComp.runWith_bind, PMF.mem_support_bind_iff] at hmem1
    obtain ⟨⟨_, ro2, srv2⟩, hspend, hpure⟩ := hmem1
    rw [liftDraftQuery, ProbOracleComp.runWith, OracleComp.runWith_sumHandler_liftRight,
      OracleComp.runWith_eq_run_interpret, OracleComp.liftLeft_query,
      OracleComp.run_interpret_query] at hspend
    simp only [romDraftOracleProg, romDraftServerStep,
      show ¬ (16 : ℕ) < 16 from by decide, decide_false, Bool.false_and,
      Bool.false_eq_true] at hspend
    simp only [↓reduceIte, Prod.map, id_eq, ProbComp.eval_map, ProbComp.eval_pure, PMF.map,
      Function.comp_def, PMF.pure_bind, PMF.mem_support_pure_iff, Prod.mk.injEq] at hspend
    obtain ⟨_, rfl, rfl⟩ := hspend
    rw [ProbOracleComp.runWith_pure, PMF.mem_support_pure_iff, Prod.mk.injEq] at hpure
    obtain ⟨rfl, rfl, rfl⟩ := hpure
    rfl
  refine ⟨PMF.map_eq_pure_iff.mpr fun r hr => hIssue r hr, ?_,
    PMF.map_eq_pure_iff.mpr fun r hr => hSpend r hr, ?_⟩
  · have hfalse :
        ProbComp.eval
            (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
              (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
              boundIssueROMAdversary) = PMF.pure false := by
      rw [romUnextractedDraftConservationExperiment, ProbComp.eval_map, PMF.map_eq_pure_iff]
      intro r hr
      simp [romConservationAccept, hIssue r hr, romSpentDebit, romIssuedAmount, romGrantedRefund]
    simp [Experiment.succProbability, Game.succProbability, hfalse]
  · have hfalse :
        ProbComp.eval
            (romUnextractedDraftConservationExperiment (id : BitString 2 → BitString 2) id
              (actTag refundEmbedFin4) trivCheckRel actSelfSig actOnePolicy 16
              boundSpendROMAdversary) = PMF.pure false := by
      rw [romUnextractedDraftConservationExperiment, ProbComp.eval_map, PMF.map_eq_pure_iff]
      intro r hr
      simp [romConservationAccept, hSpend r hr, romSpentDebit, romIssuedAmount, romGrantedRefund]
    simp [Experiment.succProbability, Game.succProbability, hfalse]

end CslibFrontierTests.Crypto.AnonymousTokenComposedVOLEACT
