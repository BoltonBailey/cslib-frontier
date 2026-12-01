/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Core
public import CslibFrontier.Crypto.Protocols.UC.Functionality.ZeroKnowledge

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Hop1
import CslibFrontier.Crypto.Protocols.UC.Constructions.SigmaZK.Steps

/-!
# Honest-Prover Indistinguishability Proofs for UC Sigma Zero-Knowledge

Internal proof module for `CslibFrontier/Crypto/Protocols/UC/Constructions/SigmaZK.lean`
proving the unified honest-prover bound (`0 ∉ C`, covering both `C = {1}` and `C = ∅`) with
distinguishing advantage at most `δ κ`. The proof factors through Shared Hop 1
(`runWith_real_eq_realNorm`) followed by one-shot approximate simulation (`closeTo_runWith_oneShot`)
consuming the HVZK budget `δ κ` at most once.

## Main results

* `Cslib.Crypto.Protocols.UC.SigmaZKInternal.advantage_sigmaZK_honestProver`.
-/

open Cslib.Crypto.Protocols.UC
open Cslib.Probability (CloseTo)
open scoped ENNReal NNReal

namespace Cslib.Crypto.Protocols.UC.SigmaZKInternal

/-! ### Private one-shot approximate simulation and simulator helper -/

private theorem closeTo_runWith_oneShot {Query : Type} {spec : Query → Type}
    {S₁ S₂ α : Type} (o₁ : (q : Query) → S₁ → PMF (spec q × S₁))
    (o₂ : (q : Query) → S₂ → PMF (spec q × S₂)) (rep : S₁ → S₂) (inv : S₁ → Prop)
    (spent : S₁ → Bool) (ε : ℝ≥0∞)
    (hpres : ∀ q s, inv s → ∀ y ∈ (o₁ q s).support, inv y.2)
    (hmono : ∀ q s, inv s → spent s = true → ∀ y ∈ (o₁ q s).support, spent y.2 = true)
    (hspent : ∀ q s, inv s → spent s = true → (o₁ q s).map (Prod.map id rep) = o₂ q (rep s))
    (hunspent : ∀ q s, inv s → spent s = false →
      ((∀ y ∈ (o₁ q s).support, spent y.2 = false) ∧
        (o₁ q s).map (Prod.map id rep) = o₂ q (rep s)) ∨
      ((∀ y ∈ (o₁ q s).support, spent y.2 = true) ∧
        CloseTo ((o₁ q s).map (Prod.map id rep)) (o₂ q (rep s)) ε))
    (prog : ProbOracleComp spec α) (s : S₁) (hs : inv s) :
    CloseTo ((ProbOracleComp.runWith o₁ prog s).map Prod.fst)
      ((ProbOracleComp.runWith o₂ prog (rep s)).map Prod.fst)
      (if spent s then 0 else ε) := by
  induction prog using ProbOracleComp.induction generalizing s with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    exact (CloseTo.refl (PMF.pure a)).mono zero_le
  | sample_bind n cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map,
      PMF.map_bind]
    exact CloseTo.bind_right _ fun i _ => ih i s hs
  | query_bind q cont ih =>
    simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, PMF.map_bind]
    cases hsp : spent s with
    | true =>
      simp only [↓reduceIte]
      rw [← hspent q s hs hsp, PMF.bind_map]
      refine CloseTo.bind_right (o₁ q s) fun ⟨a, s'⟩ hmem => ?_
      have hs' := hpres q s hs (a, s') hmem
      have hsp' := hmono q s hs hsp (a, s') hmem
      simpa only [Function.comp_apply, Prod.map_apply, id_eq, hsp', ↓reduceIte] using ih a s' hs'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hunspent q s hs hsp with ⟨hkeep, heq⟩ | ⟨hflip, hcl⟩
      · rw [← heq, PMF.bind_map]
        refine CloseTo.bind_right (o₁ q s) fun ⟨a, s'⟩ hmem => ?_
        have hs' := hpres q s hs (a, s') hmem
        have hsp' := hkeep (a, s') hmem
        simpa only [Function.comp_apply, Prod.map_apply, id_eq, hsp', Bool.false_eq_true,
          ↓reduceIte] using ih a s' hs'
      · have h1 : CloseTo ((o₁ q s).bind fun x =>
            (ProbOracleComp.runWith o₁ (cont x.1) x.2).map Prod.fst)
            ((o₁ q s).bind fun x =>
              (ProbOracleComp.runWith o₂ (cont x.1) (rep x.2)).map Prod.fst) 0 := by
          refine CloseTo.bind_right (o₁ q s) fun x hmem => ?_
          have hs' := hpres q s hs x hmem
          have hsp' := hflip x hmem
          simpa only [hsp', ↓reduceIte] using ih x.1 x.2 hs'
        have h2 := hcl.bind_left fun y => (ProbOracleComp.runWith o₂ (cont y.1) y.2).map Prod.fst
        rw [PMF.bind_map] at h2
        simpa only [zero_add] using h1.trans h2

private theorem simEnsureTranscriptPMF_of_stmt_none {X T E Z : Type}
    (simComp : ℕ → X → E → ProbComp (T × Z)) (κ : ℕ)
    (ss : SigmaZKSimState X T E Z) (sf : ZKState X)
    (htr : ss.simTranscript = none) (hs : sf.stmt = none) :
    simEnsureTranscriptPMF simComp κ ss sf = PMF.pure (none, ss) := by
  simp only [simEnsureTranscriptPMF, htr, hs]
  cases ss.fcom with
  | idle => rfl
  | active _ ph => cases ph.recDelivered <;> simp

/-! ### Unified invariant, state map, and normalized-prover helper lemmas (`0 ∉ C`) -/

variable {W X T E Z : Type} (cfg : SigmaZKParams W X T E Z)

private def proverStmtNorm : ZKProverNormState W X T Z → Option X
  | .idle => none
  | .ready x _ | .sentCommitNorm x _ _ | .sentResp x _ _ => some x

private def proverSpent : ZKProverNormState W X T Z → Bool
  | .idle | .ready _ _ => false
  | .sentCommitNorm _ _ _ | .sentResp _ _ _ => true

private def spentNorm : RealNormState W X T E Z → Bool
  | ((p, _), _) => proverSpent p

private def proverRelNorm : ZKProverNormState W X T Z → Prop
  | .ready x w => cfg.rel w x
  | _ => True

private def verifierStmtInv (p : ZKProverNormState W X T Z) (v : ZKVerifierState X T E) : Prop :=
  match v with
  | .opened _ x _ | .done (some x) => proverStmtNorm p = some x
  | _ => True

private def invHonestNorm (C : Finset (Fin 2)) : RealNormState W X T E Z → Prop
  | ((p, v), _) => ((1 : Fin 2) ∈ C → v = .idle) ∧ proverRelNorm cfg p ∧ verifierStmtInv p v

private def repHonest : RealNormState W X T E Z → IdealState X T E Z
  | ((p, v), fc) =>
    let tr : Option (X × T × Z) := match p with
      | .sentCommitNorm x t z | .sentResp x t z => some (x, t, z)
      | _ => none
    let rs : Bool := match p with | .sentResp _ _ _ => true | _ => false
    let del : Bool := match v with | .done (some _) => true | _ => false
    ({ fcom := fc, verifier := v, simTranscript := tr, respSent := rs },
     { corrupt0 := false, stmt := proverStmtNorm p, delivered := del })

private theorem verifierStmtInv_of_stmt_eq {p p' : ZKProverNormState W X T Z}
    {v : ZKVerifierState X T E} (heq : proverStmtNorm p' = proverStmtNorm p)
    (hv : verifierStmtInv p v) : verifierStmtInv p' v := by
  cases v with
  | idle | committed _ => trivial
  | opened _ _ _ => simpa [verifierStmtInv, heq] using hv
  | done ox => cases ox with
    | none => trivial
    | some _ => simpa [verifierStmtInv, heq] using hv

private theorem ensureProverCommitNormPMF_support (κ : ℕ) {p : ZKProverNormState W X T Z}
    {fc : ValComState E} {mp : Option (X × T) × ZKProverNormState W X T Z}
    (hmp : mp ∈ (ensureProverCommitNormPMF cfg κ p fc).support) :
    (proverRelNorm cfg p → proverRelNorm cfg mp.2) ∧
    proverStmtNorm mp.2 = proverStmtNorm p ∧
    (∀ x t, mp.1 = some (x, t) → proverStmtNorm mp.2 = some x) ∧
    (proverSpent p = true → proverSpent mp.2 = true) := by
  cases p with
  | idle =>
    simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
    subst hmp; exact ⟨id, rfl, fun _ _ h => by simp at h, id⟩
  | sentCommitNorm _ _ _ | sentResp _ _ _ =>
    simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
    subst hmp; refine ⟨id, rfl, fun _ _ h => ?_, id⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h; simp [proverStmtNorm, h.1]
  | ready x w =>
    cases fc with
    | idle =>
      simp only [ensureProverCommitNormPMF, PMF.mem_support_pure_iff] at hmp
      subst hmp; exact ⟨id, rfl, fun _ _ h => by simp at h, id⟩
    | active e ph =>
      cases hrec : ph.recDelivered with
      | true =>
        simp only [ensureProverCommitNormPMF, hrec, ↓reduceIte, PMF.mem_support_map_iff] at hmp
        rcases hmp with ⟨tz, _, rfl⟩
        exact ⟨fun _ => trivial, rfl, fun _ _ h => by
          simp only [Option.some.injEq, Prod.mk.injEq] at h; simp [proverStmtNorm, h.1],
          fun _ => rfl⟩
      | false =>
        simp only [ensureProverCommitNormPMF, hrec, Bool.false_eq_true, ↓reduceIte,
          PMF.mem_support_pure_iff] at hmp
        subst hmp; exact ⟨id, rfl, fun _ _ h => by simp at h, id⟩

private theorem ensureProverCommitNormPMF_spent {simComp : ℕ → X → E → ProbComp (T × Z)}
    (κ : ℕ) {p : ZKProverNormState W X T Z} (v : ZKVerifierState X T E) (fc : ValComState E)
    (hsp : proverSpent p = true) :
    ∃ x t, ensureProverCommitNormPMF cfg κ p fc = PMF.pure (some (x, t), p) ∧
      simEnsureTranscriptPMF simComp κ (repHonest ((p, v), fc)).1 (repHonest ((p, v), fc)).2 =
        PMF.pure (some (x, t), (repHonest ((p, v), fc)).1) := by
  cases p with
  | idle | ready _ _ => simp [proverSpent] at hsp
  | sentCommitNorm x t _ | sentResp x t _ =>
    exact ⟨x, t, rfl, rfl⟩

private theorem ensureProverCommitNormPMF_unspent {simComp : ℕ → X → E → ProbComp (T × Z)}
    (κ : ℕ) {p : ZKProverNormState W X T Z} (v : ZKVerifierState X T E) (fc : ValComState E)
    (hsp : proverSpent p = false) (hrel : proverRelNorm cfg p) :
    (ensureProverCommitNormPMF cfg κ p fc = PMF.pure (none, p) ∧
      simEnsureTranscriptPMF simComp κ (repHonest ((p, v), fc)).1 (repHonest ((p, v), fc)).2 =
        PMF.pure (none, (repHonest ((p, v), fc)).1)) ∨
    (∃ x w e, p = .ready x w ∧ cfg.rel w x ∧
      ensureProverCommitNormPMF cfg κ p fc =
        ((cfg.proto κ).transcript w x e).map (fun tz =>
          (some (x, tz.1), .sentCommitNorm x tz.1 tz.2)) ∧
      simEnsureTranscriptPMF simComp κ (repHonest ((p, v), fc)).1 (repHonest ((p, v), fc)).2 =
        (simComp κ x e).eval.map (fun tz =>
          (some (x, tz.1),
            { (repHonest ((p, v), fc)).1 with simTranscript := some (x, tz.1, tz.2) }))) := by
  cases p with
  | sentCommitNorm _ _ _ | sentResp _ _ _ => simp [proverSpent] at hsp
  | idle =>
    exact Or.inl ⟨rfl, simEnsureTranscriptPMF_of_stmt_none simComp κ _ _ rfl rfl⟩
  | ready x w =>
    cases fc with
    | idle => exact Or.inl ⟨rfl, rfl⟩
    | active e ph =>
      by_cases hrec : ph.recDelivered = true
      · exact Or.inr ⟨x, w, e, rfl, hrel, by simp [ensureProverCommitNormPMF, hrec],
          by simp [simEnsureTranscriptPMF, repHonest, proverStmtNorm, hrec]⟩
      · exact Or.inl ⟨by simp [ensureProverCommitNormPMF, hrec],
          by simp [simEnsureTranscriptPMF, repHonest, hrec]⟩

private theorem ensureProverRespNormVal_spec (p : ZKProverNormState W X T Z)
    (fc : ValComState E) :
    let mp := ensureProverRespNormVal p fc
    (proverRelNorm cfg p → proverRelNorm cfg mp.2) ∧
    proverStmtNorm mp.2 = proverStmtNorm p ∧
    (proverSpent p = true → proverSpent mp.2 = true) ∧
    (proverSpent p = false → mp = (none, p)) := by
  cases p with
  | idle | ready _ _ => exact ⟨id, rfl, id, fun _ => rfl⟩
  | sentResp _ _ _ => exact ⟨id, rfl, id, fun h => by simp [proverSpent] at h⟩
  | sentCommitNorm _ _ _ =>
    cases fc with
    | idle => exact ⟨id, rfl, id, fun h => by simp [proverSpent] at h⟩
    | active _ ph =>
      by_cases hop : ph.openDelivered = true <;>
        simp [ensureProverRespNormVal, hop, proverRelNorm, proverStmtNorm, proverSpent]

private theorem ensureProverRespNormVal_sim (p : ZKProverNormState W X T Z)
    (v : ZKVerifierState X T E) (fc : ValComState E) :
    simEnsureResp (repHonest ((p, v), fc)).1 =
      ((ensureProverRespNormVal p fc).1,
        (repHonest (((ensureProverRespNormVal p fc).2, v), fc)).1) := by
  cases p with
  | idle | ready _ _ | sentResp _ _ _ => rfl
  | sentCommitNorm _ _ _ =>
    cases fc with
    | idle => rfl
    | active _ ph =>
      by_cases hop : ph.openDelivered = true <;>
        simp [ensureProverRespNormVal, simEnsureResp, repHonest, hop]

private theorem ideal_deliverResp_match (p : ZKProverNormState W X T Z) (e : E) (x' : X) (t' : T)
    (fc : ValComState E) (hv : verifierStmtInv p (.opened e x' t')) :
    fzkMembershipStepDeliver (repHonest ((p, .opened e x' t'), fc)).2 =
      (repHonest (((ensureProverRespNormVal p fc).2, .done (some x')), fc)).2 := by
  have hv' : proverStmtNorm p = some x' := hv
  have hstmt : proverStmtNorm (ensureProverRespNormVal p fc).2 = some x' := by
    cases p with
    | idle | ready _ _ | sentResp _ _ _ => exact hv'
    | sentCommitNorm _ _ _ =>
      cases fc with
      | idle => exact hv'
      | active _ ph =>
        cases hop : ph.openDelivered <;>
          simpa [ensureProverRespNormVal, hop, proverStmtNorm] using hv'
  simp [repHonest, fzkMembershipStepDeliver, hv', hstmt]

private theorem repHonest_verifier (p : ZKProverNormState W X T Z) (v : ZKVerifierState X T E)
    (fc : ValComState E) : (repHonest ((p, v), fc)).1.verifier = v := rfl

public section

/-- Unified dummy-adversary distinguishing bound when prover `0` is honest (`0 ∉ C`, covering both
`C = ∅` and `C = {1}`): error at most `δ κ`. -/
theorem advantage_sigmaZK_honestProver [DecidableRel cfg.rel] [DecidableEq X] [DecidableEq T]
    [DecidableEq Z] {simComp : ℕ → X → E → ProbComp (T × Z)} {δ : ℕ → ℝ≥0} (κ : ℕ)
    (C : Finset (Fin 2)) (h0 : (0 : Fin 2) ∉ C)
    (hcom : (cfg.proto κ).CommitRealizedBy (cfg.sampleCommit κ))
    (hhvzk : ∀ w x, cfg.rel w x → ∀ e,
      CloseTo ((cfg.proto κ).transcript w x e) (simComp κ x e).eval (δ κ))
    (Env : Environment 2 (ZKInput X W) (ZKOutput X)
      (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
      (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
    (z : List Bool) :
    advantage (sigmaZKProtocol cfg) (fzkMembership cfg.rel).toProtocol
      (dummyAdversary 2 (RoutedNetQ 2 (ZKInput X W) (SigmaZKFullNetQ X T E Z))
        (RoutedNetR (ZKOutput X) (SigmaZKFullNetR X T E Z)))
      (sigmaZKSim cfg simComp) C Env κ z ≤ δ κ := by
  let e₀ : E := (cfg.sampleChallenge κ).eval.support_nonempty.some
  have hreal := exec_real_eq_runWith cfg C Env κ z
  have hideal := exec_ideal_eq_runWith cfg simComp C Env κ z
  have hnorm := runWith_real_eq_realNorm cfg κ C e₀ hcom (Env κ z)
  have hclose : CloseTo
      ((ProbOracleComp.runWith (realNormStep cfg κ C) (Env κ z) ((.idle, .idle), .idle)).map
        Prod.fst)
      ((ProbOracleComp.runWith (idealStep cfg simComp κ C) (Env κ z)
        ({}, { corrupt0 := false })).map Prod.fst) (δ κ) := by
    have h := closeTo_runWith_oneShot
      (o₁ := realNormStep cfg κ C) (o₂ := idealStep cfg simComp κ C)
      (rep := repHonest) (inv := invHonestNorm cfg C) (spent := spentNorm) (ε := (δ κ : ℝ≥0∞))
      (hpres := ?_) (hmono := ?_) (hspent := ?_) (hunspent := ?_)
      (Env κ z) ((.idle, .idle), .idle) ⟨fun _ => rfl, trivial, trivial⟩
    · simpa [spentNorm, proverSpent, repHonest, proverStmtNorm] using h
    · -- `hpres`: `realNormStep` preserves `invHonestNorm`
      intro q ⟨⟨p, v⟩, fc⟩ ⟨hvC, hp, hv⟩ y hy
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | rq))
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, realNormStep, h0, ↓reduceIte] at hy
          cases inp <;> cases p <;> simp only [PMF.mem_support_pure_iff] at hy
          all_goals try (subst hy; exact ⟨hvC, hp, hv⟩)
          · rename_i x w
            by_cases hR : cfg.rel w x <;>
              simp only [hR, ↓reduceIte, PMF.mem_support_pure_iff] at hy <;> subst hy
            · refine ⟨hvC, hR, ?_⟩
              cases v with
              | idle | committed _ => trivial
              | opened _ _ _ => simp [verifierStmtInv, proverStmtNorm] at hv
              | done ox => cases ox <;> simp [verifierStmtInv, proverStmtNorm] at hv ⊢
            · exact ⟨hvC, trivial, hv⟩
        · simp only [Fin.mk_one, Fin.isValue] at hy
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact ⟨hvC, hp, hv⟩
          · simp only [realNormStep, h1, Fin.reduceEq, ↓reduceIte] at hy
            cases inp <;> [skip; cases v <;> try (rename_i ox; cases ox)] <;>
              (rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hvC, hp, hv⟩)
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hvC, hp, hv⟩
      · cases oq with
        | initChallenge =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact ⟨hvC, hp, hv⟩
          · simp only [realNormStep, h1, ↓reduceIte] at hy
            cases v with
            | idle =>
              rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨e, _, rfl⟩
              exact ⟨fun h1' => (h1 h1').elim, hp, trivial⟩
            | committed _ | opened _ _ _ | done _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hvC, hp, hv⟩
        | readCommit =>
          simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_map_iff] at hy
          rcases hy with ⟨mp, hmp, rfl⟩
          obtain ⟨hrel, hst, _, _⟩ := ensureProverCommitNormPMF_support cfg κ hmp
          exact ⟨hvC, hrel hp, verifierStmtInv_of_stmt_eq hst hv⟩
        | deliverCommit x t =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact ⟨hvC, hp, hv⟩
          · simp only [realNormStep, h1, h0, ↓reduceIte] at hy
            cases v with
            | committed e =>
              rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨mp, hmp, rfl⟩
              obtain ⟨hrel, _, hsome, _⟩ := ensureProverCommitNormPMF_support cfg κ hmp
              split_ifs with heq
              · exact ⟨fun h1' => (h1 h1').elim, hrel hp, hsome x t heq⟩
              · exact ⟨fun h1' => (h1 h1').elim, hrel hp, trivial⟩
            | idle | opened _ _ _ | done _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hvC, hp, hv⟩
        | readResp =>
          simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_pure_iff] at hy; subst hy
          obtain ⟨hrel, hst, _, _⟩ := ensureProverRespNormVal_spec cfg p fc
          exact ⟨hvC, hrel hp, verifierStmtInv_of_stmt_eq hst hv⟩
        | deliverResp z' =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact ⟨hvC, hp, hv⟩
          · simp only [realNormStep, h1, h0, ↓reduceIte] at hy
            cases v with
            | opened e x t =>
              obtain ⟨hrel, hst, _, _⟩ := ensureProverRespNormVal_spec cfg p fc
              by_cases hz : (ensureProverRespNormVal p fc).1 = some z'
              · by_cases hvf : (cfg.proto κ).verify x t e z' = true <;>
                  simp only [hz, hvf, ↓reduceIte, PMF.mem_support_pure_iff] at hy <;> subst hy
                · exact ⟨fun h1' => (h1 h1').elim, hrel hp, hst.trans hv⟩
                · exact ⟨fun h1' => (h1 h1').elim, hrel hp, trivial⟩
              · simp only [hz, ↓reduceIte, PMF.mem_support_pure_iff] at hy; subst hy
                exact ⟨fun h1' => (h1 h1').elim, hrel hp, hst.trans hv⟩
            | idle | committed _ | done _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hvC, hp, hv⟩
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; exact ⟨hvC, hp, hv⟩
    · -- `hmono`: `spentNorm` is monotone
      intro q ⟨⟨p, v⟩, fc⟩ _ hsp y hy
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | rq))
      · fin_cases i
        · cases p <;> simp_all [spentNorm, proverSpent, realNormStep]
        · simp only [Fin.mk_one, Fin.isValue] at hy
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact hsp
          · simp only [realNormStep, h1, Fin.reduceEq, ↓reduceIte] at hy
            cases inp with
            | prove _ _ => rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
            | query =>
              cases v with
              | idle | committed _ | opened _ _ _ =>
                rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
              | done ox =>
                cases ox <;> (rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp)
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
      · cases oq with
        | initChallenge =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact hsp
          · simp only [realNormStep, h1, ↓reduceIte] at hy
            cases v with
            | idle =>
              rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨_, _, rfl⟩; exact hsp
            | committed _ | opened _ _ _ | done _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
        | readCommit =>
          simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_map_iff] at hy
          rcases hy with ⟨mp, hmp, rfl⟩
          exact (ensureProverCommitNormPMF_support cfg κ hmp).2.2.2 hsp
        | deliverCommit x t =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact hsp
          · simp only [realNormStep, h1, h0, ↓reduceIte] at hy
            cases v with
            | committed e =>
              rcases (PMF.mem_support_map_iff _ _ _).mp hy with ⟨mp, hmp, rfl⟩
              split_ifs <;> exact (ensureProverCommitNormPMF_support cfg κ hmp).2.2.2 hsp
            | idle | opened _ _ _ | done _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
        | readResp =>
          simp only [realNormStep, h0, ↓reduceIte, PMF.mem_support_pure_iff] at hy; subst hy
          exact (ensureProverRespNormVal_spec cfg p fc).2.2.1 hsp
        | deliverResp z' =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp only [realNormStep, h1, ↓reduceIte, PMF.mem_support_pure_iff] at hy
            subst hy; exact hsp
          · simp only [realNormStep, h1, h0, ↓reduceIte] at hy
            cases v with
            | opened e x t =>
              split_ifs at hy <;> rw [PMF.mem_support_pure_iff] at hy <;> subst hy <;>
                exact (ensureProverRespNormVal_spec cfg p fc).2.2.1 hsp
            | idle | committed _ | done _ =>
              rw [PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
      · simp only [realNormStep, PMF.mem_support_pure_iff] at hy; subst hy; exact hsp
    · -- `hspent`: exact simulation after `spentNorm = true`
      intro q ⟨⟨p, v⟩, fc⟩ ⟨_, _, hv⟩ hsp
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | rq))
      · fin_cases i
        · cases p with
          | idle | ready _ _ => simp [spentNorm, proverSpent] at hsp
          | sentCommitNorm _ _ _ | sentResp _ _ _ =>
            cases inp <;> simp [realNormStep, idealStep, h0, repHonest, proverStmtNorm]
        · by_cases h1 : (1 : Fin 2) ∈ C
          · simp [realNormStep, idealStep, h1]
          · cases inp with
            | prove _ _ => simp [realNormStep, idealStep, h1]
            | query =>
              cases v with
              | idle | committed _ | opened _ _ _ => simp [realNormStep, idealStep, h1, repHonest]
              | done ox =>
                cases ox with
                | none => simp [realNormStep, idealStep, h1, repHonest]
                | some x' =>
                  have hv' : proverStmtNorm p = some x' := hv
                  simp [realNormStep, idealStep, h1, repHonest, hv']
      · simp [realNormStep, idealStep]
      · cases oq with
        | initChallenge =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [realNormStep, idealStep, h1]
          · cases v <;> simp [realNormStep, idealStep, h1, repHonest, PMF.map_comp,
              Function.comp_def]
        | readCommit =>
          obtain ⟨x, t, hr, hi⟩ := ensureProverCommitNormPMF_spent cfg (simComp := simComp) κ v fc
            hsp
          simp [realNormStep, idealStep, h0, hr, hi]
        | deliverCommit x' t' =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [realNormStep, idealStep, h1]
          · cases v with
            | committed e =>
              obtain ⟨x, t, hr, hi⟩ := ensureProverCommitNormPMF_spent cfg (simComp := simComp) κ
                (.committed e) fc hsp
              simp only [realNormStep, idealStep, h1, h0, ↓reduceIte, hr, hi, PMF.pure_map]
              split_ifs <;> rfl
            | idle | opened _ _ _ | done _ => simp [realNormStep, idealStep, h1, repHonest]
        | readResp =>
          have hsim := ensureProverRespNormVal_sim p v fc
          have hst := (ensureProverRespNormVal_spec cfg p fc).2.1
          simp only [realNormStep, idealStep, h0, ↓reduceIte, PMF.pure_map, hsim]
          congr 2; ext <;> simp [repHonest, hst]
        | deliverResp z' =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [realNormStep, idealStep, h1]
          · cases v with
            | opened e x' t' =>
              have hsim := ensureProverRespNormVal_sim p (.opened e x' t') fc
              have hst := (ensureProverRespNormVal_spec cfg p fc).2.1
              have hdel := ideal_deliverResp_match p e x' t' fc hv
              simp only [realNormStep, idealStep, repHonest_verifier, h1, h0, ↓reduceIte, hsim]
              by_cases hz : (ensureProverRespNormVal p fc).1 = some z'
              · by_cases hvf : (cfg.proto κ).verify x' t' e z' = true
                · simp only [hz, hvf, ↓reduceIte, PMF.pure_map, Prod.map_apply, id_eq, hdel]
                  simp [repHonest]
                · simp only [hz, hvf, ↓reduceIte, PMF.pure_map, Prod.map_apply, id_eq]
                  simp [repHonest, hst]
              · simp only [hz, ↓reduceIte, PMF.pure_map, Prod.map_apply, id_eq]
                simp [repHonest, hst]
            | idle | committed _ | done _ => simp [realNormStep, idealStep, h1, repHonest]
      · simp [realNormStep, idealStep, repHonest]
    · -- `hunspent`: exact except on the single `ready → sentCommitNorm` HVZK step
      intro q ⟨⟨p, v⟩, fc⟩ ⟨_, hp, hv⟩ hsp
      have hresp : ensureProverRespNormVal p fc = (none, p) :=
        (ensureProverRespNormVal_spec cfg p fc).2.2.2 hsp
      have hrespSim : simEnsureResp (repHonest ((p, v), fc)).1 =
          (none, (repHonest ((p, v), fc)).1) := by
        rw [ensureProverRespNormVal_sim, hresp]
      rcases q with ⟨i, inp⟩ | (⟨_, _⟩ | (oq | rq))
      · left
        fin_cases i
        · cases p with
          | sentCommitNorm _ _ _ | sentResp _ _ _ => simp [spentNorm, proverSpent] at hsp
          | ready _ _ => cases inp <;> simp [realNormStep, idealStep, h0, repHonest, proverStmtNorm,
              spentNorm, proverSpent]
          | idle =>
            cases inp with
            | query => simp [realNormStep, idealStep, h0, spentNorm, proverSpent]
            | prove x w =>
              by_cases hR : cfg.rel w x <;>
                simp [realNormStep, idealStep, h0, repHonest, proverStmtNorm, spentNorm,
                  proverSpent, hR]
        · by_cases h1 : (1 : Fin 2) ∈ C
          · simp [realNormStep, idealStep, h1, hsp]
          · cases inp with
            | prove _ _ => simp [realNormStep, idealStep, h1, hsp]
            | query =>
              cases v with
              | idle | committed _ | opened _ _ _ =>
                simp [realNormStep, idealStep, h1, repHonest, hsp]
              | done ox =>
                cases ox with
                | none => simp [realNormStep, idealStep, h1, repHonest, hsp]
                | some x' =>
                  have hv' : proverStmtNorm p = some x' := hv
                  simp [realNormStep, idealStep, h1, repHonest, hv', hsp]
      · left; simp [realNormStep, idealStep, hsp]
      · cases oq with
        | initChallenge =>
          left
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [realNormStep, idealStep, h1, hsp]
          · cases v <;> simp [realNormStep, idealStep, h1, repHonest, spentNorm,
              show proverSpent p = false from hsp, PMF.map_comp, Function.comp_def]
        | readCommit =>
          rcases ensureProverCommitNormPMF_unspent cfg (simComp := simComp) κ v fc hsp hp with
            ⟨hr, hi⟩ | ⟨x, w, e, rfl, hR, hr, hi⟩
          · left; simp [realNormStep, idealStep, h0, hr, hi, hsp]
          · right
            refine ⟨fun y hy => ?_, ?_⟩
            · simp only [realNormStep, h0, ↓reduceIte, hr, PMF.map_comp,
                PMF.mem_support_map_iff] at hy
              rcases hy with ⟨_, _, rfl⟩; rfl
            · simp only [realNormStep, idealStep, h0, ↓reduceIte, hr, hi, PMF.map_comp,
                Function.comp_def, Prod.map_apply, id_eq]
              exact (hhvzk w x hR e).map _
        | deliverCommit x' t' =>
          by_cases h1 : (1 : Fin 2) ∈ C
          · left; simp [realNormStep, idealStep, h1, hsp]
          · cases v with
            | committed e =>
              rcases ensureProverCommitNormPMF_unspent cfg (simComp := simComp) κ (.committed e)
                  fc hsp hp with ⟨hr, hi⟩ | ⟨x, w, e', rfl, hR, hr, hi⟩
              · left; simp [realNormStep, idealStep, repHonest_verifier, h1, h0, hr, hi, hsp]
              · right
                refine ⟨fun y hy => ?_, ?_⟩
                · simp only [realNormStep, h1, h0, ↓reduceIte, hr, PMF.map_comp,
                    PMF.mem_support_map_iff] at hy
                  rcases hy with ⟨_, _, rfl⟩
                  dsimp only [Function.comp_apply]; split_ifs <;> rfl
                · simp only [realNormStep, idealStep, h1, h0, ↓reduceIte, hr, hi, PMF.map_comp]
                  let s0 : IdealState X T E Z := repHonest ((.ready x w, .committed e), fc)
                  let ss0 := s0.1
                  let sf0 := s0.2
                  have hfn :
                      (Prod.map id (repHonest (W := W)) ∘
                        (fun mp => if mp.1 = some (x', t') then
                            ((.inr (.inl .ack) :
                                ExecSpec W X T E Z (.inr (.inr (.inl (.deliverCommit x' t'))))),
                              ((mp.2, .opened e x' t'), ValComState.applyOpen fc))
                          else (.inr (.inl .ack), ((mp.2, .committed e), fc))) ∘
                        fun tz : T × Z => (some (x, tz.1), .sentCommitNorm x tz.1 tz.2)) =
                      ((fun ms : Option (X × T) × SigmaZKSimState X T E Z =>
                          if ms.1 = some (x', t') then
                            (.inr (.inl .ack),
                              ({ ms.2 with
                                  fcom := ValComState.applyOpen ms.2.fcom,
                                  verifier := .opened e x' t' }, sf0))
                          else (.inr (.inl .ack), (ms.2, sf0))) ∘
                        fun tz : T × Z =>
                          (some (x, tz.1),
                            { ss0 with simTranscript := some (x, tz.1, tz.2) })) := by
                    funext tz; dsimp only [Function.comp_def, Prod.map_apply, id_eq, ss0, sf0]
                    split_ifs <;> rfl
                  rw [hfn]
                  exact (hhvzk w x hR e').map _
            | idle | opened _ _ _ | done _ =>
              left; simp [realNormStep, idealStep, h1, repHonest, hsp]
        | readResp =>
          left; simp [realNormStep, idealStep, h0, hresp, hrespSim, hsp]
        | deliverResp z' =>
          left
          by_cases h1 : (1 : Fin 2) ∈ C
          · simp [realNormStep, idealStep, h1, hsp]
          · cases v <;> simp [realNormStep, idealStep, repHonest_verifier, h1, h0, hresp, hrespSim,
              hsp]
      · left; simp [realNormStep, idealStep, repHonest, spentNorm,
          show proverSpent p = false from hsp]
  unfold advantage
  rw [← Game.closeTo_iff_advantage_le]
  simp only [h0, decide_false] at hideal
  rw [hreal, hideal, hnorm]
  exact hclose

end

end Cslib.Crypto.Protocols.UC.SigmaZKInternal
