/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Crypto.Protocols.AnonymousToken.ACT
import CslibFrontier.Crypto.Protocols.AnonymousToken.IHAT

/-!
# Regressions and boundary witnesses for abstract IHAT and ACT games

Exercises `Cslib.Crypto.AnonymousToken.IHAT` and `Cslib.Crypto.AnonymousToken.ACT` through ordinary
module imports:

* **IHAT**:
  * a concrete `toyScheme` satisfying modular `IHAT.Scheme.Correct` (`IssueCorrect` +
    `RedeemCorrect`) and `IHAT.Scheme.NullifierDeterministic`;
  * a concrete `IHAT-OMUF` forger winning with probability `1` on an accepting scheme, paired with
    boundary rejections for duplicate nullifiers, empty Anchor Sets, and `maxShows = 0`;
  * a concrete `IHAT-ChalBind` MitM adversary winning with probability `1` on a challenge-malleable
    scheme sharing the same `Types` interface, a boundary check verifying that replaying a
    redemption under a permuted Anchor Set (`[2, 1]` vs. `[1, 2]`) does not win `chalBindAccept`,
    and a regression witness verifying that `chalBindOracle`'s `.clientRedeem` rejects duplicate
    (`[1, 1]`) and empty (`[]`) Anchor Sets without logging or breaking `ChallengeBinding` even on
    a set-canonicalizing scheme ignoring duplicate entries in `params.anchors`;
  * a concrete `IHAT-UNLINK` distinguisher achieving advantage `1` on an issuer-leaking scheme,
    plus admissibility-guard witnesses showing split-view Anchor Set probes (`pk ∉ anchors`) and
    out-of-range `showIndex ≥ maxShows` probes are rejected with zero advantage even on that leaky
    scheme;
  * a degenerate `RedeemDistIndep` scheme with one constant request and nullifier, instantiating
    `advantage_unlinkExperiment_eq_zero_of_redeemDistIndep`, and a proof that the correct multishow
    `toyScheme` does not satisfy `RedeemDistIndep`.
* **ACT**:
  * a concrete `toyActScheme` satisfying modular multi-round `ACT.Scheme.Correct` (`IssueCorrect` +
    `SpendCorrect` + `RefundCorrect`) plus a two-round `ReachableToken` balance witness;
  * a concrete `ACT-CONS` forger winning with probability `1` on an unsound scheme and refuting
    `CreditConserving` (`not_creditConserving_toyActScheme`), paired with double-spend rejection
    and one-shot `refund` handle checks;
  * a concrete `ACT-ChalBind` MitM adversary winning with probability `1` on a challenge-ignoring
    scheme sharing the same `Types` interface and refuting `ChallengeBinding`
    (`not_challengeBinding_malleableActScheme`);
  * a concrete `ACT-UNLINK` balance-leaking distinguisher achieving advantage `1`, paired with
    dual-world balance-depletion (`debit > min(bal₀, bal₁)`), `maxCredit` overflow, and concurrent
    `HeldForUpdate` stalling witnesses.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.AnonymousTokenGames

open Cslib Cslib.Crypto Cslib.Probability

/-! ## IHAT regressions and boundary witnesses -/

section IHATTests

open Cslib.Crypto.AnonymousToken.IHAT

/-! ### 1. Honest IHAT scheme satisfying modular `Correct` and `NullifierDeterministic` -/

/-- Carrier types for the deterministic toy IHAT scheme. -/
private abbrev toyTypes : Types where
  PK := ℕ
  SK := ℕ
  Context := ℕ
  Challenge := ℕ
  Nullifier := ℕ × ℕ × ℕ × ℕ
  PendingToken := ℕ
  Token := ℕ × ℕ
  IssueRequest := ℕ
  IssueResponse := ℕ × ℕ
  RedeemRequest := ℕ × ℕ × ℕ × ℕ × ℕ

/-- Simple deterministic toy IHAT scheme: `Token := (pk, ctxIss)`, `RedeemRequest := (pk, ctxIss,
ctxRed, chal, showIndex)`, `Nullifier := (pk, ctxIss, ctxRed, showIndex)`. -/
private def toyScheme : Scheme toyTypes where
  keyGen := pure ⟨1, 1⟩
  issueReq ctxIss := pure (ctxIss, ctxIss)
  issueResp sk _req ctxIss := pure (some (sk, ctxIss))
  finalizeIssue pend pk ctxIss resp :=
    if pend = ctxIss ∧ resp = (pk, ctxIss) then some (pk, ctxIss) else none
  redeemReq tok params showIndex :=
    if validAnchorSet params.anchors = true ∧ tok.1 ∈ params.anchors ∧
        tok.2 = params.ctxIss ∧ showIndex < params.maxShows
    then pure (some (tok.1, params.ctxIss, params.ctxRed, params.chal, showIndex))
    else pure none
  verifyRedeem params rreq :=
    let (pk, cIss, cRed, ch, idx) := rreq
    if validAnchorSet params.anchors = true ∧ pk ∈ params.anchors ∧
        cIss = params.ctxIss ∧ cRed = params.ctxRed ∧ ch = params.chal ∧ idx < params.maxShows
    then some (pk, cIss, cRed, idx)
    else none

private theorem toyScheme_honestIssue_eq {kp ctxIss tok}
    (hiss : toyScheme.HonestIssue kp ctxIss tok) :
    kp = ⟨1, 1⟩ ∧ tok = (1, ctxIss) := by
  cases hiss with
  | intro hkey hreq hresp hfin =>
    simp only [toyScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq, Option.some.injEq] at hkey hreq hresp
    rcases hreq with ⟨rfl, rfl⟩
    subst hkey hresp
    simp only [toyScheme, and_self, ↓reduceIte, Option.some.injEq] at hfin
    exact ⟨rfl, hfin.symm⟩

private theorem toyScheme_issueCorrect : toyScheme.IssueCorrect where
  issueResp_isSome _ _ hresp := by
    simp only [toyScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresp
    exact ⟨_, hresp⟩
  finalizeIssue_isSome {kp ctxIss pending req resp} hkey hreq hresp := by
    simp only [toyScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Prod.mk.injEq, Option.some.injEq] at hkey hreq hresp
    rcases hreq with ⟨rfl, rfl⟩
    subst hkey hresp
    exact ⟨(1, req), by simp [toyScheme]⟩

private theorem toyScheme_redeemCorrect : toyScheme.RedeemCorrect where
  redeemReq_isSome hiss hval hrreq := by
    obtain ⟨rfl, rfl⟩ := toyScheme_honestIssue_eq hiss
    have hcond :
        validAnchorSet _ = true ∧ (1 : ℕ) ∈ _ ∧ _ = _ ∧ _ < _ :=
      ⟨hval.validAnchors, hval.issuer_mem, hval.ctxIss_eq.symm, hval.showIndex_lt⟩
    simp only [toyScheme, hcond, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hrreq
    exact ⟨_, hrreq⟩
  verifyRedeem_isSome {kp ctxIss tok params showIndex rreq} hiss hval hrreq := by
    obtain ⟨rfl, rfl⟩ := toyScheme_honestIssue_eq hiss
    have hcond :
        validAnchorSet params.anchors = true ∧ (1 : ℕ) ∈ params.anchors ∧
          ctxIss = params.ctxIss ∧ showIndex < params.maxShows :=
      ⟨hval.validAnchors, hval.issuer_mem, hval.ctxIss_eq.symm, hval.showIndex_lt⟩
    simp only [toyScheme, hcond, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hrreq
    subst hrreq
    exact ⟨(1, params.ctxIss, params.ctxRed, showIndex),
      by simp [toyScheme, hval.validAnchors, hval.issuer_mem, hval.showIndex_lt]⟩

private theorem toyScheme_correct : toyScheme.Correct :=
  ⟨toyScheme_issueCorrect, toyScheme_redeemCorrect⟩

private theorem toyScheme_nullifierDeterministic : toyScheme.NullifierDeterministic := by
  intro tok p₁ p₂ showIndex rreq₁ rreq₂ nf₁ nf₂ hci hcr hr₁ hr₂ hv₁ hv₂
  simp only [toyScheme] at hr₁ hr₂ hv₁ hv₂
  split_ifs at hr₁ with h1
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hr₁
    subst hr₁
    split_ifs at hr₂ with h2
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hr₂
      subst hr₂
      split_ifs at hv₁ with hv1'
      · split_ifs at hv₂ with hv2'
        · simp only [Option.some.injEq] at hv₁ hv₂
          subst hv₁ hv₂
          simp [hci, hcr]
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hr₂
  · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff, reduceCtorEq] at hr₁

/-! ### 2. `IHAT-OMUF` satisfiability and boundary guards -/

/-- Forger making 0 issuance queries and submitting one forged redemption on `toyScheme`. -/
private def toyOmufForger : OmufAdversary toyTypes 1 :=
  fun pks =>
    pure
      { anchors := [pks ⟨0, by omega⟩]
        ctxIss := 0
        ctxRed := 0
        maxShows := 1
        redemptions := [⟨(pks ⟨0, by omega⟩, 0, 0, 42, 0), 42⟩] }

private theorem succProbability_toyOmufForger :
    Experiment.succProbability (omufExperiment toyScheme 1 toyOmufForger) = 1 := by
  have heval : ProbComp.eval (omufExperiment toyScheme 1 toyOmufForger) = PMF.pure true := by
    simp [omufExperiment, OracleComp.replicateFin_succ, OracleComp.replicateFin_zero, toyScheme,
      toyOmufForger, omufAccept, OmufOutput.redeemParams, allHonestAnchors, validAnchorSet,
      OmufState.budgetOn, OmufState.issuedCount]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Boundary check: duplicate nullifiers are rejected even when `redemptions.length > 0`. -/
private theorem omufAccept_rejects_duplicate_nullifiers :
    omufAccept toyScheme (fun _ : Fin 1 => (1 : ℕ)) ⟨[]⟩
      { anchors := [1]
        ctxIss := 0
        ctxRed := 0
        maxShows := 1
        redemptions := [⟨(1, 0, 0, 1, 0), 1⟩, ⟨(1, 0, 0, 2, 0), 2⟩] } = false := by
  decide

/-- Deliberately permissive request and verifier, isolating the game's own guards. -/
private def permissiveScheme : Scheme toyTypes :=
  { toyScheme with
    redeemReq := fun _ _ _ => pure (some (1, 0, 0, 1, 0))
    verifyRedeem := fun _ _ => some (1, 0, 0, 0) }

/-- Two distinct legal show indices collide if the verifier returns a constant nullifier. -/
private theorem showPairFailure_boundary :
    let params : RedeemParams toyTypes := ⟨[1], 0, 0, 1, 2⟩
    ProbComp.eval (permissiveScheme.showPairFailure (1, 0) params params 0 1) = PMF.pure true ∧
    ProbComp.eval (toyScheme.showPairFailure (1, 0) params params 0 1) = PMF.pure false := by
  simp [Scheme.showPairFailure, permissiveScheme, toyScheme, validAnchorSet]

/-- Boundary check with a positive control differing from either rejected input in one field. -/
private theorem omufAccept_rejects_zero_maxShows_and_empty_anchors :
    omufAccept permissiveScheme (fun _ : Fin 1 => (1 : ℕ)) ⟨[]⟩
        { anchors := [1], ctxIss := 0, ctxRed := 0, maxShows := 0,
          redemptions := [⟨(1, 0, 0, 1, 0), 1⟩] } = false ∧
      omufAccept permissiveScheme (fun _ : Fin 1 => (1 : ℕ)) ⟨[]⟩
        { anchors := [], ctxIss := 0, ctxRed := 0, maxShows := 1,
          redemptions := [⟨(1, 0, 0, 1, 0), 1⟩] } = false ∧
      omufAccept permissiveScheme (fun _ : Fin 1 => (1 : ℕ)) ⟨[]⟩
        { anchors := [1], ctxIss := 0, ctxRed := 0, maxShows := 1,
          redemptions := [⟨(1, 0, 0, 1, 0), 1⟩] } = true := by
  decide

/-! ### 3. `IHAT-ChalBind` satisfiability and Anchor-Set permutation invariance -/

/-- Scheme identical to `toyScheme` except `verifyRedeem` ignores `params.chal`
(challenge-malleable), reusing the exact same `toyTypes` interface. -/
private def malleableScheme : Scheme toyTypes :=
  { toyScheme with
    verifyRedeem := fun params rreq =>
      let (pk, cIss, cRed, _ch, idx) := rreq
      if validAnchorSet params.anchors = true ∧ pk ∈ params.anchors ∧
          cIss = params.ctxIss ∧ cRed = params.ctxRed ∧ idx < params.maxShows
      then some (pk, cIss, cRed, idx)
      else none }

/-- MitM relayer triggers one honest client issuance and redemption for `chal = 1`, then replays
the exact same redemption request under `chal = 2`. -/
private def toyChalBindAdversary : ChalBindAdversary toyTypes 1 :=
  fun pks =>
    show ProbOracleComp (chalBindReply toyTypes (N := 1)) _ from do
      let _ ← ProbOracleComp.query (spec := chalBindReply toyTypes (N := 1))
        (ChalBindQuery.clientIssue ⟨0, by omega⟩ 0)
      let rreq? ← ProbOracleComp.query (spec := chalBindReply toyTypes (N := 1))
        (ChalBindQuery.clientRedeem 0 [pks ⟨0, by omega⟩] 0 1 0 1)
      let rreq := rreq?.getD (0, 0, 0, 0, 0)
      return
        { params := ⟨[pks ⟨0, by omega⟩], 0, 0, 2, 1⟩
          req := rreq }

private theorem succProbability_toyChalBindAdversary :
    Experiment.succProbability
      (chalBindExperiment malleableScheme 1 toyChalBindAdversary) = 1 := by
  have heval :
      ProbComp.eval (chalBindExperiment malleableScheme 1 toyChalBindAdversary) =
        PMF.pure true := by
    simp [chalBindExperiment, OracleComp.replicateFin_succ, OracleComp.replicateFin_zero,
      malleableScheme, toyScheme, toyChalBindAdversary, chalBindOracle, chalBindAccept,
      allHonestAnchors, validAnchorSet]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Boundary check: replaying an honest redemption under a permuted Anchor Set (`[2, 1]` vs.
`[1, 2]`) does not win `chalBindAccept`, because Anchor Sets are compared up to `List.Perm`. -/
private theorem chalBindAccept_rejects_permuted_anchors :
    chalBindAccept toyScheme (fun k : Fin 2 => k.val + 1)
      { tokens := []
        honestNullifiers := [(1, 0, 0, 0)]
        logged := [⟨(1, 0, 0, 0), ⟨[1, 2], 0, 0, 1, 1⟩⟩] }
      { params := ⟨[2, 1], 0, 0, 1, 1⟩
        req := (1, 0, 0, 1, 0) } = false := by
  decide

/-- Set-canonicalizing variant of `toyScheme` whose `redeemReq` and `verifyRedeem` ignore duplicate
entries in `params.anchors` (checking only non-emptiness and membership, not `Nodup`). -/
private def setCanonScheme : Scheme toyTypes :=
  { toyScheme with
    redeemReq := fun tok params showIndex =>
      if !params.anchors.isEmpty ∧ tok.1 ∈ params.anchors ∧
          tok.2 = params.ctxIss ∧ showIndex < params.maxShows
      then pure (some (tok.1, params.ctxIss, params.ctxRed, params.chal, showIndex))
      else pure none
    verifyRedeem := fun params rreq =>
      let (pk, cIss, cRed, ch, idx) := rreq
      if !params.anchors.isEmpty ∧ pk ∈ params.anchors ∧
          cIss = params.ctxIss ∧ cRed = params.ctxRed ∧ ch = params.chal ∧ idx < params.maxShows
      then some (pk, cIss, cRed, idx)
      else none }

/-- Non-vacuity check: `setCanonScheme` itself accepts duplicate anchors `[1, 1]` in both
`redeemReq` and `verifyRedeem`. -/
private theorem setCanonScheme_accepts_dup_anchors :
    setCanonScheme.redeemReq (1, 0) ⟨[1, 1], 0, 0, 1, 1⟩ 0 = pure (some (1, 0, 0, 1, 0)) ∧
      setCanonScheme.verifyRedeem ⟨[1, 1], 0, 0, 1, 1⟩ (1, 0, 0, 1, 0) = some (1, 0, 0, 0) := by
  simp [setCanonScheme]

/-- Regression witness: `chalBindOracle`'s `.clientRedeem` rejects duplicate anchors `[1, 1]`
and empty anchors `[]` by returning `none` with state unchanged (not adding to `honestNullifiers`
or `logged`). The empty and singleton cases use the same permissive request algorithm. -/
private theorem chalBindOracle_rejects_dup_and_empty_anchors :
    let st : ChalBindState toyTypes := ⟨[⟨1, 0, (1, 0)⟩], [], []⟩
    ProbComp.eval ((chalBindOracle setCanonScheme (fun _ : Fin 1 => ⟨1, 1⟩)
        (.clientRedeem 0 [1, 1] 0 1 0 1)).run st) = PMF.pure (none, st) ∧
      ProbComp.eval ((chalBindOracle permissiveScheme (fun _ : Fin 1 => ⟨1, 1⟩)
        (.clientRedeem 0 [] 0 1 0 1)).run st) = PMF.pure (none, st) ∧
      ProbComp.eval ((chalBindOracle permissiveScheme (fun _ : Fin 1 => ⟨1, 1⟩)
        (.clientRedeem 0 [1] 0 1 0 1)).run st) =
        PMF.pure (some (1, 0, 0, 1, 0), { st with
          honestNullifiers := [(1, 0, 0, 0)]
          logged := [⟨(1, 0, 0, 0), ⟨[1], 0, 0, 1, 1⟩⟩] }) := by
  simp [chalBindOracle, validAnchorSet, permissiveScheme]

/-- Replay adversary attempting to trigger `.clientRedeem` with duplicate anchors `[pk0, pk0]`
and then win `chalBindAccept` under deduplicated `[pk0]`. -/
private def dupAnchorChalBindAdversary : ChalBindAdversary toyTypes 1 :=
  fun pks =>
    show ProbOracleComp (chalBindReply toyTypes (N := 1)) _ from do
      let _ ← ProbOracleComp.query (spec := chalBindReply toyTypes (N := 1))
        (ChalBindQuery.clientIssue ⟨0, by omega⟩ 0)
      let pk0 := pks ⟨0, by omega⟩
      let rreq? ← ProbOracleComp.query (spec := chalBindReply toyTypes (N := 1))
        (ChalBindQuery.clientRedeem 0 [pk0, pk0] 0 1 0 1)
      let rreq := rreq?.getD (pk0, 0, 0, 1, 0)
      return
        { params := ⟨[pk0], 0, 0, 1, 1⟩
          req := rreq }

/-- Regression witness: `dupAnchorChalBindAdversary` cannot falsely break `setCanonScheme` in
`chalBindExperiment`, because `.clientRedeem` rejects `[pk0, pk0]` before logging. -/
private theorem succProbability_dupAnchorChalBindAdversary_zero :
    Experiment.succProbability
      (chalBindExperiment setCanonScheme 1 dupAnchorChalBindAdversary) = 0 := by
  have heval :
      ProbComp.eval (chalBindExperiment setCanonScheme 1 dupAnchorChalBindAdversary) =
        PMF.pure false := by
    simp [chalBindExperiment, OracleComp.replicateFin_succ, OracleComp.replicateFin_zero,
      setCanonScheme, toyScheme, dupAnchorChalBindAdversary, chalBindOracle, chalBindAccept,
      allHonestAnchors, validAnchorSet]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- `dupAnchorChalBindAdversary` does not break `ChallengeBinding` on `setCanonScheme`. -/
private theorem challengeBinding_setCanonScheme_dupAnchorAdversary :
    ChallengeBinding (T := fun _ => toyTypes) (fun _ => setCanonScheme) (fun _ => 1)
      (Adversary := Unit) (fun _ _ => dupAnchorChalBindAdversary) (fun _ => True) := by
  refine ⟨⟨(), trivial⟩, fun _ _ => negligible_zero.congr fun _ => ?_⟩
  simpa [Game.advantage_pure_false, Experiment.succProbability] using
    succProbability_dupAnchorChalBindAdversary_zero.symm

/-- `OneMoreUnforgeable` holds against all adversaries for a scheme that rejects every request. -/
private theorem oneMoreUnforgeable_rejectingScheme :
    OneMoreUnforgeable (T := fun _ => toyTypes)
      (fun _ => { toyScheme with verifyRedeem := fun _ _ => none }) (fun _ => 1)
      (Adversary := ∀ _ : ℕ, OmufAdversary toyTypes 1) id (fun _ => True) := by
  refine ⟨⟨fun _ => toyOmufForger, trivial⟩, fun A _ => negligible_zero.congr fun n => ?_⟩
  simpa [Game.advantage_pure_false, Experiment.succProbability] using
    (succProbability_omufExperiment_eq_zero_of_no_verify
      { toyScheme with verifyRedeem := fun _ _ => none } (fun _ _ => rfl) 1 (A n)).symm

/-- One index with no contexts leaves no OMUF adversary, and `OneMoreUnforgeable` then fails. -/
private theorem not_oneMoreUnforgeable_of_isEmpty_context {T : ℕ → Types}
    [∀ n, DecidableEq (T n).PK] [∀ n, DecidableEq (T n).Context]
    [∀ n, DecidableEq (T n).Nullifier] (F : ∀ n, Scheme (T n)) (N : ℕ → ℕ)
    {Adversary : Type} (toAdv : Adversary → ∀ n, OmufAdversary (T n) (N n))
    (Admissible : Adversary → Prop) (n : ℕ) [IsEmpty (T n).Context] :
    ¬ OneMoreUnforgeable F N toAdv Admissible := by
  rintro ⟨⟨A, _⟩, _⟩
  obtain ⟨kp, _⟩ := (ProbComp.eval (F n).keyGen).support_nonempty
  obtain ⟨⟨out, _⟩, _⟩ := (ProbComp.eval (((toAdv A n fun _ => kp.pk).runState
    (omufOracle (F n) fun _ => kp)).run ⟨[]⟩)).support_nonempty
  exact isEmptyElim out.ctxIss

/-- One index with no challenges leaves no `IHAT-ChalBind` adversary, and `ChallengeBinding` then
fails. -/
private theorem not_challengeBinding_of_isEmpty_challenge {T : ℕ → Types}
    [∀ n, DecidableEq (T n).PK] [∀ n, DecidableEq (T n).Context]
    [∀ n, DecidableEq (T n).Challenge] [∀ n, DecidableEq (T n).Nullifier]
    (F : ∀ n, Scheme (T n)) (N : ℕ → ℕ) {Adversary : Type}
    (toAdv : Adversary → ∀ n, ChalBindAdversary (T n) (N n)) (Admissible : Adversary → Prop)
    (n : ℕ) [IsEmpty (T n).Challenge] : ¬ ChallengeBinding F N toAdv Admissible := by
  rintro ⟨⟨A, _⟩, _⟩
  obtain ⟨kp, _⟩ := (ProbComp.eval (F n).keyGen).support_nonempty
  obtain ⟨⟨out, _⟩, _⟩ := (ProbComp.eval (((toAdv A n fun _ => kp.pk).runState
    (chalBindOracle (F n) fun _ => kp)).run ⟨[], [], []⟩)).support_nonempty
  exact isEmptyElim out.params.chal

/-! ### 4. `IHAT-UNLINK`: issuer-leaking attack, admissibility guards, and idealized perfection -/

/-- Distinguisher against `toyScheme`: issues tokens under Anchors `1` and `2`, challenges on
`anchors = [1, 2]`, and checks whether the returned redemption exposes Anchor `2`. -/
private def leakyIssuerAdversary : UnlinkAdversary toyTypes :=
  show ProbOracleComp (unlinkReply toyTypes) Bool from do
    let (pid0, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 1 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid0 (1, 0))
    let (pid1, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 2 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid1 (2, 0))
    let rreq? ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.challenge 0 1 [1, 2] 0 7 0 0 1)
    return match rreq? with
      | some (pk, _, _, _, _) => decide (pk = 2)
      | none => false

private theorem advantage_leakyIssuerAdversary :
    Experiment.advantage
      (unlinkExperiment toyScheme leakyIssuerAdversary false)
      (unlinkExperiment toyScheme leakyIssuerAdversary true) = 1 := by
  have h0 : ProbComp.eval (unlinkExperiment toyScheme leakyIssuerAdversary false) =
      PMF.pure false := by
    simp only [unlinkExperiment, leakyIssuerAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  have h1 : ProbComp.eval (unlinkExperiment toyScheme leakyIssuerAdversary true) =
      PMF.pure true := by
    simp only [unlinkExperiment, leakyIssuerAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  simp [Experiment.advantage, Game.advantage, Game.succProbability, h0, h1]

/-- Boundary witness: split-view Anchor Set probe (`anchors = [1]`, excluding Anchor `2`) and
out-of-range `showIndex ≥ maxShows` probe both return `none` and yield `0` advantage even on
`toyScheme`. -/
private def splitViewAndRangeProbeAdversary : UnlinkAdversary toyTypes :=
  show ProbOracleComp (unlinkReply toyTypes) Bool from do
    let (pid0, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 1 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid0 (1, 0))
    let (pid1, _) ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueStart 2 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.issueFinish pid1 (2, 0))
    let rSplit? ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.challenge 0 1 [1] 0 7 0 0 1)
    let rRange? ← ProbOracleComp.query (spec := unlinkReply toyTypes)
      (UnlinkQuery.challenge 0 1 [1, 2] 0 7 0 1 1)
    return rSplit?.isSome || rRange?.isSome

private theorem advantage_splitViewAndRangeProbe_zero :
    Experiment.advantage
      (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary false)
      (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary true) = 0 := by
  have h0 : ProbComp.eval (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary false) =
      PMF.pure false := by
    simp only [unlinkExperiment, splitViewAndRangeProbeAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  have h1 : ProbComp.eval (unlinkExperiment toyScheme splitViewAndRangeProbeAdversary true) =
      PMF.pure false := by
    simp only [unlinkExperiment, splitViewAndRangeProbeAdversary, ProbOracleComp.runState_bind,
      ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
      StateT.run_pure]
    simp [StateT.run, unlinkOracle, toyScheme, challengeAdmissible, validAnchorSet,
      preservesChallengePattern]
  simp [Experiment.advantage, h0, h1]

/-- Carrier types for the degenerate constant-request scheme. -/
private abbrev idealUnlinkTypes : Types where
  PK := ℕ
  SK := ℕ
  Context := ℕ
  Challenge := ℕ
  Nullifier := ℕ
  PendingToken := Unit
  Token := Unit
  IssueRequest := Unit
  IssueResponse := Unit
  RedeemRequest := Unit

/-- Degenerate scheme with one constant request and nullifier, so a verifier rejecting repeated
nullifiers would accept only one redemption. -/
private def idealUnlinkScheme : Scheme idealUnlinkTypes where
  keyGen := pure ⟨0, 0⟩
  issueReq _ := pure ((), ())
  issueResp _ _ _ := pure (some ())
  finalizeIssue _ _ _ _ := some ()
  redeemReq _ _ _ := pure (some ())
  verifyRedeem _ _ := some 0

private theorem advantage_idealUnlinkScheme_zero (A : UnlinkAdversary idealUnlinkTypes) :
    Experiment.advantage (unlinkExperiment idealUnlinkScheme A false)
      (unlinkExperiment idealUnlinkScheme A true) = 0 :=
  advantage_unlinkExperiment_eq_zero_of_redeemDistIndep idealUnlinkScheme
    (fun _ _ _ _ _ _ _ => rfl) A

/-- The correct, nullifier-deterministic `toyScheme` gives show indices `0` and `1` of one token
different nullifiers, so it does not satisfy `RedeemDistIndep`. -/
private theorem not_redeemDistIndep_toyScheme : ¬ RedeemDistIndep toyScheme := fun hind => by
  have h := hind.nullifier_eq toyScheme_nullifierDeterministic
    (tok₀ := (1, 0)) (tok₁ := (1, 0)) (params := ⟨[1], 0, 0, 0, 2⟩) (i₀ := 0) (i₁ := 1)
    (rreq₀ := (1, 0, 0, 0, 0)) (rreq₁ := (1, 0, 0, 0, 1)) (nf₀ := (1, 0, 0, 0))
    (nf₁ := (1, 0, 0, 1)) (by decide) (by decide) (by simp [toyScheme, validAnchorSet])
    (by simp [toyScheme, validAnchorSet]) (by decide) (by decide)
  simp at h

end IHATTests

/-! ## ACT regressions and boundary witnesses -/

section ACTTests

open Cslib.Crypto.AnonymousToken.ACT

/-! ### 5. Honest ACT scheme satisfying modular multi-round `ACT.Scheme.Correct` -/

/-- Carrier types for the deterministic toy ACT scheme. -/
private abbrev toyActTypes : Types where
  PK := ℕ
  VK := ℕ
  SK := ℕ
  Context := ℕ
  Challenge := ℕ
  Nullifier := ℕ
  PendingToken := ℕ
  Token := ℕ × ℕ
  PendingSpend := ℕ
  RefundState := ℕ
  IssueRequest := ℕ
  IssueResponse := ℕ
  SpendRequest := ℕ × ℕ × ℕ × ℕ
  SpendResponse := ℕ

/-- Simple deterministic toy ACT scheme with `maxCredit = 12`:
`Token := (bal, nf)`, `PendingSpend := remBal`, `SpendRequest := (nf, debit, chal, oldBal)`. -/
private def toyActScheme : Scheme toyActTypes where
  maxCredit := 12
  maxCredit_pos := by decide
  keyGen := pure ⟨1, 1, 1⟩
  issueReq c₀ _ctxIss :=
    if 0 < c₀ ∧ c₀ ≤ 12 then pure (some (c₀, c₀)) else pure none
  issueResp _sk req c₀ _ctxIss :=
    if 0 < c₀ ∧ c₀ ≤ 12 ∧ req = c₀ then pure (some c₀) else pure none
  finalizeIssue pend _pk c₀ _ctxIss resp :=
    if pend = c₀ ∧ resp = c₀ then some (c₀, c₀) else none
  balance tok := tok.1
  spendReq tok _pk _ctxIss chal debit :=
    if 0 < debit ∧ debit ≤ tok.1 then
      pure (some (tok.1 - debit, (tok.2, debit, chal, tok.1)))
    else
      pure none
  verifySpend _vk sreq _ctxIss chal :=
    let (nf, debit, ch, _oldBal) := sreq
    if 0 < debit ∧ ch = chal then some ⟨nf, debit, debit⟩ else none
  issueRefund _sk _refSt refund := pure (some refund)
  parseRefund resp := some resp
  finalizeSpend psp _pk _ctxIss resp :=
    if psp + resp ≤ 12 then some (psp + resp, psp + resp + 100) else none

private theorem toyActScheme_reachable_balance {kt ctxIss bal tok}
    (htok : toyActScheme.ReachableToken kt ctxIss bal tok) :
    tok.1 = bal := by
  induction htok with
  | of_issue _ hc₀_pos hc₀_le hreq hresp hfin =>
    simp only [toyActScheme] at hc₀_le hreq hresp hfin
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hreq
    rcases hreq with ⟨rfl, rfl⟩
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hresp
    subst hresp
    simp only [and_self, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    rfl
  | of_spend_refund _ hd_pos hd_le hcap hsreq _ href hfin ih =>
    simp only [toyActScheme, ih, hd_pos, hd_le.1, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hsreq
    rcases hsreq with ⟨rfl, _⟩
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Option.some.injEq] at href
    subst href
    simp only [Scheme.RefundFits, toyActScheme, Bool.false_eq_true, ↓reduceIte] at hcap hfin
    simp only [hcap, ↓reduceIte, Option.some.injEq] at hfin
    subst hfin
    rfl

private theorem toyActScheme_reachablePending_eq {kt ctxIss remBal psp refSt}
    (hpend : toyActScheme.ReachablePendingSpend kt ctxIss remBal psp refSt) :
    psp = remBal := by
  cases hpend with
  | intro htok hd_pos hd_le hsreq _ =>
    have hbal := toyActScheme_reachable_balance htok
    simp only [toyActScheme, hbal, hd_pos, hd_le.1, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hsreq
    exact hsreq.1

private theorem toyActScheme_issueCorrect : toyActScheme.IssueCorrect where
  issueReq_isSome hc₀_pos hc₀_le hireq := by
    simp only [toyActScheme] at hc₀_le hireq
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hireq
    exact ⟨_, _, hireq⟩
  issueResp_isSome _ hc₀_pos hc₀_le hireq hiresp := by
    simp only [toyActScheme] at hc₀_le hireq hiresp
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hireq
    rcases hireq with ⟨rfl, rfl⟩
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hiresp
    exact ⟨_, hiresp⟩
  finalizeIssue_eq {kt c₀ ctxIss pending req iresp} _ hc₀_pos hc₀_le hireq hiresp := by
    simp only [toyActScheme] at hc₀_le hireq hiresp
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hireq
    rcases hireq with ⟨rfl, rfl⟩
    simp only [hc₀_pos, hc₀_le, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq] at hiresp
    subst hiresp
    exact ⟨(iresp, iresp), by simp [toyActScheme], rfl⟩

private theorem toyActScheme_spendCorrect : toyActScheme.SpendCorrect where
  spendReq_isSome htok hd_pos hd_le hsreq := by
    have hbal := toyActScheme_reachable_balance htok
    simp only [toyActScheme, hbal, hd_pos, hd_le.1, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsreq
    exact ⟨_, _, hsreq⟩
  verifySpend_eq {kt ctxIss bal tok chal debit psp sreq} htok hd_pos hd_le hsreq := by
    have hbal := toyActScheme_reachable_balance htok
    simp only [toyActScheme, hbal, hd_pos, hd_le.1, and_self, ↓reduceIte,
      ProbComp.eval_pure, PMF.mem_support_pure_iff, Option.some.injEq, Prod.mk.injEq] at hsreq
    rcases hsreq with ⟨_, rfl⟩
    exact ⟨⟨tok.2, debit, debit⟩, by simp [toyActScheme, hd_pos], rfl⟩

private theorem toyActScheme_refundCorrect : toyActScheme.RefundCorrect where
  issueRefund_isSome _ _ hsresp := by
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hsresp
    exact ⟨_, hsresp⟩
  parseRefund_eq _ _ hsresp := by
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Option.some.injEq] at hsresp
    subst hsresp
    rfl
  finalizeSpend_eq {kt ctxIss remBal psp refSt refund sresp} hpend hcap hsresp := by
    have hpsp := toyActScheme_reachablePending_eq hpend
    subst hpsp
    simp only [toyActScheme, ProbComp.eval_pure, PMF.mem_support_pure_iff,
      Option.some.injEq] at hsresp
    subst hsresp
    simp only [Scheme.RefundFits, toyActScheme, Bool.false_eq_true, ↓reduceIte] at hcap
    exact ⟨(psp + sresp, psp + sresp + 100), by simp [toyActScheme, hcap], rfl⟩

private theorem toyActScheme_correct : toyActScheme.Correct :=
  ⟨toyActScheme_issueCorrect, toyActScheme_spendCorrect, toyActScheme_refundCorrect⟩

/-- Multi-round witness: issue `10`, spend `4` + refund `2` (`→ 8`), then spend `3` + refund `1`
(`→ 6`), and apply `Correct.balance_eq_of_reachable`. -/
private theorem toyActScheme_twoRound_balance :
    toyActScheme.balance (6, 106) = 6 := by
  have h0 : toyActScheme.ReachableToken ⟨1, 1, 1⟩ 0 10 (10, 10) :=
    Scheme.ReachableToken.of_issue (S := toyActScheme) (pending := 10) (req := 10) (resp := 10)
      (by simp [toyActScheme]) (by omega) (by decide)
      (by simp [toyActScheme]) (by simp [toyActScheme]) (by simp [toyActScheme])
  have h1 : toyActScheme.ReachableToken ⟨1, 1, 1⟩ 0 (10 - 4 + 2) (8, 108) :=
    Scheme.ReachableToken.of_spend_refund (S := toyActScheme) (chal := 1) (psp := 6)
      (sreq := (10, 4, 1, 10)) (vs := ⟨10, 4, 4⟩) (sresp := 2) h0 (by omega) (by decide) (by decide)
      (by simp [toyActScheme]) (by simp [toyActScheme])
      (by simp [toyActScheme]) (by simp [toyActScheme])
  have h2 : toyActScheme.ReachableToken ⟨1, 1, 1⟩ 0 (8 - 3 + 1) (6, 106) :=
    Scheme.ReachableToken.of_spend_refund (S := toyActScheme) (chal := 2) (psp := 5)
      (sreq := (108, 3, 2, 8)) (vs := ⟨108, 3, 3⟩) (sresp := 1) h1
      (by omega) (by decide) (by decide)
      (by simp [toyActScheme]) (by simp [toyActScheme])
      (by simp [toyActScheme]) (by simp [toyActScheme])
  exact toyActScheme_correct.balance_eq_of_reachable h2

/-- Two honest issuances collide at equal balances. Refreshing the first token also checks
that the updated nullifier is used. -/
private theorem honest_clients_replay_boundary :
    ProbComp.eval (toyActScheme.clientsFail ⟨1, 1, 1⟩
      [⟨0, 10, [(1, 4, 2), (2, 3, 1)]⟩] []) = PMF.pure false ∧
    ProbComp.eval (toyActScheme.clientsFail ⟨1, 1, 1⟩
      [⟨0, 10, [(1, 4, 2)]⟩, ⟨0, 10, [(2, 3, 1)]⟩] []) = PMF.pure true := by
  simp [Scheme.clientsFail, Scheme.runRounds, toyActScheme]

/-! ### 6. `ACT-CONS`: forger satisfiability, double-spend rejection, and one-shot refunds -/

/-- Forger making 0 issuances and submitting one forged spend of 5 credits on `toyActScheme`. -/
private def toyConsForger : ConsAdversary toyActTypes :=
  fun _pk _vk =>
    show ProbOracleComp (consReply toyActTypes) Unit from do
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes)
        (ConsQuery.spend (99, 5, 1, 5) 0 1)
      return ()

private theorem succProbability_toyConsForger :
    Experiment.succProbability (consExperiment toyActScheme .pub toyConsForger) = 1 := by
  have heval : ProbComp.eval (consExperiment toyActScheme .pub toyConsForger) = PMF.pure true := by
    simp only [consExperiment, toyConsForger,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure]
    simp [StateT.run, consOracle, toyActScheme, consAccept,
      ConsState.totalIssued, ConsState.totalSpent, ConsState.totalRefunded, sumForCtx]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Nonvacuity witness for `ACT.CreditConserving`: the unsound `toyActScheme` family fails
`CreditConserving` in `.pub` mode because `toyConsForger` wins with constant probability `1`. -/
private theorem not_creditConserving_toyActScheme :
    ¬ CreditConserving (T := fun _ => toyActTypes) (fun _ => toyActScheme) .pub
        (Adversary := ∀ _ : ℕ, ConsAdversary toyActTypes) id (fun _ => True) := by
  intro hsec
  refine not_negligible_const one_ne_zero
    ((hsec (fun _ => toyConsForger) trivial).congr fun _ => ?_)
  simpa [Game.advantage_pure_false, Experiment.succProbability] using
    succProbability_toyConsForger

/-- An accepted spend records one nullifier and one handle. Replaying it in either game
does not allocate a second handle. A spent refund handle stays consumed. -/
private theorem replay_and_refund_replies :
    let key : KeyTriple toyActTypes.PK toyActTypes.VK toyActTypes.SK := ⟨1, 1, 1⟩
    let initial : ConsState toyActTypes := ⟨[(0, 10)], [], [], [], []⟩
    let spent : ConsState toyActTypes :=
      ⟨[(0, 10)], [(0, 7)], [], [(0, 10)], [some (0, 7)]⟩
    let paid : ConsState toyActTypes :=
      ⟨[(0, 10)], [(0, 7)], [(0, 2)], [(0, 10)], [none]⟩
    let bound : ChalBindState toyActTypes := ⟨[some 7], [(0, 10)], [], [], [], []⟩
    consAccept spent = false ∧
    consAccept { spent with spent := [(0, 7), (0, 7)] } = true ∧
    ProbComp.eval ((consOracle toyActScheme key (.spend (10, 7, 1, 10) 0 1)).run initial) =
      PMF.pure (some ⟨10, 7, 0⟩, spent) ∧
    ProbComp.eval ((consOracle toyActScheme key (.spend (10, 7, 2, 10) 0 2)).run spent) =
      PMF.pure (none, spent) ∧
    ProbComp.eval ((consOracle toyActScheme key (.refund 0 2)).run spent) =
      PMF.pure (some 2, paid) ∧
    ProbComp.eval ((consOracle toyActScheme key (.refund 0 2)).run paid) =
      PMF.pure (none, paid) ∧
    ProbComp.eval ((chalBindOracle toyActScheme key (.spend (10, 7, 1, 10) 0 1)).run
      ⟨[], [], [], [], [], []⟩) = PMF.pure (some ⟨10, 7, 0⟩, bound) ∧
    ProbComp.eval ((chalBindOracle toyActScheme key (.spend (10, 7, 2, 10) 0 2)).run bound) =
      PMF.pure (none, bound) := by
  simp [chalBindOracle, toyActScheme, consAccept, ConsState.totalIssued,
    ConsState.totalSpent, ConsState.totalRefunded, sumForCtx, StateT.run_bind]
  simp [StateT.run, consOracle]

/-- Honest client adversary issuing 10 credits, spending 4 twice with the SAME nullifier (second
rejected), and calling `refund` twice on `rid = 0` (second rejected): conservation holds
(`4 ≤ 10 + 2`) so winning probability is `0`. -/
private def doubleSpendAndDoubleRefundAdversary : ConsAdversary toyActTypes :=
  fun _pk _vk =>
    show ProbOracleComp (consReply toyActTypes) Unit from do
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes) (ConsQuery.issue 10 10 0)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes)
        (ConsQuery.spend (10, 4, 1, 10) 0 1)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes)
        (ConsQuery.spend (10, 4, 2, 10) 0 2)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes) (ConsQuery.refund 0 2)
      let _ ← ProbOracleComp.query (spec := consReply toyActTypes) (ConsQuery.refund 0 2)
      return ()

private theorem succProbability_doubleSpendAndDoubleRefund_zero :
    Experiment.succProbability
      (consExperiment toyActScheme .priv doubleSpendAndDoubleRefundAdversary) = 0 := by
  have heval :
      ProbComp.eval (consExperiment toyActScheme .priv doubleSpendAndDoubleRefundAdversary) =
        PMF.pure false := by
    simp only [consExperiment, doubleSpendAndDoubleRefundAdversary,
      ProbOracleComp.runState_bind, ProbOracleComp.runState_query, ProbOracleComp.runState_pure,
      StateT.run_bind, StateT.run_pure]
    simp [StateT.run, consOracle, toyActScheme, consAccept, ConsState.totalIssued,
      ConsState.totalSpent, ConsState.totalRefunded, sumForCtx]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-! ### 7. `ACT-ChalBind`: MitM challenge-hijack witness on a challenge-ignoring scheme -/

/-- ACT scheme ignoring `chal` inside `verifySpend` (modeling missing per-spend challenge
binding), reusing the exact same `toyActTypes` interface. -/
private def malleableActScheme : Scheme toyActTypes :=
  { toyActScheme with
    verifySpend := fun _vk sreq _ctxIss _chal =>
      let (nf, debit, _ch, _oldBal) := sreq
      if 0 < debit then some ⟨nf, debit, debit⟩ else none }

/-- MitM relayer triggers an honest client spend for `chal = 1`, then replays `sreq` under
`chal = 2`. -/
private def toyActChalBindAdversary : ChalBindAdversary toyActTypes :=
  fun _pk _vk =>
    show ProbOracleComp (chalBindReply toyActTypes) _ from do
      let _ ← ProbOracleComp.query (spec := chalBindReply toyActTypes)
        (ChalBindQuery.clientIssue 10 0)
      let sp? ← ProbOracleComp.query (spec := chalBindReply toyActTypes)
        (ChalBindQuery.clientSpend 0 1 3)
      let sreq := match sp? with | some (_, req) => req | none => (0, 0, 0, 0)
      return { req := sreq, ctxIss := 0, chal := 2 }

private theorem succProbability_toyActChalBindAdversary :
    Experiment.succProbability
      (chalBindExperiment malleableActScheme .pub toyActChalBindAdversary) = 1 := by
  have heval :
      ProbComp.eval (chalBindExperiment malleableActScheme .pub toyActChalBindAdversary) =
        PMF.pure true := by
    simp [chalBindExperiment, malleableActScheme, toyActScheme,
      toyActChalBindAdversary, chalBindOracle, chalBindAccept]
  simp [Experiment.succProbability, Game.succProbability, heval]

/-- Nonvacuity witness for `ACT.ChallengeBinding`: the challenge-ignoring `malleableActScheme`
family fails `ChallengeBinding` in `.pub` mode because `toyActChalBindAdversary` wins with
constant probability `1`. -/
private theorem not_challengeBinding_malleableActScheme :
    ¬ ChallengeBinding (T := fun _ => toyActTypes) (fun _ => malleableActScheme) .pub
        (Adversary := ∀ _ : ℕ, ChalBindAdversary toyActTypes) id (fun _ => True) := by
  intro hsec
  refine not_negligible_const one_ne_zero
    ((hsec.2 (fun _ => toyActChalBindAdversary) trivial).congr fun _ => ?_)
  simpa [Game.advantage_pure_false, Experiment.succProbability] using
    succProbability_toyActChalBindAdversary

/-- One index with no challenges leaves no `ACT-ChalBind` adversary, and `ChallengeBinding` then
fails. -/
private theorem not_actChallengeBinding_of_isEmpty_challenge {T : ℕ → Types}
    [∀ n, DecidableEq (T n).Context] [∀ n, DecidableEq (T n).Challenge]
    [∀ n, DecidableEq (T n).Nullifier] (F : ∀ n, Scheme (T n)) (mode : VerifiabilityMode)
    {Adversary : Type} (toAdv : Adversary → ∀ n, ChalBindAdversary (T n))
    (Admissible : Adversary → Prop) (n : ℕ) [IsEmpty (T n).Challenge] :
    ¬ ChallengeBinding F mode toAdv Admissible := by
  rintro ⟨⟨A, _⟩, _⟩
  obtain ⟨kt, _⟩ := (ProbComp.eval (F n).keyGen).support_nonempty
  -- Any oracle extracts an output; this one answers every query with `none`.
  obtain ⟨⟨out, _⟩, _⟩ := (ProbComp.eval (((toAdv A n kt.pk none).runState (σ := Unit)
    fun q => match q with
      | .issue .. | .spend .. | .refund .. | .clientIssue .. | .clientSpend ..
      | .clientFinalize .. => pure none).run ())).support_nonempty
  exact isEmptyElim out.chal

/-! ### 8. `ACT-UNLINK`: balance-leaking attack, overdraft/overflow guards, and stalling -/

/-- Distinguisher against `toyActScheme`: issues tokens with balances `10` and `5`, pairs them,
spends `3` on `PairSlot.left`, and reads the leaked `oldBal` field (`5` iff `b = true`). -/
private def leakyBalanceAdversary : UnlinkAdversary toyActTypes :=
  show ProbOracleComp (unlinkReply toyActTypes) Bool from do
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 10 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 0 10)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 5 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 1 5)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.pair 0 1)
    let sreq? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .left 1 3)
    match sreq? with
    | some (_, _, _, oldBal) => return decide (oldBal = 5)
    | none => return false

private theorem advantage_leakyBalanceAdversary :
    Experiment.advantage
      (unlinkExperiment toyActScheme leakyBalanceAdversary false)
      (unlinkExperiment toyActScheme leakyBalanceAdversary true) = 1 := by
  have h0 : ProbComp.eval (unlinkExperiment toyActScheme leakyBalanceAdversary false) =
      PMF.pure false := by
    simp [unlinkExperiment, toyActScheme, leakyBalanceAdversary, unlinkOracle,
      Scheme.DebitFits, ChallengePair.getSlot, ChallengePair.setSlot]
  have h1 : ProbComp.eval (unlinkExperiment toyActScheme leakyBalanceAdversary true) =
      PMF.pure true := by
    simp [unlinkExperiment, toyActScheme, leakyBalanceAdversary, unlinkOracle,
      Scheme.DebitFits, ChallengePair.getSlot, ChallengePair.setSlot]
  simp [Experiment.advantage, Game.advantage, Game.succProbability, h0, h1]

/-- Boundary witness exercising dual-world balance depletion (`debit = 8 > bal1 = 5`),
`maxCredit = 12` overflow (`8 + 5 > 12`), and concurrent stalling (spending `.right` while `.left`
remains `held`). -/
private def guardsAndStallingWitness : UnlinkAdversary toyActTypes :=
  show ProbOracleComp (unlinkReply toyActTypes) Bool from do
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 10 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 0 10)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueStart 1 5 0)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.issueFinish 1 5)
    let _ ← ProbOracleComp.query (spec := unlinkReply toyActTypes) (UnlinkQuery.pair 0 1)
    let over? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .left 1 8)
    let spL? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .left 2 2)
    let finOver ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairFinalize 0 .left 5)
    let spR? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .right 3 1)
    let retry? ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairSpend 0 .left 4 1)
    let finL ← ProbOracleComp.query (spec := unlinkReply toyActTypes)
      (UnlinkQuery.pairFinalize 0 .left 1)
    return over?.isNone && spL?.isSome && !finOver && spR?.isSome && retry?.isNone && finL

private theorem guardsAndStallingWitness_holds_false :
    ProbComp.eval (unlinkExperiment toyActScheme guardsAndStallingWitness false) =
      PMF.pure true := by
  simp [unlinkExperiment, toyActScheme, guardsAndStallingWitness, unlinkOracle,
    Scheme.RefundFits, Scheme.DebitFits, ChallengePair.getSlot, ChallengePair.setSlot]

private theorem guardsAndStallingWitness_holds_true :
    ProbComp.eval (unlinkExperiment toyActScheme guardsAndStallingWitness true) =
      PMF.pure true := by
  simp [unlinkExperiment, toyActScheme, guardsAndStallingWitness, unlinkOracle,
    Scheme.RefundFits, Scheme.DebitFits, ChallengePair.getSlot, ChallengePair.setSlot]

private theorem guardsAndStallingWitness_holds (b : Bool) :
    ProbComp.eval (unlinkExperiment toyActScheme guardsAndStallingWitness b) = PMF.pure true := by
  cases b
  · exact guardsAndStallingWitness_holds_false
  · exact guardsAndStallingWitness_holds_true

end ACTTests

end CslibFrontierTests.Crypto.AnonymousTokenGames
