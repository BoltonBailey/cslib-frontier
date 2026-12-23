/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import CslibFrontier.Crypto.Computational.Signature.MultiKeyPolyTime
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.OMUF
public import CslibFrontier.Crypto.Protocols.AnonymousToken.MintPresent.IHAT.PolyTimeEncoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Polynomial-time CRS-model `IHAT-OMUF` reduction witnesses for Commit-and-Prove IHAT

This module provides uniform strict-PPT and strict-oracle-PPT word-level realizations, exact law
and dyadic-scaled probability equalities, and an asymptotic `Negligible` CRS-model security step
certifying all five multishow one-more unforgeability (`IHAT-OMUF`) reductions in
`CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/OMUF.lean`:

1. `ihatOmufSingleKeyForger` → `ihatOmufSingleKeyForgerWord` (reusing
   `Signature.singleKeyOfMultiKeyForgerWord` and `isOraclePPT_singleKeyOfMultiKeyForgerWord` from
   `CslibFrontier/Crypto/Computational/Signature/MultiKeyPolyTime.lean`),
2. `ihatOmufTagCollider` → `ihatOmufTagColliderWord`,
3. `ihatOmufComBinder` → `ihatOmufComBinderWord`,
4. `ihatOmufIssueExtractAdv` → `ihatOmufIssueExtractAdvWord` (syntactically
   extractor-independent and trapdoor-free),
5. `ihatOmufRedeemExtractAdv` → `ihatOmufRedeemExtractAdvWord` (syntactically
   extractor-independent and trapdoor-free).

## Scope

This is an original **CRS-model** asymptotic security step (`WordPresentationSystem` samples
independent `(crs, tdExt)` pairs via `setup`, exposing only public `WordIhatPublicParams`
`⟨ck, crsIss, crsRed⟩` to all adversaries while keeping extraction trapdoors `tdExtIss`, `tdExtRed`
private to `WordIhatExtractors` and simulation trapdoors private to `simSetup`/`simulate`). It does
not formalize random-oracle / VOLE-in-the-Head rewinding or transcript extraction as in
`[VOLEIHAT2026]` or `[VoleMole2026]`, which remains open under `#7068`.

All five word-level reductions operate uniformly for any `cfg : WordIhatConfig`, any unary
polynomial-time anchor-count schedule `numKeys : ℕ → ℕ` (including `numKeys n = 0`), both
proof-bearing (`proofFreeIssue = false`) and proof-free tagged (`proofFreeIssue = true`) issuance
modes, and arbitrary optional wire caps (`maxShowsCap`, `maxAnchorsCap`).

## Main definitions

* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatTagCollisionWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatIssueMultiExtractWordGame`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatRedeemMultiExtractWordGame`: CRS-model word-level
  OMUF, tag-collision, and trapdoored straight-line multi-proof extraction games averaged over
  `ck ← cfg.com.keyGen n` and independent proof-system CRS setups.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufWordOracle`,
  `Cslib.Crypto.AnonymousToken.MintPresent.runIhatOmufTranscriptWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufSignHandlerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufMultiKeyForgerWord`: shared word-level OMUF
  transcript runner and multi-key EUF-CMA reduction.
* `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufSingleKeyForgerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufTagColliderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufComBinderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufIssueExtractAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.ihatOmufRedeemExtractAdvWord`: the five certified
  word-level OMUF reduction programs.

## Main results

* `Cslib.Crypto.AnonymousToken.MintPresent.isOraclePPT_ihatOmufSingleKeyForgerWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufTagColliderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufComBinderWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufIssueExtractAdvWord`,
  `Cslib.Crypto.AnonymousToken.MintPresent.isPPTOn_ihatOmufRedeemExtractAdvWord`: uniform strict
  PPT / oracle-PPT efficiency certificates for all five reductions.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_eufCmaGame_ihatOmufForgerWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_ihatTagCollision_ihatOmufColliderWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_bindingGame_ihatOmufComBinderWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_ihatIssueExtract_ihatOmufAdvWord_eq`,
  `Cslib.Crypto.AnonymousToken.MintPresent.eval_ihatRedeemExtract_ihatOmufAdvWord_eq`:
  exact dyadic-scaled / `PMF` law equalities linking each certified word program to its typed
  `CslibFrontier/Crypto/Protocols/AnonymousToken/MintPresent/IHAT/OMUF.lean` reduction averaged
  over commitment key and CRS setup.
* `Cslib.Crypto.AnonymousToken.MintPresent.succProbability_ihatOmufWordGame_le`: concrete
  word-level OMUF bound with dyadic factor `dyadicSize (numKeys n)`.
* `Cslib.Crypto.AnonymousToken.MintPresent.negligible_ihatOmufWordGame_of_assumptions`: asymptotic
  CRS-model word-level `IHAT-OMUF` security step from `WordSignatureScheme.EUFCMA`,
  `CommitmentScheme.Binding`, and tag-collision and trapdoored multi-proof extraction negligibility
  (plus helper bridges `ihatTagCollisionIndist_of_com_inj` and
  `ihatTagCollisionIndist_of_collisionResistantFor`).

## References

* [T. Zhang and C. Patton, *VOLE-IHAT*][VOLEIHAT2026], protocol and `IHAT-OMUF` game design
  (adapted here to CRS-model trapdoor extraction; ROM / VOLE-in-the-Head extraction remains open).
* [C. Patton and T. Zhang, *vole-mole*][VoleMole2026], proof-bearing and proof-free tagged IHAT
  issuance modes.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 8.1
  (Definitions 8.1–8.2), Section 8.12 (Definition 8.8), and Section 13.1 (Definition 13.2).
-/

public section

namespace Cslib.Crypto.AnonymousToken.MintPresent

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open Cslib.Crypto.Signature (WordMultiKeySignQuery encWordMultiKeySignQuery
  wordMultiKeySignQueryDecoder WordMultiKeyForgery encWordMultiKeyForgery WordMultiKeyForger
  singleKeyOfMultiKeyForger singleKeyOfMultiKeyForgerWord)
open scoped BigOperators ENNReal NNReal

/-! ### 1. Word-level CRS-model OMUF games and transcript runner -/

/-- Word-level CRS-model multishow `IHAT-OMUF` game at security parameter `n`: samples
`ck ← cfg.com.keyGen n`, `(crsIss, _) ← cfg.issueSys.setup n`, and
`(crsRed, _) ← cfg.redeemSys.setup n`, exposes only `pp := ⟨ck, crsIss, crsRed⟩` (withholding all
trapdoors), and runs `IHAT.omufExperiment` across `numKeys n` honest Anchors. -/
@[expose] def ihatOmufWordGame (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  let (crsIss, _) ← cfg.issueSys.setup n
  let (crsRed, _) ← cfg.redeemSys.setup n
  let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
  IHAT.omufExperiment (commitProveIHAT (cfg.toTyped n pp)) (numKeys n)
    (A.toTyped n pp (numKeys n))

/-- Word-level tag-collision game averaged over `ck ← cfg.com.keyGen n`. -/
@[expose] def ihatTagCollisionWordGame (cfg : WordIhatConfig)
    (B : ℕ → List Bool →
      ProbComp (Option (IhatTagPair (List Bool) (List Bool) ×
        IhatTagPair (List Bool) (List Bool))))
    (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  ihatTagCollisionExperiment (cfg.toTyped n ⟨ck, [], []⟩) (B n ck)

/-- Word-level CRS-model multi-proof issuance extraction-failure game: samples
`ck ← cfg.com.keyGen n` and `(crsIss, tdExtIss) ← cfg.issueSys.setup n`, gives the
extractor-independent adversary `B` only `(n, ck, crsIss)` (withholding `tdExtIss`), and runs
`multiExtractFailExperiment` with `issExtract n ck crsIss tdExtIss`. -/
@[expose] noncomputable def ihatIssueMultiExtractWordGame (cfg : WordIhatConfig)
    (issExtract : ℕ → List Bool → List Bool → List Bool →
      IhatIssueStmt (List Bool) (List Bool) → List Bool →
      Option (IhatIssueWit (List Bool) (List Bool)))
    (B : ℕ → List Bool → List Bool →
      ProbComp (List (IhatIssueStmt (List Bool) (List Bool) × List Bool)))
    (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  let (crsIss, tdExtIss) ← cfg.issueSys.setup n
  multiExtractFailExperiment (cfg.toTyped n ⟨ck, crsIss, []⟩).mint.issueProof
    (issExtract n ck crsIss tdExtIss) (B n ck crsIss)

/-- Word-level CRS-model multi-proof redemption extraction-failure game: samples
`ck ← cfg.com.keyGen n` and `(crsRed, tdExtRed) ← cfg.redeemSys.setup n`, gives the
extractor-independent adversary `B` only `(n, ck, crsRed)` (withholding `tdExtRed`), and runs
`multiExtractFailExperiment` with `redExtract n ck crsRed tdExtRed`. -/
@[expose] noncomputable def ihatRedeemMultiExtractWordGame (cfg : WordIhatConfig)
    (redExtract : ℕ → List Bool → List Bool → List Bool →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) → List Bool →
      Option (IhatRedeemWit (List Bool) (List Bool) (List Bool)))
    (B : ℕ → List Bool → List Bool →
      ProbComp (List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) × List Bool)))
    (n : ℕ) : ProbComp Bool := do
  let ck ← cfg.com.keyGen n
  let (crsRed, tdExtRed) ← cfg.redeemSys.setup n
  multiExtractFailExperiment (cfg.toTyped n ⟨ck, [], crsRed⟩).redeemSys
    (redExtract n ck crsRed tdExtRed) (B n ck crsRed)

/-- Stateful local word-level `IHAT-OMUF` issuance oracle over
`keys : List (List Bool × List Bool)` at public parameters `pp`. Out-of-range anchor queries
(`q.anchor ≥ keys.length`) return `encSilentOption encBits none` without signing or logging. -/
@[expose] def ihatOmufWordOracle (cfg : WordIhatConfig) (n : ℕ) (pp : WordIhatPublicParams)
    (keys : List (List Bool × List Bool)) (req : Unit × List Bool) :
    StateT (List WordIhatIssueRecord) ProbComp (List Bool) := fun log =>
  let q := wordIhatOmufQueryDecoder.decode req.2
  if q.anchor < keys.length then
    if !cfg.issueSys.verify n pp.ck pp.crsIss (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩)
        q.req.proof then
      pure (encSilentOption encBits none, log)
    else do
      let σ ← cfg.sig.sign (keys.getD q.anchor ([], [])).2 (cfg.tag n pp.ck q.req.c q.ctxIss)
      return (encSilentOption encBits (some σ), ⟨q.anchor, q.ctxIss, q.req.c, q.req.proof⟩ :: log)
  else
    pure (encSilentOption encBits none, log)

/-- Local word-level `IHAT-OMUF` transcript sampler at public parameters `pp`: generates
`numKeys n` Anchor key pairs, runs `A` against `ihatOmufWordOracle`, and returns `(pks, out, log)`.
-/
@[expose] def runIhatOmufTranscriptWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (pp : WordIhatPublicParams) :
    ProbComp (List (List Bool) × IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) := do
  let keys ← OracleComp.replicate (numKeys n) (cfg.sig.keyGen n)
  let pks := keys.map Prod.fst
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (ihatOmufWordOracle cfg n pp keys))
    (A n (encProd encWordIhatPublicParams (encList encBits) (pp, pks)))).run []
  return (pks, res.1, res.2)

/-! ### 2. Certified word-level OMUF reduction programs -/

/-- Open stateful `IHAT-OMUF` handler forwarding accepted issuance queries to the external
`WordMultiKeySignQuery` oracle (truncating signature replies to `sigBound n tgt.length` bits) while
logging `List WordIhatIssueRecord`. -/
@[expose] def ihatOmufSignHandlerWord (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ)
    (n : ℕ) (pp : WordIhatPublicParams) (numAnchors : ℕ) (req : Unit × List Bool)
    (log : List WordIhatIssueRecord) :
    FunctionOracleComp Unit (List Bool × List WordIhatIssueRecord) :=
  let q := wordIhatOmufQueryDecoder.decode req.2
  if q.anchor < numAnchors then
    if !cfg.issueSys.verify n pp.ck pp.crsIss (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩)
        q.req.proof then
      pure (encSilentOption encBits none, log)
    else
      let tgt := cfg.tag n pp.ck q.req.c q.ctxIss
      let mq : WordMultiKeySignQuery := ⟨q.anchor, tgt⟩
      (fun σ => (encSilentOption encBits (some σ),
        ⟨q.anchor, q.ctxIss, q.req.c, q.req.proof⟩ :: log)) <$>
        (List.take (sigBound n tgt.length) <$>
          ProbOracleComp.query ((), encWordMultiKeySignQuery mq))
  else
    pure (encSilentOption encBits none, log)

/-- Word-level `WordMultiKeyForger` realizing `ihatOmufMultiKeyForger` averaged over commitment
key and CRS setups: samples `ck ← cfg.com.keyGen n`, `(crsIss, _) ← cfg.issueSys.setup n`, and
`(crsRed, tdRed) ← cfg.redeemSys.setup n`, runs `A` on public `⟨ck, crsIss, crsRed⟩` via
`ihatOmufSignHandlerWord`, extracts using the private trapdoor `tdRed`, and outputs the
corresponding `WordMultiKeyForgery`. -/
@[expose] def ihatOmufMultiKeyForgerWord (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) : WordMultiKeyForger :=
  fun n pksWord => do
    let ck ← ProbOracleComp.sample (cfg.com.keyGen n)
    let (crsIss, _) ← ProbOracleComp.sample (cfg.issueSys.setup n)
    let (crsRed, tdRed) ← ProbOracleComp.sample (cfg.redeemSys.setup n)
    let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
    let pks := (Decoder.list Decoder.bits).decode pksWord
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (ihatOmufSignHandlerWord cfg sigBound n pp pks.length))
      (A n (encProd encWordIhatPublicParams (encList encBits) (pp, pks)))).run []
    let out := res.1
    let log := res.2
    let found? := out.redemptions.findSome? fun r =>
      let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
      (ext.redExtract n ck crsRed tdRed stmt r.req.proof).elim none fun w =>
        if !checkIhatRedeemRel (C := wordIhatCarriers) (cfg.maxShowsCap n) (cfg.maxAnchorsCap n)
              (cfg.deriveNf n) (ihatBlindComOfWord cfg.com n ck)
              (cfg.tag n ck) (cfg.sig.toScheme n) stmt w then none
        else out.anchors[w.anchorIdx]?.elim none fun pkJ =>
          let tgt := cfg.tag n ck
            (cfg.com.eval n ck (encIhatComMsg ⟨w.nfKey, out.ctxIss⟩) w.r) out.ctxIss
          let alreadySigned := log.any fun e =>
            decide (pks.getD e.anchor [] = pkJ ∧ cfg.tag n ck e.c e.ctxIss = tgt)
          if alreadySigned then none
          else ((List.range pks.length).find? fun k => decide (pks.getD k [] = pkJ)).map
            fun k => (⟨k, tgt, w.sig⟩ : WordMultiKeyForgery)
    return found?.getD ⟨0, [], []⟩

/-- Word-level strict oracle-PPT single-key EUF-CMA forger realizing `ihatOmufSingleKeyForger` via
`Signature.singleKeyOfMultiKeyForgerWord` (handling both `numKeys n = 0` and `numKeys n = m + 1`).
-/
@[expose] noncomputable def ihatOmufSingleKeyForgerWord (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ) (ext : WordIhatExtractors)
    (A : WordIhatOmufAdversary) : Cslib.Crypto.Forger :=
  singleKeyOfMultiKeyForgerWord cfg.sig numKeys sigBound
    (ihatOmufMultiKeyForgerWord cfg sigBound ext A)

/-- Word-level strict-PPT tag-collision reduction realizing `ihatOmufTagCollider` (independent of
`ext.issExtract`), sampling both proof-system CRSes and holding `tdRed` privately. -/
@[expose] def ihatOmufTagColliderWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ) (ck : List Bool) :
    ProbComp (Option (IhatTagPair (List Bool) (List Bool) ×
      IhatTagPair (List Bool) (List Bool))) := do
  let (crsIss, _) ← cfg.issueSys.setup n
  let (crsRed, tdRed) ← cfg.redeemSys.setup n
  let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
  ihatOmufTagCollider (cfg.toTyped n pp) (numKeys n)
    (ext.redExtract n ck crsRed tdRed) (A.toTyped n pp (numKeys n))

/-- Word-level strict-PPT commitment-binding reduction realizing `ihatOmufComBinder` against
`cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist`. Extracts `ck := dropDelimited ckWord`,
samples both proof-system CRSes with private extraction trapdoors, invokes `ihatOmufComBinder`, and
encodes the resulting collision messages with `encIhatComMsg`. -/
@[expose] def ihatOmufComBinderWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ) (ckWord : List Bool) :
    ProbComp (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) := do
  let ck := dropDelimited ckWord
  let (crsIss, tdIss) ← cfg.issueSys.setup n
  let (crsRed, tdRed) ← cfg.redeemSys.setup n
  let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
  (fun col => (col.commitment, (encIhatComMsg col.msg₀, col.opening₀),
      (encIhatComMsg col.msg₁, col.opening₁))) <$>
    ihatOmufComBinder (cfg.toTyped n pp) (numKeys n)
      (ext.issExtract n ck crsIss tdIss) (ext.redExtract n ck crsRed tdRed)
      (A.toTyped n pp (numKeys n)) ()

/-- Extractor-independent, trapdoor-free word-level strict-PPT issuance extraction-failure
adversary realizing `ihatOmufIssueExtractAdv`. Receives only `(n, ck, crsIss)`, samples
`(crsRed, _) ← cfg.redeemSys.setup n`, and outputs the accepted issuance `(stmt, pf)` pairs. -/
@[expose] def ihatOmufIssueExtractAdvWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (ck crsIss : List Bool) :
    ProbComp (List (IhatIssueStmt (List Bool) (List Bool) × List Bool)) := do
  let (crsRed, _) ← cfg.redeemSys.setup n
  let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
  ihatOmufIssueExtractAdv (cfg.toTyped n pp) (numKeys n) (A.toTyped n pp (numKeys n))

/-- Extractor-independent, trapdoor-free word-level strict-PPT redemption extraction-failure
adversary realizing `ihatOmufRedeemExtractAdv`. Receives only `(n, ck, crsRed)`, samples
`(crsIss, _) ← cfg.issueSys.setup n`, and outputs the submitted redemption `(stmt, pf)` pairs. -/
@[expose] def ihatOmufRedeemExtractAdvWord (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (ck crsRed : List Bool) :
    ProbComp (List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
      List Bool)) := do
  let (crsIss, _) ← cfg.issueSys.setup n
  let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
  ihatOmufRedeemExtractAdv (cfg.toTyped n pp) (numKeys n) (A.toTyped n pp (numKeys n))

/-! ### 3. Uniform strict-PPT and strict-oracle-PPT certificates -/

private def toWordIssueRecord {N : ℕ} (e : IhatIssueRecord wordIhatCarriers N) :
    WordIhatIssueRecord :=
  ⟨e.anchor.val, e.ctxIss, e.c, e.proof⟩

/-- Exact `PMF` law equality equating `runIhatOmufTranscriptWord` with the word projection of
typed `runIhatOmufTranscript` at `cfg.toTyped n pp` and `A.toTyped n pp (numKeys n)`. -/
private theorem eval_runIhatOmufTranscriptWord_eq (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (A : WordIhatOmufAdversary) (n : ℕ) (pp : WordIhatPublicParams) :
    ProbComp.eval (runIhatOmufTranscriptWord cfg numKeys A n pp) =
      (ProbComp.eval (runIhatOmufTranscript (cfg.toTyped n pp) (numKeys n)
        (A.toTyped n pp (numKeys n)))).map fun ⟨pks, out, log⟩ =>
          (List.ofFn pks, out, log.map toWordIssueRecord) := by
  simp only [runIhatOmufTranscriptWord, runIhatOmufTranscript, WordIhatConfig.toTyped_mint_sig,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign,
    ← OracleComp.map_ofFn_replicateFin,
    ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.run_simulateState,
    ProbOracleComp.eval_runState, WordIhatOmufAdversary.toTyped, ProbOracleComp.runWith_simulate,
    pmf_norm]
  refine congrArg (ProbComp.eval (OracleComp.replicateFin (numKeys n) (cfg.sig.keyGen n))).bind
    (funext fun keys => ?_)
  let pks : Fin (numKeys n) → List Bool := fun k => (keys k).1
  rw [show (List.ofFn keys).map Prod.fst = List.ofFn pks from List.map_ofFn]
  rw [show (fun a : IHAT.OmufOutput wordIhatTypes ×
        List (IhatIssueRecord wordIhatCarriers (numKeys n)) =>
      PMF.pure (List.ofFn fun k => (keys k).1, a.1, List.map toWordIssueRecord a.2)) =
      (fun a : IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord =>
        PMF.pure (List.ofFn pks, a.1, a.2)) ∘
        fun (a, s') => (a, List.map toWordIssueRecord s') from rfl,
    ← PMF.bind_map]
  refine congrArg (fun p : PMF (IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) =>
      p.bind fun a => PMF.pure (List.ofFn pks, a.1, a.2)) ?_
  rw [show ([] : List WordIhatIssueRecord) =
      ([] : List (IhatIssueRecord wordIhatCarriers (numKeys n))).map toWordIssueRecord from rfl]
  refine (ProbOracleComp.runWith_map_state _ _ (List.map toWordIssueRecord)
    (fun req log => ?_) _ []).symm
  dsimp only [ihatOmufWordOracle]
  set q := wordIhatOmufQueryDecoder.decode req.2
  by_cases hlt : q.anchor < numKeys n
  · simp only [hlt, List.length_ofFn, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ihatOmufSignHandler, WordIhatConfig.toTyped_mint_tag,
      StateT.run]
    rw [WordIhatConfig.toTyped_mint_issueProof_verify]
    cases cfg.issueSys.verify n pp.ck pp.crsIss (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩)
        q.req.proof with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.run_pure, pmf_norm, PMF.pure_map,
        Prod.map_apply, id_eq]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, List.getD_ofFn_of_lt keys hlt,
        pmf_norm, PMF.map_bind, PMF.pure_map, Prod.map_apply, id_eq, List.map_cons,
        toWordIssueRecord]
  · simp only [hlt, List.length_ofFn, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_pure,
      pmf_norm, PMF.pure_map]

private theorem computableInPolyTime_ihatTagDistinct {γ : Type} {encIn : γ ↪ List Bool}
    (proofFreeIssue : Bool) {p₁ p₂ : γ → IhatTagPair (List Bool) (List Bool)}
    (hp₁ : ComputableInPolyTime p₁ encIn encIhatTagPair)
    (hp₂ : ComputableInPolyTime p₂ encIn encIhatTagPair) :
    ComputableInPolyTime
      (fun x => ihatTagDistinct (C := wordIhatCarriers) proofFreeIssue (p₁ x) (p₂ x))
      encIn encBool := by
  cases proofFreeIssue <;> realize_ppt [ihatTagDistinct]

attribute [local fun_prop] computableInPolyTime_ihatTagDistinct

private theorem exists_issueRecord_growth_bound :
    ∃ c d : ℕ, ∀ (w : List Bool) (log : List WordIhatIssueRecord),
      let q := wordIhatOmufQueryDecoder.decode w
      (encList encWordIhatIssueRecord
        (⟨q.anchor, q.ctxIss, q.req.c, q.req.proof⟩ :: log)).length ≤
        (encList encWordIhatIssueRecord log).length + (8 * (c * (w.length + 1) ^ d) + 32) := by
  obtain ⟨c, d, hdec⟩ := wordIhatOmufQueryDecoder.computableInPolyTime.polyBounded_length.exists_le
  refine ⟨c, d, fun w log => ?_⟩
  have hlen := hdec w
  simp only [encBits_apply] at hlen
  set q := wordIhatOmufQueryDecoder.decode w
  enc_len [encWordIhatOmufQuery_apply, encWordIhatIssueRecord_apply,
    encIhatIssueRequest_apply] at hlen ⊢

/-- `runIhatOmufTranscriptWord` is uniformly strict PPT in `(n, pp)` whenever `numKeys` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
private theorem isPPTOn_runIhatOmufTranscriptWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encWordIhatPublicParams)
      (encProd (encList encBits) (encProd encIhatOmufOutput (encList encWordIhatIssueRecord)))
      (fun p => runIhatOmufTranscriptWord cfg numKeys A p.1 p.2) := by
  obtain ⟨c, d, hgrow⟩ := exists_issueRecord_growth_bound
  let callerEnc : (ℕ × WordIhatPublicParams) × List (List Bool × List Bool) ↪ List Bool :=
    encProd (encProd encUnary encWordIhatPublicParams) (encList (encProd encBits encBits))
  have hrun : IsPPTOn callerEnc (encProd encIhatOmufOutput (encList encWordIhatIssueRecord))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
          (ihatOmufWordOracle cfg a.1.1 a.1.2 a.2))
        (A a.1.1 (encProd encWordIhatPublicParams (encList encBits)
          (a.1.2, a.2.map Prod.fst)))).run []) :=
    hA.run_interpret_preprocess_of_bounded_growth (input := callerEnc)
      (operationEncoding := encUnit) (stateEncoding := encList encWordIhatIssueRecord)
      (handler := fun a req log => ihatOmufWordOracle cfg a.1.1 a.1.2 a.2 req log)
      (prepare := fun a =>
        (a.1.1, encProd encWordIhatPublicParams (encList encBits) (a.1.2, a.2.map Prod.fst)))
      (initial := fun _ => [])
      (growth := fun _ w => 8 * (c * (w.length + 1) ^ d) + 32)
      (by dsimp only [callerEnc]; realize_ppt)
      (by dsimp only [callerEnc, encHandlerCall, ihatOmufWordOracle]; realize_ppt)
      (by dsimp only [callerEnc]; realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by growth_poly)
      (fun a req log _ res hres => by
        refine ⟨trivial, ?_⟩
        dsimp only [ihatOmufWordOracle] at hres
        split_ifs at hres
        · supp_cases hres with ⟨rfl⟩
          exact Nat.le_add_right _ _
        · supp_cases hres with ⟨σ, _, rfl⟩
          exact hgrow req.2 log
        · supp_cases hres with ⟨rfl⟩
          exact Nat.le_add_right _ _)
  have _ := cfg.sig.keyGen_ppt
  realize_ppt [runIhatOmufTranscriptWord]

private def omufWordFindForge (cfg : WordIhatConfig) (ext : WordIhatExtractors)
    (n : ℕ) (ck crsRed tdRed : List Bool) (pks : List (List Bool))
    (out : IHAT.OmufOutput wordIhatTypes) (log : List WordIhatIssueRecord) :
    Option WordMultiKeyForgery :=
  out.redemptions.findSome? fun r =>
    let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
    (ext.redExtract n ck crsRed tdRed stmt r.req.proof).elim none fun w =>
      if !checkIhatRedeemRel (C := wordIhatCarriers) (cfg.maxShowsCap n) (cfg.maxAnchorsCap n)
            (cfg.deriveNf n) (ihatBlindComOfWord cfg.com n ck)
            (cfg.tag n ck) (cfg.sig.toScheme n) stmt w then none
      else out.anchors[w.anchorIdx]?.elim none fun pkJ =>
        let tgt := cfg.tag n ck
          (cfg.com.eval n ck (encIhatComMsg ⟨w.nfKey, out.ctxIss⟩) w.r) out.ctxIss
        let alreadySigned := log.any fun e =>
          decide (pks.getD e.anchor [] = pkJ ∧ cfg.tag n ck e.c e.ctxIss = tgt)
        if alreadySigned then none
        else ((List.range pks.length).find? fun k => decide (pks.getD k [] = pkJ)).map
          fun k => (⟨k, tgt, w.sig⟩ : WordMultiKeyForgery)

private theorem computableInPolyTime_omufWordFindForge (cfg : WordIhatConfig)
    (ext : WordIhatExtractors) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {ck crsRed tdRed : γ → List Bool} {pks : γ → List (List Bool)}
    {out : γ → IHAT.OmufOutput wordIhatTypes} {log : γ → List WordIhatIssueRecord}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hck : ComputableInPolyTime ck encIn encBits)
    (hcrs : ComputableInPolyTime crsRed encIn encBits)
    (htd : ComputableInPolyTime tdRed encIn encBits)
    (hpks : ComputableInPolyTime pks encIn (encList encBits))
    (hout : ComputableInPolyTime out encIn encIhatOmufOutput)
    (hlog : ComputableInPolyTime log encIn (encList encWordIhatIssueRecord)) :
    ComputableInPolyTime
      (fun x => omufWordFindForge cfg ext (n x) (ck x) (crsRed x) (tdRed x) (pks x) (out x) (log x))
      encIn (encSilentOption encWordMultiKeyForgery) :=
  ComputableInPolyTime.listFindSome?_with (by realize_ppt) (by realize_ppt)

/-- `ihatOmufMultiKeyForgerWord` is uniformly strict oracle PPT whenever `sigBound` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
private theorem isOraclePPT_ihatOmufMultiKeyForgerWord (cfg : WordIhatConfig)
    {sigBound : ℕ → ℕ → ℕ} (ext : WordIhatExtractors) {A : WordIhatOmufAdversary}
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsOraclePPT encWordMultiKeyForgery (ihatOmufMultiKeyForgerWord cfg sigBound ext A) := by
  obtain ⟨c, d, hgrow⟩ := exists_issueRecord_growth_bound
  let callerEnc : (ℕ × WordIhatPublicParams) × List (List Bool) ↪ List Bool :=
    encProd (encProd encUnary encWordIhatPublicParams) (encList encBits)
  have hrun : IsOraclePPTOn callerEnc (encProd encIhatOmufOutput (encList encWordIhatIssueRecord))
      (fun a => (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (ihatOmufSignHandlerWord cfg sigBound a.1.1 a.1.2 a.2.length))
        (A a.1.1 (encProd encWordIhatPublicParams (encList encBits) (a.1.2, a.2)))).run []) :=
    hA.run_interpret_preprocess_open_of_bounded_growth (input := callerEnc)
      (operationEncoding := encUnit) (stateEncoding := encList encWordIhatIssueRecord)
      (handler := fun a req log =>
        ihatOmufSignHandlerWord cfg sigBound a.1.1 a.1.2 a.2.length req log)
      (prepare := fun a =>
        (a.1.1, encProd encWordIhatPublicParams (encList encBits) (a.1.2, a.2)))
      (initial := fun _ => [])
      (growth := fun _ w => 8 * (c * (w.length + 1) ^ d) + 32)
      (by dsimp only [callerEnc]; realize_ppt)
      (by dsimp only [callerEnc, encHandlerCall, ihatOmufSignHandlerWord]; realize_ppt)
      (by dsimp only [callerEnc]; realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by growth_poly)
      (fun a req log _ res hres => by
        refine ⟨trivial, ?_⟩
        dsimp only [ihatOmufSignHandlerWord] at hres
        split_ifs at hres <;> supp_cases hres [OracleComp.support] <;>
          first | exact Nat.le_add_right _ _ | exact hgrow req.2 log)
  have _ := cfg.com.keyGen_ppt
  have _ := cfg.issueSys.setup_ppt
  have _ := cfg.redeemSys.setup_ppt
  have _ := @computableInPolyTime_omufWordFindForge cfg ext
  rw [IsOraclePPT]
  change IsOraclePPTOn _ _ fun x : ℕ × List Bool => do
    let ck ← ProbOracleComp.sample (cfg.com.keyGen x.1)
    let (crsIss, _) ← ProbOracleComp.sample (cfg.issueSys.setup x.1)
    let (crsRed, tdRed) ← ProbOracleComp.sample (cfg.redeemSys.setup x.1)
    let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
    let pks := (Decoder.list Decoder.bits).decode x.2
    let res ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (ihatOmufSignHandlerWord cfg sigBound x.1 pp pks.length))
      (A x.1 (encProd encWordIhatPublicParams (encList encBits) (pp, pks)))).run []
    return (omufWordFindForge cfg ext x.1 ck crsRed tdRed pks res.1 res.2).getD ⟨0, [], []⟩
  realize_ppt

/-- `ihatOmufSingleKeyForgerWord` is uniformly strict oracle PPT whenever `numKeys` and `sigBound`
are unary polynomial-time computable and `A` is uniformly strict oracle PPT. -/
theorem isOraclePPT_ihatOmufSingleKeyForgerWord (cfg : WordIhatConfig)
    {numKeys : ℕ → ℕ} {sigBound : ℕ → ℕ → ℕ} (ext : WordIhatExtractors)
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsOraclePPT (encProd encBits encBits)
      (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) :=
  Signature.isOraclePPT_singleKeyOfMultiKeyForgerWord cfg.sig hnumKeys hsigBound
    (isOraclePPT_ihatOmufMultiKeyForgerWord cfg ext hsigBound hA)

/-- Framed encoding of an optional pair of colliding IHAT tag inputs. -/
abbrev encIhatTagCollisionOut :
    Option (IhatTagPair (List Bool) (List Bool) × IhatTagPair (List Bool) (List Bool)) ↪
      List Bool :=
  encSilentOption (encProd encIhatTagPair encIhatTagPair)

private def omufWordFindTagColl (cfg : WordIhatConfig) (ext : WordIhatExtractors)
    (n : ℕ) (ck crsRed tdRed : List Bool) (out : IHAT.OmufOutput wordIhatTypes)
    (log : List WordIhatIssueRecord) :
    Option (IhatTagPair (List Bool) (List Bool) × IhatTagPair (List Bool) (List Bool)) :=
  out.redemptions.findSome? fun r =>
    let stmt := IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf
    (ext.redExtract n ck crsRed tdRed stmt r.req.proof).elim none fun w =>
      let p₂ : IhatTagPair (List Bool) (List Bool) :=
        ⟨cfg.com.eval n ck (encIhatComMsg ⟨w.nfKey, out.ctxIss⟩) w.r, out.ctxIss⟩
      (log.find? fun e =>
        let p₁ : IhatTagPair (List Bool) (List Bool) := ⟨e.c, e.ctxIss⟩
        ihatTagDistinct (C := wordIhatCarriers) cfg.proofFreeIssue p₁ p₂ &&
          decide (cfg.tag n ck p₁.c p₁.ctxIss = cfg.tag n ck p₂.c p₂.ctxIss)).map
        fun e => (⟨e.c, e.ctxIss⟩, p₂)

/-- `ihatOmufTagColliderWord` is uniformly strict PPT in `(n, ck)` whenever `numKeys` is unary
polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufTagColliderWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    (ext : WordIhatExtractors) {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits)
      encIhatTagCollisionOut
      (fun p => ihatOmufTagColliderWord cfg numKeys ext A p.1 p.2) := by
  have _ := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  have _ := cfg.issueSys.setup_ppt
  have _ := cfg.redeemSys.setup_ppt
  let postEnc :=
    encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encBits encBits))
      (encProd (encList encBits) (encProd encIhatOmufOutput (encList encWordIhatIssueRecord)))
  have hsearch : ComputableInPolyTime
      (fun x : (((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool)) ×
          (List (List Bool) × IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord) =>
        omufWordFindTagColl cfg ext x.1.1.1.1 x.1.1.1.2 x.1.2.1 x.1.2.2 x.2.2.1 x.2.2.2)
      postEnc encIhatTagCollisionOut :=
    ComputableInPolyTime.listFindSome?_with (by dsimp only [postEnc]; realize_ppt)
      (by dsimp only [postEnc]; realize_ppt)
  have hword : IsPPTOn (encProd encUnary encBits) encIhatTagCollisionOut
      (fun p => do
        let (crsIss, _) ← cfg.issueSys.setup p.1
        let (crsRed, tdRed) ← cfg.redeemSys.setup p.1
        let (_, out, log) ← runIhatOmufTranscriptWord cfg numKeys A p.1 ⟨p.2, crsIss, crsRed⟩
        return omufWordFindTagColl cfg ext p.1 p.2 crsRed tdRed out log) := by
    realize_ppt
  refine hword.congr fun ⟨n, ck⟩ => ?_
  simp only [ihatOmufTagColliderWord, ihatOmufTagCollider, pmf_norm]
  refine congrArg _ (funext fun ⟨crsIss, _⟩ => congrArg _ (funext fun ⟨crsRed, tdRed⟩ => ?_))
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  refine congrArg _ (funext fun ⟨_, out, log⟩ => ?_)
  dsimp only [Function.comp_apply, omufWordFindTagColl]
  congr 2
  funext r
  cases ext.redExtract n ck crsRed tdRed
      (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof with
  | none => rfl
  | some w => dsimp only [Option.elim]; rw [List.find?_map, Option.map_map]; rfl

private def omufWordIssOpens (cfg : WordIhatConfig) (ext : WordIhatExtractors)
    (n : ℕ) (ck crsIss tdIss : List Bool) (log : List WordIhatIssueRecord) :
    List (OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool)) :=
  if cfg.proofFreeIssue then []
  else log.filterMap fun e =>
    (ext.issExtract n ck crsIss tdIss ⟨e.ctxIss, e.c⟩ e.proof).map fun iw =>
      ⟨⟨iw.nfKey, e.ctxIss⟩, iw.r⟩

private def omufWordRedOpens (ext : WordIhatExtractors) (n : ℕ) (ck crsRed tdRed : List Bool)
    (out : IHAT.OmufOutput wordIhatTypes) :
    List (OpenedMsg (IhatComMsg (List Bool) (List Bool)) (List Bool)) :=
  out.redemptions.filterMap fun r =>
    (ext.redExtract n ck crsRed tdRed (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf)
      r.req.proof).map fun w => ⟨⟨w.nfKey, out.ctxIss⟩, w.r⟩

/-- `ihatOmufComBinderWord` is uniformly strict PPT (matching `CommitmentScheme.Binding`) whenever
`numKeys` is unary polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufComBinderWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    (ext : WordIhatExtractors) {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => ihatOmufComBinderWord cfg numKeys ext A input.1 input.2) := by
  have _ := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  have _ := cfg.issueSys.setup_ppt
  have _ := cfg.redeemSys.setup_ppt
  have _ := cfg.nfKeyGen_ppt
  have _ := cfg.com.openSample_ppt
  let postEnc := encProd (encProd (encProd (encProd encUnary encBits) (encProd encBits encBits))
      (encProd encBits encBits))
    (encProd (encList encBits) (encProd encIhatOmufOutput (encList encWordIhatIssueRecord)))
  have hiss : ComputableInPolyTime (fun x =>
      omufWordIssOpens cfg ext x.1.1.1.1 (dropDelimited x.1.1.1.2) x.1.1.2.1 x.1.1.2.2 x.2.2.2)
      postEnc (encList encIhatOpenedMsg) := by
    cases hpf : cfg.proofFreeIssue <;>
      simp only [omufWordIssOpens, hpf, ↓reduceIte, Bool.false_eq_true]
    · exact computableInPolyTime_filterMapWithInput (by dsimp only [postEnc]; realize_ppt)
        (by dsimp only [postEnc]; realize_ppt)
    · exact ComputableInPolyTime.const []
  have hred : ComputableInPolyTime (fun x =>
      omufWordRedOpens ext x.1.1.1.1 (dropDelimited x.1.1.1.2) x.1.2.1 x.1.2.2 x.2.2.1)
      postEnc (encList encIhatOpenedMsg) :=
    computableInPolyTime_filterMapWithInput (by dsimp only [postEnc]; realize_ppt)
      (by dsimp only [postEnc]; realize_ppt)
  have _ := computableInPolyTime_findBindingCollision (encIn := postEnc) cfg.com
    (n := fun x => x.1.1.1.1) (ck := fun x => dropDelimited x.1.1.1.2)
    (opens := fun x =>
      omufWordIssOpens cfg ext x.1.1.1.1 (dropDelimited x.1.1.1.2) x.1.1.2.1 x.1.1.2.2 x.2.2.2 ++
      omufWordRedOpens ext x.1.1.1.1 (dropDelimited x.1.1.1.2) x.1.2.1 x.1.2.2 x.2.2.1)
    (by dsimp only [postEnc]; realize_ppt) (by dsimp only [postEnc]; realize_ppt)
    (by dsimp only [postEnc]; realize_ppt)
  have hword : IsPPTOn (encProd encUnary encBits)
      (encProd encBits (encProd (encProd encBits encBits) (encProd encBits encBits)))
      (fun input => do
        let ck := dropDelimited input.2
        let (crsIss, tdIss) ← cfg.issueSys.setup input.1
        let (crsRed, tdRed) ← cfg.redeemSys.setup input.1
        let (_, out, log) ← runIhatOmufTranscriptWord cfg numKeys A input.1 ⟨ck, crsIss, crsRed⟩
        let col? := (findBindingCollision (ihatBlindComOfWord cfg.com input.1 ck).eval
            (omufWordIssOpens cfg ext input.1 ck crsIss tdIss log ++
              omufWordRedOpens ext input.1 ck crsRed tdRed out)).map fun col =>
          (col.commitment, (encIhatComMsg col.msg₀, col.opening₀),
            (encIhatComMsg col.msg₁, col.opening₁))
        col?.elim (do
            let k₀ ← cfg.nfKeyGen input.1
            let r₀ ← cfg.com.openSample input.1
            let m₀ : IhatComMsg (List Bool) (List Bool) := ⟨k₀, out.ctxIss⟩
            return (cfg.com.eval input.1 ck (encIhatComMsg m₀) r₀,
              (encIhatComMsg m₀, r₀), (encIhatComMsg m₀, r₀))) pure) := by
    realize_ppt
  refine hword.congr fun ⟨n, ckWord⟩ => ?_
  set ck := dropDelimited ckWord
  simp only [ihatOmufComBinderWord, ihatOmufComBinder, WordIhatConfig.toTyped_proofFreeIssue,
    WordIhatConfig.toTyped_mint_com, ihatBlindComOfWord, blindComOfWord, pmf_norm, PMF.map_bind]
  refine congrArg _ (funext fun ⟨crsIss, tdIss⟩ => congrArg _ (funext fun ⟨crsRed, tdRed⟩ => ?_))
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨_, out, log⟩ => ?_)
  simp only [Function.comp_apply, omufWordIssOpens, omufWordRedOpens, List.filterMap_map,
    Function.comp_def, toWordIssueRecord]
  cases findBindingCollision (fun m r => cfg.com.eval n ck (encIhatComMsg m) r) _ with
  | none => simp only [Option.map_none, Option.elim, pmf_norm, PMF.map_bind, PMF.pure_map]; rfl
  | some col => simp only [Option.map_some, Option.elim, pmf_norm, PMF.pure_map]

/-- `ihatOmufIssueExtractAdvWord` is uniformly strict PPT in `(n, ck, crsIss)` whenever `numKeys` is
unary polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufIssueExtractAdvWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn encSecWordPair (encList (encProd encIhatIssueStmt encBits))
      (fun p => ihatOmufIssueExtractAdvWord cfg numKeys A p.1 p.2.1 p.2.2) := by
  have _ := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  have _ := cfg.redeemSys.setup_ppt
  have hword : IsPPTOn encSecWordPair (encList (encProd encIhatIssueStmt encBits))
      (fun p => do
        let (crsRed, _) ← cfg.redeemSys.setup p.1
        let (_, _, log) ← runIhatOmufTranscriptWord cfg numKeys A p.1 ⟨p.2.1, p.2.2, crsRed⟩
        return log.map fun e => (⟨e.ctxIss, e.c⟩, e.proof)) := by
    realize_ppt
  refine hword.congr fun ⟨n, ck, crsIss⟩ => ?_
  simp only [ihatOmufIssueExtractAdvWord, ihatOmufIssueExtractAdv, pmf_norm]
  refine congrArg _ (funext fun ⟨crsRed, _⟩ => ?_)
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  refine congrArg _ (funext fun ⟨_, _, log⟩ => ?_)
  simp only [Function.comp_apply, List.map_map]
  rfl

/-- `ihatOmufRedeemExtractAdvWord` is uniformly strict PPT in `(n, ck, crsRed)` whenever `numKeys`
is unary polynomial-time computable and `A` is uniformly strict oracle PPT. -/
@[program_certificate]
theorem isPPTOn_ihatOmufRedeemExtractAdvWord (cfg : WordIhatConfig) {numKeys : ℕ → ℕ}
    {A : WordIhatOmufAdversary}
    (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hA : IsOraclePPT encIhatOmufOutput A) :
    IsPPTOn encSecWordPair (encList (encProd encIhatRedeemStmt encBits))
      (fun p => ihatOmufRedeemExtractAdvWord cfg numKeys A p.1 p.2.1 p.2.2) := by
  have _ := isPPTOn_runIhatOmufTranscriptWord cfg hnumKeys hA
  have _ := cfg.issueSys.setup_ppt
  have hword : IsPPTOn encSecWordPair (encList (encProd encIhatRedeemStmt encBits))
      (fun p => do
        let (crsIss, _) ← cfg.issueSys.setup p.1
        let (_, out, _) ← runIhatOmufTranscriptWord cfg numKeys A p.1 ⟨p.2.1, crsIss, p.2.2⟩
        return out.redemptions.map fun r =>
          (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf, r.req.proof)) := by
    realize_ppt
  refine hword.congr fun ⟨n, ck, crsRed⟩ => ?_
  simp only [ihatOmufRedeemExtractAdvWord, ihatOmufRedeemExtractAdv, pmf_norm]
  refine congrArg _ (funext fun ⟨crsIss, _⟩ => ?_)
  rw [eval_runIhatOmufTranscriptWord_eq, PMF.bind_map]
  rfl

/-! ### 4. Exact law and dyadic-scaled probability equalities -/

/-- Exact `PMF` law equality between `ihatTagCollisionWordGame` on `ihatOmufTagColliderWord` and
the setup-averaged typed `ihatTagCollisionExperiment` of `ihatOmufTagCollider`. -/
theorem eval_ihatTagCollision_ihatOmufColliderWord_eq (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ) :
    ProbComp.eval (ihatTagCollisionWordGame cfg
        (ihatOmufTagColliderWord cfg numKeys ext A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
          (ProbComp.eval (cfg.redeemSys.setup n)).bind fun red =>
            ProbComp.eval (ihatTagCollisionExperiment (cfg.toTyped n ⟨ck, iss.1, red.1⟩)
              (ihatOmufTagCollider (cfg.toTyped n ⟨ck, iss.1, red.1⟩) (numKeys n)
                (ext.redExtract n ck red.1 red.2)
                (A.toTyped n ⟨ck, iss.1, red.1⟩ (numKeys n)))) := by
  simp only [ihatTagCollisionWordGame, ihatOmufTagColliderWord, ihatTagCollisionExperiment,
    WordIhatConfig.toTyped_proofFreeIssue, WordIhatConfig.toTyped_mint_tag, pmf_norm]
  rfl

/-- Exact `PMF` law equality between `cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist` on
`ihatOmufComBinderWord` and the setup-averaged typed `bindingExperiment` of `ihatOmufComBinder`. -/
theorem eval_bindingGame_ihatOmufComBinderWord_eq (cfg : WordIhatConfig)
    (numKeys : ℕ → ℕ) (ext : WordIhatExtractors)
    (A : WordIhatOmufAdversary) (n : ℕ) :
    cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
        (ihatOmufComBinderWord cfg numKeys ext A) n =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
          (ProbComp.eval (cfg.redeemSys.setup n)).bind fun red =>
            ProbComp.eval
              ((cfg.toTyped n ⟨ck, iss.1, red.1⟩).mint.com.toCommitmentScheme.bindingExperiment
                (ihatOmufComBinder (cfg.toTyped n ⟨ck, iss.1, red.1⟩) (numKeys n)
                  (ext.issExtract n ck iss.1 iss.2) (ext.redExtract n ck red.1 red.2)
                  (A.toTyped n ⟨ck, iss.1, red.1⟩ (numKeys n)))) := by
  simp only [CommitmentScheme.bindingGame, CommitmentScheme.isBindingCollision,
    Unlinkability.WordOpeningCommitment.keyDist,
    Unlinkability.WordOpeningCommitment.toCommitmentScheme,
    Commitment.Scheme.bindingExperiment, BlindCom.toCommitmentScheme,
    ihatOmufComBinderWord, dropDelimited_encProd_encBits, WordIhatConfig.toTyped_mint_com,
    ihatBlindComOfWord, blindComOfWord, pmf_norm, PMF.bind_map, Function.comp_def]
  refine congrArg _ (funext fun ck => congrArg _ (funext fun iss =>
    congrArg _ (funext fun red => congrArg _ (funext fun col => ?_))))
  simp only [encIhatComMsg.injective.ne_iff]
  congr!

/-- Exact `PMF` law equality between `ihatIssueMultiExtractWordGame` on
`ihatOmufIssueExtractAdvWord` and the setup-averaged typed `multiExtractFailExperiment` of
`ihatOmufIssueExtractAdv`. -/
theorem eval_ihatIssueExtract_ihatOmufAdvWord_eq
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (issExtract : ℕ → List Bool → List Bool → List Bool →
      IhatIssueStmt (List Bool) (List Bool) → List Bool →
      Option (IhatIssueWit (List Bool) (List Bool)))
    (A : WordIhatOmufAdversary) (n : ℕ) :
    ProbComp.eval (ihatIssueMultiExtractWordGame cfg issExtract
        (ihatOmufIssueExtractAdvWord cfg numKeys A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
          (ProbComp.eval (cfg.redeemSys.setup n)).bind fun red =>
            ProbComp.eval (multiExtractFailExperiment
              (cfg.toTyped n ⟨ck, iss.1, red.1⟩).mint.issueProof
              (issExtract n ck iss.1 iss.2)
              (ihatOmufIssueExtractAdv (cfg.toTyped n ⟨ck, iss.1, red.1⟩) (numKeys n)
                (A.toTyped n ⟨ck, iss.1, red.1⟩ (numKeys n)))) := by
  simp only [ihatIssueMultiExtractWordGame, ihatOmufIssueExtractAdvWord,
    multiExtractFailExperiment, pmf_norm]
  rfl

/-- Exact `PMF` law equality between `ihatRedeemMultiExtractWordGame` on
`ihatOmufRedeemExtractAdvWord` and the setup-averaged typed `multiExtractFailExperiment` of
`ihatOmufRedeemExtractAdv`. -/
theorem eval_ihatRedeemExtract_ihatOmufAdvWord_eq
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ)
    (redExtract : ℕ → List Bool → List Bool → List Bool →
      IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) → List Bool →
      Option (IhatRedeemWit (List Bool) (List Bool) (List Bool)))
    (A : WordIhatOmufAdversary) (n : ℕ) :
    ProbComp.eval (ihatRedeemMultiExtractWordGame cfg redExtract
        (ihatOmufRedeemExtractAdvWord cfg numKeys A) n) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
          (ProbComp.eval (cfg.redeemSys.setup n)).bind fun red =>
            ProbComp.eval (multiExtractFailExperiment
              (cfg.toTyped n ⟨ck, iss.1, red.1⟩).redeemSys
              (redExtract n ck red.1 red.2)
              (ihatOmufRedeemExtractAdv (cfg.toTyped n ⟨ck, iss.1, red.1⟩) (numKeys n)
                (A.toTyped n ⟨ck, iss.1, red.1⟩ (numKeys n)))) := by
  simp only [ihatRedeemMultiExtractWordGame, ihatOmufRedeemExtractAdvWord,
    multiExtractFailExperiment, pmf_norm]
  refine congrArg _ (funext fun ck => ?_)
  rw [PMF.bind_comm (ProbComp.eval (cfg.redeemSys.setup n))]
  rfl

private theorem find?_range_pks_eq_finRange {m : ℕ} (pks : Fin (m + 1) → List Bool)
    (pkJ : List Bool) :
    ((List.range (m + 1)).find? fun k => decide ((List.ofFn pks).getD k [] = pkJ)) =
      ((List.finRange (m + 1)).find? fun k => decide (pks k = pkJ)).map Fin.val := by
  rw [show List.range (m + 1) = (List.finRange (m + 1)).map Fin.val from
    List.ext_getElem (by simp) fun i _ _ => by simp, List.find?_map]
  simp only [Function.comp_def, List.getD_ofFn]

private theorem slotSignHandler_support_length_le (S : WordSignatureScheme)
    (sigBound : ℕ → ℕ → ℕ) {n m : ℕ} {pk sk : List Bool} {guess : Fin (m + 1)}
    {otherKeys : Fin m → List Bool × List Bool}
    (hkeys : (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support)
    (hother : otherKeys ∈ (ProbComp.eval (OracleComp.replicateFin m (S.keyGen n))).support)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (S.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    {q : Signature.MultiKeySignQuery (m + 1) (List Bool)}
    {log : List (List Bool × List Bool)} {sig : List Bool} {log' : List (List Bool × List Bool)}
    (hmem : (sig, log') ∈ (ProbOracleComp.runWith
      (fun msg l => ProbComp.eval ((fun r => (r, l ++ [(msg, r)])) <$> S.sign sk msg))
      (Signature.slotSignHandler (S.toScheme n) guess otherKeys q) log).support) :
    sig.length ≤ sigBound n q.msg.length := by
  dsimp only [Signature.slotSignHandler] at hmem
  by_cases hslot : q.slot = guess
  · rw [hslot, Fin.insertNth_apply_same] at hmem
    simp only [ProbOracleComp.runWith_query, ProbComp.eval_map, PMF.mem_support_map_iff,
      Prod.mk.injEq] at hmem
    obtain ⟨r, hr, rfl, _⟩ := hmem
    exact hsigBound (pk, sk) hkeys q.msg r hr
  · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hslot
    rw [← hj, Fin.insertNth_apply_succAbove] at hmem
    simp only [WordSignatureScheme.toScheme_sign, ProbOracleComp.runWith_sample,
      PMF.mem_support_map_iff, Prod.mk.injEq] at hmem
    obtain ⟨r, hr, rfl, _⟩ := hmem
    exact hsigBound (otherKeys j) ((ProbComp.mem_support_replicateFin_iff _ _ _).mp hother j)
      q.msg r hr

private theorem eval_ihatOmufSignHandlerWord_simulate_eq
    (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ) (A : WordIhatOmufAdversary)
    {n m : ℕ} {pk sk : List Bool} {guess : Fin (m + 1)}
    {otherKeys : Fin m → List Bool × List Bool} (pp : WordIhatPublicParams)
    (hkeys : (pk, sk) ∈ (ProbComp.eval (cfg.sig.keyGen n)).support)
    (hother : otherKeys ∈ (ProbComp.eval (OracleComp.replicateFin m (cfg.sig.keyGen n))).support)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    let pks : Fin (m + 1) → List Bool := guess.insertNth pk fun j => (otherKeys j).1
    ProbComp.eval ((ProbOracleComp.simulate
        (Signature.slotSignHandler (cfg.sig.toScheme n) guess otherKeys)
        (ProbOracleComp.simulate
          (fun req : Unit × List Bool =>
            let q := wordMultiKeySignQueryDecoder.decode req.2
            if h : q.slot < m + 1 then ProbOracleComp.query ⟨⟨q.slot, h⟩, q.msg⟩ else pure [])
          ((OracleComp.interpret
            (OracleComp.sumHandler
              (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
              (ihatOmufSignHandlerWord cfg sigBound n pp (m + 1)))
            (A n (encProd encWordIhatPublicParams (encList encBits) (pp, List.ofFn pks)))).run
              []))).runState
          (fun msg l => (fun r => (r, l ++ [(msg, r)])) <$> cfg.sig.sign sk msg) |>.run []) =
      (ProbComp.eval ((ProbOracleComp.simulate
        (Signature.slotSignHandler (cfg.sig.toScheme n) guess otherKeys)
        ((ProbOracleComp.simulateState (ihatOmufSignHandler (cfg.toTyped n pp) (m + 1))
          (A.toTyped n pp (m + 1) pks)).run [])).runState
          (fun msg l => (fun r => (r, l ++ [(msg, r)])) <$> cfg.sig.sign sk msg) |>.run [])).map
        fun ⟨⟨out, log⟩, l⟩ => ((out, log.map toWordIssueRecord), l) := by
  intro pks
  rw [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate,
    ProbOracleComp.runWith_simulate, ProbOracleComp.runWith_run_interpret,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate,
    ProbOracleComp.simulateState, ProbOracleComp.runWith_run_interpret,
    WordIhatOmufAdversary.toTyped, ProbOracleComp.runWith_simulate, PMF.map_comp]
  rw [show ((fun x : (IHAT.OmufOutput wordIhatTypes ×
          List (IhatIssueRecord wordIhatCarriers (m + 1))) × List (List Bool × List Bool) =>
        ((x.1.1, x.1.2.map toWordIssueRecord), x.2)) ∘
      fun x : IHAT.OmufOutput wordIhatTypes ×
          List (IhatIssueRecord wordIhatCarriers (m + 1)) × List (List Bool × List Bool) =>
        ((x.1, x.2.1), x.2.2)) =
      (fun x : IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord ×
          List (List Bool × List Bool) => ((x.1, x.2.1), x.2.2)) ∘
        fun (a, st) => (a, (st.1.map toWordIssueRecord, st.2)) from rfl,
    ← PMF.map_comp]
  refine congrArg (PMF.map fun x : IHAT.OmufOutput wordIhatTypes × List WordIhatIssueRecord ×
      List (List Bool × List Bool) => ((x.1, x.2.1), x.2.2)) ?_
  rw [show (([] : List WordIhatIssueRecord), ([] : List (List Bool × List Bool))) =
      (([] : List (IhatIssueRecord wordIhatCarriers (m + 1))).map toWordIssueRecord, []) from rfl]
  refine (ProbOracleComp.runWith_map_state _ _
    (fun st : List (IhatIssueRecord wordIhatCarriers (m + 1)) × List (List Bool × List Bool) =>
      (st.1.map toWordIssueRecord, st.2)) (fun req ⟨log, signLog⟩ => ?_) _ ([], [])).symm
  dsimp only [StateT.run, ihatOmufSignHandlerWord]
  set q := wordIhatOmufQueryDecoder.decode req.2
  by_cases hlt : q.anchor < m + 1
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, ihatOmufSignHandler, WordIhatConfig.toTyped_mint_tag]
    rw [WordIhatConfig.toTyped_mint_issueProof_verify]
    cases cfg.issueSys.verify n pp.ck pp.crsIss (encIhatIssueStmt ⟨q.ctxIss, q.req.c⟩)
        q.req.proof with
    | false =>
      simp only [Bool.not_false, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm, PMF.pure_map,
        Prod.map_apply, id_eq]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure,
        wordMultiKeySignQueryDecoder.decode_enc, hlt, ↓reduceDIte, pmf_norm, PMF.map_bind,
        PMF.map_comp, PMF.pure_map, Function.comp_def]
      refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨sig, l'⟩ hmem => ?_
      simp only [← ProbComp.eval_map] at hmem
      simp only [Function.comp_apply, Prod.map_apply, id_eq, List.map_cons, toWordIssueRecord,
        List.take_of_length_le
          (slotSignHandler_support_length_le cfg.sig sigBound hkeys hother hsigBound hmem)]
  · simp only [hlt, ↓reduceDIte, ↓reduceIte, ProbOracleComp.runWith_pure, pmf_norm,
      PMF.pure_map]

private noncomputable def omufSetupPMF (cfg : WordIhatConfig) (n : ℕ) :
    PMF (List Bool × (List Bool × List Bool) × (List Bool × List Bool)) :=
  (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
    (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
      (ProbComp.eval (cfg.redeemSys.setup n)).map fun red => (ck, iss, red)

private lemma omufSetupPMF_bind {α : Type} (cfg : WordIhatConfig) (n : ℕ)
    (f : List Bool × (List Bool × List Bool) × (List Bool × List Bool) → PMF α) :
    (omufSetupPMF cfg n).bind f =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
          (ProbComp.eval (cfg.redeemSys.setup n)).bind fun red => f (ck, iss, red) := by
  simp only [omufSetupPMF, PMF.bind_bind, PMF.bind_map, Function.comp_def]

private theorem eval_singleKey_ihatOmufMultiKeyForgerWord_toTyped_eq
    (cfg : WordIhatConfig) (sigBound : ℕ → ℕ → ℕ) (ext : WordIhatExtractors)
    (A : WordIhatOmufAdversary) {n m : ℕ}
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    ProbComp.eval ((cfg.sig.toScheme n).eufCmaExperiment
        (singleKeyOfMultiKeyForger (cfg.sig.toScheme n) m
          ((ihatOmufMultiKeyForgerWord cfg sigBound ext A).toTyped n m))) =
      (ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
        (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
          (ProbComp.eval (cfg.redeemSys.setup n)).bind fun red =>
            ProbComp.eval ((cfg.toTyped n ⟨ck, iss.1, red.1⟩).mint.sig.eufCmaExperiment
              (ihatOmufSingleKeyForger (cfg.toTyped n ⟨ck, iss.1, red.1⟩) (m + 1)
                (ext.redExtract n ck red.1 red.2)
                (A.toTyped n ⟨ck, iss.1, red.1⟩ (m + 1)))) := by
  rw [← omufSetupPMF_bind (f := fun s =>
    ProbComp.eval ((cfg.toTyped n ⟨s.1, s.2.1.1, s.2.2.1⟩).mint.sig.eufCmaExperiment
      (ihatOmufSingleKeyForger (cfg.toTyped n ⟨s.1, s.2.1.1, s.2.2.1⟩) (m + 1)
        (ext.redExtract n s.1 s.2.2.1 s.2.2.2)
        (A.toTyped n ⟨s.1, s.2.1.1, s.2.2.1⟩ (m + 1)))))]
  simp only [ihatOmufSingleKeyForger, Signature.Scheme.eufCmaExperiment, forgeExperiment,
    singleKeyOfMultiKeyForger, WordIhatConfig.toTyped_mint_sig, WordSignatureScheme.toScheme_keyGen,
    WordSignatureScheme.toScheme_sign, WordSignatureScheme.toScheme_verify,
    show ∀ sk : List Bool, Signer.ofSign cfg.sig.sign sk = fun _ msg => some (cfg.sig.sign sk msg)
      from fun _ => rfl, ProbOracleComp.runLogWith_some, ProbOracleComp.runLog,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, pmf_norm]
  rw [PMF.bind_comm (omufSetupPMF cfg n)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  rw [PMF.bind_comm (omufSetupPMF cfg n)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun guess _ => ?_
  rw [PMF.bind_comm (omufSetupPMF cfg n)]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun otherKeys hother => ?_
  let pks : Fin (m + 1) → List Bool := guess.insertNth pk fun j => (otherKeys j).1
  rw [omufSetupPMF_bind]
  simp only [WordMultiKeyForger.toTyped, ihatOmufMultiKeyForgerWord, ihatOmufMultiKeyForger,
    (Decoder.list Decoder.bits).decode_enc, List.length_ofFn,
    ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample, ProbOracleComp.simulate_pure,
    ProbOracleComp.runState_bind, ProbOracleComp.runState_sample, ProbOracleComp.runState_pure,
    StateT.run_bind, StateT.run_lift, StateT.run_pure, pmf_norm]
  refine congrArg _ (funext fun ck => congrArg _ (funext fun ⟨crsIss, _⟩ =>
    congrArg _ (funext fun ⟨crsRed, tdRed⟩ => ?_)))
  let pp : WordIhatPublicParams := ⟨ck, crsIss, crsRed⟩
  rw [eval_ihatOmufSignHandlerWord_simulate_eq cfg sigBound A pp hkeys hother hsigBound,
    PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨⟨out, log⟩, signLog⟩ _ => ?_
  dsimp only [Function.comp_apply]
  suffices hopt : ∀ (o₁ : Option WordMultiKeyForgery)
      (o₂ : Option (Signature.MultiKeyForgery (m + 1) (List Bool) (List Bool))),
      o₁ = o₂.map (fun f => ⟨f.slot.val, f.msg, f.sig⟩) →
      PMF.pure (cfg.sig.verify pk (o₁.getD ⟨0, [], []⟩).msg (o₁.getD ⟨0, [], []⟩).sig &&
        freshMessage (o₁.getD ⟨0, [], []⟩).msg (o₁.getD ⟨0, [], []⟩).sig signLog) =
      PMF.pure (cfg.sig.verify pk (o₂.getD ⟨0, default, default⟩).msg
          (o₂.getD ⟨0, default, default⟩).sig &&
        freshMessage (o₂.getD ⟨0, default, default⟩).msg
          (o₂.getD ⟨0, default, default⟩).sig signLog) by
    refine hopt _ _ ?_
    rw [List.map_findSome?]
    congr 1
    funext r
    dsimp only [Function.comp_apply]
    cases ext.redExtract n ck crsRed tdRed
        (IhatRedeemStmt.ofParams (out.redeemParams r.chal) r.req.nf) r.req.proof with
    | none => rfl
    | some w =>
      dsimp only [Option.elim]
      rw [WordIhatConfig.toTyped_maxShowsCap, WordIhatConfig.toTyped_maxAnchorsCap,
        WordIhatConfig.toTyped_deriveNf, WordIhatConfig.toTyped_mint_com,
        WordIhatConfig.toTyped_mint_tag, WordIhatConfig.toTyped_mint_sig]
      split_ifs with hchk
      · rfl
      · cases out.anchors[w.anchorIdx]? with
        | none => rfl
        | some pkJ =>
          dsimp only [Option.elim]
          rw [show (log.map toWordIssueRecord).any _ = log.any (fun e =>
              decide (pks e.anchor = pkJ ∧ cfg.tag n ck e.c e.ctxIss =
                cfg.tag n ck ((ihatBlindComOfWord cfg.com n ck).eval ⟨w.nfKey, out.ctxIss⟩ w.r)
                  out.ctxIss)) by
            rw [List.any_map]
            refine congrArg (List.any log) (funext fun e => ?_)
            simp only [Function.comp_apply, toWordIssueRecord, ihatBlindComOfWord, blindComOfWord,
              List.getD_ofFn]
            exact decide_eq_decide.mpr Iff.rfl]
          split_ifs with hs
          · rfl
          · rw [find?_range_pks_eq_finRange pks pkJ, Option.map_map, Option.map_map]
            rfl
  rintro _ (_ | f) rfl <;> rfl

/-- Exact dyadic-scaled success-probability equality between `ihatOmufSingleKeyForger` (averaged
over commitment key and CRS setups) and `ihatOmufSingleKeyForgerWord` (in `cfg.sig.eufCmaGame`),
holding for every `n : ℕ` (both `numKeys n = 0` and `numKeys n = m + 1`) whenever `sigBound`
bounds `cfg.sig.sign` output lengths on supported keys. -/
theorem succProbability_eufCmaGame_ihatOmufForgerWord_eq
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    ((numKeys n : ℕ) : ℝ) *
        (Game.succProbability
          ((ProbComp.eval (cfg.com.keyGen n)).bind fun ck =>
            (ProbComp.eval (cfg.issueSys.setup n)).bind fun iss =>
              (ProbComp.eval (cfg.redeemSys.setup n)).bind fun red =>
                ProbComp.eval ((cfg.toTyped n ⟨ck, iss.1, red.1⟩).mint.sig.eufCmaExperiment
                  (ihatOmufSingleKeyForger (cfg.toTyped n ⟨ck, iss.1, red.1⟩) (numKeys n)
                    (ext.redExtract n ck red.1 red.2)
                    (A.toTyped n ⟨ck, iss.1, red.1⟩ (numKeys n))))) : ℝ) =
      ((dyadicSize (numKeys n) : ℕ) : ℝ) *
        (Game.succProbability
          (ProbComp.eval (cfg.sig.eufCmaGame
            (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n)) : ℝ) := by
  cases hN : numKeys n with
  | zero =>
    have hzero : ProbComp.eval (cfg.sig.eufCmaGame
        (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n) = PMF.pure false := by
      simp only [ihatOmufSingleKeyForgerWord, WordSignatureScheme.eufCmaGame,
        singleKeyOfMultiKeyForgerWord, hN, Nat.not_lt_zero, ↓reduceIte,
        ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_sample, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        ProbOracleComp.runWith_pure, WordSignatureScheme.signingOracle,
        SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, Prod.map_apply, id_eq,
        pmf_norm, List.contains_cons, beq_self_eq_true, Bool.true_or, Bool.not_true,
        Bool.false_and, PMF.bind_const]
    rw [hzero]
    simp only [Nat.cast_zero, zero_mul, Game.succProbability, PMF.pure_apply, Bool.true_eq_false,
      ↓reduceIte, ENNReal.toNNReal_zero, NNReal.coe_zero, mul_zero]
  | succ m =>
    have hmain := Signature.succProbability_eufCmaGame_singleKeyOfMultiKeyForgerWord_eq
      cfg.sig numKeys sigBound (ihatOmufMultiKeyForgerWord cfg sigBound ext A) hN hsigBound
    rw [Experiment.succProbability,
      eval_singleKey_ihatOmufMultiKeyForgerWord_toTyped_eq cfg sigBound ext A hsigBound] at hmain
    simpa only [ihatOmufSingleKeyForgerWord, hN] using hmain

/-! ### 5. Concrete word-level OMUF bound, asymptotic CRS-model step, and tag-collision helpers -/

/-- Concrete CRS-model word-level `IHAT-OMUF` bound for every `n : ℕ` (handling `numKeys n = 0`
and both issuance modes), expressing `ihatOmufWordGame` via the five certified word-level
reductions with dyadic loss factor `dyadicSize (numKeys n) ≤ 2 * (numKeys n + 1)`. -/
theorem succProbability_ihatOmufWordGame_le
    (cfg : WordIhatConfig) (numKeys : ℕ → ℕ) (sigBound : ℕ → ℕ → ℕ)
    (ext : WordIhatExtractors) (A : WordIhatOmufAdversary) (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (cfg.sig.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (cfg.sig.sign keys.2 msg)).support →
        sig.length ≤ sigBound n msg.length) :
    (Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) : ℝ) ≤
      ((dyadicSize (numKeys n) : ℕ) : ℝ) *
        (Game.succProbability (ProbComp.eval
          (cfg.sig.eufCmaGame
            (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A) n)) : ℝ) +
      (Game.succProbability (ProbComp.eval
        (ihatTagCollisionWordGame cfg
          (ihatOmufTagColliderWord cfg numKeys ext A) n)) : ℝ) +
      (Game.succProbability
        (cfg.com.toCommitmentScheme.bindingGame cfg.com.keyDist
          (ihatOmufComBinderWord cfg numKeys ext A) n) : ℝ) +
      (if cfg.proofFreeIssue then (0 : ℝ) else
        (Game.succProbability (ProbComp.eval
          (ihatIssueMultiExtractWordGame cfg ext.issExtract
            (ihatOmufIssueExtractAdvWord cfg numKeys A) n)) : ℝ)) +
      (Game.succProbability (ProbComp.eval
        (ihatRedeemMultiExtractWordGame cfg ext.redExtract
          (ihatOmufRedeemExtractAdvWord cfg numKeys A) n)) : ℝ) := by
  let μ := omufSetupPMF cfg n
  let S := List Bool × (List Bool × List Bool) × (List Bool × List Bool)
  let ppOf (s : S) : WordIhatPublicParams := ⟨s.1, s.2.1.1, s.2.2.1⟩
  let c (s : S) := cfg.toTyped n (ppOf s)
  let a (s : S) := A.toTyped n (ppOf s) (numKeys n)
  let iExt (s : S) := ext.issExtract n s.1 s.2.1.1 s.2.1.2
  let rExt (s : S) := ext.redExtract n s.1 s.2.2.1 s.2.2.2
  let fOmuf s := ProbComp.eval (IHAT.omufExperiment (commitProveIHAT (c s)) (numKeys n) (a s))
  let fSig s := ProbComp.eval ((c s).mint.sig.eufCmaExperiment
    (ihatOmufSingleKeyForger (c s) (numKeys n) (rExt s) (a s)))
  let fTag s := ProbComp.eval (ihatTagCollisionExperiment (c s)
    (ihatOmufTagCollider (c s) (numKeys n) (rExt s) (a s)))
  let fBind s := ProbComp.eval ((c s).mint.com.toCommitmentScheme.bindingExperiment
    (ihatOmufComBinder (c s) (numKeys n) (iExt s) (rExt s) (a s)))
  let fIss s : PMF Bool := if cfg.proofFreeIssue then PMF.pure false
    else ProbComp.eval (multiExtractFailExperiment (c s).mint.issueProof (iExt s)
      (ihatOmufIssueExtractAdv (c s) (numKeys n) (a s)))
  let fRed s := ProbComp.eval (multiExtractFailExperiment (c s).redeemSys (rExt s)
    (ihatOmufRedeemExtractAdv (c s) (numKeys n) (a s)))
  have hpt s :
      fOmuf s true ≤ (numKeys n : ℝ≥0∞) * fSig s true + fTag s true + fBind s true +
        fIss s true + fRed s true := by
    have hconc := commitProveIHAT_omufExperiment_succProbability_le
      (c s) (numKeys n) (iExt s) (rExt s) (a s)
    rw [← ENNReal.coe_le_coe] at hconc
    cases hpf : cfg.proofFreeIssue <;>
      simp only [fIss, hpf, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false, c,
        WordIhatConfig.toTyped_proofFreeIssue, PMF.pure_apply, ENNReal.coe_add, ENNReal.coe_mul,
        ENNReal.coe_natCast, ENNReal.coe_zero, Experiment.succProbability, Game.succProbability,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)] at hconc ⊢ <;> exact hconc
  have havg : (μ.bind fOmuf) true ≤ (numKeys n : ℝ≥0∞) * (μ.bind fSig) true + (μ.bind fTag) true +
      (μ.bind fBind) true + (μ.bind fIss) true + (μ.bind fRed) true := by
    simp only [PMF.bind_apply]
    refine (tsum_le_tsum fun s => mul_le_mul_of_nonneg_left (hpt s) zero_le).trans_eq ?_
    simp_rw [mul_add, mul_left_comm (μ _)]
    simp only [tsum_add, ENNReal.tsum_mul_left]; rfl
  have hnn' : Game.succProbability (μ.bind fOmuf) ≤ (numKeys n : ℝ≥0) * Game.succProbability
      (μ.bind fSig) + Game.succProbability (μ.bind fTag) + Game.succProbability (μ.bind fBind) +
      Game.succProbability (μ.bind fIss) + Game.succProbability (μ.bind fRed) := by
    ennreal_to_nnreal [Game.succProbability] using havg
  have hnn := NNReal.coe_le_coe.mpr hnn'
  simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, μ, omufSetupPMF_bind,
    fOmuf, fSig, fTag, fBind, fRed, c, a, iExt, rExt, ppOf] at hnn
  have homuf : ProbComp.eval (ihatOmufWordGame cfg numKeys A n) = μ.bind fOmuf := by
    simp only [ihatOmufWordGame, μ, omufSetupPMF_bind, fOmuf, c, a, ppOf, pmf_norm]
  rw [homuf, omufSetupPMF_bind]
  dsimp only [fOmuf, c, a, ppOf]
  rw [succProbability_eufCmaGame_ihatOmufForgerWord_eq cfg numKeys sigBound ext A n hsigBound,
    ← eval_ihatTagCollision_ihatOmufColliderWord_eq cfg numKeys ext A n,
    ← eval_bindingGame_ihatOmufComBinderWord_eq cfg numKeys ext A n,
    ← eval_ihatRedeemExtract_ihatOmufAdvWord_eq cfg numKeys ext.redExtract A n] at hnn
  cases hpf : cfg.proofFreeIssue with
  | true =>
    simp only [fIss, hpf, ↓reduceIte, PMF.bind_const, Game.succProbability, PMF.pure_apply,
      Bool.true_eq_false, ENNReal.toNNReal_zero, NNReal.coe_zero] at hnn
    simp only [↓reduceIte]; linarith
  | false =>
    simp only [fIss, hpf, Bool.false_eq_true, ↓reduceIte, c, a, iExt, ppOf] at hnn
    rw [← eval_ihatIssueExtract_ihatOmufAdvWord_eq cfg numKeys ext.issExtract A n] at hnn
    simp only [Bool.false_eq_true, ↓reduceIte]; linarith

/-- Asymptotic CRS-model word-level `IHAT-OMUF` security step (not a ROM / VOLE-in-the-Head
extraction proof as in `[VOLEIHAT2026]` or `[VoleMole2026]`, which remains open under `#7068`):
if `cfg.sig.EUFCMA` holds (`[BonehShoup2023]`, Section 13.1, Definition 13.2),
`cfg.com.toCommitmentScheme.Binding` holds under `cfg.com.keyDist` (`[BonehShoup2023]`,
Section 8.12, Definition 8.8), tag collisions are negligible against uniform strict-PPT finders,
and the trapdoored CRS extractors `ext.issExtract` (when `proofFreeIssue = false`) and
`ext.redExtract` have negligible multi-proof extraction failure against trapdoor-free uniform
strict-PPT adversaries seeing only `(n, ck, crs)`, then every uniform strict oracle-PPT
`WordIhatOmufAdversary` has negligible winning probability in `ihatOmufWordGame cfg numKeys A` for
any unary polynomial-time anchor-count schedule `numKeys`. -/
theorem negligible_ihatOmufWordGame_of_assumptions
    (cfg : WordIhatConfig) (ext : WordIhatExtractors)
    {numKeys : ℕ → ℕ} (hnumKeys : ComputableInPolyTime numKeys encUnary encUnary)
    (hEUF : cfg.sig.EUFCMA)
    (hTag : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)))
    (hBind : cfg.com.toCommitmentScheme.Binding cfg.com.keyDist)
    (hIssExt : cfg.proofFreeIssue = false →
      Game.Indistinguishable
        (fun B n => ProbComp.eval (ihatIssueMultiExtractWordGame cfg ext.issExtract B n))
        (fun _ _ => PMF.pure false)
        (fun B => IsPPTOn encSecWordPair
          (encList (encProd encIhatIssueStmt encBits)) (fun p => B p.1 p.2.1 p.2.2)))
    (hRedExt : Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatRedeemMultiExtractWordGame cfg ext.redExtract B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn encSecWordPair
        (encList (encProd encIhatRedeemStmt encBits)) (fun p => B p.1 p.2.1 p.2.2)))
    (A : WordIhatOmufAdversary) (hA : IsOraclePPT encIhatOmufOutput A) :
    Negligible fun n =>
      Game.succProbability (ProbComp.eval (ihatOmufWordGame cfg numKeys A n)) := by
  obtain ⟨sigBound, hsigPoly, hsigLen⟩ := cfg.sig.toSignatureScheme.exists_sign_length_bound
  have hSig := hEUF.negligible
    (ihatOmufSingleKeyForgerWord cfg numKeys sigBound ext A)
    (isOraclePPT_ihatOmufSingleKeyForgerWord cfg ext hnumKeys hsigPoly hA)
  have hTagN : Negligible fun n => Game.succProbability (ProbComp.eval
      (ihatTagCollisionWordGame cfg (ihatOmufTagColliderWord cfg numKeys ext A) n)) := by
    simpa only [Game.advantage_pure_false] using hTag
      (ihatOmufTagColliderWord cfg numKeys ext A)
      (isPPTOn_ihatOmufTagColliderWord cfg ext hnumKeys hA)
  have hBindN := hBind
    (ihatOmufComBinderWord cfg numKeys ext A)
    (isPPTOn_ihatOmufComBinderWord cfg ext hnumKeys hA)
  have hRedN : Negligible fun n => Game.succProbability (ProbComp.eval
      (ihatRedeemMultiExtractWordGame cfg ext.redExtract
        (ihatOmufRedeemExtractAdvWord cfg numKeys A) n)) := by
    simpa only [Game.advantage_pure_false] using hRedExt
      (ihatOmufRedeemExtractAdvWord cfg numKeys A)
      (isPPTOn_ihatOmufRedeemExtractAdvWord cfg hnumKeys hA)
  cases hpf : cfg.proofFreeIssue with
  | true =>
    negligible using fun n => by
      simpa only [hpf, ↓reduceIte] using
        succProbability_ihatOmufWordGame_le cfg numKeys sigBound ext A n (hsigLen n)
  | false =>
    have hIssN : Negligible fun n => Game.succProbability (ProbComp.eval
        (ihatIssueMultiExtractWordGame cfg ext.issExtract
          (ihatOmufIssueExtractAdvWord cfg numKeys A) n)) := by
      simpa only [Game.advantage_pure_false] using hIssExt hpf
        (ihatOmufIssueExtractAdvWord cfg numKeys A)
        (isPPTOn_ihatOmufIssueExtractAdvWord cfg hnumKeys hA)
    negligible using fun n => by
      simpa only [hpf, Bool.false_eq_true, ↓reduceIte] using
        succProbability_ihatOmufWordGame_le cfg numKeys sigBound ext A n (hsigLen n)

/-- In proof-bearing mode (`proofFreeIssue = false`), whenever `cfg.tag` is injective in its
commitment argument (e.g. `tag n ck c _ = c`), `ihatTagCollisionWordGame` has success probability
identically `0`, unconditionally discharging the tag-collision premise of
`negligible_ihatOmufWordGame_of_assumptions`. -/
theorem ihatTagCollisionIndist_of_com_inj (cfg : WordIhatConfig)
    (hPB : cfg.proofFreeIssue = false)
    (hInj : ∀ n ck c₁ c₂ ctx₁ ctx₂, cfg.tag n ck c₁ ctx₁ = cfg.tag n ck c₂ ctx₂ → c₁ = c₂) :
    Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)) := by
  intro B _
  have hzero (n : ℕ) :
      Game.advantage (ProbComp.eval (ihatTagCollisionWordGame cfg B n)) (PMF.pure false) = 0 := by
    have ht (ck : List Bool) :
        ProbComp.eval (ihatTagCollisionExperiment (cfg.toTyped n ⟨ck, [], []⟩) (B n ck)) true =
          0 := by
      have hsp := congrArg ENNReal.ofNNReal
        (ihatTagCollisionExperiment_eq_zero_of_com_inj (cfg.toTyped n ⟨ck, [], []⟩)
          hPB (hInj n ck) (B n ck))
      simpa only [Experiment.succProbability, Game.succProbability,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_zero] using hsp
    simp only [Game.advantage_pure_false, Game.succProbability, ihatTagCollisionWordGame,
      ProbComp.eval_bind, PMF.bind_apply, ht, mul_zero, tsum_zero, ENNReal.toNNReal_zero]
  simpa only [hzero] using negligible_zero

/-- Word-level `CollisionFinderFor (ℕ × List Bool)` lifting a tag-collision finder into
`CollisionResistantFor (encProd encUnary encBits) cfg.com.keyDist cfg.tagHash`. -/
private def ihatTagCollisionFinder
    (B : ℕ → List Bool →
      ProbComp (Option (IhatTagPair (List Bool) (List Bool) ×
        IhatTagPair (List Bool) (List Bool)))) :
    CollisionFinderFor (ℕ × List Bool) := fun n k => do
  match ← B n k.2 with
  | none => return ([], [])
  | some (p₁, p₂) => return (encIhatTagPair p₁, encIhatTagPair p₂)

/-- `ihatTagCollisionFinder B` is uniformly strict PPT whenever `B` is uniformly strict PPT. -/
private theorem isPPTOn_ihatTagCollisionFinder
    {B : ℕ → List Bool →
      ProbComp (Option (IhatTagPair (List Bool) (List Bool) ×
        IhatTagPair (List Bool) (List Bool)))}
    (hB : IsPPTOn (encProd encUnary encBits)
      encIhatTagCollisionOut (fun p => B p.1 p.2)) :
    IsPPTOn (encProd encUnary (encProd encUnary encBits)) (encProd encBits encBits)
      (fun p => ihatTagCollisionFinder B p.1 p.2) := by
  realize_ppt [ihatTagCollisionFinder]

/-- Standard `CollisionResistantFor` on `cfg.tagHash` under `cfg.com.keyDist` (`[BonehShoup2023]`,
Section 8.1, Definitions 8.1–8.2) discharges the tag-collision premise of
`negligible_ihatOmufWordGame_of_assumptions` in both proof-free and proof-bearing modes. -/
theorem ihatTagCollisionIndist_of_collisionResistantFor (cfg : WordIhatConfig)
    (hCR : CollisionResistantFor (encProd encUnary encBits) cfg.com.keyDist cfg.tagHash) :
    Game.Indistinguishable
      (fun B n => ProbComp.eval (ihatTagCollisionWordGame cfg B n))
      (fun _ _ => PMF.pure false)
      (fun B => IsPPTOn (encProd encUnary encBits)
        encIhatTagCollisionOut (fun p => B p.1 p.2)) := by
  intro B hB
  have hneg := hCR.negligible (ihatTagCollisionFinder B) (isPPTOn_ihatTagCollisionFinder hB)
  have hle (n : ℕ) :
      Game.advantage (ProbComp.eval (ihatTagCollisionWordGame cfg B n)) (PMF.pure false) ≤
        Game.succProbability (collisionGameFor cfg.com.keyDist cfg.tagHash (fun _ _ _ => true)
          (ihatTagCollisionFinder B) n) := by
    rw [Game.advantage_pure_false]
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [ihatTagCollisionWordGame, ihatTagCollisionExperiment, collisionGameFor,
      Game.withSetup, collisionExperiment, Unlinkability.WordOpeningCommitment.keyDist,
      ihatTagCollisionFinder, pmf_norm, PMF.bind_map, Function.comp_def]
    refine PMF.bind_apply_mono_on_support _ true fun ck _ =>
      PMF.bind_apply_mono_on_support _ true fun res _ => ?_
    cases res with
    | none => simp [isCollisionFor]
    | some pair =>
      rcases pair with ⟨p₁, p₂⟩
      simp only [pmf_norm, PMF.pure_apply, isCollisionFor, WordIhatConfig.tagHash,
        ihatTagPairDecoder.decode_enc, Bool.true_and, WordIhatConfig.toTyped_proofFreeIssue,
        WordIhatConfig.toTyped_mint_tag]
      by_cases ht : cfg.tag n ck p₁.c p₁.ctxIss = cfg.tag n ck p₂.c p₂.ctxIss
      · by_cases hd : ihatTagDistinct (C := wordIhatCarriers) cfg.proofFreeIssue p₁ p₂ = true
        · have hne : p₁ ≠ p₂ := by
            cases hpf : cfg.proofFreeIssue <;>
              simp only [ihatTagDistinct, hpf, ↓reduceIte, Bool.false_eq_true,
                decide_eq_true_eq] at hd
            · exact mt (congrArg IhatTagPair.c) hd
            · exact hd
          have hneW : encIhatTagPair p₁ ≠ encIhatTagPair p₂ :=
            encIhatTagPair.injective.ne_iff.mpr hne
          simp only [ht, hd, bne_iff_ne.mpr hneW, decide_true, Bool.true_and, ↓reduceIte, le_refl]
        · simp only [hd, Bool.false_and, Bool.true_eq_false, ↓reduceIte, zero_le]
      · simp only [ht, decide_false, Bool.and_false, Bool.true_eq_false, ↓reduceIte, zero_le]
  exact negligible_of_le hneg hle

/-! ### 6. Positive and negative witnesses for CRS-model word-level IHAT-OMUF -/

private def omufNegWitnessConfig : WordIhatConfig where
  sig :=
    { keyGen := fun _ => pure ([], [])
      sign := fun _ _ => pure []
      verify := fun _ _ _ => true
      keyGen_ppt := by realize_ppt
      sign_ppt := by realize_ppt
      verify_polyTime := by realize_ppt
      verify_sign := fun _ _ _ _ _ _ _ => rfl }
  com :=
    { keyGen := fun _ => pure []
      openSample := fun _ => pure []
      eval := fun _ _ _ _ => []
      keyGen_ppt := by realize_ppt
      openSample_ppt := by realize_ppt
      eval_polyTime := by realize_ppt }
  nfKeyGen := fun _ => pure []
  deriveNf := fun _ _ _ _ => []
  tag := fun _ _ _ _ => []
  proofFreeIssue := false
  issueSys :=
    { setup := fun _ => pure ([], [])
      prove := fun _ _ _ _ _ => pure []
      verify := fun _ _ _ _ _ => true
      simSetup := fun _ => pure ([], [])
      simulate := fun _ _ _ _ _ => pure []
      setup_ppt := by realize_ppt
      prove_ppt := by realize_ppt
      verify_polyTime := by realize_ppt
      simSetup_ppt := by realize_ppt
      simulate_ppt := by realize_ppt }
  redeemSys :=
    { setup := fun _ => pure ([], [])
      prove := fun _ _ _ _ _ => pure []
      verify := fun _ _ _ _ _ => true
      simSetup := fun _ => pure ([], [])
      simulate := fun _ _ _ _ _ => pure []
      setup_ppt := by realize_ppt
      prove_ppt := by realize_ppt
      verify_polyTime := by realize_ppt
      simSetup_ppt := by realize_ppt
      simulate_ppt := by realize_ppt }
  nfKeyGen_ppt := by realize_ppt
  deriveNf_polyTime := by realize_ppt
  tag_polyTime := by realize_ppt
  maxShowsCap_polyTime := by realize_ppt
  maxAnchorsCap_polyTime := by realize_ppt

private example :
    let A : WordIhatOmufAdversary := fun _ _ =>
      pure ⟨[[]], [], [], 1, [⟨⟨[], []⟩, []⟩]⟩
    Game.succProbability (ProbComp.eval (ihatOmufWordGame omufNegWitnessConfig (fun _ => 1) A 0)) =
      1 := by
  intro A
  have hev : ProbComp.eval (ihatOmufWordGame omufNegWitnessConfig (fun _ => 1) A 0) =
      PMF.pure true := by
    simp only [ihatOmufWordGame, IHAT.omufExperiment, WordIhatOmufAdversary.toTyped, A,
      omufNegWitnessConfig, WordIhatConfig.toTyped, commitProveIHAT,
      WordPresentationSystem.toPresentationSystem, WordSignatureScheme.toScheme,
      OracleComp.replicateFin_succ, OracleComp.replicateFin_zero,
      ProbOracleComp.simulate_pure, ProbOracleComp.runState_pure, StateT.run_pure, pmf_norm,
      IHAT.omufAccept, IHAT.validAnchorSet, IHAT.allHonestAnchors,
      IHAT.OmufOutput.redeemParams, IHAT.OmufState.budgetOn, IHAT.OmufState.issuedCount,
      IhatConfig.withinCaps, IhatRedeemStmt.ofParams, withinCap,
      List.isEmpty_cons, List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil,
      List.all_cons, List.all_nil, List.finRange_succ, List.finRange_zero, List.any_cons,
      List.mapM_cons, List.mapM_nil, List.length_cons, List.length_nil, List.count_nil,
      List.map_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Fin.cons_zero,
      decide_true, Bool.not_false, Bool.true_and, Bool.and_true, Bool.true_or, ↓reduceIte]
    rfl
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private example :
    let B : ℕ → List Bool →
        ProbComp (Option (IhatTagPair (List Bool) (List Bool) ×
          IhatTagPair (List Bool) (List Bool))) :=
      fun _ _ => pure (some (⟨[], []⟩, ⟨[true], []⟩))
    Game.succProbability (ProbComp.eval (ihatTagCollisionWordGame omufNegWitnessConfig B 0)) =
      1 := by
  intro B
  have hev : ProbComp.eval (ihatTagCollisionWordGame omufNegWitnessConfig B 0) = PMF.pure true := by
    simp only [ihatTagCollisionWordGame, ihatTagCollisionExperiment, B, omufNegWitnessConfig,
      WordIhatConfig.toTyped, ihatTagDistinct, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.pure_bind, Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true,
      decide_true, Bool.and_self]
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private example :
    let B : ℕ → List Bool → List Bool →
        ProbComp (List (IhatIssueStmt (List Bool) (List Bool) × List Bool)) :=
      fun _ _ _ => pure [(⟨[], []⟩, [])]
    Game.succProbability (ProbComp.eval (ihatIssueMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ _ _ => none) B 0)) = 1 := by
  intro B
  have hev : ProbComp.eval (ihatIssueMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ _ _ => none) B 0) = PMF.pure true := by
    simp only [ihatIssueMultiExtractWordGame, multiExtractFailExperiment, B, omufNegWitnessConfig,
      WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      List.any_cons, Bool.true_and, Bool.true_or]
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private example :
    let B : ℕ → List Bool → List Bool →
        ProbComp (List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
          List Bool)) :=
      fun _ _ _ => pure [(⟨[], [], [], [], 0, []⟩, [])]
    Game.succProbability (ProbComp.eval (ihatRedeemMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ _ _ => none) B 0)) = 1 := by
  intro B
  have hev : ProbComp.eval (ihatRedeemMultiExtractWordGame omufNegWitnessConfig
      (fun _ _ _ _ _ _ => none) B 0) = PMF.pure true := by
    simp only [ihatRedeemMultiExtractWordGame, multiExtractFailExperiment, B, omufNegWitnessConfig,
      WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind,
      List.any_cons, Bool.true_and, Bool.true_or]
  simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

private theorem crsPosWitnessIssueVerify_polyTime :
    ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool × List Bool × List Bool =>
        let stmt := ihatIssueStmtDecoder.decode x.2.2.2.1
        let msg := ihatComMsgDecoder.decode stmt.c
        (x.2.2.2.2 == true :: x.2.2.1) && (encIhatComMsg msg == stmt.c) &&
          (msg.ctxIss == stmt.ctxIss))
      encSecWordQuad encBool := by
  have hmsg : ComputableInPolyTime
      (fun x : ℕ × List Bool × List Bool × List Bool × List Bool =>
        encIhatComMsg (ihatComMsgDecoder.decode (ihatIssueStmtDecoder.decode x.2.2.2.1).c))
      encSecWordQuad encBits :=
    (ComputableInPolyTime.of_eq (f := encIhatComMsg) (encIn := encIhatComMsg)
      (encOut := encBits) (fun _ => rfl)).comp (by realize_ppt)
  realize_ppt

private noncomputable def crsPosWitnessConfig : WordIhatConfig where
  sig :=
    { keyGen := fun _ => pure ([], [])
      sign := fun _ _ => pure []
      verify := fun _ _ s => s == []
      keyGen_ppt := by realize_ppt
      sign_ppt := by realize_ppt
      verify_polyTime := by realize_ppt
      verify_sign := fun _ _ _ _ _ _ hs => by
        simp only [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hs
        subst hs; rfl }
  com :=
    { keyGen := fun _ => pure []
      openSample := fun _ => pure []
      eval := fun _ _ m _ => m
      keyGen_ppt := by realize_ppt
      openSample_ppt := by realize_ppt
      eval_polyTime := by realize_ppt }
  nfKeyGen := fun _ => pure []
  deriveNf := fun _ k _ _ => k
  tag := fun _ _ c _ => c
  proofFreeIssue := false
  issueSys :=
    { setup := fun _ => (fun b => ([b], [true])) <$> ProbComp.uniform Bool
      prove := fun _ _ crs _ _ => pure (true :: crs)
      verify := fun _ _ crs stmtWord pf =>
        let stmt := ihatIssueStmtDecoder.decode stmtWord
        let msg := ihatComMsgDecoder.decode stmt.c
        (pf == true :: crs) && (encIhatComMsg msg == stmt.c) && (msg.ctxIss == stmt.ctxIss)
      simSetup := fun _ => (fun b => ([b], [true])) <$> ProbComp.uniform Bool
      simulate := fun _ _ crsSim tdSim _ => pure (tdSim ++ crsSim)
      setup_ppt := by realize_ppt
      prove_ppt := by realize_ppt
      verify_polyTime := crsPosWitnessIssueVerify_polyTime
      simSetup_ppt := by realize_ppt
      simulate_ppt := by realize_ppt }
  redeemSys :=
    { setup := fun _ => (fun b => ([b], [true])) <$> ProbComp.uniform Bool
      prove := fun _ _ crs _ _ => pure (true :: crs)
      verify := fun _ _ crs stmtWord pf =>
        let stmt := ihatRedeemStmtDecoder.decode stmtWord
        (pf == true :: crs) && IHAT.validAnchorSet stmt.anchors && decide (0 < stmt.maxShows)
      simSetup := fun _ => (fun b => ([b], [true])) <$> ProbComp.uniform Bool
      simulate := fun _ _ crsSim tdSim _ => pure (tdSim ++ crsSim)
      setup_ppt := by realize_ppt
      prove_ppt := by realize_ppt
      verify_polyTime := by realize_ppt
      simSetup_ppt := by realize_ppt
      simulate_ppt := by realize_ppt }
  nfKeyGen_ppt := by realize_ppt
  deriveNf_polyTime := by realize_ppt
  tag_polyTime := by realize_ppt
  maxShowsCap_polyTime := by realize_ppt
  maxAnchorsCap_polyTime := by realize_ppt

private def crsPosWitnessExtractors : WordIhatExtractors where
  issExtract _ _ crs tdExt stmt pf :=
    if pf == tdExt ++ crs then some ⟨(ihatComMsgDecoder.decode stmt.c).nfKey, []⟩ else none
  redExtract _ _ crs tdExt stmt pf :=
    if pf == tdExt ++ crs then some ⟨0, stmt.nf, [], 0, []⟩ else none
  issExtract_polyTime := by realize_ppt
  redExtract_polyTime := by realize_ppt

private example (n : ℕ) (bIss bRed : Bool)
    (D : ℕ → List Bool → FunctionOracleComp Unit Bool) :
    let pp : WordIhatPublicParams := ⟨[], [bIss], [bRed]⟩
    (crsPosWitnessConfig.toTyped n pp).mint.issueProof.Complete ∧
    (crsPosWitnessConfig.toTyped n pp).redeemSys.Complete ∧
    Game.advantage (ProbComp.eval (ihatSecretOpeningZKWordGame crsPosWitnessConfig D false n))
      (ProbComp.eval (ihatSecretOpeningZKWordGame crsPosWitnessConfig D true n)) = 0 := by
  intro pp
  refine ⟨fun s w hrel pf hpf => ?_, fun s w hrel pf hpf => ?_, ?_⟩
  · simp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      crsPosWitnessConfig, IhatIssueRel, ihatBlindComOfWord, blindComOfWord,
      Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure, PMF.support_pure,
      Set.mem_singleton_iff] at hrel hpf
    subst hpf
    simp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      crsPosWitnessConfig, ihatIssueStmtDecoder.decode_enc, ← hrel,
      ihatComMsgDecoder.decode_enc, beq_self_eq_true, Bool.and_self]
  · simp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      crsPosWitnessConfig, ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hpf
    subst hpf
    have hpos : 0 < s.maxShows := Nat.lt_of_le_of_lt (Nat.zero_le _) hrel.showIndex_lt
    simp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
      crsPosWitnessConfig, ihatRedeemStmtDecoder.decode_enc, beq_self_eq_true, Bool.true_and,
      hrel.validAnchors, hpos, decide_true]
  · have heq : ProbComp.eval (ihatSecretOpeningZKWordGame crsPosWitnessConfig D false n) =
        ProbComp.eval (ihatSecretOpeningZKWordGame crsPosWitnessConfig D true n) := by
      simp only [ihatSecretOpeningZKWordGame, crsPosWitnessConfig, Bool.false_eq_true, ↓reduceIte,
        ProbComp.eval_bind, ProbComp.eval_map, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_map,
        Function.comp_def]
      refine congrArg _ (funext fun x => congrArg _ (funext fun y => ?_))
      simp only [ProbOracleComp.eval_runState]
      refine congrArg (PMF.map Prod.fst) (congrArg (fun o => ProbOracleComp.runWith o _ []) ?_)
      funext req st
      simp only [ihatSecretOpeningZKWordOracle, Bool.false_eq_true, ↓reduceIte]
      cases ihatZKQueryDecoder.decode req.2 with
      | commit _ => rfl
      | prove handles stmt aux =>
        dsimp only [StateT.run, secretOpeningZKOracle, ihatCombinedSys, PresentationSystem.sum,
          WordIhatConfig.toTyped, WordIhatConfig.toSimTyped,
          WordPresentationSystem.toPresentationSystem,
          WordPresentationSystem.toSimPresentationSystem, crsPosWitnessConfig]
        cases (handles.mapM fun cid => st[cid]?).bind (fun entries => ihatMkWit entries aux) with
        | none => rfl
        | some wit =>
          cases stmt <;> cases wit <;>
            simp only [Bool.false_eq_true, ↓reduceIte, List.singleton_append]
    rw [heq, Game.advantage_self]

private example (n : ℕ)
    (BIss : ℕ → List Bool → List Bool →
      ProbComp (List (IhatIssueStmt (List Bool) (List Bool) × List Bool)))
    (BRed : ℕ → List Bool → List Bool →
      ProbComp (List (IhatRedeemStmt (List Bool) (List Bool) (List Bool) (List Bool) ×
        List Bool))) :
    Game.succProbability (ProbComp.eval (ihatIssueMultiExtractWordGame crsPosWitnessConfig
      crsPosWitnessExtractors.issExtract BIss n)) = 0 ∧
    Game.succProbability (ProbComp.eval (ihatRedeemMultiExtractWordGame crsPosWitnessConfig
      crsPosWitnessExtractors.redExtract BRed n)) = 0 := by
  have hck : (crsPosWitnessConfig.com.keyGen n).eval = PMF.pure [] := ProbComp.eval_pure []
  have his : (crsPosWitnessConfig.issueSys.setup n).eval =
      (ProbComp.uniform Bool).eval.map (fun b => ([b], [true])) := ProbComp.eval_map _ _
  have hrd : (crsPosWitnessConfig.redeemSys.setup n).eval =
      (ProbComp.uniform Bool).eval.map (fun b => ([b], [true])) := ProbComp.eval_map _ _
  refine ⟨?_, ?_⟩
  · have hzero (b : Bool) : ProbComp.eval (multiExtractFailExperiment
        (crsPosWitnessConfig.toTyped n ⟨[], [b], []⟩).mint.issueProof
        (crsPosWitnessExtractors.issExtract n [] [b] [true]) (BIss n [] [b])) true = 0 := by
      have hsp := congrArg ENNReal.ofNNReal
        (multiExtractFailExperiment_succProbability_eq_zero_of_sound
          (crsPosWitnessConfig.toTyped n ⟨[], [b], []⟩).mint.issueProof
          (crsPosWitnessExtractors.issExtract n [] [b] [true]) (fun s p hv => by
          simp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
            crsPosWitnessConfig, ihatIssueStmtDecoder.decode_enc, Bool.and_eq_true,
            beq_iff_eq] at hv
          refine ⟨⟨(ihatComMsgDecoder.decode s.c).nfKey, []⟩, ?_, ?_⟩
          · simp only [crsPosWitnessExtractors, hv.1.1, List.singleton_append, beq_self_eq_true,
              ↓reduceIte]
          · simp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
              crsPosWitnessConfig, IhatIssueRel, ihatBlindComOfWord, blindComOfWord,
              Bool.false_eq_true, ↓reduceIte, ← hv.2, hv.1.2]) (BIss n [] [b]))
      simpa only [Experiment.succProbability, Game.succProbability,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_zero] using hsp
    simp only [ihatIssueMultiExtractWordGame, Game.succProbability, ProbComp.eval_bind, hck, his,
      PMF.pure_bind, PMF.bind_map, Function.comp_def, PMF.bind_apply, hzero, mul_zero, tsum_zero,
      ENNReal.toNNReal_zero]
  · have hzero (b : Bool) : ProbComp.eval (multiExtractFailExperiment
        (crsPosWitnessConfig.toTyped n ⟨[], [], [b]⟩).redeemSys
        (crsPosWitnessExtractors.redExtract n [] [b] [true]) (BRed n [] [b])) true = 0 := by
      have hsp := congrArg ENNReal.ofNNReal
        (multiExtractFailExperiment_succProbability_eq_zero_of_sound
          (crsPosWitnessConfig.toTyped n ⟨[], [], [b]⟩).redeemSys
          (crsPosWitnessExtractors.redExtract n [] [b] [true]) (fun s p hv => by
          simp only [WordIhatConfig.toTyped, WordPresentationSystem.toPresentationSystem,
            crsPosWitnessConfig, ihatRedeemStmtDecoder.decode_enc, Bool.and_eq_true,
            beq_iff_eq, decide_eq_true_eq] at hv
          have hne : 0 < s.anchors.length := by
            cases ha : s.anchors with
            | nil =>
              simp only [IHAT.validAnchorSet, ha, List.isEmpty_nil, Bool.not_true,
                Bool.false_and, Bool.false_eq_true] at hv
              exact hv.1.2.elim
            | cons _ _ => exact Nat.succ_pos _
          refine ⟨⟨0, s.nf, [], 0, []⟩, ?_, ⟨hv.1.2, rfl, rfl, hne, hv.2, rfl, rfl⟩⟩
          simp only [crsPosWitnessExtractors, hv.1.1, List.singleton_append, beq_self_eq_true,
            ↓reduceIte]) (BRed n [] [b]))
      simpa only [Experiment.succProbability, Game.succProbability,
        ENNReal.coe_toNNReal (PMF.apply_ne_top _ _), ENNReal.coe_zero] using hsp
    simp only [ihatRedeemMultiExtractWordGame, Game.succProbability, ProbComp.eval_bind, hck, hrd,
      PMF.pure_bind, PMF.bind_map, Function.comp_def, PMF.bind_apply, hzero, mul_zero, tsum_zero,
      ENNReal.toNNReal_zero]

private example (n : ℕ) :
    Game.succProbability (ProbComp.eval (ihatIssueMultiExtractWordGame crsPosWitnessConfig
      (fun m ck crs _ s pf => crsPosWitnessExtractors.issExtract m ck crs [] s pf)
      (fun _ _ crs => pure [(⟨[], encIhatComMsg ⟨[], []⟩⟩, true :: crs)]) n)) = 1 ∧
    Game.succProbability (ProbComp.eval (ihatRedeemMultiExtractWordGame crsPosWitnessConfig
      (fun m ck crs _ s pf => crsPosWitnessExtractors.redExtract m ck crs [] s pf)
      (fun _ _ crs => pure [(⟨[[]], [], [], [], 1, []⟩, true :: crs)]) n)) = 1 := by
  refine ⟨?_, ?_⟩
  · have hev : ProbComp.eval (ihatIssueMultiExtractWordGame crsPosWitnessConfig
        (fun m ck crs _ s pf => crsPosWitnessExtractors.issExtract m ck crs [] s pf)
        (fun _ _ crs => pure [(⟨[], encIhatComMsg ⟨[], []⟩⟩, true :: crs)]) n) = PMF.pure true := by
      simp only [ihatIssueMultiExtractWordGame, multiExtractFailExperiment, crsPosWitnessConfig,
        crsPosWitnessExtractors, WordIhatConfig.toTyped,
        WordPresentationSystem.toPresentationSystem, ihatIssueStmtDecoder.decode_enc,
        ihatComMsgDecoder.decode_enc, pmf_norm, PMF.bind_map, Function.comp_def, List.any_cons,
        List.any_nil, List.nil_append, beq_self_eq_true, Bool.and_self, Bool.true_and,
        Bool.or_false, show ∀ b : Bool, ([true, b] == [b]) = false from fun b => by cases b <;> rfl,
        Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
    simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]
  · have hev : ProbComp.eval (ihatRedeemMultiExtractWordGame crsPosWitnessConfig
        (fun m ck crs _ s pf => crsPosWitnessExtractors.redExtract m ck crs [] s pf)
        (fun _ _ crs => pure [(⟨[[]], [], [], [], 1, []⟩, true :: crs)]) n) = PMF.pure true := by
      simp only [ihatRedeemMultiExtractWordGame, multiExtractFailExperiment, crsPosWitnessConfig,
        crsPosWitnessExtractors, WordIhatConfig.toTyped,
        WordPresentationSystem.toPresentationSystem, ihatRedeemStmtDecoder.decode_enc,
        IHAT.validAnchorSet, List.isEmpty_cons, List.nodup_cons, List.not_mem_nil,
        not_false_eq_true, List.nodup_nil, pmf_norm, PMF.bind_map, Function.comp_def, List.any_cons,
        List.any_nil, List.nil_append, beq_self_eq_true, Bool.not_false, and_self, decide_true,
        show decide (0 < 1) = true from rfl, Bool.and_self, Bool.true_and, Bool.or_false,
        show ∀ b : Bool, ([true, b] == [b]) = false from fun b => by cases b <;> rfl,
        Bool.false_eq_true, ↓reduceIte, PMF.bind_const]
    simp only [hev, Game.succProbability, PMF.pure_apply, ↓reduceIte, ENNReal.toNNReal_one]

end Cslib.Crypto.AnonymousToken.MintPresent
