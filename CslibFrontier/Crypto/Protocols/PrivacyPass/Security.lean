/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Protocols.OPRF.Security
public import CslibFrontier.Crypto.Protocols.PrivacyPass.Spec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PolyTime
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Security of RFC 9578 Privacy Pass VOPRF: Direct-Evaluation One-More Unforgeability and
# Single-Request Issuance Blindness

This module formalizes two narrowed security steps toward IETF RFC 9578 (*Privacy Pass Issuance
Protocols*, S. Celi, A. Davidson, S. Valdez, and C. A. Wood, June 2024, Sections 5.1-5.4) on top
of the merged RFC 9497 VOPRF specification
(`CslibFrontier.Crypto.Protocols.OPRF.RFC9497.Spec`) and the merged word-level ROM Diffie–Hellman
OPRF security framework (`CslibFrontier.Crypto.Protocols.OPRF.Scheme`,
`CslibFrontier.Crypto.Protocols.OPRF.Security`). Full blind-issuance RFC 9578 VOPRF one-more
unforgeability (OMUF) and malicious-issuer issuance-to-redemption token unlinkability are tracked
separately in `#18278`:

1. **Direct-Evaluation (Non-Blind) One-More Unforgeability Step (`directEvalOneMoreForgeGame`,
   `DirectEvalOneMoreUnforgeable`):** formalizes a direct-evaluation (non-blind) one-more
   unforgeability step over `OPRFOp.eval` (`x ↦ H'(x, k • H(x))` on `List Bool` inputs) rather than
   full blind-issuance RFC 9578 VOPRF OMUF (which requires an interactive one-more Diffie–Hellman
   assumption and the `Spec.issueToken` blind-evaluation oracle; tracked in `#18278`). An oracle
   adversary given `(n, d, pk)` (`pk = F.encode d (k • g)` in VOPRF mode `includePK = true`, or
   `[]` in base OPRF mode `includePK = false`) makes adaptive `.eval` queries and outputs a
   `TokenForgeryAttempt` of candidate `(tokenInput, authenticator)` `TokenClaim`s, winning iff all
   claimed `tokenInput`s are pairwise distinct, strictly outnumber the `.eval` queries, and every
   claim verifies against `oprfPRFRealHandler`.
   * **Certified strict-PPT reduction to `OPRFWordPRF` and standard `CDH` (zero novel hardness
     assumptions):** `directEvalToOPRFDistinguisher` (certified `IsOraclePPTOn` in
     `isOraclePPTOn_directEvalToOPRFDistinguisher`) logs `.eval` queries, selects the first
     unqueried claim via the pigeonhole principle, and checks it with a single `.eval` query.
     `succProbability_directEvalOneMoreForgeGame_le` establishes the concrete `ℝ≥0` bound
     `Game.succProbability (directEvalOneMoreForgeGame ...) ≤ Game.advantage ... + 1 / 2 ^ ℓ`.
   * **Asymptotic direct-evaluation unforgeability:** `OPRFWordPRF.directEvalOneMoreUnforgeable`,
     `WordCDH.directEvalOneMoreUnforgeable`, and `CDH.directEvalOneMoreUnforgeable` derive
     asymptotic `DirectEvalOneMoreUnforgeable` whenever `outLen` is polynomial-time computable in
     unary and eventually satisfies `n ≤ outLen n`.
   * **Non-vacuity:** `zeroOutLenForger` achieves `Pr[directEvalOneMoreForgeGame ...] = 1` when
     `outLen = 0` (`directEvalOneMoreForgeGame_zeroOutLen_prob_eq_one`,
     `not_directEvalOneMoreUnforgeable_zeroOutLen`), showing that super-logarithmic output length
     is load-bearing.
2. **Single-Request Issuance Blindness (exact group-level, fair-coin word-level, and unblinded
   negative attack witness):** formalizes single-request issuance blindness (the blinded request
   distribution alone, without modeling issuer responses, VOPRF DLEQ verification, or redeemed
   `Token` observation) rather than full malicious-issuer issuance-to-redemption RFC 9578 VOPRF
   unlinkability (tracked in `#18278`).
   * **Exact information-theoretic single-request issuance blindness (`requestBlindnessGame`,
     `requestBlindness_advantage_eq_zero`):** for any two valid `(nonce, challengeDigest)` pairs
     sharing the issuer's `tokenKeyId` whose `tokenInput`s hash away from `0`, any (even
     unbounded and randomized) adversarial issuer inspecting the blinded `BlindTokenRequest`
     has exact distinguishing advantage `0`, proved directly from
     `Cslib.Crypto.Protocols.OPRF.RFC9497.blind_distrib_eq_of_ne_zero`.
   * **Fair-coin word-level statistical single-request issuance blindness
     (`wordRequestBlindnessGame`, `wordRequestBlindness_advantage_le`,
     `wordRequestBlindness_negligible`):** replacing exact uniform unit sampling with
     `PrimeOrderGroupFamily.sampleNonzeroExp` via `oprfBlind1Word` bounds any issuer's advantage
     by `2 / 2 ^ n`, proved directly from `Cslib.Crypto.Protocols.OPRF.oprf1_receiver_blindness`,
     with asymptotic negligibility generalized to `n`-dependent `d`, `H1`, `tokenKeyId`, `p₀`,
     `p₁`, and `issuer`.
   * **Negative attack witness (`unblindedTokenRequest`, `unblindedDistinguisher`,
     `unblinded_requestBlindness_advantage_eq_one`):** removing scalar blinding lets an explicit
     distinguishing issuer achieve exact advantage `1` whenever `H1 ti₀ ≠ H1 ti₁`.

## Scope and model boundaries

* **Direct-evaluation issuance oracle vs. full blind issuance (`#18278`):**
  `directEvalOneMoreForgeGame` grants adaptive access to the direct evaluation oracle
  `x ↦ H'(x, k • H(x))` of `OPRFOp` (matching `OPRFWordPRF` in
  `CslibFrontier.Crypto.Protocols.OPRF.Security`), so standard `PrimeOrderGroupFamily.CDH`
  suffices without interactive one-more Diffie–Hellman assumptions (`OneMoreGapDH`). Full
  blind-issuance RFC 9578 VOPRF OMUF (evaluating `Spec.issueToken` on adversarially chosen blinded
  group elements) is tracked in `#18278`.
* **Single-request issuance blindness vs. full malicious-issuer unlinkability (`#18278`):**
  `requestBlindnessGame` and `wordRequestBlindnessGame` fix a common `tokenKeyId` across both
  worlds and inspect only the blinded issuance request distribution, without modeling issuer
  responses, DLEQ proof verification, or redeemed `Token` observation; full malicious-issuer
  issuance-to-redemption RFC 9578 VOPRF unlinkability is tracked in `#18278`.

## Main definitions

* `Cslib.Crypto.Protocols.PrivacyPass.TokenClaim`,
  `Cslib.Crypto.Protocols.PrivacyPass.encTokenClaim`,
  `Cslib.Crypto.Protocols.PrivacyPass.TokenForgeryAttempt`,
  `Cslib.Crypto.Protocols.PrivacyPass.encTokenForgeryAttempt`: forgery-claim records and encodings.
* `Cslib.Crypto.Protocols.PrivacyPass.directEvalOneMoreForgeGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.DirectEvalOneMoreUnforgeable`: ROM direct-evaluation
  one-more forgery game and asymptotic security predicate.
* `Cslib.Crypto.Protocols.PrivacyPass.directEvalToOPRFDistinguisher`,
  `Cslib.Crypto.Protocols.PrivacyPass.zeroOutLenForger`: certified `OPRFWordPRF` reduction
  distinguisher and degenerate-length non-vacuity forger.
* `Cslib.Crypto.Protocols.PrivacyPass.TokenMintParams`,
  `Cslib.Crypto.Protocols.PrivacyPass.WordTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.requestBlindnessGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.wordCreateTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.wordRequestBlindnessGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.unblindedTokenRequest`,
  `Cslib.Crypto.Protocols.PrivacyPass.unblindedRequestBlindnessGame`,
  `Cslib.Crypto.Protocols.PrivacyPass.unblindedDistinguisher`: exact, fair-coin word-level, and
  unblinded negative-control single-request issuance blindness games.

## Main results

* `Cslib.Crypto.Protocols.PrivacyPass.isOraclePPTOn_directEvalToOPRFDistinguisher`: uniform strict
  oracle-PPT certificate for `directEvalToOPRFDistinguisher`.
* `Cslib.Crypto.Protocols.PrivacyPass.succProbability_directEvalOneMoreForgeGame_le`: concrete
  direct-evaluation one-more forgery bound in `ℝ≥0`.
* `Cslib.Crypto.Protocols.PrivacyPass.OPRFWordPRF.directEvalOneMoreUnforgeable`,
  `Cslib.Crypto.Protocols.PrivacyPass.WordCDH.directEvalOneMoreUnforgeable`,
  `Cslib.Crypto.Protocols.PrivacyPass.CDH.directEvalOneMoreUnforgeable`: asymptotic
  direct-evaluation one-more unforgeability from `OPRFWordPRF`, `WordCDH`, and standard `CDH`.
* `Cslib.Crypto.Protocols.PrivacyPass.directEvalOneMoreForgeGame_zeroOutLen_prob_eq_one`,
  `Cslib.Crypto.Protocols.PrivacyPass.not_directEvalOneMoreUnforgeable_zeroOutLen`: non-vacuity
  witness for `directEvalOneMoreForgeGame`.
* `Cslib.Crypto.Protocols.PrivacyPass.requestBlindness_advantage_eq_zero`: exact
  information-theoretic single-request issuance blindness (`advantage = 0`).
* `Cslib.Crypto.Protocols.PrivacyPass.wordRequestBlindness_advantage_le`,
  `Cslib.Crypto.Protocols.PrivacyPass.wordRequestBlindness_negligible`: fair-coin word-level
  statistical single-request issuance blindness (`advantage ≤ 2 / 2 ^ n`).
* `Cslib.Crypto.Protocols.PrivacyPass.unblinded_requestBlindness_advantage_eq_one`: negative
  attack witness achieving exact advantage `1` without blinding.

## References

* S. Celi, A. Davidson, S. Valdez, and C. A. Wood, *Privacy Pass Issuance Protocols*, IETF RFC
  9578, June 2024, Section 5 (Sections 5.1-5.4, privately verifiable token issuance and
  verification) and Section 7 (Security Considerations).
* [A. Davidson, A. Faz-Hernandez, N. Sullivan, and C. A. Wood, *Oblivious Pseudorandom Functions
  (OPRFs) Using Prime-Order Groups*, IRTF RFC 9497, December 2023]
  [DavidsonFazHernandezSullivanWood2023], Section 3.1 (`modeVOPRF = 0x01`), Sections 3.3.1-3.3.2
  (`VOPRF Protocol`), and Section 4.4 (`OPRF(P-384, SHA-384)`).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.6.3 (eq. (11.21), pp. 454–456) and Exercise 11.3
  (p. 458).
-/

public section

namespace Cslib.Crypto.Protocols.PrivacyPass

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.Protocols.OPRF
open Cslib.Crypto.Protocols.OPRF.RFC9497
open Turing.MultiTapeTM
open scoped NNReal ENNReal

/-! ### Part 1: Direct-Evaluation (Non-Blind) One-More Unforgeability Step (`#18278`) -/

/-- A candidate `(tokenInput, authenticator)` pair submitted in the direct-evaluation (non-blind)
one-more unforgeability game over `OPRFOp.eval` (full blind-issuance RFC 9578 VOPRF OMUF is
tracked in `#18278`). -/
@[ext] structure TokenClaim where
  /-- Serialized token input bitstring (modeling the canonical `tokenInput`). -/
  tokenInput : List Bool
  /-- Claimed VOPRF authenticator bitstring. -/
  authenticator : List Bool
  deriving DecidableEq, Repr

/-- Encoding of `TokenClaim`: delimited `tokenInput` followed by `authenticator`. -/
enc_structure encTokenClaim : TokenClaim where
  tokenInput : encBits, authenticator : encBits

/-- Output of a direct-evaluation (non-blind) one-more unforgeability adversary over `OPRFOp.eval`:
a list of candidate `TokenClaim`s (full blind-issuance RFC 9578 VOPRF OMUF is tracked in
`#18278`). -/
@[ext] structure TokenForgeryAttempt where
  /-- Candidate `(tokenInput, authenticator)` claims produced by the adversary. -/
  claims : List TokenClaim
  deriving DecidableEq, Repr

/-- Encoding of `TokenForgeryAttempt`: framed list of `TokenClaim`s. -/
enc_structure encTokenForgeryAttempt : TokenForgeryAttempt where
  claims : (encList encTokenClaim)

/-- Real-world direct-evaluation one-more oracle handler (non-blind `OPRFOp.eval` model; full
blind-issuance RFC 9578 VOPRF OMUF is tracked in `#18278`): delegates `.hashIn`, `.hashOut`, and
`.eval` identically to `oprfPRFRealHandler`, while recording every `.eval` input onto the issuance
log `issued`. -/
@[expose] noncomputable def directEvalRealHandler (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (req : OPRFOp × List Bool) :
    StateT ((List (List Bool × List Bool) × List (List Bool × List Bool)) × List (List Bool))
      ProbComp (List Bool) :=
  fun (st, issued) => do
    let (reply, st') ← oprfPRFRealHandler F n d outLen k req st
    let issued' := match req.1 with
      | .eval => req.2 :: issued
      | _ => issued
    return (reply, (st', issued'))

/-- Evaluate a single `TokenClaim` against `oprfPRFRealHandler` in the direct-evaluation
(non-blind) `OPRFOp.eval` model (`#18278`), returning `true` iff the real evaluation on
`c.tokenInput` equals `c.authenticator`. -/
@[expose] noncomputable def evalRealTokenClaim (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (c : TokenClaim) :
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp Bool :=
  fun st => do
    let (expected, st') ← oprfPRFRealHandler F n d outLen k (.eval, c.tokenInput) st
    return (expected == c.authenticator, st')

/-- Sequentially verify every `TokenClaim` in `claims` against `oprfPRFRealHandler` in the
direct-evaluation (non-blind) `OPRFOp.eval` model (`#18278`), returning `true` iff every claim
matches the real evaluation. -/
@[expose] noncomputable def verifyRealTokenClaims (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) : List TokenClaim →
    StateT (List (List Bool × List Bool) × List (List Bool × List Bool)) ProbComp Bool
  | [] => fun st => pure (true, st)
  | c :: cs => fun st => do
      let (ok, st₁) ← evalRealTokenClaim F n d outLen k c st
      if ok then
        verifyRealTokenClaims F n d outLen k cs st₁
      else
        pure (false, st₁)

/-- Direct-evaluation (non-blind) one-more unforgeability game over `OPRFOp.eval`
(`x ↦ H'(x, k • H(x))` on `List Bool` inputs), rather than full blind-issuance RFC 9578 VOPRF
OMUF (which requires an interactive one-more DH assumption and the `Spec.issueToken`
blind-evaluation oracle; tracked in `#18278`). Samples `d ← setup n` and key pair
`kp ← oprfKeyGenWord F n d`, runs `adversary (n, d, pk)` (`pk = kp.publicKey` when
`includePK = true`; `[]` when `includePK = false`) with oracle access to `OPRFOp`, and outputs
`true` iff all claimed `tokenInput`s are pairwise distinct, strictly outnumber the `.eval` queries,
and every claim verifies against `oprfPRFRealHandler`. -/
@[expose] noncomputable def directEvalOneMoreForgeGame (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let kp ← oprfKeyGenWord F n d
    let pk := if includePK then kp.publicKey else []
    let (attempt, (st, issued)) ←
      ((adversary (n, d, pk)).runState fun q =>
        directEvalRealHandler F n d (outLen n) kp.secretKey q).run (([], []), [])
    if (attempt.claims.map TokenClaim.tokenInput).Nodup ∧
        issued.length < attempt.claims.length then
      Prod.fst <$> verifyRealTokenClaims F n d (outLen n) kp.secretKey attempt.claims st
    else
      pure false

/-- Asymptotic direct-evaluation (non-blind) one-more unforgeability over `OPRFOp.eval`
(`x ↦ H'(x, k • H(x))` on `List Bool` inputs), rather than full blind-issuance RFC 9578 VOPRF
OMUF (tracked in `#18278`): every uniform strict oracle-PPT adversary wins
`directEvalOneMoreForgeGame` with negligible probability. -/
@[expose] def DirectEvalOneMoreUnforgeable (F : PrimeOrderGroupFamily) (setup : ℕ → PMF F.Desc)
    (includePK : Bool) (outLen : ℕ → ℕ) : Prop :=
  ∀ adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt,
    IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt adversary →
      Negligible fun n =>
        Game.succProbability (directEvalOneMoreForgeGame F setup includePK outLen adversary n)

/-! ### Certified `OPRFWordPRF` reduction distinguisher -/

private noncomputable def oprfReplyLimit (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) : OPRFOp → ℕ
  | .hashIn => F.elemLenBound d
  | .hashOut => outLen n
  | .eval => outLen n

private noncomputable def directEvalLogHandler (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (n : ℕ) (d : F.Desc) (req : OPRFOp × List Bool) :
    StateT (List (List Bool)) (FunctionOracleComp OPRFOp) (List Bool) :=
  fun issued =>
    (fun reply => (reply, match req.1 with | .eval => req.2 :: issued | _ => issued)) <$>
      (List.take (oprfReplyLimit F outLen n d req.1) <$>
        ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool) req)

private noncomputable def runWithIssuanceLog (F : PrimeOrderGroupFamily) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (input : ℕ × F.Desc × List Bool) :
    FunctionOracleComp OPRFOp (TokenForgeryAttempt × List (List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler
      (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (directEvalLogHandler F outLen input.1 input.2.1))
    (adversary input)).run []

private def selectFreshClaim (attempt : TokenForgeryAttempt) (issued : List (List Bool)) :
    Option TokenClaim :=
  if decide ((attempt.claims.map TokenClaim.tokenInput).Nodup) &&
      decide (issued.length < attempt.claims.length) then
    attempt.claims.find? fun c => !issued.contains c.tokenInput
  else
    none

/-- Explicit `OPRFWordPRF` distinguisher reducing the direct-evaluation (non-blind) one-more
unforgeability step over `OPRFOp.eval` (`#18278`) to `OPRFWordPRF`: runs `adversary` while logging
all `.eval` queries, selects the first unqueried forged claim via the pigeonhole principle, and
verifies that single claim with one external `.eval` query. -/
noncomputable def directEvalToOPRFDistinguisher (F : PrimeOrderGroupFamily)
    (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (input : ℕ × F.Desc × List Bool) : FunctionOracleComp OPRFOp Bool := do
  let (attempt, issued) ← runWithIssuanceLog F outLen adversary input
  (selectFreshClaim attempt issued).elim (pure false) fun freshClaim =>
    (· == freshClaim.authenticator) <$>
      (List.take (outLen input.1) <$>
        ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool)
          (.eval, freshClaim.tokenInput))

/-! #### Pigeonhole lemma and PPT certification -/

private theorem selectFreshClaim_eq_some_not_mem {attempt : TokenForgeryAttempt}
    {issued : List (List Bool)} {c : TokenClaim}
    (h : selectFreshClaim attempt issued = some c) : c.tokenInput ∉ issued := by
  unfold selectFreshClaim at h
  split_ifs at h
  intro hm
  have hpred := List.find?_some h
  simp [hm] at hpred

private theorem selectFreshClaim_isSome_of_valid {attempt : TokenForgeryAttempt}
    {issued : List (List Bool)}
    (hnodup : (attempt.claims.map TokenClaim.tokenInput).Nodup)
    (hlt : issued.length < attempt.claims.length) :
    ∃ c, selectFreshClaim attempt issued = some c ∧
      c ∈ attempt.claims ∧ c.tokenInput ∉ issued := by
  have hex : ∃ c ∈ attempt.claims, (!issued.contains c.tokenInput) = true := by
    by_contra hall
    push Not at hall
    have hsub : (attempt.claims.map TokenClaim.tokenInput).toFinset ⊆ issued.toFinset :=
      fun x hx => by
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact List.mem_toFinset.mpr (List.contains_iff_mem.mp (by simpa using hall c hc))
    have hle := (Finset.card_le_card hsub).trans (List.toFinset_card_le issued)
    rw [List.toFinset_card_of_nodup hnodup, List.length_map] at hle
    omega
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hsel : selectFreshClaim attempt issued = some c := by
    simp only [selectFreshClaim, decide_eq_true hnodup, decide_eq_true hlt, Bool.and_self,
      ↓reduceIte, hc]
  exact ⟨c, hsel, List.mem_of_find?_eq_some hc, selectFreshClaim_eq_some_not_mem hsel⟩

private theorem computableInPolyTime_oprfReplyLimit {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {op : γ → OPRFOp}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hd : ComputableInPolyTime d encIn F.encDesc)
    (hop : ComputableInPolyTime op encIn (encFinEnum OPRFOp)) :
    ComputableInPolyTime (fun a => oprfReplyLimit F outLen (n a) (d a) (op a)) encIn encUnary := by
  have hcond : ComputableInPolyTime (fun a => decide (op a = OPRFOp.hashIn)) encIn encBool :=
    ComputableInPolyTime.decide_eq' hop (.const OPRFOp.hashIn)
  have helem : ComputableInPolyTime (fun a => F.elemLenBound (d a)) encIn encUnary :=
    F.computableInPolyTime_elemLenBound hd
  have hout' : ComputableInPolyTime (fun a => outLen (n a)) encIn encUnary := hout.comp hn
  refine (ComputableInPolyTime.ite' hcond helem hout').of_enc_eq fun a => ?_
  cases op a <;> rfl

private theorem isOraclePPTOn_directEvalLogHandlerStep {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits))
      (encProd encBits (encList encBits))
      fun ⟨caller, req, issued⟩ =>
        directEvalLogHandler F outLen caller.1 caller.2.1 req issued := by
  have hlim : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × (OPRFOp × List Bool) × List (List Bool) =>
        oprfReplyLimit F outLen p.1.1 p.1.2.1 p.2.1.1)
      (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits)) encUnary :=
    computableInPolyTime_oprfReplyLimit hout (by polytime) (by polytime) (by polytime)
  have hq : IsOraclePPTOn
      (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits)) encBits
      fun p : (ℕ × F.Desc × List Bool) × (OPRFOp × List Bool) × List (List Bool) =>
        List.take (oprfReplyLimit F outLen p.1.1 p.1.2.1 p.2.1.1) <$>
          ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool) p.2.1 :=
    IsOraclePPTOn.query_take_with (opEncoding := encFinEnum OPRFOp)
      (by polytime) (by polytime) hlim
  have hpost : ComputableInPolyTime
      (fun q : ((ℕ × F.Desc × List Bool) × (OPRFOp × List Bool) × List (List Bool)) × List Bool =>
        (q.2, if q.1.2.1.1 == OPRFOp.eval then q.1.2.1.2 :: q.1.2.2 else q.1.2.2))
      (encProd (encHandlerCall (encOPRFPRFInput F) (encFinEnum OPRFOp) (encList encBits)) encBits)
      (encProd encBits (encList encBits)) := by
    polytime
  refine (hq.map_with
      (f := fun p reply => (reply, if p.2.1.1 == OPRFOp.eval then p.2.1.2 :: p.2.2 else p.2.2))
      hpost).of_eq fun ⟨caller, req, issued⟩ => ?_
  rcases req with ⟨op, w⟩
  cases op <;> rfl

private theorem isOraclePPTOn_runWithIssuanceLog {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt adversary) :
    IsOraclePPTOn (encOPRFPRFInput F) (encProd encTokenForgeryAttempt (encList encBits))
      (runWithIssuanceLog F outLen adversary) := by
  refine hA.run_interpret_preprocess_open_of_cons_le
    (operationEncoding := encFinEnum OPRFOp) (entryEncoding := encBits)
    (handler := fun caller => directEvalLogHandler F outLen caller.1 caller.2.1)
    (prepare := id) (initial := fun _ => [])
    (entryBound := fun _ w => w.length)
    (by polytime) (isOraclePPTOn_directEvalLogHandlerStep hout) (by polytime) (by growth_poly) ?_
  intro caller req issued result hresult
  obtain ⟨reply, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hresult
  cases req.1
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨req.2, rfl, le_rfl⟩

private theorem computableInPolyTime_selectFreshClaim {γ : Type} {encIn : γ ↪ List Bool}
    {attempt : γ → TokenForgeryAttempt} {issued : γ → List (List Bool)}
    (hatt : ComputableInPolyTime attempt encIn encTokenForgeryAttempt)
    (hiss : ComputableInPolyTime issued encIn (encList encBits)) :
    ComputableInPolyTime (fun a => selectFreshClaim (attempt a) (issued a))
      encIn (encSilentOption encTokenClaim) := by
  have hclaims : ComputableInPolyTime (fun a => (attempt a).claims) encIn
      (encList encTokenClaim) := by
    fun_prop
  have hinputs : ComputableInPolyTime
      (fun a => (attempt a).claims.map TokenClaim.tokenInput) encIn (encList encBits) :=
    ComputableInPolyTime.mapWith (encP := encBool)
      (f := fun p : Bool × TokenClaim => p.2.tokenInput)
      (by polytime) (.const false) hclaims
  have hnodup : ComputableInPolyTime
      (fun a => decide ((attempt a).claims.map TokenClaim.tokenInput).Nodup) encIn encBool :=
    ComputableInPolyTime.decide_nodup_bits hinputs
  have hlt : ComputableInPolyTime
      (fun a => decide ((issued a).length < (attempt a).claims.length)) encIn encBool := by
    have hl1 : ComputableInPolyTime (fun a => (issued a).length) encIn encUnary :=
      ComputableInPolyTime.length_list' hiss
    have hl2 : ComputableInPolyTime (fun a => (attempt a).claims.length) encIn encUnary :=
      ComputableInPolyTime.length_list' hclaims
    exact ComputableInPolyTime.unary_lt' hl1 hl2
  have hcond : ComputableInPolyTime
      (fun a => decide ((attempt a).claims.map TokenClaim.tokenInput).Nodup &&
        decide ((issued a).length < (attempt a).claims.length)) encIn encBool := by
    fun_prop
  have hfind : ComputableInPolyTime
      (fun a => (attempt a).claims.find? fun c => !(issued a).contains c.tokenInput)
      encIn (encSilentOption encTokenClaim) := by
    refine ComputableInPolyTime.findWithInput hclaims ?_
    have hmem : ComputableInPolyTime
        (fun p : γ × TokenClaim => (issued p.1).contains p.2.tokenInput)
        (encProd encIn encTokenClaim) encBool :=
      ComputableInPolyTime.contains (hiss.comp (.fst _ _)) (by fun_prop)
    have hnot : ComputableInPolyTime Bool.not encBool encBool :=
      ComputableInPolyTime.of_finite Bool.not
    exact hnot.comp hmem
  have hnone : ComputableInPolyTime (fun _ : γ => (none : Option TokenClaim))
      encIn (encSilentOption encTokenClaim) :=
    ComputableInPolyTime.const none
  exact ComputableInPolyTime.ite' hcond hfind hnone

/-- `directEvalToOPRFDistinguisher` is uniform strict oracle-PPT whenever `outLen` is computable in
polynomial time (in unary) and `adversary` is uniform strict oracle-PPT (direct-evaluation
non-blind `OPRFOp.eval` step; full blind-issuance RFC 9578 VOPRF OMUF is tracked in `#18278`). -/
theorem isOraclePPTOn_directEvalToOPRFDistinguisher {F : PrimeOrderGroupFamily}
    {outLen : ℕ → ℕ} (hout : ComputableInPolyTime outLen encUnary encUnary)
    {adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt}
    (hA : IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt adversary) :
    IsOraclePPTOn (encOPRFPRFInput F) encBool
      (directEvalToOPRFDistinguisher F outLen adversary) := by
  have hrun := isOraclePPTOn_runWithIssuanceLog hout hA
  refine hrun.bind_with ?_
  have hsel : ComputableInPolyTime
      (fun p : (ℕ × F.Desc × List Bool) × (TokenForgeryAttempt × List (List Bool)) =>
        selectFreshClaim p.2.1 p.2.2)
      (encProd (encOPRFPRFInput F) (encProd encTokenForgeryAttempt (encList encBits)))
      (encSilentOption encTokenClaim) :=
    computableInPolyTime_selectFreshClaim (by polytime) (by polytime)
  refine IsOraclePPTOn.optionElim hsel (by realize_ppt) ?_
  have hq : IsOraclePPTOn
      (encProd (encProd (encOPRFPRFInput F) (encProd encTokenForgeryAttempt (encList encBits)))
        encTokenClaim) encBits
      fun q => List.take (outLen q.1.1.1) <$>
        ProbOracleComp.query (spec := fun _ : OPRFOp × List Bool => List Bool)
          (OPRFOp.eval, q.2.tokenInput) :=
    IsOraclePPTOn.query_take OPRFOp.eval (by polytime)
      (hout.comp (ComputableInPolyTime.fst _ _ |>.comp
        (ComputableInPolyTime.fst _ _ |>.comp (ComputableInPolyTime.fst _ _))))
  exact hq.map_with (by polytime)

/-! #### Real-world and ideal-world probability bounds -/

private theorem memoize_discard_bind {β : Type} (dist : List Bool → PMF (List Bool))
    (q₁ q₂ : List Bool) (f : List Bool → PMF β) (cache : List (List Bool × List Bool)) :
    ((memoize dist q₁ cache).bind fun r => (memoize dist q₂ r.2).bind fun r' => f r'.1) =
    (memoize dist q₂ cache).bind fun r' => f r'.1 := by
  simpa only [ProbOracleComp.runWith_query, pmf_norm] using
    congrArg (PMF.bind · f) (RandomOracle.runWith_memoize_discard_prog dist
      (ProbOracleComp.query (spec := fun _ : List Bool => List Bool) q₁)
      (ProbOracleComp.query (spec := fun _ : List Bool => List Bool) q₂) cache)

private theorem evalRealTokenClaim_after (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (x₀ : List Bool) (c : TokenClaim)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool)) :
    ProbComp.eval (do
      let (_, st₁) ← oprfPRFRealHandler F n d outLen k (.eval, x₀) st
      Prod.fst <$> evalRealTokenClaim F n d outLen k c st₁) =
    ProbComp.eval (Prod.fst <$> evalRealTokenClaim F n d outLen k c st) := by
  rcases st with ⟨cH, cH'⟩
  simp only [evalRealTokenClaim, oprfPRFRealHandler, ProbComp.eval_memoize, pmf_norm]
  refine (congrArg (PMF.bind _) (funext fun r₁ => ?_)).trans
    (memoize_discard_bind (fun _ => ProbComp.eval (oprfSampleGroupWord F n d)) x₀ c.tokenInput
      (fun hWord => (memoize (fun _ => ProbComp.eval (BitString.sampleList outLen))
        (encProd encBits encBits (c.tokenInput, F.smul (d, k, hWord))) cH').bind fun r₄ =>
          PMF.pure (r₄.1 == c.authenticator)) cH)
  pmf_swap with r₃
  exact memoize_discard_bind _ _ _ (fun y => PMF.pure (y == c.authenticator)) _

private theorem verifyRealTokenClaims_prob_le_mem (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen k : ℕ) (claims : List TokenClaim) {c : TokenClaim} (hc : c ∈ claims)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool)) :
    (ProbComp.eval (Prod.fst <$> verifyRealTokenClaims F n d outLen k claims st)) true ≤
      (ProbComp.eval (Prod.fst <$> evalRealTokenClaim F n d outLen k c st)) true := by
  induction claims generalizing st with
  | nil => cases hc
  | cons c₀ cs ih =>
    rcases List.mem_cons.mp hc with rfl | hcs
    · simp only [verifyRealTokenClaims, pmf_norm]
      exact PMF.bind_apply_mono_on_support _ true fun
        | (false, _), _ => by simp
        | (true, _), _ => (PMF.coe_le_one _ true).trans_eq (PMF.pure_apply_self true).symm
    · rw [← evalRealTokenClaim_after F n d outLen k c₀.tokenInput c st]
      simp only [verifyRealTokenClaims, evalRealTokenClaim, pmf_norm]
      exact PMF.bind_apply_mono_on_support _ true fun ⟨expected, st₁⟩ _ => by
        split_ifs
        · simpa only [evalRealTokenClaim, pmf_norm] using ih hcs st₁
        · simp

private def RealCacheLenBounded (F : PrimeOrderGroupFamily) (d : F.Desc) (outLen : ℕ)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool)) : Prop :=
  (∀ p ∈ st.1, p.2.length ≤ F.elemLenBound d) ∧ (∀ p ∈ st.2, p.2.length ≤ outLen)

private theorem oprfPRFRealHandler_len_preserved (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ → ℕ) (k : ℕ) (req : OPRFOp × List Bool)
    {st : List (List Bool × List Bool) × List (List Bool × List Bool)}
    (hst : RealCacheLenBounded F d (outLen n) st)
    {reply : List Bool} {st' : List (List Bool × List Bool) × List (List Bool × List Bool)}
    (hmem : (reply, st') ∈ (ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req st)).support) :
    reply.length ≤ oprfReplyLimit F outLen n d req.1 ∧ RealCacheLenBounded F d (outLen n) st' := by
  have hH_val : ∀ y ∈ (ProbComp.eval (oprfSampleGroupWord F n d)).support,
      y.length ≤ F.elemLenBound d := by
    intro y hy
    supp_cases hy [oprfSampleGroupWord] with ⟨e, _, rfl⟩
    exact F.length_smul_encode_le_elemLenBound d e (F.generator d)
  have hB_val : ∀ y ∈ (ProbComp.eval (BitString.sampleList (outLen n))).support,
      y.length ≤ outLen n := by
    intro y hy
    rw [BitString.eval_sampleList] at hy
    exact le_of_eq (BitString.length_of_mem_support_uniformList hy)
  rcases st with ⟨cH, cH'⟩
  rcases hst with ⟨hcH, hcH'⟩
  rcases hop : req.1 with _ | _ | _
  · supp_cases hmem [oprfPRFRealHandler, hop] with ⟨⟨hWord, cH₁⟩, hmr, rfl, rfl⟩
    rw [ProbComp.eval_memoize] at hmr
    obtain ⟨hlen, hcH₁⟩ := RandomOracle.memoize_invariant
      (fun _ => ProbComp.eval (oprfSampleGroupWord F n d))
      (fun _ y => y.length ≤ F.elemLenBound d) req.2 cH hcH hH_val (reply, cH₁) hmr
    exact ⟨hlen, hcH₁, hcH'⟩
  · supp_cases hmem [oprfPRFRealHandler, hop] with ⟨⟨y, cH₁'⟩, hmr, rfl, rfl⟩
    rw [ProbComp.eval_memoize] at hmr
    obtain ⟨hlen, hcH₁'⟩ := RandomOracle.memoize_invariant
      (fun _ => ProbComp.eval (BitString.sampleList (outLen n)))
      (fun _ y => y.length ≤ outLen n) req.2 cH' hcH' hB_val (reply, cH₁') hmr
    exact ⟨hlen, hcH, hcH₁'⟩
  · supp_cases hmem [oprfPRFRealHandler, hop] with ⟨⟨hWord, cH₁⟩, hmr1, ⟨y, cH₁'⟩, hmr2, rfl, rfl⟩
    rw [ProbComp.eval_memoize] at hmr1 hmr2
    obtain ⟨_, hcH₁⟩ := RandomOracle.memoize_invariant
      (fun _ => ProbComp.eval (oprfSampleGroupWord F n d))
      (fun _ y => y.length ≤ F.elemLenBound d) req.2 cH hcH hH_val (hWord, cH₁) hmr1
    obtain ⟨hlen, hcH₁'⟩ := RandomOracle.memoize_invariant
      (fun _ => ProbComp.eval (BitString.sampleList (outLen n)))
      (fun _ y => y.length ≤ outLen n)
      (encProd encBits encBits (req.2, F.smul (d, k, hWord))) cH' hcH' hB_val (reply, cH₁') hmr2
    exact ⟨hlen, hcH₁, hcH₁'⟩

private theorem runWith_runWithIssuanceLog_real_eq {α : Type} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (outLen : ℕ → ℕ) (k : ℕ)
    (prog : FunctionOracleComp OPRFOp α)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool))
    (hst : RealCacheLenBounded F d (outLen n) st) (issued : List (List Bool)) :
    (ProbOracleComp.runWith
        (fun req s => ProbComp.eval (oprfPRFRealHandler F n d (outLen n) k req s))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (directEvalLogHandler F outLen n d))
          prog).run issued) st).map (fun ((a, iss'), st') => (a, (st', iss'))) =
      ProbOracleComp.runWith
        (fun req s => ProbComp.eval (directEvalRealHandler F n d (outLen n) k req s))
        prog (st, issued) :=
  ProbOracleComp.runWith_run_interpret_map_state_of_invariant
    (directEvalLogHandler F outLen n d) _ _
    (fun iss s => (s, iss)) (fun _ s => RealCacheLenBounded F d (outLen n) s)
    (fun q _ s hs _ _ _ hm => by
      supp_cases hm [StateT.run, directEvalLogHandler, runWith_norm, pmf_norm] with
        ⟨⟨_, _⟩, hr, rfl, rfl, rfl⟩
      exact (oprfPRFRealHandler_len_preserved F n d outLen k q hs hr).2)
    (fun q iss s hs => by
      simp only [StateT.run, directEvalLogHandler, directEvalRealHandler, runWith_norm, pmf_norm]
      exact Cslib.Probability.PMF.map_congr_on_support _ _ _ fun r hr =>
        congrArg (fun w => (w, r.2, match q.1 with | .eval => q.2 :: iss | _ => iss))
          (List.take_of_length_le (oprfPRFRealHandler_len_preserved F n d outLen k q hs hr).1))
    prog issued st hst

private theorem directEvalOneMoreForgeGame_true_le_realDistinguisher (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) :
    directEvalOneMoreForgeGame F setup includePK outLen adversary n true ≤
      oprfPRFWordRealGame F setup includePK outLen
        (directEvalToOPRFDistinguisher F outLen adversary) n true := by
  simp only [directEvalOneMoreForgeGame, oprfPRFWordRealGame, Game.withSetup,
    directEvalToOPRFDistinguisher, runWithIssuanceLog, ProbOracleComp.eval_runState, pmf_norm]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun d _ => ?_
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true fun kp _ => ?_
  set pk := if includePK then kp.publicKey else []
  rw [ProbOracleComp.runWith_bind, PMF.map_bind,
    ← runWith_runWithIssuanceLog_real_eq F n d outLen kp.secretKey
      (adversary (n, d, pk)) ([], []) ⟨by simp, by simp⟩ [],
    PMF.bind_map]
  refine Cslib.Probability.PMF.bind_apply_mono_on_support _ true
    fun ⟨⟨attempt, issued⟩, st⟩ hr => ?_
  have hst : RealCacheLenBounded F d (outLen n) st :=
    ProbOracleComp.runWith_invariant _ (RealCacheLenBounded F d (outLen n))
      (fun q _ hs _ _ hm =>
        (oprfPRFRealHandler_len_preserved F n d outLen kp.secretKey q hs hm).2)
      _ ([], []) ⟨by simp, by simp⟩ (attempt, issued) st hr
  by_cases hvalid : (attempt.claims.map TokenClaim.tokenInput).Nodup ∧
      issued.length < attempt.claims.length
  · obtain ⟨c, hsel, hmem, _⟩ := selectFreshClaim_isSome_of_valid hvalid.1 hvalid.2
    simp only [hvalid, and_self, ↓reduceIte, hsel, Option.elim_some, runWith_norm, pmf_norm]
    have hle := verifyRealTokenClaims_prob_le_mem F n d (outLen n) kp.secretKey
      attempt.claims hmem st
    rw [ProbComp.eval_map] at hle
    refine hle.trans_eq ?_
    simp only [evalRealTokenClaim, pmf_norm]
    exact congrFun (congrArg DFunLike.coe (Cslib.Probability.PMF.map_congr_on_support _ _ _
      fun r hy => congrArg (· == c.authenticator) (List.take_of_length_le
        (oprfPRFRealHandler_len_preserved F n d outLen kp.secretKey
          (.eval, c.tokenInput) hst hy).1).symm)) true
  · simp [hvalid]

/-! #### Ideal-world upper bound (`≤ 1 / 2 ^ outLen n`) -/

private def IdealEvalSubset (issued : List (List Bool))
    (st : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)) : Prop :=
  ∀ p ∈ st.2.2, p.1 ∈ issued

private theorem oprfPRFIdealHandler_eval_subset (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (outLen : ℕ) (req : OPRFOp × List Bool)
    {st : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)}
    {issued : List (List Bool)} (hsub : IdealEvalSubset issued st)
    {reply : List Bool}
    {st' : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)}
    (hmem : (reply, st') ∈ (ProbComp.eval (oprfPRFIdealHandler F n d outLen req st)).support) :
    IdealEvalSubset (match req.1 with | .eval => req.2 :: issued | _ => issued) st' := by
  rcases st with ⟨cH, cH', cEval⟩
  rcases hop : req.1 with _ | _ | _
  · supp_cases hmem [oprfPRFIdealHandler, hop] with ⟨⟨_, _⟩, _, rfl, rfl⟩
    exact hsub
  · supp_cases hmem [oprfPRFIdealHandler, hop] with ⟨⟨_, _⟩, _, rfl, rfl⟩
    exact hsub
  · supp_cases hmem [oprfPRFIdealHandler, hop] with ⟨⟨_, cEval₁⟩, hmr, rfl, rfl⟩
    rw [ProbComp.eval_memoize] at hmr
    exact (RandomOracle.memoize_invariant
      (fun _ => ProbComp.eval (BitString.sampleList outLen)) (fun k _ => k ∈ req.2 :: issued)
      req.2 cEval (fun p hp => List.mem_cons_of_mem _ (hsub p hp))
      (fun _ _ => List.mem_cons_self) (reply, cEval₁) hmr).2

private theorem runWith_runWithIssuanceLog_ideal_support {α : Type} (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (outLen : ℕ → ℕ)
    (prog : FunctionOracleComp OPRFOp α)
    (st : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool))
    (issued : List (List Bool)) (hsub : IdealEvalSubset issued st)
    {a : α} {issued' : List (List Bool)}
    {st' : List (List Bool × List Bool) × List (List Bool × List Bool) ×
      List (List Bool × List Bool)}
    (hmem : ((a, issued'), st') ∈
      (ProbOracleComp.runWith
        (fun req s => ProbComp.eval (oprfPRFIdealHandler F n d (outLen n) req s))
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (directEvalLogHandler F outLen n d))
          prog).run issued) st).support) :
    IdealEvalSubset issued' st' := by
  rw [ProbOracleComp.runWith_run_interpret] at hmem
  supp_cases hmem with ⟨⟨a', iss', s'⟩, hsupp, ⟨rfl, rfl⟩, rfl⟩
  exact ProbOracleComp.runWith_invariant _ (fun s => IdealEvalSubset s.1 s.2)
    (fun req ⟨iss, s⟩ hs _ ⟨iss₁, s₁⟩ hm => by
      supp_cases hm [StateT.run, directEvalLogHandler, runWith_norm, pmf_norm] with
        ⟨⟨_, _⟩, hr, rfl, rfl, rfl⟩
      exact oprfPRFIdealHandler_eval_subset F n d (outLen n) req hs hr)
    prog (issued, st) hsub a' (iss', s') hsupp

private theorem idealDistinguisher_true_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) :
    oprfPRFWordIdealGame F setup includePK outLen
        (directEvalToOPRFDistinguisher F outLen adversary) n true ≤
      ((1 / 2 ^ outLen n : ℝ≥0) : ℝ≥0∞) := by
  simp only [oprfPRFWordIdealGame, Game.withSetup, ProbOracleComp.eval_runState, pmf_norm]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun d _ => ?_
  refine Cslib.Probability.PMF.bind_apply_le_on_support _ fun kp _ => ?_
  set pk := if includePK then kp.publicKey else []
  unfold directEvalToOPRFDistinguisher runWithIssuanceLog
  rw [ProbOracleComp.runWith_bind, PMF.map_bind]
  refine Cslib.Probability.PMF.bind_apply_le_on_support _
    fun ⟨⟨attempt, issued⟩, ⟨cH, cH', cEval⟩⟩ hmem => ?_
  have hsub := runWith_runWithIssuanceLog_ideal_support F n d outLen
    (adversary (n, d, pk)) ([], [], []) [] (by simp [IdealEvalSubset]) hmem
  cases hsel : selectFreshClaim attempt issued with
  | none =>
    simp [hsel, runWith_norm, pmf_norm]
  | some freshClaim =>
    have hnotmem : freshClaim.tokenInput ∉ issued := selectFreshClaim_eq_some_not_mem hsel
    have hlookup : cEval.lookup freshClaim.tokenInput = none :=
      List.lookup_eq_none_iff.mpr fun p hp =>
        bne_iff_ne.mpr fun heq => hnotmem (heq ▸ hsub p hp)
    simp only [hsel, Option.elim_some, runWith_norm, pmf_norm, oprfPRFIdealHandler, memoize,
      hlookup, BitString.eval_sampleList, PMF.bind_apply]
    rw [tsum_eq_single freshClaim.authenticator fun y hy => by
      by_cases hsup : y ∈ (BitString.uniformList (outLen n)).support
      · rw [List.take_of_length_le (le_of_eq (BitString.length_of_mem_support_uniformList hsup))]
        simp [hy]
      · simp [(PMF.apply_eq_zero_iff _ _).mpr hsup]]
    refine (mul_le_of_le_one_right zero_le (PMF.coe_le_one _ true)).trans ?_
    simpa only [ENNReal.coe_div (pow_ne_zero (outLen n) two_ne_zero), ENNReal.coe_one,
      ENNReal.coe_pow, ENNReal.coe_ofNat] using
      BitString.uniformList_apply_le (outLen n) freshClaim.authenticator

/-! ### Concrete and asymptotic direct-evaluation one-more unforgeability theorems -/

/-- **Concrete direct-evaluation (non-blind) one-more forgery bound in `ℝ≥0`**: formalizes the
direct-evaluation one-more unforgeability step over `OPRFOp.eval` (`x ↦ H'(x, k • H(x))` on
`List Bool` inputs) rather than full blind-issuance RFC 9578 VOPRF OMUF (tracked in `#18278`).
For every adversary (without any runtime assumption), the success probability in
`directEvalOneMoreForgeGame` is bounded by the `OPRFWordPRF` distinguishing advantage of
`directEvalToOPRFDistinguisher` plus `1 / 2 ^ outLen n`. -/
theorem succProbability_directEvalOneMoreForgeGame_le (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (outLen : ℕ → ℕ)
    (adversary : ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt)
    (n : ℕ) :
    Game.succProbability (directEvalOneMoreForgeGame F setup includePK outLen adversary n) ≤
      Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (directEvalToOPRFDistinguisher F outLen adversary) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (directEvalToOPRFDistinguisher F outLen adversary) n) +
      (1 / 2 ^ outLen n : ℝ≥0) := by
  calc Game.succProbability (directEvalOneMoreForgeGame F setup includePK outLen adversary n)
      ≤ Game.succProbability (oprfPRFWordRealGame F setup includePK outLen
          (directEvalToOPRFDistinguisher F outLen adversary) n) := by
        ennreal_to_nnreal [Game.succProbability] using
          directEvalOneMoreForgeGame_true_le_realDistinguisher F setup includePK outLen adversary n
    _ ≤ Game.advantage _ (oprfPRFWordIdealGame F setup includePK outLen
          (directEvalToOPRFDistinguisher F outLen adversary) n) +
        Game.succProbability (oprfPRFWordIdealGame F setup includePK outLen
          (directEvalToOPRFDistinguisher F outLen adversary) n) := by
        simpa only [Game.advantage_pure_false] using Game.advantage_triangle _ _ (PMF.pure false)
    _ ≤ _ := add_le_add le_rfl (by
        ennreal_to_nnreal [Game.succProbability] using
          idealDistinguisher_true_le F setup includePK outLen adversary n)

/-- **Asymptotic direct-evaluation (non-blind) one-more unforgeability from `OPRFWordPRF`**:
formalizes the direct-evaluation one-more unforgeability step over `OPRFOp.eval`
(`x ↦ H'(x, k • H(x))` on `List Bool` inputs) rather than full blind-issuance RFC 9578 VOPRF
OMUF (tracked in `#18278`). Whenever `OPRFWordPRF` holds, `outLen` is unary polynomial-time
computable, and `n ≤ outLen n` eventually, `DirectEvalOneMoreUnforgeable` holds. -/
theorem OPRFWordPRF.directEvalOneMoreUnforgeable {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {includePK : Bool} {outLen : ℕ → ℕ}
    (hPRF : OPRFWordPRF F setup includePK outLen)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hgrow : ∀ᶠ n in Filter.atTop, n ≤ outLen n) :
    DirectEvalOneMoreUnforgeable F setup includePK outLen := by
  intro adversary hA
  have hdist : Negligible fun n =>
      Game.advantage
        (oprfPRFWordRealGame F setup includePK outLen
          (directEvalToOPRFDistinguisher F outLen adversary) n)
        (oprfPRFWordIdealGame F setup includePK outLen
          (directEvalToOPRFDistinguisher F outLen adversary) n) :=
    hPRF (directEvalToOPRFDistinguisher F outLen adversary)
      (isOraclePPTOn_directEvalToOPRFDistinguisher hout hA)
  have htail := Cslib.Crypto.negligible_inv_two_pow_of_eventually_le hgrow
  negligible using succProbability_directEvalOneMoreForgeGame_le F setup includePK outLen adversary

/-- **Asymptotic direct-evaluation (non-blind) one-more unforgeability from `WordCDH`**:
formalizes the direct-evaluation one-more unforgeability step over `OPRFOp.eval`
(`x ↦ H'(x, k • H(x))` on `List Bool` inputs) rather than full blind-issuance RFC 9578 VOPRF
OMUF (tracked in `#18278`). Under `WordCDH`, polynomially bounded group descriptions, and unary
polynomial-time `outLen` with `n ≤ outLen n` eventually, `DirectEvalOneMoreUnforgeable` holds
with zero novel hardness assumptions. -/
theorem WordCDH.directEvalOneMoreUnforgeable {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.WordCDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hgrow : ∀ᶠ n in Filter.atTop, n ≤ outLen n) :
    DirectEvalOneMoreUnforgeable F setup includePK outLen :=
  OPRFWordPRF.directEvalOneMoreUnforgeable (WordCDH.oprfWordPRF hCDH hout hdesc) hout hgrow

/-- **Asymptotic direct-evaluation (non-blind) one-more unforgeability from standard `CDH`**:
formalizes the direct-evaluation one-more unforgeability step over `OPRFOp.eval`
(`x ↦ H'(x, k • H(x))` on `List Bool` inputs) rather than full blind-issuance RFC 9578 VOPRF
OMUF (tracked in `#18278`). Over any `DecodablePrimeOrderGroupFamily`, standard
`PrimeOrderGroupFamily.CDH` implies `DirectEvalOneMoreUnforgeable` for both VOPRF mode
(`includePK = true`) and base OPRF mode (`includePK = false`). -/
theorem CDH.directEvalOneMoreUnforgeable {F : DecodablePrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} {includePK : Bool} {outLen : ℕ → ℕ}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (hout : ComputableInPolyTime outLen encUnary encUnary)
    (hdesc : ∃ c k : ℕ, ∀ n, ∀ d ∈ (setup n).support,
      (F.encDesc d).length ≤ c * (n + 1) ^ k)
    (hgrow : ∀ᶠ n in Filter.atTop, n ≤ outLen n) :
    DirectEvalOneMoreUnforgeable F.toPrimeOrderGroupFamily setup includePK outLen :=
  OPRFWordPRF.directEvalOneMoreUnforgeable (CDH.oprfWordPRF hCDH hout hdesc) hout hgrow

/-! ### Non-vacuity witness for `directEvalOneMoreForgeGame` -/

/-- Zero-query PPT adversary outputting a single empty claim `⟨[], []⟩`, winning
`directEvalOneMoreForgeGame` with exact probability `1` when `outLen = 0` (confirming the
direct-evaluation one-more game is satisfiable and output-length growth is load-bearing; full
blind-issuance RFC 9578 VOPRF OMUF is tracked in `#18278`). -/
@[expose] noncomputable def zeroOutLenForger {F : PrimeOrderGroupFamily} :
    ℕ × F.Desc × List Bool → FunctionOracleComp OPRFOp TokenForgeryAttempt :=
  fun _ => pure ⟨[⟨[], []⟩]⟩

/-- `zeroOutLenForger` is uniform strict oracle-PPT. -/
theorem isOraclePPTOn_zeroOutLenForger {F : PrimeOrderGroupFamily} :
    IsOraclePPTOn (encOPRFPRFInput F) encTokenForgeryAttempt (zeroOutLenForger (F := F)) := by
  realize_ppt [zeroOutLenForger]

/-- **Non-vacuity of `directEvalOneMoreForgeGame`**: in the direct-evaluation (non-blind)
`OPRFOp.eval` model (`#18278`), when `outLen = 0`, `zeroOutLenForger` wins with exact probability
`1` for every group family, setup law, and security parameter. -/
theorem directEvalOneMoreForgeGame_zeroOutLen_prob_eq_one (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) (n : ℕ) :
    Pr[directEvalOneMoreForgeGame F setup includePK (fun _ => 0) zeroOutLenForger n] = 1 := by
  have hgame : directEvalOneMoreForgeGame F setup includePK (fun _ => 0) zeroOutLenForger n =
      PMF.pure true := by
    have hinner : ∀ (d : F.Desc) (kp : OPRFKeyPair),
        PMF.map Prod.fst (ProbComp.eval (verifyRealTokenClaims F n d 0 kp.secretKey [⟨[], []⟩]
          ([], []))) = PMF.pure true := fun d kp => by
      simp [verifyRealTokenClaims, evalRealTokenClaim, oprfPRFRealHandler, memoize,
        BitString.eval_sampleList, BitString.uniformList_zero, pmf_norm]
    simp only [directEvalOneMoreForgeGame, Game.withSetup, zeroOutLenForger,
      ProbOracleComp.eval_runState, runWith_norm, pmf_norm, List.map_cons, List.map_nil,
      List.nodup_cons, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_self,
      List.length_nil, List.length_cons, Nat.zero_lt_succ, ↓reduceIte, hinner, PMF.bind_const]
  rw [hgame]
  simp

/-- **Non-vacuity of `DirectEvalOneMoreUnforgeable`**: in the direct-evaluation (non-blind)
`OPRFOp.eval` model (`#18278`), `DirectEvalOneMoreUnforgeable` fails unconditionally when
`outLen = 0`. -/
theorem not_directEvalOneMoreUnforgeable_zeroOutLen (F : PrimeOrderGroupFamily)
    (setup : ℕ → PMF F.Desc) (includePK : Bool) :
    ¬ DirectEvalOneMoreUnforgeable F setup includePK (fun _ => 0) := by
  intro hunf
  have hneg := hunf zeroOutLenForger isOraclePPTOn_zeroOutLenForger
  have hev := (hneg 0).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  have h1 : Game.succProbability
      (directEvalOneMoreForgeGame F setup includePK (fun _ => 0) zeroOutLenForger N) = 1 := by
    apply NNReal.eq
    simpa only [Game.coe_succProbability, NNReal.coe_one] using
      directEvalOneMoreForgeGame_zeroOutLen_prob_eq_one F setup includePK N
  have hlt := hN N le_rfl
  simp only [pow_zero, one_mul, h1] at hlt
  exact lt_irrefl (1 : ℝ≥0) hlt

/-! ### Part 2: Single-Request Issuance Blindness & Unblinded Negative Witness (`#18278`) -/

/-- Client-side `(nonce, challengeDigest)` pair for minting a Privacy Pass token request under a
fixed issuer `tokenKeyId` in the single-request issuance blindness games (`#18278`). -/
@[ext] structure TokenMintParams where
  /-- Client's 32-byte nonce. -/
  nonce : List Byte
  /-- 32-byte digest of the `TokenChallenge`. -/
  challengeDigest : List Byte
  deriving DecidableEq, Repr

/-- Word-level Privacy Pass token request pairing `tokenType` and `truncatedTokenKeyId` with an
encoded blinded group-element bitstring (used in `wordRequestBlindnessGame`; full malicious-issuer
RFC 9578 VOPRF unlinkability is tracked in `#18278`). -/
@[ext] structure WordTokenRequest where
  /-- Two-byte token type identifier (`tokenTypeVOPRF`). -/
  tokenType : ℕ
  /-- Single-byte truncated token key identifier. -/
  truncatedTokenKeyId : Byte
  /-- Encoded blinded group-element bitstring. -/
  blindedWord : List Bool
  deriving DecidableEq, Repr

/-- Single-request issuance blindness experiment over a prime-order group `G`: formalizes only the
blinded request distribution (without modeling issuer responses, VOPRF DLEQ verification, or
redeemed `Token` observation) rather than full malicious-issuer issuance-to-redemption RFC 9578
VOPRF unlinkability (tracked in `#18278`). Draws a uniform unit blinding scalar
`r ← PMF.uniformOfFintype (ZMod q)ˣ`, forms
`createTokenRequest H1 p.nonce p.challengeDigest tokenKeyId r`, and passes the resulting request
to any (even unbounded and randomized) adversarial issuer `issuer`. -/
@[expose] noncomputable def requestBlindnessGame (q : ℕ) [NeZero q] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G]
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p : TokenMintParams)
    (issuer : Option (BlindTokenRequest G) → Game) : Game :=
  (PMF.uniformOfFintype (ZMod q)ˣ).bind fun r =>
    issuer (createTokenRequest H1 p.nonce p.challengeDigest tokenKeyId r)

/-- **Exact information-theoretic single-request issuance blindness** (IETF RFC 9578, Section 5.1):
formalizes single-request issuance blindness (the blinded request
distribution alone, without modeling issuer responses, VOPRF DLEQ verification, or redeemed `Token`
observation) rather than full malicious-issuer issuance-to-redemption RFC 9578 VOPRF unlinkability
(tracked in `#18278`). In a prime-order group `G` generated by `g`, for any two valid
`(nonce, challengeDigest)` pairs `p₀, p₁` sharing `tokenKeyId` whose `tokenInput`s hash away from
the identity (`H1 ti₀ ≠ 0`, `H1 ti₁ ≠ 0`), every (even unbounded) adversarial issuer has exact
distinguishing advantage `0`. Reduces directly to `RFC9497.blind_distrib_eq_of_ne_zero`. -/
theorem requestBlindness_advantage_eq_zero {q : ℕ} [Fact q.Prime] {G : Type} [AddCommGroup G]
    [Module (ZMod q) G] [DecidableEq G] {g : G}
    (hg : Function.Surjective fun c : ZMod q => c • g)
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p₀ p₁ : TokenMintParams)
    {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput ⟨tokenTypeVOPRF, p₀.nonce, p₀.challengeDigest, tokenKeyId⟩ = some ti₀)
    (hti₁ : tokenInput ⟨tokenTypeVOPRF, p₁.nonce, p₁.challengeDigest, tokenKeyId⟩ = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hH₁ : H1 ti₁ ≠ 0)
    (issuer : Option (BlindTokenRequest G) → Game) :
    Game.advantage
      (requestBlindnessGame q H1 tokenKeyId p₀ issuer)
      (requestBlindnessGame q H1 tokenKeyId p₁ issuer) = 0 := by
  have hreq (p : TokenMintParams) {ti : List Byte}
      (hti : tokenInput ⟨tokenTypeVOPRF, p.nonce, p.challengeDigest, tokenKeyId⟩ = some ti) :
      requestBlindnessGame q H1 tokenKeyId p issuer =
        ((PMF.uniformOfFintype (ZMod q)ˣ).map (RFC9497.blind H1 ti)).bind fun ob =>
          issuer (ob.map (BlindTokenRequest.mk tokenTypeVOPRF (truncatedKeyId tokenKeyId))) := by
    simp only [requestBlindnessGame, createTokenRequest, blindTokenInput, hti, Option.bind_eq_bind,
      Option.bind_some, PMF.bind_map, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    cases RFC9497.blind H1 ti r <;> rfl
  rw [hreq p₀ hti₀, hreq p₁ hti₁, RFC9497.blind_distrib_eq_of_ne_zero hg H1 hH₀ hH₁,
    Game.advantage_self]

/-! #### Fair-coin word-level statistical single-request issuance blindness -/

/-- Fair-coin word-level Privacy Pass token request generator using `oprfBlind1Word` (for
single-request issuance blindness; full malicious-issuer RFC 9578 VOPRF unlinkability is tracked in
`#18278`): validates `tokenInput`, rejects `H1 ti = 0`, and blinds `F.encode d (H1 ti)` with a
fair-coin nonzero exponent drawn via `F.sampleNonzeroExp n d`. -/
@[expose] noncomputable def wordCreateTokenRequest (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (H1 : List Byte → F.Carrier d) (tokenKeyId : List Byte)
    (p : TokenMintParams) : ProbComp (Option WordTokenRequest) :=
  match tokenInput ⟨tokenTypeVOPRF, p.nonce, p.challengeDigest, tokenKeyId⟩ with
  | none => pure none
  | some ti =>
      if H1 ti = 0 then
        pure none
      else
        (fun st => some ⟨tokenTypeVOPRF, truncatedKeyId tokenKeyId, st.requestWord⟩) <$>
          oprfBlind1Word F n d (F.encode d (H1 ti))

/-- Fair-coin word-level single-request issuance blindness game: formalizes only the blinded
request distribution (without modeling issuer responses, VOPRF DLEQ verification, or redeemed
`Token` observation) rather than full malicious-issuer issuance-to-redemption RFC 9578 VOPRF
unlinkability (tracked in `#18278`). Generates a word-level blinded request via
`wordCreateTokenRequest` and feeds it to any adversarial issuer. -/
@[expose] noncomputable def wordRequestBlindnessGame (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (H1 : List Byte → F.Carrier d) (tokenKeyId : List Byte)
    (p : TokenMintParams) (issuer : Option WordTokenRequest → Game) : Game :=
  (ProbComp.eval (wordCreateTokenRequest F n d H1 tokenKeyId p)).bind issuer

/-- **Fair-coin word-level statistical single-request issuance blindness**: formalizes
single-request issuance blindness (the blinded request distribution alone, without modeling issuer
responses, VOPRF DLEQ verification, or redeemed `Token` observation) rather than full
malicious-issuer issuance-to-redemption RFC 9578 VOPRF unlinkability (tracked in `#18278`). For
any two valid `(nonce, challengeDigest)` pairs `p₀, p₁` sharing `tokenKeyId` with `H1 ti₀ ≠ 0` and
`H1 ti₁ ≠ 0`, every (even unbounded) adversarial issuer has distinguishing advantage at most
`2 / 2 ^ n`. Reduces directly to `Cslib.Crypto.Protocols.OPRF.oprf1_receiver_blindness`. -/
theorem wordRequestBlindness_advantage_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (H1 : List Byte → F.Carrier d) (tokenKeyId : List Byte)
    (p₀ p₁ : TokenMintParams) {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput ⟨tokenTypeVOPRF, p₀.nonce, p₀.challengeDigest, tokenKeyId⟩ = some ti₀)
    (hti₁ : tokenInput ⟨tokenTypeVOPRF, p₁.nonce, p₁.challengeDigest, tokenKeyId⟩ = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hH₁ : H1 ti₁ ≠ 0)
    (issuer : Option WordTokenRequest → Game) :
    Game.advantage
      (wordRequestBlindnessGame F n d H1 tokenKeyId p₀ issuer)
      (wordRequestBlindnessGame F n d H1 tokenKeyId p₁ issuer) ≤ (2 / 2 ^ n : ℝ≥0) := by
  have hlaw (p : TokenMintParams) {ti : List Byte}
      (hti : tokenInput ⟨tokenTypeVOPRF, p.nonce, p.challengeDigest, tokenKeyId⟩ = some ti)
      (hH : H1 ti ≠ 0) :
      wordRequestBlindnessGame F n d H1 tokenKeyId p issuer =
        ((ProbComp.eval (oprfBlind1Word F n d (F.encode d (H1 ti)))).map
          OPRF1BlindState.requestWord).bind fun w =>
          issuer (some ⟨tokenTypeVOPRF, truncatedKeyId tokenKeyId, w⟩) := by
    simp only [wordRequestBlindnessGame, wordCreateTokenRequest, hti, hH, ↓reduceIte,
      ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  rw [hlaw p₀ hti₀ hH₀, hlaw p₁ hti₁ hH₁]
  exact Game.advantage_bind_le_of_closeTo (oprf1_receiver_blindness F n d hH₀ hH₁) _

/-- **Asymptotic word-level single-request issuance blindness**: formalizes single-request issuance
blindness (the blinded request distribution alone, without modeling issuer responses, VOPRF DLEQ
verification, or redeemed `Token` observation) rather than full malicious-issuer
issuance-to-redemption RFC 9578 VOPRF unlinkability (tracked in `#18278`). Allowing `d`, `H1`,
`tokenKeyId`, `p₀`, `p₁`, and `issuer` all to depend on the security parameter `n`, the fair-coin
issuer distinguishing advantage is negligible in `n`. -/
theorem wordRequestBlindness_negligible (F : PrimeOrderGroupFamily) (d : ℕ → F.Desc)
    (H1 : ∀ n, List Byte → F.Carrier (d n)) (tokenKeyId : ℕ → List Byte)
    (p₀ p₁ : ℕ → TokenMintParams) {ti₀ ti₁ : ℕ → List Byte}
    (hti₀ : ∀ n, tokenInput ⟨tokenTypeVOPRF, (p₀ n).nonce, (p₀ n).challengeDigest,
      tokenKeyId n⟩ = some (ti₀ n))
    (hti₁ : ∀ n, tokenInput ⟨tokenTypeVOPRF, (p₁ n).nonce, (p₁ n).challengeDigest,
      tokenKeyId n⟩ = some (ti₁ n))
    (hH₀ : ∀ n, H1 n (ti₀ n) ≠ 0) (hH₁ : ∀ n, H1 n (ti₁ n) ≠ 0)
    (issuer : ℕ → Option WordTokenRequest → Game) :
    Negligible fun n =>
      Game.advantage
        (wordRequestBlindnessGame F n (d n) (H1 n) (tokenKeyId n) (p₀ n) (issuer n))
        (wordRequestBlindnessGame F n (d n) (H1 n) (tokenKeyId n) (p₁ n) (issuer n)) := by
  have hle : ∀ n, Game.advantage
      (wordRequestBlindnessGame F n (d n) (H1 n) (tokenKeyId n) (p₀ n) (issuer n))
      (wordRequestBlindnessGame F n (d n) (H1 n) (tokenKeyId n) (p₁ n) (issuer n)) ≤
      (2 : ℝ≥0) * ((2 : ℝ≥0) ^ n)⁻¹ := fun n => by
    simpa only [div_eq_mul_inv] using
      wordRequestBlindness_advantage_le F n (d n) (H1 n) (tokenKeyId n) (p₀ n) (p₁ n)
        (hti₀ n) (hti₁ n) (hH₀ n) (hH₁ n) (issuer n)
  negligible using hle

/-! #### Negative attack witness: broken unblinded token request (`advantage = 1`) -/

/-- Broken **unblinded** token request variant (negative control for single-request issuance
blindness; `#18278`): sends raw `H1 (tokenInput ...)` without multiplying by a random blinding
scalar `r`. -/
@[expose] def unblindedTokenRequest {G : Type} [Zero G] [DecidableEq G]
    (H1 : List Byte → G) (nonce challengeDigest tokenKeyId : List Byte) :
    Option (BlindTokenRequest G) := do
  let ti ← tokenInput ⟨tokenTypeVOPRF, nonce, challengeDigest, tokenKeyId⟩
  if H1 ti = 0 then
    none
  else
    some ⟨tokenTypeVOPRF, truncatedKeyId tokenKeyId, H1 ti⟩

/-- Single-request issuance blindness game for the broken unblinded token request variant (models
only the request distribution, without issuer responses, DLEQ verification, or redeemed `Token`
observation; full malicious-issuer RFC 9578 VOPRF unlinkability is tracked in `#18278`). -/
@[expose] noncomputable def unblindedRequestBlindnessGame {G : Type} [Zero G] [DecidableEq G]
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p : TokenMintParams)
    (issuer : Option (BlindTokenRequest G) → Game) : Game :=
  issuer (unblindedTokenRequest H1 p.nonce p.challengeDigest tokenKeyId)

/-- Explicit distinguishing issuer for the unblinded negative attack witness: outputs `true` iff
the request carries the target element `target`. -/
@[expose] noncomputable def unblindedDistinguisher {G : Type} [DecidableEq G] (target : G)
    (req : Option (BlindTokenRequest G)) : Game :=
  PMF.pure <| match req with
    | some r => decide (r.blindedElement = target)
    | none => false

/-- **Negative Attack Witness for single-request issuance blindness**: formalizes the unblinded
negative control for the single-request issuance blindness model (blinded request distribution
alone, without issuer responses, DLEQ verification, or redeemed `Token` observation; full
malicious-issuer RFC 9578 VOPRF unlinkability is tracked in `#18278`). Removing scalar blinding
breaks request blindness completely — `unblindedDistinguisher (H1 ti₀)` distinguishes `p₀` from
`p₁` with exact advantage `1` whenever `H1 ti₀ ≠ H1 ti₁` (with `H1 ti₀ ≠ 0`). -/
theorem unblinded_requestBlindness_advantage_eq_one {G : Type} [Zero G] [DecidableEq G]
    (H1 : List Byte → G) (tokenKeyId : List Byte) (p₀ p₁ : TokenMintParams)
    {ti₀ ti₁ : List Byte}
    (hti₀ : tokenInput ⟨tokenTypeVOPRF, p₀.nonce, p₀.challengeDigest, tokenKeyId⟩ = some ti₀)
    (hti₁ : tokenInput ⟨tokenTypeVOPRF, p₁.nonce, p₁.challengeDigest, tokenKeyId⟩ = some ti₁)
    (hH₀ : H1 ti₀ ≠ 0) (hne : H1 ti₀ ≠ H1 ti₁) :
    Game.advantage
      (unblindedRequestBlindnessGame H1 tokenKeyId p₀ (unblindedDistinguisher (H1 ti₀)))
      (unblindedRequestBlindnessGame H1 tokenKeyId p₁ (unblindedDistinguisher (H1 ti₀))) = 1 := by
  have h0 : unblindedRequestBlindnessGame H1 tokenKeyId p₀ (unblindedDistinguisher (H1 ti₀)) =
      PMF.pure true := by
    simp only [unblindedRequestBlindnessGame, unblindedTokenRequest, unblindedDistinguisher,
      hti₀, hH₀, Option.bind_eq_bind, Option.bind_some, ↓reduceIte, decide_true]
  have h1 : unblindedRequestBlindnessGame H1 tokenKeyId p₁ (unblindedDistinguisher (H1 ti₀)) =
      PMF.pure false := by
    by_cases hH₁ : H1 ti₁ = 0
    · simp only [unblindedRequestBlindnessGame, unblindedTokenRequest, unblindedDistinguisher,
        hti₁, hH₁, Option.bind_eq_bind, Option.bind_some, ↓reduceIte]
    · simp only [unblindedRequestBlindnessGame, unblindedTokenRequest, unblindedDistinguisher,
        hti₁, hH₁, Option.bind_eq_bind, Option.bind_some, ↓reduceIte,
        decide_eq_false_iff_not.mpr hne.symm]
  rw [h0, h1, Game.advantage_pure_false]
  simp [Game.succProbability]

/-! ### Concrete security and negative-control witnesses -/

/- Concrete `ZMod 7` witness contrasting blinded RFC 9578 single-request issuance blindness
(`advantage = 0`) against the broken unblinded variant (`advantage = 1`) on the same two valid
token inputs and the same distinguishing issuer. -/
private example :
    let H1 : List Byte → ZMod 7 := fun bs => ((bs.getD 2 0x00).val : ZMod 7)
    let cd : List Byte := List.replicate 32 0x10
    let kid : List Byte := List.replicate 32 0x21
    let p₀ : TokenMintParams := ⟨List.replicate 32 0x01, cd⟩
    let p₁ : TokenMintParams := ⟨List.replicate 32 0x02, cd⟩
    Game.advantage
      (requestBlindnessGame 7 H1 kid p₀ (unblindedDistinguisher 1))
      (requestBlindnessGame 7 H1 kid p₁ (unblindedDistinguisher 1)) = 0 ∧
    Game.advantage
      (unblindedRequestBlindnessGame H1 kid p₀ (unblindedDistinguisher 1))
      (unblindedRequestBlindnessGame H1 kid p₁ (unblindedDistinguisher 1)) = 1 := by
  intro H1 cd kid p₀ p₁
  let ti₀ : List Byte := [0x00, 0x01] ++ p₀.nonce ++ cd ++ kid
  let ti₁ : List Byte := [0x00, 0x01] ++ p₁.nonce ++ cd ++ kid
  have hti₀ : tokenInput ⟨tokenTypeVOPRF, p₀.nonce, p₀.challengeDigest, kid⟩ = some ti₀ := by
    decide
  have hti₁ : tokenInput ⟨tokenTypeVOPRF, p₁.nonce, p₁.challengeDigest, kid⟩ = some ti₁ := by
    decide
  have hH₀ : H1 ti₀ = 1 := rfl
  have hH₁ : H1 ti₁ = 2 := rfl
  have hH₀_ne : H1 ti₀ ≠ 0 := by rw [hH₀]; decide
  have hH₁_ne : H1 ti₁ ≠ 0 := by rw [hH₁]; decide
  have hne : H1 ti₀ ≠ H1 ti₁ := by rw [hH₀, hH₁]; decide
  have hprime : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hg : Function.Surjective fun c : ZMod 7 => c • (1 : ZMod 7) :=
    fun x => ⟨x, by simp⟩
  refine ⟨@requestBlindness_advantage_eq_zero 7 hprime (ZMod 7) _ _ _ 1 hg H1 kid p₀ p₁
    ti₀ ti₁ hti₀ hti₁ hH₀_ne hH₁_ne (unblindedDistinguisher 1), ?_⟩
  simpa only [hH₀] using
    unblinded_requestBlindness_advantage_eq_one H1 kid p₀ p₁ hti₀ hti₁ hH₀_ne hne

end Cslib.Crypto.Protocols.PrivacyPass
