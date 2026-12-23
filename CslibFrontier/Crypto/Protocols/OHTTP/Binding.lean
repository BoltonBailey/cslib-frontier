/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.FlipHeadBit
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Protocols.OHTTP.BindingCore
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Foundations.Data.List.SortedAssoc
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# OHTTP Request-Response Binding: Asymptotic Security and Missing-`enc`-in-Salt Counterexample

This module builds on `CslibFrontier.Crypto.Protocols.OHTTP.BindingCore` (re-exported via
`public import`, which formalizes the intermediate selective shared-exporter-secret concrete step
`ohttpSelectiveSharedExpBinding_succProb_le`) to establish:

1. **Asymptotic Response-Layer Binding (`ohttpRespBindingGame`,
   `ohttpRespBinding_negligible_of_prf_intCtxt`):**
   Over fixed-length concatenations `salt = enc ++ rn`, proves `Negligible` forging probability
   against every uniform strict oracle-PPT adversary directly from `PseudorandomFunctionOn` (for the
   response HKDF) and `NonceCipher.CiphertextIntegrity` (for the response AEAD), with `IsOraclePPT`
   certificates for `ohttpRespBindingToPrfRed`, `ohttpRespBindingSameCiRed`, and
   `ohttpRespBindingFreshCiRed`.
2. **Defensive Missing-`enc`-in-Salt Counterexample (`ohttpBindingNoEncInSaltExperiment`,
   `ohttpCrossRequestSpliceAdv`, `ohttpBindingNoEncInSalt_broken_of_kemCollision`):**
   In the fixed-length (`encLen`, `rnLen`) gateway model where the cross-request oracle calls
   `E.decaps keys.2 q.enc` to derive per-request `expKs ss' infoStar` but omits `enc` from `salt`
   (`salt := q.rn`), proves that for any non-ciphertext-binding KEM whose head-bit-flipped
   encapsulation collides on the same shared secret (`E.decaps sk (flipHeadBit enc*) =
   some ss*`, with `1 ≤ encLen` and `1 ≤ rnLen`) and any correct AEAD, the 1-query valid-length
   splicing adversary `ohttpCrossRequestSpliceAdv` wins with exact probability `1`. This shows why
   RFC 9458 Section 4.4 binds `enc` into `salt = concat(enc, response_nonce)` as defense in depth
   against non-binding KEMs (whereas a ciphertext-binding KEM whose `E.decaps` yields distinct
   shared secrets blocks the splice even without `enc` in `salt`).

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.ohttpSaltValid`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingToPrfRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpRespBindingFreshCiRed`: asymptotic response-layer binding game
  and explicit reductions to `PseudorandomFunctionOn` and `NonceCipher.CiphertextIntegrity`.
* `Cslib.Crypto.Protocols.OHTTP.ohttpBindingCrossOracleNoEncInSalt`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpBindingNoEncInSaltExperiment`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpCrossRequestSpliceAdv`: fixed-length `E.decaps`-backed game
  omitting `enc` from `salt` and valid-length bit-flip cross-request splicing adversary.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRespBindingToPrfRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRespBindingSameCiRed`,
  `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpRespBindingFreshCiRed`: uniform strict oracle-PPT
  certificates for the response-layer reductions.
* `Cslib.Crypto.Protocols.OHTTP.ohttpRespBinding_negligible_of_prf_intCtxt`: asymptotic
  Request-Response Binding from `PseudorandomFunctionOn` and `NonceCipher.CiphertextIntegrity`.
* `Cslib.Crypto.Protocols.OHTTP.ohttpBindingNoEncInSalt_broken_of_kemCollision`: exact probability-1
  valid-length cross-request splicing counterexample when `enc` is omitted from `salt` and the KEM
  has a head-bit-flip shared-secret collision.

## References

* M. Thomson and C. A. Wood, *Oblivious HTTP*, IETF RFC 9458, January 2024, Sections 4.4 and 8
  (locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.2 and 9.5.
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Crypto.Protocols.HPKE Cslib.Probability
  Turing.MultiTapeTM
open scoped NNReal

/-! ### 4. Asymptotic Response-Layer Binding (`PseudorandomFunctionOn` + `INT-CTXT`) -/

/-- Domain predicate recognizing fixed-length RFC 9458 response salts `salt = enc ++ rn` of length
`encLen n + rnLen n`. -/
@[expose] def ohttpSaltValid (encLen rnLen : ℕ → ℕ) (n : ℕ) (salt : List Bool) : Bool :=
  salt.length == encLen n + rnLen n

/-- Cross-request response oracle for the asymptotic fixed-length response-layer binding game:
accepts `(enc', rn', resp')` with `enc'.length = encLen n`, `rn'.length = rnLen n`,
`enc' ≠ encStar`, and `validResp n resp' = true`, evaluating `respKdf secret (enc' ++ rn')` and
splitting into `(keyLen n, nonceLen n)`. -/
@[expose] def ohttpRespBindingCrossOracle
    (encLen rnLen keyLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (n : ℕ) (secret encStar : List Bool) (req : Unit × List Bool) : List Bool :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc.length == encLen n && q.rn.length == rnLen n && q.enc != encStar &&
      validResp n q.resp then
    let kn := respKdf secret (q.enc ++ q.rn)
    encSilentOption encBits
      (some ((aead n).encrypt (kn.take (keyLen n)) q.resp [] (kn.drop (keyLen n))))
  else
    []

/-- **Asymptotic RFC 9458 response-layer Request-Response Binding game** using raw fixed-length
concatenation `salt = enc ++ rn`: samples `secret ← BitString.sampleList n`,
`enc* ← BitString.sampleList (encLen n)`, `rn* ← BitString.sampleList (rnLen n)`, computes
`ctHonest`, grants adaptive cross-request oracle access for `enc' ≠ enc*`, and accepts `some cand`
iff `cand.rn.length = rnLen n`, `(cand.rn, cand.ct) ≠ (rn*, ctHonest)`, and `cand.ct` decrypts
under `respKdf secret (enc* ++ cand.rn)`. -/
@[expose] noncomputable def ohttpRespBindingGame
    (encLen rnLen keyLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (n : ℕ) : ProbComp Bool := do
  let secret ← BitString.sampleList n
  let encStar ← BitString.sampleList (encLen n)
  let rnStar ← BitString.sampleList (rnLen n)
  let knStar := respKdf secret (encStar ++ rnStar)
  let ctHonest := (aead n).encrypt (knStar.take (keyLen n)) (honestResp n) []
    (knStar.drop (keyLen n))
  let out ← (A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest))).run
    fun req => pure (ohttpRespBindingCrossOracle encLen rnLen keyLen respKdf aead validResp
      n secret encStar req)
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen n && (cand.rn, cand.ct) != (rnStar, ctHonest) then
      let knCand := respKdf secret (encStar ++ cand.rn)
      return ((aead n).decrypt (knCand.take (keyLen n)) cand.ct []
        (knCand.drop (keyLen n))).isSome
    else
      return false

private def respBindingPrfHandler
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (n : ℕ) (encStar : List Bool)
    (req : Unit × List Bool) : FunctionOracleComp Unit (List Bool) :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc.length == encLen n && q.rn.length == rnLen n && q.enc != encStar &&
      validResp n q.resp then do
    let kn ← List.take (keyLen n + nonceLen n) <$> ProbOracleComp.query ((), q.enc ++ q.rn)
    return encSilentOption encBits
      (some ((aead n).encrypt (kn.take (keyLen n)) q.resp [] (kn.drop (keyLen n))))
  else
    pure []

/-- **Explicit uniform `PseudorandomFunctionOn` distinguisher** for `ohttpRespBindingGame`. -/
noncomputable def ohttpRespBindingToPrfRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    OracleDistinguisher :=
  fun n _ => do
    let encStar ← ProbOracleComp.sample (BitString.sampleList (encLen n))
    let rnStar ← ProbOracleComp.sample (BitString.sampleList (rnLen n))
    let knStar ← List.take (keyLen n + nonceLen n) <$> ProbOracleComp.query ((), encStar ++ rnStar)
    let ctHonest := (aead n).encrypt (knStar.take (keyLen n)) (honestResp n) []
      (knStar.drop (keyLen n))
    let out ← OracleComp.interpret
      (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
        (respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp n encStar))
      (A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest)))
    match out with
    | none => return false
    | some cand =>
      if cand.rn.length == rnLen n && (cand.rn, cand.ct) != (rnStar, ctHonest) then do
        let knCand ← List.take (keyLen n + nonceLen n) <$>
          ProbOracleComp.query ((), encStar ++ cand.rn)
        return ((aead n).decrypt (knCand.take (keyLen n)) cand.ct []
          (knCand.drop (keyLen n))).isSome
      else
        return false

private noncomputable def lazyAsymCrossHandler
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (n : ℕ) (encStar : List Bool)
    (req : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun cache =>
    let q := decOHTTPBindingQuery.decode req.2
    if q.enc.length == encLen n && q.rn.length == rnLen n && q.enc != encStar &&
        validResp n q.resp then do
      let (kn, cache') ← cachedRandomFunctionOracle (fun _ => true) (keyLen n + nonceLen n)
        (q.enc ++ q.rn) cache
      return (encSilentOption encBits
        (some ((aead n).encrypt (kn.take (keyLen n)) q.resp [] (kn.drop (keyLen n)))), cache')
    else
      pure ([], cache)

private noncomputable def runLazyAsymCross
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (n : ℕ) (encStar rnStar ctHonest : List Bool) : ProbComp (Option OHTTPBindingForgery) :=
  Prod.fst <$>
    ((A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest))).runState
      (lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp n encStar)).run []

/-- **Explicit uniform 1-query same-nonce `CiphertextIntegrity` reduction** for
`ohttpRespBindingGame`. -/
noncomputable def ohttpRespBindingSameCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ℕ → List Bool → FunctionOracleComp Unit
      (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let encStar ← ProbOracleComp.sample (BitString.sampleList (encLen n))
    let rnStar ← ProbOracleComp.sample (BitString.sampleList (rnLen n))
    let respNonce ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let rawCt ← List.take (ctCap n + 1) <$>
      ProbOracleComp.query ((), encEncQuery encBits encBits encBits ⟨honestResp n, [], respNonce⟩)
    match (Decoder.option Decoder.bits).decode rawCt with
    | none => return none
    | some ctHonest =>
      let out ← ProbOracleComp.sample
        (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A n encStar rnStar ctHonest)
      match out with
      | none => return none
      | some cand =>
        if cand.rn.length == rnLen n && cand.rn == rnStar && cand.ct != ctHonest then
          return some ⟨cand.ct, [], respNonce⟩
        else
          return none

/-- **Explicit uniform 0-query fresh-nonce `CiphertextIntegrity` reduction** for
`ohttpRespBindingGame`. -/
noncomputable def ohttpRespBindingFreshCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    ℕ → List Bool → FunctionOracleComp Unit
      (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let encStar ← ProbOracleComp.sample (BitString.sampleList (encLen n))
    let rnStar ← ProbOracleComp.sample (BitString.sampleList (rnLen n))
    let kStar ← ProbOracleComp.sample (BitString.sampleList (keyLen n))
    let nStar ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
    let out ← ProbOracleComp.sample
      (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A n encStar rnStar ctHonest)
    match out with
    | none => return none
    | some cand =>
      if cand.rn.length == rnLen n && cand.rn != rnStar then do
        let nCand ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
        return some ⟨cand.ct, [], nCand⟩
      else
        return none

private theorem append_ne_of_prefix_ne {a₁ b₁ a₂ b₂ : List Bool}
    (hlen : a₁.length = a₂.length) (hne : a₁ ≠ a₂) : a₁ ++ b₁ ≠ a₂ ++ b₂ :=
  fun h => hne (List.append_inj_left h hlen)

private theorem eval_ohttpRespBindingToPrfRed_real
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (hLen : ∀ key query, ohttpSaltValid encLen rnLen key.length query = true →
      (respKdf key query).length = keyLen key.length + nonceLen key.length)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval (prfRealGameOn (ohttpSaltValid encLen rnLen) respKdf
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n) =
      ProbComp.eval (ohttpRespBindingGame encLen rnLen keyLen respKdf aead validResp
        honestResp A n) := by
  simp only [prfRealGameOn, ohttpRespBindingToPrfRed, ohttpRespBindingGame,
    BitString.eval_sampleList, runWith_norm, pmf_norm]
  peel_binds sec encStar rnStar
  have hsecLen := BitString.length_of_mem_support_uniformList sec_mem
  have hencLen := BitString.length_of_mem_support_uniformList encStar_mem
  have hrnLen := BitString.length_of_mem_support_uniformList rnStar_mem
  have htake (e r : List Bool) (he : e.length = encLen n) (hr : r.length = rnLen n) :
      ohttpSaltValid encLen rnLen n (e ++ r) = true ∧
        List.take (keyLen n + nonceLen n) (respKdf sec (e ++ r)) = respKdf sec (e ++ r) := by
    have hv : ohttpSaltValid encLen rnLen n (e ++ r) = true := by simp [ohttpSaltValid, he, hr]
    have hEq := hLen sec (e ++ r) (by simpa [hsecLen] using hv)
    exact ⟨hv, List.take_of_length_le (by rw [hsecLen] at hEq; exact hEq.le)⟩
  simp only [prfOracleOn, (htake encStar rnStar hencLen hrnLen).1, ↓reduceIte,
    (htake encStar rnStar hencLen hrnLen).2]
  congr 1
  · congr 2
    funext req
    dsimp only [respBindingPrfHandler, ohttpRespBindingCrossOracle]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      simp [runWith_norm, htake _ _ hcond.1.1.1 hcond.1.1.2]
    · simp [runWith_norm]
  · funext out
    cases out with
    | none => simp [runWith_norm]
    | some cand =>
      dsimp only
      split_ifs with hcond
      · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
        simp [runWith_norm, htake _ _ hencLen hcond.1]
      · simp [runWith_norm]

private theorem lazyAsymCross_cache_inv
    {encLen rnLen keyLen nonceLen : ℕ → ℕ}
    {aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validResp : ℕ → List Bool → Bool} {n : ℕ} {encStar : List Bool}
    (hencLen : encStar.length = encLen n)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n)
    (a : List Bool) (cache' : List (List Bool × List Bool))
    (hmem : (a, cache') ∈ (ProbComp.eval (lazyAsymCrossHandler encLen rnLen keyLen nonceLen
      aead validResp n encStar req cache)).support) :
    ∀ e ∈ cache', (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n := by
  dsimp only [lazyAsymCrossHandler] at hmem
  split_ifs at hmem with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    have hqe : (decOHTTPBindingQuery.decode req.2).enc.length = encLen n := hcond.1.1.1
    have hne : (decOHTTPBindingQuery.decode req.2).enc ≠ encStar := hcond.1.2
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, cachedRandomFunctionOracle,
      eval_cachedSamplerOracle, cachedDistOracle, ↓reduceIte, Cslib.memoize,
      BitString.eval_sampleList, pmf_norm] at hmem
    cases hcl : cache.lookup
        ((decOHTTPBindingQuery.decode req.2).enc ++ (decOHTTPBindingQuery.decode req.2).rn) with
    | some w =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem
      exact hinv
    | none =>
      simp only [hcl, pmf_norm] at hmem
      supp_cases hmem with ⟨kn, hkn, _, rfl⟩
      exact List.forall_mem_cons.mpr
        ⟨⟨fun rn => append_ne_of_prefix_ne (hqe.trans hencLen.symm) hne,
          BitString.length_of_mem_support_uniformList hkn⟩, hinv⟩
  · simp only [ProbComp.eval_pure] at hmem
    supp_cases hmem
    exact hinv

private theorem lazyAsymCross_handler_bisim
    {encLen rnLen keyLen nonceLen : ℕ → ℕ}
    {aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validResp : ℕ → List Bool → Bool} {n : ℕ} {encStar rnStar knStar : List Bool}
    (hencLen : encStar.length = encLen n)
    (req : Unit × List Bool) (cache : List (List Bool × List Bool))
    (hinv : ∀ e ∈ cache, (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n) :
    (ProbComp.eval (lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp n encStar
      req cache)).map (fun p => (p.1, p.2 ++ [(encStar ++ rnStar, knStar)])) =
    ProbOracleComp.runWith
      (fun r s => cachedDistOracle (ohttpSaltValid encLen rnLen n)
        (BitString.uniformList (keyLen n + nonceLen n)) r.2 s)
      (respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp n encStar req)
      (cache ++ [(encStar ++ rnStar, knStar)]) := by
  dsimp only [lazyAsymCrossHandler, respBindingPrfHandler]
  rcases hq : decOHTTPBindingQuery.decode req.2 with ⟨qe, qr, qm⟩
  dsimp only
  split_ifs with hcond
  · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
    have hval : ohttpSaltValid encLen rnLen n (qe ++ qr) = true := by
      simp [ohttpSaltValid, hcond.1.1.1, hcond.1.1.2]
    have hsaltNe : (qe ++ qr == encStar ++ rnStar) = false :=
      beq_eq_false_iff_ne.mpr (append_ne_of_prefix_ne (hcond.1.1.1.trans hencLen.symm) hcond.1.2)
    simp only [runWith_norm, cachedRandomFunctionOracle, eval_cachedSamplerOracle,
      cachedDistOracle, hval, ↓reduceIte, Cslib.memoize, BitString.eval_sampleList,
      List.lookup_append, List.lookup, hsaltNe, Option.or_none, pmf_norm]
    cases hcl : cache.lookup (qe ++ qr) with
    | some w => simp [List.take_of_length_le (hinv _ (List.mem_of_lookup_eq_some hcl)).2.le]
    | none =>
      simp only [pmf_norm, List.cons_append]
      peel_binds kn
      rw [List.take_of_length_le (BitString.length_of_mem_support_uniformList kn_mem).le]
  · simp [runWith_norm]

private theorem bind_uniformList_add_take_drop {α : Type} (kLen nLen : ℕ)
    (f : List Bool → List Bool → List Bool → PMF α) :
    (BitString.uniformList (kLen + nLen)).bind
        (fun kn => f kn ((List.take (kLen + nLen) kn).take kLen)
          ((List.take (kLen + nLen) kn).drop kLen)) =
      (BitString.uniformList kLen).bind fun k =>
        (BitString.uniformList nLen).bind fun r => f (k ++ r) k r := by
  rw [BitString.uniformList_add, PMF.bind_bind]
  peel_binds k
  rw [PMF.bind_map]
  peel_binds r
  have hkL := BitString.length_of_mem_support_uniformList k_mem
  have hrL := BitString.length_of_mem_support_uniformList r_mem
  simp [List.take_of_length_le (by simp [hkL, hrL] : (k ++ r).length ≤ kLen + nLen),
    show (k ++ r).take kLen = k by rw [← hkL, List.take_left],
    show (k ++ r).drop kLen = r by rw [← hkL, List.drop_left]]

private theorem eval_ohttpRespBindingPrfIdeal
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn (ohttpSaltValid encLen rnLen)
        (fun m => keyLen m + nonceLen m)
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n) =
      (BitString.uniformList (encLen n)).bind fun encStar =>
      (BitString.uniformList (rnLen n)).bind fun rnStar =>
      (BitString.uniformList (keyLen n)).bind fun kStar =>
      (BitString.uniformList (nonceLen n)).bind fun nStar =>
      let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
      (ProbComp.eval (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
        n encStar rnStar ctHonest)).bind fun out =>
      match out with
      | none => PMF.pure false
      | some cand =>
        if cand.rn.length == rnLen n && (cand.rn, cand.ct) != (rnStar, ctHonest) then
          if cand.rn == rnStar then
            PMF.pure ((aead n).decrypt kStar cand.ct [] nStar).isSome
          else
            (BitString.uniformList (keyLen n)).bind fun kC =>
            (BitString.uniformList (nonceLen n)).bind fun nC =>
              PMF.pure ((aead n).decrypt kC cand.ct [] nC).isSome
        else
          PMF.pure false := by
  simp only [prfIdealGameOn, ohttpRespBindingToPrfRed, runLazyAsymCross,
    ProbOracleComp.eval_run_interpret_eq_runWith, cachedRandomFunctionOracle,
    eval_cachedSamplerOracle, BitString.eval_sampleList, runWith_norm, pmf_norm]
  peel_binds encStar rnStar
  have hencLen := BitString.length_of_mem_support_uniformList encStar_mem
  have hrnLen := BitString.length_of_mem_support_uniformList rnStar_mem
  have hvalStar : ohttpSaltValid encLen rnLen n (encStar ++ rnStar) = true := by
    simp [ohttpSaltValid, hencLen, hrnLen]
  simp only [cachedDistOracle, hvalStar, ↓reduceIte, Cslib.memoize, List.lookup_nil, pmf_norm]
  rw [bind_uniformList_add_take_drop (keyLen n) (nonceLen n) fun kn kStar nStar => _]
  peel_binds kStar nStar
  have hkLen := BitString.length_of_mem_support_uniformList kStar_mem
  have hnLen := BitString.length_of_mem_support_uniformList nStar_mem
  have htakeStar : List.take (keyLen n + nonceLen n) (kStar ++ nStar) = kStar ++ nStar :=
    List.take_of_length_le (by simp [hkLen, hnLen])
  have htk : (kStar ++ nStar).take (keyLen n) = kStar := by rw [← hkLen, List.take_left]
  have hdn : (kStar ++ nStar).drop (keyLen n) = nStar := by rw [← hkLen, List.drop_left]
  simp only [htakeStar, htk, hdn]
  let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
  let inv : List (List Bool × List Bool) → Prop :=
    fun c => ∀ e ∈ c, (∀ rn, e.1 ≠ encStar ++ rn) ∧ e.2.length = keyLen n + nonceLen n
  have hbisim := ProbOracleComp.runWith_map_state_of_invariant _ _
    (fun c => c ++ [(encStar ++ rnStar, kStar ++ nStar)]) inv
    (lazyAsymCross_cache_inv (rnLen := rnLen) (aead := aead) (validResp := validResp) hencLen)
    (lazyAsymCross_handler_bisim (rnLen := rnLen) (aead := aead) (validResp := validResp) hencLen)
    (A n (encProd encBits (encProd encBits encBits) (encStar, rnStar, ctHonest))) [] (by simp [inv])
  simp only [List.nil_append, cachedDistOracle, Cslib.memoize, PMF.monad_pure_eq_pure,
    PMF.monad_bind_eq_bind] at hbisim
  rw [← hbisim, PMF.bind_map, ProbOracleComp.eval_runState]
  simp only [Function.comp_def]
  peel_binds res
  have hresInv : inv res.2 := ProbOracleComp.runWith_invariant _ inv
    (lazyAsymCross_cache_inv hencLen) _ [] (by simp [inv]) res.1 res.2 res_mem
  cases hcand : res.1 with
  | none => simp [runWith_norm, pmf_norm]
  | some cand =>
    dsimp only
    split_ifs with hcond hSame
    · have hnoneStar := List.lookup_eq_none_of_forall_ne fun e he => (hresInv e he).1 rnStar
      simp only [runWith_norm, eq_of_beq hSame, hvalStar, ↓reduceIte, List.lookup_append,
        hnoneStar, List.lookup, beq_self_eq_true, Option.none_or, htakeStar,
        show (kStar ++ nStar).take (keyLen n) = kStar by rw [← hkLen, List.take_left],
        show (kStar ++ nStar).drop (keyLen n) = nStar by rw [← hkLen, List.drop_left], pmf_norm]
    · simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hcond
      have hvalC : ohttpSaltValid encLen rnLen n (encStar ++ cand.rn) = true := by
        simp [ohttpSaltValid, hencLen, hcond.1]
      have hnone := List.lookup_eq_none_of_forall_ne fun e he => (hresInv e he).1 cand.rn
      have hsaltNe : (encStar ++ cand.rn == encStar ++ rnStar) = false :=
        beq_eq_false_iff_ne.mpr fun h => hSame (beq_iff_eq.mpr (List.append_cancel_left h))
      simp only [runWith_norm, hvalC, ↓reduceIte, List.lookup_append, hnone, List.lookup, hsaltNe,
        Option.none_or, pmf_norm]
      exact bind_uniformList_add_take_drop (keyLen n) (nonceLen n) fun _ kC nC =>
        PMF.pure ((aead n).decrypt kC cand.ct [] nC).isSome
    · simp [runWith_norm, pmf_norm]

private theorem eval_ohttpRespBindingSameCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (hHonestValid : ∀ n, validResp n (honestResp n) = true)
    (hCtCap : ∀ n k, k.length = keyLen n → ∀ r, r.length = nonceLen n →
      ((aead n).encrypt k (honestResp n) [] r).length ≤ ctCap n)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A
          n [])) =
      (BitString.uniformList (encLen n)).bind fun encStar =>
      (BitString.uniformList (rnLen n)).bind fun rnStar =>
      (BitString.uniformList (keyLen n)).bind fun kStar =>
      (BitString.uniformList (nonceLen n)).bind fun nStar =>
      let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
      (ProbComp.eval (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
        n encStar rnStar ctHonest)).bind fun out =>
      PMF.pure (match out with
        | none => false
        | some cand =>
          cand.rn.length == rnLen n && cand.rn == rnStar && cand.ct != ctHonest &&
            ((aead n).decrypt kStar cand.ct [] nStar).isSome) := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpRespBindingSameCiRed, BitString.eval_sampleList, runWith_norm, pmf_norm]
  pmf_swap with encStar rnStar
  peel_binds kStar nStar
  have hkLen := BitString.length_of_mem_support_uniformList kStar_mem
  have hnLen := BitString.length_of_mem_support_uniformList nStar_mem
  rw [encQueryCodec.functionOracle_stateT_of_some _
    ((encQueryCodec.decodeQuery_eq_some_iff
      ((), encEncQuery encBits encBits encBits ⟨honestResp n, [], nStar⟩)
      ⟨honestResp n, [], nStar⟩).mpr rfl)]
  have htake := take_encSilentOption_some_of_le (hCtCap n kStar hkLen nStar hnLen)
  simp only [NonceCipher.intCtxtOracle, hHonestValid n, hnLen, beq_self_eq_true,
    List.not_mem_nil, not_false_eq_true, decide_true, Bool.and_self, ↓reduceIte, encQueryCodec,
    pmf_norm, htake, (Decoder.option Decoder.bits).decode_enc, runWith_norm]
  peel_binds out
  cases out with
  | none => simp [runWith_norm]
  | some cand =>
    by_cases h1 : cand.rn.length == rnLen n && cand.rn == rnStar &&
        cand.ct != (aead n).encrypt kStar (honestResp n) [] nStar
    · have hne : cand.ct ≠ (aead n).encrypt kStar (honestResp n) [] nStar :=
        bne_iff_ne.mp ((Bool.and_eq_true _ _).mp h1).2
      simp [h1, hnLen, hne, runWith_norm]
    · simp [h1, runWith_norm]

private theorem eval_ohttpRespBindingFreshCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A
          n [])) =
      (BitString.uniformList (encLen n)).bind fun encStar =>
      (BitString.uniformList (rnLen n)).bind fun rnStar =>
      (BitString.uniformList (keyLen n)).bind fun kStar =>
      (BitString.uniformList (nonceLen n)).bind fun nStar =>
      let ctHonest := (aead n).encrypt kStar (honestResp n) [] nStar
      (ProbComp.eval (runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
        n encStar rnStar ctHonest)).bind fun out =>
      match out with
      | none => PMF.pure false
      | some cand =>
        if cand.rn.length == rnLen n && cand.rn != rnStar then
          (BitString.uniformList (keyLen n)).bind fun kC =>
          (BitString.uniformList (nonceLen n)).bind fun nC =>
            PMF.pure ((aead n).decrypt kC cand.ct [] nC).isSome
        else
          PMF.pure false := by
  rw [NonceCipher.ciGame, NonceCipher.eval_intCtxtExperiment]
  simp_rw [encQueryCodec.runWith_adapt]
  simp only [ohttpRespBindingFreshCiRed, BitString.eval_sampleList, runWith_norm, pmf_norm]
  pmf_swap with encStar rnStar
  conv_lhs => rw [PMF.bind_comm]
  peel_binds kStar
  pmf_swap with nStar out
  cases out with
  | none => simp [PMF.bind_const]
  | some cand =>
    by_cases h1 : cand.rn.length == rnLen n && cand.rn != rnStar
    · simp only [h1, ↓reduceIte, BitString.eval_sampleList, runWith_norm, pmf_norm]
      peel_binds kC nC
      simp [BitString.length_of_mem_support_uniformList nC_mem]
    · simp [h1, PMF.bind_const]

private theorem succProb_respBindingPrfIdeal_le
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (hHonestValid : ∀ n, validResp n (honestResp n) = true)
    (hCtCap : ∀ n k, k.length = keyLen n → ∀ r, r.length = nonceLen n →
      ((aead n).encrypt k (honestResp n) [] r).length ≤ ctCap n)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery)) (n : ℕ) :
    Game.succProbability (ProbComp.eval (prfIdealGameOn (ohttpSaltValid encLen rnLen)
        (fun m => keyLen m + nonceLen m)
        (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n)) ≤
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A
          n []))) +
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A
          n []))) := by
  rw [eval_ohttpRespBindingPrfIdeal encLen rnLen keyLen nonceLen aead validResp honestResp A n,
    eval_ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap
      hHonestValid hCtCap A n,
    eval_ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A n]
  refine Game.succProbability_bind_le_add_on_support _ fun encStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun rnStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun kStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun nStar _ =>
    Game.succProbability_bind_le_add_on_support _ fun out _ => ?_
  cases out with
  | none => simp
  | some cand =>
    by_cases hlen : cand.rn.length == rnLen n
    · by_cases hEq : (cand.rn, cand.ct) != (rnStar, (aead n).encrypt kStar (honestResp n) [] nStar)
      · by_cases hSame : cand.rn == rnStar
        · have hneCt : (cand.ct != (aead n).encrypt kStar (honestResp n) [] nStar) = true :=
            bne_iff_ne.mpr fun hc => by simp [eq_of_beq hSame, hc] at hEq
          simp [hlen, hEq, hSame, hneCt]
        · have hneRn : (cand.rn != rnStar) = true := by simp [bne, hSame]
          simp [hlen, hEq, hSame, hneRn, Game.succProbability_pure_false]
      · simp [hlen, hEq, Game.succProbability_pure_false]
    · simp [hlen, Game.succProbability_pure_false]

/-- **Strict oracle-PPT certificate for `ohttpRespBindingToPrfRed`.** -/
theorem isOraclePPT_ohttpRespBindingToPrfRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPT encBool
      (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) := by
  have hHandler : IsOraclePPTOn (encStatelessHandlerCall (encProd encUnary encBits) encUnit)
      encBits
      (fun p : (ℕ × List Bool) × (Unit × List Bool) =>
        respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp p.1.1 p.1.2 p.2) := by
    dsimp only [encStatelessHandlerCall]
    unfold respBindingPrfHandler
    realize_ppt
  have hRun : IsOraclePPTOn
      (encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        OracleComp.interpret
          (OracleComp.sumHandler (fun m => ProbOracleComp.sample (ProbComp.unifFin m))
            (respBindingPrfHandler encLen rnLen keyLen nonceLen aead validResp p.1.1.1 p.1.1.2))
          (A p.1.1.1 (encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2)))) :=
    hA.interpret_preprocess_open
      (input := encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (operationEncoding := encUnit)
      (prepare := fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        (p.1.1.1, encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2)))
      (by realize_ppt)
      (hHandler.preprocess
        (prepare := fun p : (((ℕ × List Bool) × List Bool) × List Bool) × (Unit × List Bool) =>
          ((p.1.1.1.1, p.1.1.1.2), p.2))
        (by dsimp only [encStatelessHandlerCall]; realize_ppt))
  unfold ohttpRespBindingToPrfRed
  realize_ppt

private theorem isPPTOn_runLazyAsymCross
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsPPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (encSilentOption encOHTTPBindingForgery)
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
          p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hKeyPoly := hKeyLen.polyBounded
  have hNoncePoly := hNonceLen.polyBounded
  have hHandler : IsPPTOn
      (encHandlerCall (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnit
        (encList (encProd encBits encBits)))
      (encProd encBits (encList (encProd encBits encBits)))
      (fun ⟨caller, req, cache⟩ =>
        lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp
          caller.1.1.1 caller.1.1.2 req cache) := by
    dsimp only [encHandlerCall]
    unfold lazyAsymCrossHandler cachedRandomFunctionOracle
    realize_ppt
  have hRun : IsPPTOn (encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (encProd (encSilentOption encOHTTPBindingForgery) (encList (encProd encBits encBits)))
      (fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        ((A p.1.1.1 (encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2))).runState
          (lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp
            p.1.1.1 p.1.1.2)).run []) := by
    refine hA.run_interpret_preprocess_of_cons_le
      (input := encProd (encProd (encProd encUnary encBits) encBits) encBits)
      (operationEncoding := encUnit) (entryEncoding := encProd encBits encBits)
      (handler := fun p req cache =>
        lazyAsymCrossHandler encLen rnLen keyLen nonceLen aead validResp p.1.1.1 p.1.1.2 req cache)
      (prepare := fun p : ((ℕ × List Bool) × List Bool) × List Bool =>
        (p.1.1.1, encProd encBits (encProd encBits encBits) (p.1.1.2, p.1.2, p.2)))
      (entryBound := fun p w => 4 * w.length + 2 + (keyLen p.1.1.1 + nonceLen p.1.1.1))
      (by realize_ppt) hHandler (.const []) (by growth_poly) ?_
    intro p req cache result hres
    dsimp only [lazyAsymCrossHandler] at hres
    split_ifs at hres with hcond
    · simp only [ProbComp.eval_bind, ProbComp.eval_pure] at hres
      supp_cases hres with ⟨res, hmemC, rfl⟩
      rcases cachedSamplerOracle_cache_of_mem_support hmemC with heq | ⟨_, hfresh, heq⟩
      · exact Or.inl heq
      · simp only [cachedRandomFunctionOracle, eval_cachedSamplerOracle, cachedDistOracle,
          ↓reduceIte, Cslib.memoize, hfresh, BitString.eval_sampleList, pmf_norm] at hmemC
        supp_cases hmemC with ⟨kn, hkn, rfl⟩
        set q := decOHTTPBindingQuery.decode req.2
        refine Or.inr ⟨(q.enc ++ q.rn, kn), rfl, ?_⟩
        have hqEnc : q.enc.length ≤ req.2.length := Cslib.Encoding.length_undelimit_le _
        have hqRn : q.rn.length ≤ req.2.length :=
          (Cslib.Encoding.length_undelimit_le _).trans (Cslib.Encoding.length_dropDelimited_le _)
        have hknLen : kn.length = keyLen p.1.1.1 + nonceLen p.1.1.1 :=
          BitString.length_of_mem_support_uniformList hkn
        enc_len [hqEnc, hqRn, hknLen]
    · supp_cases hres
      exact Or.inl rfl
  unfold runLazyAsymCross
  exact hRun.map (.fst (encSilentOption encOHTTPBindingForgery) _)

/-- **Strict oracle-PPT certificate for `ohttpRespBindingSameCiRed`.** -/
theorem isOraclePPT_ohttpRespBindingSameCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hCtCap : ComputableInPolyTime ctCap encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap
        A) := by
  have hLazy := isPPTOn_runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
    hEncLen hRnLen hKeyLen hNonceLen hEnc hValidResp hA
  unfold ohttpRespBindingSameCiRed
  realize_ppt

/-- **Strict oracle-PPT certificate for `ohttpRespBindingFreshCiRed`.** -/
theorem isOraclePPT_ohttpRespBindingFreshCiRed
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool)
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A) := by
  have hLazy := isPPTOn_runLazyAsymCross encLen rnLen keyLen nonceLen aead validResp A
    hEncLen hRnLen hKeyLen hNonceLen hEnc hValidResp hA
  unfold ohttpRespBindingFreshCiRed
  realize_ppt

/-- **Asymptotic OHTTP Request-Response Binding from `PseudorandomFunctionOn` and
`NonceCipher.CiphertextIntegrity`:** when the response HKDF `respKdf` is a domain-restricted PRF on
`salt = enc ++ rn` and `aead` satisfies `CiphertextIntegrity`, every uniform strict oracle-PPT
adversary has negligible probability of forging a cross-request or tampered response in
`ohttpRespBindingGame`. -/
theorem ohttpRespBinding_negligible_of_prf_intCtxt
    (encLen rnLen keyLen nonceLen : ℕ → ℕ)
    (respKdf : List Bool → List Bool → List Bool)
    (aead : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validResp : ℕ → List Bool → Bool) (honestResp : ℕ → List Bool) (ctCap : ℕ → ℕ)
    (hEncLen : ComputableInPolyTime encLen encUnary encUnary)
    (hRnLen : ComputableInPolyTime rnLen encUnary encUnary)
    (hKeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hCtCapPoly : ComputableInPolyTime ctCap encUnary encUnary)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).encrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) encBits)
    (hDec : ComputableInPolyTime
      (fun p : ℕ × (((List Bool × List Bool) × List Bool) × List Bool) =>
        (aead p.1).decrypt p.2.1.1.1 p.2.1.1.2 p.2.1.2 p.2.2)
      (encProd encUnary encAEADInputBits) (encSilentOption encBits))
    (hValidResp : ComputableInPolyTime (fun p : ℕ × List Bool => validResp p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hHonestResp : ComputableInPolyTime honestResp encUnary encBits)
    (hHonestValid : ∀ n, validResp n (honestResp n) = true)
    (hCtCap : ∀ n k, k.length = keyLen n → ∀ r, r.length = nonceLen n →
      ((aead n).encrypt k (honestResp n) [] r).length ≤ ctCap n)
    (hPRF : PseudorandomFunctionOn (ohttpSaltValid encLen rnLen)
      (fun n => keyLen n + nonceLen n) respKdf)
    (hCI : CiphertextIntegrity aead (fun n => BitString.sampleList (keyLen n))
      validResp (fun n r => r.length == nonceLen n))
    (A : ℕ → List Bool → FunctionOracleComp Unit (Option OHTTPBindingForgery))
    (hA : IsOraclePPT (encSilentOption encOHTTPBindingForgery) A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame encLen rnLen keyLen respKdf aead validResp honestResp A n))) := by
  have hPrfNeg := hPRF.secure
    (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A)
    (isOraclePPT_ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A
      hEncLen hRnLen hKeyLen hNonceLen hEnc hDec hValidResp hHonestResp hA)
  have hSameNeg := hCI.negligible
    (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A)
    (isOraclePPT_ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp
      ctCap A hEncLen hRnLen hKeyLen hNonceLen hCtCapPoly hEnc hValidResp hHonestResp hA)
  have hFreshNeg := hCI.negligible
    (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A)
    (isOraclePPT_ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp
      A hEncLen hRnLen hKeyLen hNonceLen hEnc hValidResp hHonestResp hA)
  have hBound (n : ℕ) : Game.succProbability (ProbComp.eval
      (ohttpRespBindingGame encLen rnLen keyLen respKdf aead validResp honestResp A n)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGameOn (ohttpSaltValid encLen rnLen) respKdf
          (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n))
        (ProbComp.eval (prfIdealGameOn (ohttpSaltValid encLen rnLen)
          (fun m => keyLen m + nonceLen m)
          (ohttpRespBindingToPrfRed encLen rnLen keyLen nonceLen aead validResp honestResp A) n)) +
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingSameCiRed encLen rnLen keyLen nonceLen aead validResp honestResp ctCap A
          n []))) +
      Game.succProbability (ProbComp.eval ((aead n).ciGame (BitString.sampleList (keyLen n))
        (validResp n) (fun r => r.length == nonceLen n)
        (ohttpRespBindingFreshCiRed encLen rnLen keyLen nonceLen aead validResp honestResp A
          n []))) := by
    rw [← eval_ohttpRespBindingToPrfRed_real encLen rnLen keyLen nonceLen respKdf hPRF.length_eq
      aead validResp honestResp A n]
    exact ((Game.succProbability_le_add_of_advantage_le le_rfl).trans
      (add_le_add (succProb_respBindingPrfIdeal_le encLen rnLen keyLen nonceLen aead validResp
        honestResp ctCap hHonestValid hCtCap A n) le_rfl)).trans_eq (by ring)
  negligible using hBound

/-! ### 5. Defensive Missing-`enc`-in-Salt Counterexample -/

/-- Gateway cross-request response oracle for the missing-`enc`-in-salt ablation: enforces fixed
lengths `q.enc.length = encLen` and `q.rn.length = rnLen`, checks `q.enc ≠ encStar` and
`validResp q.resp`, decapsulates `E.decaps sk q.enc` to derive per-request
`expSec' := expKs ss' infoStar`, and derives response keys using only `salt := q.rn` (omitting
`q.enc`). -/
@[expose] def ohttpBindingCrossOracleNoEncInSalt
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (encLen rnLen : ℕ) (validResp : List Bool → Bool) (sk infoStar encStar : List Bool)
    (req : Unit × List Bool) : List Bool :=
  let q := decOHTTPBindingQuery.decode req.2
  if q.enc.length == encLen && q.rn.length == rnLen && q.enc != encStar && validResp q.resp then
    match E.decaps sk q.enc with
    | none => []
    | some ss' =>
      let kn := respKdf (expKs ss' infoStar) q.rn
      encSilentOption encBits (some (aead.encrypt kn.1 q.resp [] kn.2))
  else
    []

/-- Fixed-length `E.decaps`-backed Request-Response Binding ablation omitting `enc` from response
HKDF `salt`: enforces `q.enc.length = encLen`, `q.rn.length = rnLen`, and `cand.rn.length = rnLen`
and decapsulates each cross-request query with `E.decaps keys.2 q.enc`, while using `salt := rn`
instead of `concat(enc, rn)`. -/
@[expose] noncomputable def ohttpBindingNoEncInSaltExperiment
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleRN : ProbComp (List Bool)) (encLen rnLen : ℕ) (validResp : List Bool → Bool)
    (infoStar honestResp : List Bool)
    (A : OHTTPBindingInput → FunctionOracleComp Unit (Option OHTTPBindingForgery)) :
    Experiment := do
  let keys ← E.keyGen
  let encOut ← E.encaps keys.1
  let expSec := expKs encOut.2 infoStar
  let rnStar ← sampleRN
  let respKN := respKdf expSec rnStar
  let ctHonest := aead.encrypt respKN.1 honestResp [] respKN.2
  let out ← (A ⟨keys.1, encOut.1, rnStar, ctHonest⟩).run fun req =>
    pure (ohttpBindingCrossOracleNoEncInSalt E expKs respKdf aead encLen rnLen validResp
      keys.2 infoStar encOut.1 req)
  match out with
  | none => return false
  | some cand =>
    if cand.rn.length == rnLen && (cand.rn, cand.ct) != (rnStar, ctHonest) then
      let kn := respKdf expSec cand.rn
      return (aead.decrypt kn.1 cand.ct [] kn.2).isSome
    else
      return false

/-- Explicit 1-query valid-length cross-request splicing adversary: flips the head bit of both
`inp.encStar` and `inp.rnStar` (preserving lengths `encLen` and `rnLen`), queries the cross-request
oracle with valid response `resp₀`, and replays the resulting `(rn', ct')` onto target `enc*`. -/
@[expose] def ohttpCrossRequestSpliceAdv (resp₀ : List Bool)
    (inp : OHTTPBindingInput) : FunctionOracleComp Unit (Option OHTTPBindingForgery) := do
  let rn' := flipHeadBit inp.rnStar
  let raw ← ProbOracleComp.query
    ((), encOHTTPBindingQuery ⟨flipHeadBit inp.encStar, rn', resp₀⟩)
  match (Decoder.option Decoder.bits).decode raw with
  | none => return none
  | some ct' => return some ⟨rn', ct'⟩

/-- **Defensive missing-`enc`-in-salt counterexample under a non-binding KEM:** in the fixed-length
`E.decaps`-backed ablation `ohttpBindingNoEncInSaltExperiment` (where `salt := rn` omits `enc`),
whenever `1 ≤ encLen`, `1 ≤ rnLen`, `E` produces `encLen`-bit ciphertexts whose head-bit flip
decapsulates to the same shared secret `ss*` (`E.decaps sk (flipHeadBit enc*) = some ss*`),
`sampleRN` produces `rnLen`-bit nonces, and `aead` is `Correct`, `ohttpCrossRequestSpliceAdv` wins
with exact probability `1`. This shows why RFC 9458 Section 4.4 includes `enc` in `salt` as defense
in depth against non-ciphertext-binding KEMs. -/
theorem ohttpBindingNoEncInSalt_broken_of_kemCollision
    (E : KEM (List Bool) (List Bool) (List Bool) (List Bool))
    (expKs : List Bool → List Bool → List Bool)
    (respKdf : List Bool → List Bool → List Bool × List Bool)
    (aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (hAeadCorr : aead.Correct) (sampleRN : ProbComp (List Bool))
    (encLen rnLen : ℕ) (hEncPos : 1 ≤ encLen) (hRnPos : 1 ≤ rnLen)
    (hEncLen : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support, encOut.1.length = encLen)
    (hRnLen : ∀ rn ∈ (ProbComp.eval sampleRN).support, rn.length = rnLen)
    (hKemCollide : ∀ keys ∈ (ProbComp.eval E.keyGen).support,
      ∀ encOut ∈ (ProbComp.eval (E.encaps keys.1)).support,
        E.decaps keys.2 (flipHeadBit encOut.1) = some encOut.2)
    (validResp : List Bool → Bool) (infoStar honestResp resp₀ : List Bool)
    (hResp₀ : validResp resp₀ = true) :
    Game.succProbability (ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment E expKs respKdf aead sampleRN encLen rnLen validResp
        infoStar honestResp (ohttpCrossRequestSpliceAdv resp₀))) = 1 := by
  have heval : ProbComp.eval
      (ohttpBindingNoEncInSaltExperiment E expKs respKdf aead sampleRN encLen rnLen validResp
        infoStar honestResp (ohttpCrossRequestSpliceAdv resp₀)) = PMF.pure true := by
    simp only [ohttpBindingNoEncInSaltExperiment, ohttpCrossRequestSpliceAdv,
      ohttpBindingCrossOracleNoEncInSalt, decOHTTPBindingQuery.decode_enc, runWith_norm, pmf_norm]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun keys hkeys => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun encOut henc => ?_
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun rnStar hrn => ?_
    have heL : encOut.1.length = encLen := hEncLen keys hkeys encOut henc
    have hrL : rnStar.length = rnLen := hRnLen rnStar hrn
    have hEncNeNil : encOut.1 ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hRnNeNil : rnStar ≠ [] := List.ne_nil_of_length_pos (by omega)
    have hneEnc : (flipHeadBit encOut.1 != encOut.1) = true :=
      bne_iff_ne.mpr (flipHeadBit_ne_self _)
    have hpairNe : ((flipHeadBit rnStar,
        aead.encrypt (respKdf (expKs encOut.2 infoStar) (flipHeadBit rnStar)).1 resp₀ []
          (respKdf (expKs encOut.2 infoStar) (flipHeadBit rnStar)).2) !=
        (rnStar, aead.encrypt (respKdf (expKs encOut.2 infoStar) rnStar).1 honestResp []
          (respKdf (expKs encOut.2 infoStar) rnStar).2)) = true :=
      bne_iff_ne.mpr fun h => flipHeadBit_ne_self _ (congrArg Prod.fst h)
    simp only [length_flipHeadBit_of_ne_nil hEncNeNil, length_flipHeadBit_of_ne_nil hRnNeNil,
      heL, hrL, beq_self_eq_true, hneEnc, hResp₀,
      hKemCollide keys hkeys encOut henc, Bool.and_self, ↓reduceIte,
      (Decoder.option Decoder.bits).decode_enc, runWith_norm, pmf_norm, hpairNe]
    rw [hAeadCorr _ _ _ _]
    rfl
  rw [heval, Game.succProbability_pure_true]

end Cslib.Crypto.Protocols.OHTTP
