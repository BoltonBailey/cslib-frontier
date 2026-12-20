/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MAC.Scheme
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Nonce-based message authentication codes (`NonceMACScheme`)

Defines uniform nonce-based message authentication codes (`NonceMACScheme`) and their
nonce-respecting adaptive chosen-message security experiments (`SUFCMA`, `EUFCMA`) following
[Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023].

## Main definitions

* `Cslib.Crypto.NonceMessage`, `Cslib.Crypto.encNonceMessage`,
  `Cslib.Crypto.NonceTaggedMessage`, `Cslib.Crypto.encNonceTaggedMessage`: records for
  nonce-bearing messages `(msg, nonce)` and nonce-tagged messages `((msg, nonce), tag)` with their
  `enc_structure` encodings.
* `Cslib.Crypto.NonceMACForger`, `Cslib.Crypto.NonceMACScheme`: uniform nonce-based message
  authentication code and adaptive forger.
* `Cslib.Crypto.NonceMACScheme.signingPairOracle`, `sufCmaGame`, `eufCmaGame`, `SUFCMA`,
  `EUFCMA`: nonce-respecting adaptive chosen-message security experiments and predicates requiring
  distinct queried nonces (`(tr.map (·.nonce)).Nodup`).

## Main results

* `Cslib.Crypto.NonceMACScheme.exists_sign_length_bound`, `isPPTOn_run_signingPairOracle`,
  `isPPTOn_sufCmaGame`, `isPPT_sufCmaGame`, `isPPTOn_eufCmaGame`, `isPPT_eufCmaGame`: polynomial
  tag-length bound and strict PPT certificates.
* `Cslib.Crypto.NonceMACScheme.succProbability_eufCmaGame_le_sufCmaGame`, `SUFCMA.eufCma`,
  `eval_sufCmaGame_eq_freshPair_of_unique_tag`: implication from `SUFCMA` to `EUFCMA` and
  unique-tag pair-freshness characterization.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 7,
  Section 7.5 (Attack Game 7.4).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- A message paired with a nonce, the authenticated input of a nonce-based MAC. -/
@[ext] structure NonceMessage where
  /-- Authenticated message bit word. -/
  msg : List Bool
  /-- Nonce bit word paired with `msg`. -/
  nonce : List Bool
  deriving DecidableEq

/-- Multi-tape encoding of `NonceMessage` as the framed pair `(msg, nonce)`: the message word is
framed and the nonce word is not. -/
enc_structure encNonceMessage : NonceMessage where
  msg : encBits, nonce : encBits

/-- A nonce-tagged message `((msg, nonce), tag)`: the output of a nonce-based MAC forger and an
entry of the signing oracle's log. -/
@[ext] structure NonceTaggedMessage extends NonceMessage where
  /-- Authentication tag bit word for `(msg, nonce)`. -/
  tag : List Bool
  deriving DecidableEq

/-- Multi-tape encoding of `NonceTaggedMessage` as `((msg, nonce), tag)`: `toNonceMessage`
(`(msg, nonce)`, with `msg` framed inside it) is framed, followed by the tag word. -/
enc_structure encNonceTaggedMessage : NonceTaggedMessage where
  toNonceMessage : encNonceMessage, tag : encBits

/-- An adaptive nonce-based MAC forger receives a unary security parameter and an auxiliary word,
queries a nonce-respecting tagging oracle on encoded `(message, nonce)` pairs
(`encProd encBits encBits (msg, nonce)`), and outputs a candidate `NonceTaggedMessage`
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). -/
abbrev NonceMACForger :=
  ℕ → List Bool → FunctionOracleComp Unit NonceTaggedMessage

/-- A uniform symmetric nonce-based message authentication code (`NonceMACScheme`) on `msgLen n`-bit
messages and `nonceLen n`-bit nonces at security parameter `n` (both defaulting to `n`), with plain
polynomial-time length schedules, strict polynomial-time key generation and tag generation,
deterministic polynomial-time verification, and perfect completeness on supported keys,
`msgLen n`-bit messages, `nonceLen n`-bit nonces, and tags
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). -/
structure NonceMACScheme where
  /-- Message length authenticated at unary security parameter `n` (defaults to `n`). -/
  msgLen : ℕ → ℕ := fun n => n
  /-- The message-length schedule is computable in plain polynomial time in unary. -/
  msgLen_polyTime : ComputableInPolyTime msgLen encUnary encUnary := by
    exact ComputableInPolyTime.id'
  /-- Nonce length required at unary security parameter `n` (defaults to `n`). -/
  nonceLen : ℕ → ℕ := fun n => n
  /-- The nonce-length schedule is computable in plain polynomial time in unary. -/
  nonceLen_polyTime : ComputableInPolyTime nonceLen encUnary encUnary := by
    exact ComputableInPolyTime.id'
  /-- Sample a secret MAC key `sk` at unary security parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool)
  /-- Compute a MAC tag on message `msg` and nonce `nonce` using the secret key `sk`. -/
  sign : List Bool → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministically verify a candidate `tag` on `(msg, nonce)` under secret key `sk`. -/
  verify : List Bool → List Bool → List Bool → List Bool → Bool
  /-- Key generation is uniformly strict PPT in the unary security parameter. -/
  keyGen_ppt : IsPPTOn encUnary encBits keyGen
  /-- Tag generation is uniformly strict PPT in the encoded `(sk, msg, nonce)`. -/
  sign_ppt : IsPPTOn encBitsTriple encBits (fun p => sign p.1 p.2.1 p.2.2)
  /-- Verification is computable in plain polynomial time on `(sk, msg, nonce, tag)`. -/
  verify_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool × List Bool => verify p.1 p.2.1 p.2.2.1 p.2.2.2)
    (encProd encBits encBitsTriple) encBool
  /-- Every tag produced by `sign` on a `msgLen n`-bit message and `nonceLen n`-bit nonce under a
  supported secret key at security parameter `n` is accepted by `verify`. -/
  verify_sign : ∀ n sk, sk ∈ (ProbComp.eval (keyGen n)).support →
    ∀ msg, msg.length = msgLen n →
    ∀ nonce, nonce.length = nonceLen n →
    ∀ tag, tag ∈ (ProbComp.eval (sign sk msg nonce)).support →
    verify sk msg nonce tag = true

namespace NonceMACScheme

attribute [program_certificate]
  msgLen_polyTime nonceLen_polyTime keyGen_ppt sign_ppt verify_polyTime

/-- Composing `M.msgLen` with a plain polynomial-time unary parameter function is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_msgLen_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => M.msgLen (n a)) encIn encUnary :=
  M.msgLen_polyTime.comp hn

/-- Composing `M.nonceLen` with a plain polynomial-time unary parameter function is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_nonceLen_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => M.nonceLen (n a)) encIn encUnary :=
  M.nonceLen_polyTime.comp hn

/-- Composing `M.keyGen` with a plain polynomial-time unary parameter function is strict PPT. -/
@[program_certificate]
theorem isPPTOn_keyGen_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => M.keyGen (n a)) :=
  M.keyGen_ppt.preprocess hn

/-- Composing `M.sign` with plain polynomial-time key, message, and nonce selectors is strict
PPT. -/
@[program_certificate]
theorem isPPTOn_sign_comp (M : NonceMACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {sk msg nonce : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hnonce : ComputableInPolyTime nonce encIn encBits) :
    IsPPTOn encIn encBits (fun a => M.sign (sk a) (msg a) (nonce a)) :=
  M.sign_ppt.preprocess (hsk.prod (hmsg.prod hnonce))

/-- Composing `M.verify` with plain polynomial-time key, message, nonce, and tag selectors is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_verify_comp (M : NonceMACScheme)
    {γ : Type} {encIn : γ ↪ List Bool} {sk msg nonce tag : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (hnonce : ComputableInPolyTime nonce encIn encBits)
    (htag : ComputableInPolyTime tag encIn encBits) :
    ComputableInPolyTime
      (fun a => M.verify (sk a) (msg a) (nonce a) (tag a)) encIn encBool := by
  polytime

/-- Tags have polynomially bounded length: some plain polynomial-time `bound n ℓ` bounds every tag
on an `ℓ`-bit message under a `M.nonceLen n`-bit nonce and a key sampled at parameter `n`. -/
theorem exists_sign_length_bound (M : NonceMACScheme) :
    ∃ bound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2) (encProd encUnary encUnary) encUnary ∧
      ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg nonce,
        nonce.length = M.nonceLen n → ∀ tag ∈ (ProbComp.eval (M.sign sk msg nonce)).support,
          tag.length ≤ bound n msg.length := by
  obtain ⟨ck, dk, hlenk⟩ := M.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := M.sign_ppt.length_le
  have := M.nonceLen_polyTime
  refine ⟨fun n ℓ => cs * (2 * (ck * (n + 1) ^ dk) + 2 * ℓ + M.nonceLen n + 4) ^ ds,
    by fun_prop, fun n sk hsk msg nonce hnonceLen tag htag => ?_⟩
  have hkeyLen := hlenk n sk hsk
  have htagLen := hlens (sk, msg, nonce) tag htag
  simp only [encUnary_apply, List.length_replicate, length_encProd,
    encBits_apply] at hkeyLen htagLen
  exact htagLen.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by lia) ds))

/-- Stateful nonce-based MAC tagging oracle at parameter `n` that decodes `(msg, nonce)` from the
framed query word `request.2`, tags `(msg, nonce)` under `sk` when `msg` has `M.msgLen n` bits and
`nonce` has `M.nonceLen n` bits, and prepends the returned `NonceTaggedMessage` entry to the
transcript ([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). It answers any other
request with the empty word, without tagging or recording it, so queries lie in the message and
nonce spaces. -/
noncomputable def signingPairOracle (M : NonceMACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List NonceTaggedMessage) ProbComp (List Bool) :=
  fun queriedTriples =>
    let msg := undelimit request.2
    let nonce := dropDelimited request.2
    if (msg.length == M.msgLen n) && (nonce.length == M.nonceLen n) then do
      let tag ← M.sign sk msg nonce
      return (tag, ⟨⟨msg, nonce⟩, tag⟩ :: queriedTriples)
    else
      return ([], queriedTriples)

/-- The strong nonce-based MAC SUF-CMA experiment
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]): sample `sk ← M.keyGen n`, run
the adaptive forger on `(n, [])` with oracle access to `M.signingPairOracle n sk`, and accept when:
1. the candidate message has length `M.msgLen n` and the candidate nonce has length `M.nonceLen n`,
2. all nonces queried during the signing phase are pairwise distinct
   (`decide (out.2.map (·.nonce)).Nodup`),
3. the candidate `NonceTaggedMessage` was never returned by the tagging oracle
   (`!out.2.contains out.1`), and
4. `M.verify sk cand.msg cand.nonce cand.tag = true`. -/
noncomputable def sufCmaGame (M : NonceMACScheme) (adversary : NonceMACForger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingPairOracle n sk)) (adversary n [])).run []
  let cand := out.1
  return (cand.msg.length == M.msgLen n) && (cand.nonce.length == M.nonceLen n) &&
    decide (out.2.map (·.nonce)).Nodup && !out.2.contains cand &&
    M.verify sk cand.msg cand.nonce cand.tag

/-- The fresh-message nonce-based MAC EUF-CMA experiment: identical to `sufCmaGame` except that the
candidate message `cand.msg` must never have been queried during the signing phase
(`!(out.2.map (·.msg)).contains cand.msg`). -/
noncomputable def eufCmaGame (M : NonceMACScheme) (adversary : NonceMACForger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingPairOracle n sk)) (adversary n [])).run []
  let cand := out.1
  return (cand.msg.length == M.msgLen n) && (cand.nonce.length == M.nonceLen n) &&
    decide (out.2.map (·.nonce)).Nodup &&
    !(out.2.map (·.msg)).contains cand.msg &&
    M.verify sk cand.msg cand.nonce cand.tag

/-- Running an oracle-PPT nonce-MAC forger against `signingPairOracle` is uniformly strict PPT in
the unary security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_signingPairOracle (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd encNonceTaggedMessage (encList encNonceTaggedMessage))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracle caller.1 caller.2)) (adversary caller.1 [])).run []) := by
  obtain ⟨c, d, hlen⟩ := M.sign_ppt.length_le
  apply hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ([] : List NonceTaggedMessage))
    (entryBound := fun caller query =>
      4 * query.length + c * (2 * caller.2.length + query.length + 3) ^ d + 3)
    (by realize_ppt) (by realize_ppt [signingPairOracle]) (by realize_ppt) (by growth_poly)
  intro caller request queriedTriples result hresult
  cases hv : ((undelimit request.2).length == M.msgLen caller.1) &&
      ((dropDelimited request.2).length == M.nonceLen caller.1)
  · simp only [signingPairOracle, hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hresult
    exact Or.inl (congrArg Prod.snd hresult)
  · simp only [signingPairOracle, hv, ↓reduceIte] at hresult
    supp_cases hresult with ⟨tag, htag, rfl⟩
    have htagLen := hlen (caller.2, undelimit request.2, dropDelimited request.2) tag htag
    simp only [encBits_apply, length_encProd] at htagLen
    have hframe := length_undelimit_add_dropDelimited_le request.2
    have htag_le : tag.length ≤ c * (2 * caller.2.length + request.2.length + 3) ^ d :=
      htagLen.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
    exact Or.inr ⟨_, rfl, by enc_len [encNonceTaggedMessage_apply, encNonceMessage_apply]⟩

/-- Run the complete nonce-based MAC SUF-CMA experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_sufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary encBool (M.sufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingPairOracle hadversary
  realize_ppt [sufCmaGame]

/-- The nonce-based MAC SUF-CMA experiment is uniformly strict PPT, independently of unused
auxiliary input. -/
@[program_certificate]
theorem isPPT_sufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPT encBool (fun n _ => M.sufCmaGame adversary n) :=
  ((M.isPPTOn_sufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Run the complete nonce-based MAC EUF-CMA experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_eufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPTOn encUnary encBool (M.eufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingPairOracle hadversary
  realize_ppt [eufCmaGame]

/-- The nonce-based MAC EUF-CMA experiment is uniformly strict PPT, independently of unused
auxiliary input. -/
@[program_certificate]
theorem isPPT_eufCmaGame (M : NonceMACScheme) {adversary : NonceMACForger}
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    IsPPT encBool (fun n _ => M.eufCmaGame adversary n) :=
  ((M.isPPTOn_eufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Strong existential unforgeability under nonce-respecting adaptive chosen-message attack
(`SUFCMA`) for a `NonceMACScheme` against uniform strict oracle-PPT adversaries
([Boneh and Shoup, Section 7.5, Attack Game 7.4][BonehShoup2023]). A run that repeats a nonce
loses, as the source forbids repeated nonces. As in the source, tagging queries and the forgery lie
in the spaces of `msgLen n`-bit messages and `nonceLen n`-bit nonces: the oracle answers any other
query with the empty word, without tagging or recording it. -/
def SUFCMA (M : NonceMACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encNonceTaggedMessage)

/-- Strong nonce-based unforgeability gives negligible SUF-CMA forgery probability for every
oracle-PPT forger. -/
theorem SUFCMA.negligible {M : NonceMACScheme} (h : M.SUFCMA)
    (adversary : NonceMACForger)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish nonce-based SUF-CMA security by bounding every oracle-PPT forger's success
probability. -/
theorem SUFCMA.of_negligible {M : NonceMACScheme}
    (h : ∀ adversary, IsOraclePPT encNonceTaggedMessage adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)))) :
    M.SUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- Fresh-message existential unforgeability under nonce-respecting adaptive chosen-message attack
(`EUFCMA`) for a `NonceMACScheme` against uniform strict oracle-PPT adversaries: [BonehShoup2023],
Attack Game 7.4 and Definition 7.6 (p. 274), with one difference. A forgery counts only on a
message that was never queried, where the source accepts any new triple `(m, t, N)` (`SUFCMA`). As
in the source, tagging queries and the forgery lie in the spaces of `msgLen n`-bit messages and
`nonceLen n`-bit nonces: the oracle answers any other query with the empty word, without tagging or
recording it. The notion is therefore weaker than the source's, which implies it (`SUFCMA.eufCma`).
A run that repeats a nonce loses, as the source forbids repeated nonces. -/
def EUFCMA (M : NonceMACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.eufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encNonceTaggedMessage)

/-- Nonce-based EUF-CMA security gives negligible forgery probability for every oracle-PPT
forger. -/
theorem EUFCMA.negligible {M : NonceMACScheme} (h : M.EUFCMA)
    (adversary : NonceMACForger)
    (hadversary : IsOraclePPT encNonceTaggedMessage adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish nonce-based EUF-CMA security by bounding every oracle-PPT forger's success
probability. -/
theorem EUFCMA.of_negligible {M : NonceMACScheme}
    (h : ∀ adversary, IsOraclePPT encNonceTaggedMessage adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)))) :
    M.EUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-- **Quantitative EUF-CMA vs. SUF-CMA bound for `NonceMACScheme`**: for every `NonceMACScheme`,
adaptive forger, and security parameter `n`, the fresh-message `eufCmaGame` forgery probability is
at most the strong fresh-triple `sufCmaGame` forgery probability. -/
theorem succProbability_eufCmaGame_le_sufCmaGame (M : NonceMACScheme)
    (adversary : NonceMACForger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)) := by
  simp only [eufCmaGame, sufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine Game.succProbability_bind_mono_on_support _ fun sk _ =>
    Game.succProbability_bind_mono_on_support _ fun ⟨cand, tr⟩ _ => ?_
  cases h : tr.contains cand
  · cases (tr.map (·.msg)).contains cand.msg <;> simp [Game.succProbability]
  · rw [List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp h))]

/-- Strong unforgeability (`SUFCMA`) implies fresh-message unforgeability (`EUFCMA`) for every
`NonceMACScheme`. -/
theorem SUFCMA.eufCma {M : NonceMACScheme} (h : M.SUFCMA) : M.EUFCMA :=
  h.of_succProbability_le fun adversary _ => M.succProbability_eufCmaGame_le_sufCmaGame adversary

private theorem mem_support_signingPairOracle (M : NonceMACScheme) (n : ℕ) (sk : List Bool)
    (prog : FunctionOracleComp Unit NonceTaggedMessage)
    (result : NonceTaggedMessage)
    (queriedTriples : List NonceTaggedMessage)
    (hmem : (result, queriedTriples) ∈ (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (M.signingPairOracle n sk)) prog).run [])).support) :
    ∀ entry ∈ queriedTriples,
      entry.tag ∈ (ProbComp.eval (M.sign sk entry.msg entry.nonce)).support := by
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hmem
  refine ProbOracleComp.runWith_invariant
    (fun q s => ProbComp.eval (M.signingPairOracle n sk q s))
    (fun s => ∀ entry ∈ s,
      entry.tag ∈ (ProbComp.eval (M.sign sk entry.msg entry.nonce)).support)
    (fun request s hs _ s' hstep entry hentry => ?_) prog [] (by simp) result queriedTriples hmem
  cases hv : ((undelimit request.2).length == M.msgLen n) &&
      ((dropDelimited request.2).length == M.nonceLen n)
  · simp only [signingPairOracle, hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff, Prod.mk.injEq] at hstep
    exact hs entry (hstep.2 ▸ hentry)
  · simp only [signingPairOracle, hv, ↓reduceIte] at hstep
    supp_cases hstep with ⟨tag, htag, rfl, rfl⟩
    exact (List.mem_cons.mp hentry).elim (· ▸ htag) (hs entry)

/-- For any `NonceMACScheme` whose valid tags on `M.msgLen n`-bit messages and `M.nonceLen n`-bit
nonces under supported secret keys agree with every tag in the support of `M.sign`, strong
triple-freshness (`!out.2.contains out.1`) in `sufCmaGame` is identical to `NonceMessage`
freshness (`!(out.2.map (·.toNonceMessage)).contains out.1.toNonceMessage`). -/
theorem eval_sufCmaGame_eq_freshPair_of_unique_tag (M : NonceMACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n →
      ∀ nonce, nonce.length = M.nonceLen n → ∀ tag tag',
      M.verify sk msg nonce tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg nonce)).support → tag' = tag)
    (adversary : NonceMACForger) (n : ℕ) :
    ProbComp.eval (M.sufCmaGame adversary n) =
      ProbComp.eval (do
        let sk ← M.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracle n sk)) (adversary n [])).run []
        let cand := out.1
        return (cand.msg.length == M.msgLen n) && (cand.nonce.length == M.nonceLen n) &&
          decide (out.2.map (·.nonce)).Nodup &&
          !(out.2.map (·.toNonceMessage)).contains cand.toNonceMessage &&
          M.verify sk cand.msg cand.nonce cand.tag) := by
  simp only [sufCmaGame, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk =>
    PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨msg, nonce⟩, tag⟩, queriedTriples⟩ hout => congrArg _ ?_
  have hinv := M.mem_support_signingPairOracle n sk (adversary n [])
    ⟨⟨msg, nonce⟩, tag⟩ queriedTriples hout
  cases hpre : ((msg.length == M.msgLen n) && (nonce.length == M.nonceLen n) &&
      decide (queriedTriples.map (·.nonce)).Nodup)
  · simp
  · cases hver : M.verify sk msg nonce tag
    · simp
    · simp only [Bool.and_eq_true, beq_iff_eq] at hpre
      have hmem_iff : (⟨⟨msg, nonce⟩, tag⟩ : NonceTaggedMessage) ∈ queriedTriples ↔
          ⟨msg, nonce⟩ ∈ queriedTriples.map (·.toNonceMessage) :=
        ⟨List.mem_map_of_mem, fun h => by
          obtain ⟨⟨_, qtag⟩, hmemEntry, ⟨⟩⟩ := List.mem_map.mp h
          exact huniq n sk hsk msg hpre.1.1 nonce hpre.1.2 tag qtag hver
            (hinv _ hmemEntry) ▸ hmemEntry⟩
      simp [List.contains_eq_mem, decide_eq_decide.mpr hmem_iff]

end NonceMACScheme

end Cslib.Crypto
