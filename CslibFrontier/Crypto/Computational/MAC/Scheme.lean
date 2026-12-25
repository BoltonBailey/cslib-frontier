/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.ForgerBridge
public import CslibFrontier.Crypto.Computational.GeneratorReindex
public import CslibFrontier.Crypto.Game.Forgery
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Handler
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Uniform symmetric message authentication codes (`MACScheme`)

Defines `MACScheme`, its adaptive and one-time strong (`SUFCMA`, `OneTimeSUFCMA`) and
fresh-message (`EUFCMA`, `OneTimeEUFCMA`) unforgeability games ([Boneh and Shoup, Attack Game 6.1 /
Definition 6.2 and Section 7.6][BonehShoup2023]), the `PK = Unit` bridge to `forgeExperiment`,
unique-tag equivalences, and schedule reindexing (`reindex`, `reindexForger`).

## Main definitions

* `Cslib.Crypto.encBitsTriple`: framed-triple encoding of `(sk, msg, tag)` verification inputs.
* `Cslib.Crypto.MACScheme`: uniform symmetric message authentication code on `msgLen n`-bit
  messages ([Boneh and Shoup, Definition 6.1][BonehShoup2023]).
* `Cslib.Crypto.MACScheme.signingPairOracleOn`, `signingPairOracle`, `oneTimeSigningPairOracle`,
  `signingOracle`, `oneTimeSigningOracle`: guarded adaptive and one-time tagging oracles.
* `Cslib.Crypto.MACScheme.sufCmaGame`, `SUFCMA`, `sufOneTimeGame`, `OneTimeSUFCMA`, `eufCmaGame`,
  `EUFCMA`, `eufOneTimeGame`, `OneTimeEUFCMA`: strong and fresh-message adaptive and one-time
  unforgeability experiments and predicates.
* `Cslib.Crypto.MACScheme.toForgeExperiment`, `reindex`, `reindexForger`: `PK = Unit` bridge to
  `forgeExperiment` and monotone schedule reindexing.

## Main results

* `Cslib.Crypto.MACScheme.isPPTOn_run_signingOracle`, `isPPTOn_sufCmaGame`, `isPPT_sufCmaGame`,
  `isPPTOn_sufOneTimeGame`, `isPPT_sufOneTimeGame`, `isPPTOn_eufCmaGame`, `isPPT_eufCmaGame`,
  `isPPTOn_eufOneTimeGame`, `isPPT_eufOneTimeGame`: strict PPT experiment certificates.
* `Cslib.Crypto.MACScheme.eufCmaGame_eq_forgeExperiment`, `eufOneTimeGame_eq_forgeExperiment`,
  `sufCmaGame_eq_forgeExperiment`, `sufOneTimeGame_eq_forgeExperiment`: exact distributional
  identification with `forgeExperiment`.
* `Cslib.Crypto.MACScheme.succProbability_eufCmaGame_le_sufCmaGame`,
  `succProbability_eufOneTimeGame_le_sufOneTimeGame`, `SUFCMA.eufCma`, `SUFCMA.oneTimeSUFCMA`,
  `OneTimeSUFCMA.oneTimeEUFCMA`, `SUFCMA.oneTimeEUFCMA`, `EUFCMA.oneTimeEUFCMA`: implications
  between strong, fresh-message, and one-time unforgeability.
* `Cslib.Crypto.MACScheme.sufCma_iff_eufCma_of_unique_tag`,
  `oneTimeSUFCMA_iff_oneTimeEUFCMA_of_unique_tag`: equivalence for unique-tag MACs.
* `Cslib.Crypto.MACScheme.SUFCMA.reindex`, `OneTimeSUFCMA.reindex`, `EUFCMA.reindex`,
  `OneTimeEUFCMA.reindex`: preservation of MAC security under schedule reindexing.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Chapter 6,
  Sections 6.1–6.2 (Definitions 6.1–6.2) and Chapter 7, Section 7.6.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open SignatureScheme (isPPTOn_run_signingOracleOn isPPTOn_run_oneTimeSigningOracleOn)
open scoped NNReal ENNReal

/-- Three bit words `(x, y, z)`; `x` and `y` are framed, `z` is not. It encodes the verification
input `(sk, msg, tag)` of a `MACScheme`, the tagging input `(sk, msg, nonce)` of a
`NonceMACScheme`, and the part `(msg, nonce, tag)` of its verification input after the key. -/
abbrev encBitsTriple : List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encBits (encProd encBits encBits)

/-- A uniform symmetric message authentication code (MAC) on `msgLen n`-bit messages at security
parameter `n` (defaulting to `msgLen = id`, i.e., `n`-bit messages), with plain polynomial-time
message-length schedule, strict polynomial-time key generation and tag generation, deterministic
polynomial-time verification, and perfect completeness on supported keys, `msgLen n`-bit messages,
and tags [Boneh and Shoup, Definition 6.1][BonehShoup2023]. -/
structure MACScheme where
  /-- Message length authenticated at unary security parameter `n` (defaults to `n`). -/
  msgLen : ℕ → ℕ := fun n => n
  /-- The message-length schedule is computable in plain polynomial time in unary. -/
  msgLen_polyTime : ComputableInPolyTime msgLen encUnary encUnary := by
    exact ComputableInPolyTime.id'
  /-- Sample a secret MAC key `sk` at unary security parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool)
  /-- Compute a MAC tag on message `msg` using the secret key `sk`. -/
  sign : List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministically verify a candidate `tag` on `msg` under secret key `sk`. -/
  verify : List Bool → List Bool → List Bool → Bool
  /-- Key generation is uniformly strict PPT in the unary security parameter. -/
  keyGen_ppt : IsPPTOn encUnary encBits keyGen
  /-- Tag generation is uniformly strict PPT in the encoded secret key and message. -/
  sign_ppt : IsPPTOn (encProd encBits encBits) encBits (fun p => sign p.1 p.2)
  /-- Verification is computable in plain polynomial time on `(sk, msg, tag)`. -/
  verify_polyTime : ComputableInPolyTime
    (fun p : List Bool × List Bool × List Bool => verify p.1 p.2.1 p.2.2)
    encBitsTriple encBool
  /-- Every tag produced by `sign` on a `msgLen n`-bit message under a supported secret key at
  security parameter `n` is accepted by `verify`. -/
  verify_sign : ∀ n sk, sk ∈ (ProbComp.eval (keyGen n)).support →
    ∀ msg, msg.length = msgLen n →
    ∀ tag, tag ∈ (ProbComp.eval (sign sk msg)).support →
    verify sk msg tag = true

namespace MACScheme

attribute [program_certificate] msgLen_polyTime keyGen_ppt sign_ppt verify_polyTime

/-- Composing `M.msgLen` with a plain polynomial-time unary parameter function is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_msgLen_comp (M : MACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    ComputableInPolyTime (fun a => M.msgLen (n a)) encIn encUnary :=
  M.msgLen_polyTime.comp hn

/-- Composing `M.keyGen` with a plain polynomial-time unary parameter function is strict PPT. -/
@[program_certificate]
theorem isPPTOn_keyGen_comp (M : MACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => M.keyGen (n a)) :=
  M.keyGen_ppt.preprocess hn

/-- Composing `M.sign` with plain polynomial-time key and message selectors is strict PPT. -/
@[program_certificate]
theorem isPPTOn_sign_comp (M : MACScheme) {γ : Type} {encIn : γ ↪ List Bool}
    {sk msg : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    IsPPTOn encIn encBits (fun a => M.sign (sk a) (msg a)) :=
  M.sign_ppt.preprocess (hsk.prod hmsg)

/-- Composing `M.verify` with plain polynomial-time key, message, and tag selectors is plain
polynomial-time. -/
@[program_certificate]
theorem computableInPolyTime_verify_comp (M : MACScheme)
    {γ : Type} {encIn : γ ↪ List Bool} {sk msg tag : γ → List Bool}
    (hsk : ComputableInPolyTime sk encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits)
    (htag : ComputableInPolyTime tag encIn encBits) :
    ComputableInPolyTime (fun a => M.verify (sk a) (msg a) (tag a)) encIn encBool := by
  polytime

/-! ### Guarded pair-logging oracle -/

/-- Guarded pair-logging MAC tagging oracle: answers `request` with `M.sign sk` and prepends
`(request.2, tag)` when `admit request.2 queriedPairs = true`, and answers `[]` without updating
`queriedPairs` otherwise. The full and one-time pair oracles are its instances
(`signingPairOracle`, `oneTimeSigningPairOracle`). -/
noncomputable def signingPairOracleOn (M : MACScheme)
    (admit : List Bool → List (List Bool × List Bool) → Bool) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun queriedPairs =>
    if admit request.2 queriedPairs then do
      let tag ← M.sign sk request.2
      return (tag, (request.2, tag) :: queriedPairs)
    else
      return ([], queriedPairs)

private theorem isPPTOn_run_signingPairOracleOn (M : MACScheme)
    {admit : ℕ → List Bool → List (List Bool × List Bool) → Bool}
    (hadmit : ComputableInPolyTime
      (fun p : ℕ × List Bool × List (List Bool × List Bool) => admit p.1 p.2.1 p.2.2)
      (encProd encUnary (encProd encBits (encList (encProd encBits encBits)))) encBool)
    {adversary : Forger} (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracleOn (admit caller.1) caller.2))
          (adversary caller.1 [])).run []) := by
  obtain ⟨c, d, hlen⟩ := M.sign_ppt.length_le
  apply hadversary.on.run_interpret_preprocess_of_cons_le (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ([] : List (List Bool × List Bool)))
    (entryBound := fun caller query =>
      2 * query.length + c * (2 * caller.2.length + 1 + query.length + 1) ^ d + 1)
    (by realize_ppt) (by realize_ppt [signingPairOracleOn]) (by realize_ppt) (by growth_poly)
  intro caller request queriedPairs result hresult
  cases hpol : admit caller.1 request.2 queriedPairs
  · simp only [signingPairOracleOn, hpol, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hresult
    exact Or.inl (congrArg Prod.snd hresult)
  · simp only [signingPairOracleOn, hpol, ↓reduceIte] at hresult
    supp_cases hresult with ⟨tag, htag, rfl⟩
    have htagLen := hlen (caller.2, request.2) tag htag
    simp only [encBits_apply, length_encProd] at htagLen
    exact Or.inr ⟨(request.2, tag), rfl, by enc_len⟩

/-! ### Full adaptive chosen-message security (`EUFCMA`) -/

/-- Stateful MAC tagging oracle at parameter `n`: it tags a `M.msgLen n`-bit requested message
under `sk` and prepends the message to the list of queried messages, and it answers a request of any
other length with the empty word, without tagging or recording it
(`SignatureScheme.signingOracleOn` on the `M.msgLen n`-bit words). -/
noncomputable def signingOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  SignatureScheme.signingOracleOn (·.length == M.msgLen n) M.sign sk request

/-- The fresh-message MAC EUF-CMA experiment: sample `sk ← M.keyGen n`, run the adaptive forger on
`(n, [])` with oracle access to `M.signingOracle n sk`, which tags `M.msgLen n`-bit messages only,
and accept when the forger outputs a valid `(msg, tag)` pair on a `M.msgLen n`-bit message `msg`
that was never queried to the tagging oracle.

Unlike [Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023], which logs `(msg, tag)`
pairs and rejects only previously returned pairs, this experiment logs queried messages and rejects
any previously queried message (`!out.2.contains msg`). The two notions differ for randomized
`sign` algorithms, and coincide for deterministic canonical MACs such as `prfMAC`. -/
noncomputable def eufCmaGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains msg &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `signingOracle` is uniformly strict PPT in the unary
security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_signingOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  (isPPTOn_run_signingOracleOn (adm := fun n m => m.length == M.msgLen n) (by realize_ppt)
    M.sign_ppt hadversary).preprocess (prepare := fun p : ℕ × _ => (p.1, [], p.2)) (by realize_ppt)

/-- Run the complete MAC EUF-CMA experiment on its unary security parameter for any oracle-PPT
forger. -/
@[program_certificate]
theorem isPPTOn_eufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.eufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingOracle hadversary
  realize_ppt [eufCmaGame]

/-- The MAC EUF-CMA experiment is uniformly strict PPT, independently of unused auxiliary input. -/
@[program_certificate]
theorem isPPT_eufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.eufCmaGame adversary n) :=
  ((M.isPPTOn_eufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Fresh-message existential unforgeability under adaptive chosen-message attack (`EUFCMA`) for a
symmetric MAC against uniform strict oracle-PPT adversaries.

Note that `eufCmaGame` enforces fresh-message unforgeability (`msg ∉ queried`), whereas
[Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023] defines the stronger fresh-pair
variant (`(msg, tag) ∉ queriedPairs`) for general (possibly randomized) signing algorithms. As in
the source, tagging queries and the forgery lie in the message space of `msgLen n`-bit words: the
tagging oracle answers a query of any other length with the empty word, without tagging or
recording it. The notion is therefore weaker than the source's, which implies it
(`SUFCMA.eufCma`). -/
def EUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.eufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Full EUF-CMA security gives negligible forgery probability for every oracle-PPT forger. -/
theorem EUFCMA.negligible {M : MACScheme} (h : M.EUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish EUF-CMA security by bounding every oracle-PPT forger's success probability. -/
theorem EUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)))) :
    M.EUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-! ### One-time adaptive chosen-message security (`OneTimeEUFCMA`) -/

/-- One-time MAC oracle at parameter `n` that answers at most the first `M.msgLen n`-bit tagging
query using `M.sign sk` and returns the empty word without tagging or recording on any other query
(`SignatureScheme.oneTimeSigningOracleOn` on the `M.msgLen n`-bit words). A query of another length
does not use up the one answer. -/
noncomputable def oneTimeSigningOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool)) ProbComp (List Bool) :=
  SignatureScheme.oneTimeSigningOracleOn (·.length == M.msgLen n) M.sign sk request

/-- The one-time MAC EUF-CMA experiment: sample `sk ← M.keyGen n`, run the adaptive forger on
`(n, [])` with oracle access to `M.oneTimeSigningOracle n sk`, which answers at most one tagging
query, on a `M.msgLen n`-bit message, and accept when the forger outputs a valid tag on a
`M.msgLen n`-bit message distinct from the queried message (if any). -/
noncomputable def eufOneTimeGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.oneTimeSigningOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains msg &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `oneTimeSigningOracle` is uniformly strict PPT in the
unary security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_oneTimeSigningOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList encBits))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.oneTimeSigningOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  (isPPTOn_run_oneTimeSigningOracleOn (adm := fun n m => m.length == M.msgLen n) (by realize_ppt)
    M.sign_ppt hadversary).preprocess (prepare := fun p : ℕ × _ => (p.1, [], p.2)) (by realize_ppt)

/-- Run the complete one-time MAC EUF-CMA experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_eufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.eufOneTimeGame adversary) := by
  have _ := M.isPPTOn_run_oneTimeSigningOracle hadversary
  realize_ppt [eufOneTimeGame]

/-- The one-time MAC EUF-CMA experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_eufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.eufOneTimeGame adversary n) :=
  ((M.isPPTOn_eufOneTimeGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Fresh-message existential unforgeability of a symmetric MAC under a one-time adaptive
chosen-message attack, against uniform strict oracle-PPT forgers. It is the one-time game of
[BonehShoup2023], Section 7.6 (p. 275), Attack Game 6.1 (pp. 218–219) with a single signing query,
with two differences. Section 7.6 defines unconditional security, negligible advantage for all
adversaries, even computationally unbounded ones; here the forgers are efficient, as for the
one-time secure MAC of Theorem 9.2 (p. 367). A forgery counts only on a message that was not
queried, where the source accepts any new message–tag pair (`OneTimeSUFCMA`). As in the source, the
tagging query and the forgery lie in the message space of `msgLen n`-bit words: the oracle answers
only the first `msgLen n`-bit query, and it answers a query of any other length with the empty word,
without tagging or recording it, so such a query does not use up the one answer. The notion is
therefore weaker than the source's, which implies it (`OneTimeSUFCMA.oneTimeEUFCMA`). -/
def OneTimeEUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.eufOneTimeGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- One-time EUF-CMA security gives negligible forgery probability for every oracle-PPT forger. -/
theorem OneTimeEUFCMA.negligible {M : MACScheme} (h : M.OneTimeEUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish one-time EUF-CMA security by bounding every oracle-PPT forger's success
probability. -/
theorem OneTimeEUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n)))) :
    M.OneTimeEUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

private theorem exists_oneTimeTagBound (M : MACScheme) :
    ∃ bound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => bound p.1 p.2) (encProd encUnary encUnary) encUnary ∧
      ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg tag,
        tag ∈ (ProbComp.eval (M.sign sk msg)).support → tag.length ≤ bound n msg.length := by
  obtain ⟨ck, dk, hlenk⟩ := M.keyGen_ppt.length_le
  obtain ⟨cs, ds, hlens⟩ := M.sign_ppt.length_le
  refine ⟨fun n L => cs * (2 * (ck * (n + 1) ^ dk) + L + 2) ^ ds, by fun_prop,
    fun n sk hsk msg tag htag => ?_⟩
  have hskLen := hlenk n sk hsk
  have htagLen := hlens (sk, msg) tag htag
  simp only [encUnary_apply, List.length_replicate, length_encProd, encBits_apply] at hskLen htagLen
  exact htagLen.trans (Nat.mul_le_mul_left cs (Nat.pow_le_pow_left (by lia) ds))

/-- Every `MACScheme` admits a plain polynomial-time bound `tagBound : ℕ → ℕ` on the length of tags
produced on `M.msgLen n`-bit messages under keys sampled from `M.keyGen n`. -/
theorem exists_tag_length_bound_of_length_eq (M : MACScheme) :
    ∃ tagBound : ℕ → ℕ,
      ComputableInPolyTime tagBound encUnary encUnary ∧
      ∀ n, ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support,
        ∀ msg, msg.length = M.msgLen n →
        ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ tagBound n := by
  obtain ⟨bound, hpoly, hb⟩ := M.exists_oneTimeTagBound
  have hlen := M.msgLen_polyTime
  refine ⟨fun n => bound n (M.msgLen n), by fun_prop,
    fun n sk hsk msg hmsg tag htag => by simpa only [hmsg] using hb n sk hsk msg tag htag⟩

/-! ### Strong adaptive chosen-message security (`SUFCMA`, Boneh–Shoup Attack Game 6.1) -/

/-- Stateful MAC tagging oracle at parameter `n` that tags a `M.msgLen n`-bit requested message
under `sk` and prepends the returned `(msg, tag)` pair to the transcript of queried message/tag
pairs ([Boneh and Shoup, Attack Game 6.1][BonehShoup2023]). It answers a request of any other
length with the empty word, without tagging or recording it, so tagging queries lie in the message
space. -/
noncomputable def signingPairOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  M.signingPairOracleOn (fun msg _ => msg.length == M.msgLen n) sk request

/-- The strong (fresh-pair) MAC SUF-CMA experiment
([Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023]): sample `sk ← M.keyGen n`,
run the adaptive forger on `(n, [])` with oracle access to `M.signingPairOracle n sk`, and accept
when the forger outputs a valid `(msg, tag)` pair on a `M.msgLen n`-bit message `msg` such that
`(msg, tag)` was never returned by the tagging oracle (`!out.2.contains out.1`). -/
noncomputable def sufCmaGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.signingPairOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains out.1 &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `signingPairOracle` is uniformly strict PPT in the unary
security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_signingPairOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.signingPairOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  M.isPPTOn_run_signingPairOracleOn (admit := fun n msg _ => msg.length == M.msgLen n)
    (by realize_ppt) hadversary

/-- Run the complete MAC SUF-CMA experiment on its unary security parameter for any oracle-PPT
forger. -/
@[program_certificate]
theorem isPPTOn_sufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.sufCmaGame adversary) := by
  have _ := M.isPPTOn_run_signingPairOracle hadversary
  realize_ppt [sufCmaGame]

/-- The MAC SUF-CMA experiment is uniformly strict PPT, independently of unused auxiliary input. -/
@[program_certificate]
theorem isPPT_sufCmaGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.sufCmaGame adversary n) :=
  ((M.isPPTOn_sufCmaGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Strong (fresh-pair) existential unforgeability under adaptive chosen-message attack (`SUFCMA`)
for a symmetric MAC against uniform strict oracle-PPT adversaries
([Boneh and Shoup, Attack Game 6.1 / Definition 6.2][BonehShoup2023]), on the message space of
`msgLen n`-bit words. Tagging queries and the forgery both lie in that space: the tagging oracle
answers a query of any other length with the empty word, without tagging or recording it. -/
def SUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufCmaGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Strong unforgeability gives negligible SUF-CMA forgery probability for every oracle-PPT
forger. -/
theorem SUFCMA.negligible {M : MACScheme} (h : M.SUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish SUF-CMA security by bounding every oracle-PPT forger's success probability. -/
theorem SUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)))) :
    M.SUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-! ### Strong one-time adaptive chosen-message security (`OneTimeSUFCMA`, Boneh–Shoup Section 7.6)
-/

/-- One-time pair-logging MAC tagging oracle at parameter `n` ([Boneh and Shoup, Section 7.6,
printed p. 275][BonehShoup2023]): answers at most the first `M.msgLen n`-bit tagging query using
`M.sign sk`, recording the returned `(msg, tag)` pair, and returns `[]` without tagging or recording
on any other query. A query of another length does not use up the one answer. -/
noncomputable def oneTimeSigningPairOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) : StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  M.signingPairOracleOn
    (fun msg queriedPairs => msg.length == M.msgLen n && queriedPairs.isEmpty) sk request

/-- The strong (fresh-pair) one-time MAC experiment
([Boneh and Shoup, Attack Game 6.1 (printed pp. 218-219) and Section 7.6 (printed
p. 275)][BonehShoup2023]): sample `sk ← M.keyGen n`, run the adaptive forger on `(n, [])` with
oracle access to `M.oneTimeSigningPairOracle n sk` (which answers at most one signing query, on
a `M.msgLen n`-bit message), and accept when the forger outputs a valid `(msg, tag)` pair on a
`M.msgLen n`-bit message `msg` distinct from the queried `(msg, tag)` pair (if any). -/
noncomputable def sufOneTimeGame (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp Bool := do
  let sk ← M.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (M.oneTimeSigningPairOracle n sk)) (adversary n [])).run []
  let (msg, tag) := out.1
  return (msg.length == M.msgLen n) && !out.2.contains out.1 &&
    M.verify sk msg tag

/-- Running an oracle-PPT forger against `oneTimeSigningPairOracle` is uniformly strict PPT in the
unary security parameter and secret key. -/
@[program_certificate]
theorem isPPTOn_run_oneTimeSigningPairOracle (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn (encProd encUnary encBits)
      (encProd (encProd encBits encBits) (encList (encProd encBits encBits)))
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (M.oneTimeSigningPairOracle caller.1 caller.2)) (adversary caller.1 [])).run []) :=
  M.isPPTOn_run_signingPairOracleOn
    (admit := fun n msg queriedPairs => msg.length == M.msgLen n && queriedPairs.isEmpty)
    (by realize_ppt) hadversary

/-- Run the complete strong one-time MAC experiment on its unary security parameter for any
oracle-PPT forger. -/
@[program_certificate]
theorem isPPTOn_sufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPTOn encUnary encBool (M.sufOneTimeGame adversary) := by
  have _ := M.isPPTOn_run_oneTimeSigningPairOracle hadversary
  realize_ppt [sufOneTimeGame]

/-- The strong one-time MAC experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_sufOneTimeGame (M : MACScheme) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsPPT encBool (fun n _ => M.sufOneTimeGame adversary n) :=
  ((M.isPPTOn_sufOneTimeGame hadversary).preprocess (by realize_ppt)).isPPT

/-- Strong (fresh-pair) existential unforgeability under one-time adaptive chosen-message attack
(`OneTimeSUFCMA`) for a symmetric MAC against uniform strict oracle-PPT adversaries: the
advantage `MAC1adv` of [BonehShoup2023], Section 7.6 (p. 275), in Attack Game 6.1 (pp. 218–219)
with a single signing query, is negligible, as for the one-time secure MAC of Theorem 9.2
(p. 367), on the message space of `msgLen n`-bit words. The tagging query and the forgery both lie
in that space: the oracle answers only the first `msgLen n`-bit query, and it answers a query of any
other length with the empty word, without tagging or recording it, so such a query does not use up
the one answer. -/
def OneTimeSUFCMA (M : MACScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufOneTimeGame adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encBits encBits))

/-- Strong one-time unforgeability gives negligible `sufOneTimeGame` forgery probability for every
oracle-PPT forger. -/
theorem OneTimeSUFCMA.negligible {M : MACScheme} (h : M.OneTimeSUFCMA)
    (adversary : Forger) (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n))) :=
  Game.Indistinguishable.negligible_succProbability h adversary hadversary

/-- Establish `OneTimeSUFCMA` security by bounding every oracle-PPT forger's success probability. -/
theorem OneTimeSUFCMA.of_negligible {M : MACScheme}
    (h : ∀ adversary, IsOraclePPT (encProd encBits encBits) adversary →
      Negligible (fun n => Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n)))) :
    M.OneTimeSUFCMA :=
  Game.Indistinguishable.of_negligible_succProbability h

/-! ### Bridge to `forgeExperiment` (`PK = Unit`) and SUF/EUF/one-time consequences -/

/-- The typed `PK = Unit` forgery experiment of `M` at security parameter `n` under signing policy
`signer` and freshness test `fresh`: sample `sk ← M.keyGen n` (with public key `()`), run
`adversary.toTyped n []` against `signer sk`, and accept when the candidate `(msg, tag)` has
`msg.length = M.msgLen n`, verifies under `sk`, and satisfies `fresh`. -/
noncomputable abbrev toForgeExperiment (M : MACScheme)
    (signer : Signer (List Bool) (List Bool) (List Bool))
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (adversary : Forger) (n : ℕ) : Experiment :=
  forgeExperiment (((), ·) <$> M.keyGen n) signer
    (fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
    fresh (fun () => adversary.toTyped n [])

private theorem eval_toForgeExperiment_eq_map (M : MACScheme) {σ : Type}
    (signer : Signer (List Bool) (List Bool) (List Bool))
    (oracle : List Bool → Unit × List Bool → StateT σ ProbComp (List Bool))
    (represent : List (List Bool × List Bool) → σ)
    (step : ∀ sk (request : Unit × List Bool) (log : List (List Bool × List Bool)),
      (ProbComp.eval (ProbOracleComp.logOracle (signer sk) request.2 log)).map
          (fun (a, log') => (a, represent log')) =
        ProbComp.eval (oracle sk request (represent log)))
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (check : List Bool → List Bool → σ → Bool)
    (hfresh : ∀ msg tag log, fresh msg tag log = check msg tag (represent log))
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.toForgeExperiment signer fresh adversary n) =
      ProbComp.eval (do
        let sk ← M.keyGen n
        let out ← (OracleComp.interpret
          (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
            (oracle sk)) (adversary n [])).run (represent [])
        let (msg, tag) := out.1
        return (msg.length == M.msgLen n) && check msg tag out.2 &&
          M.verify sk msg tag) := by
  simp only [toForgeExperiment, forgeExperiment, Forger.toTyped, pmf_norm]
  refine congrArg _ (funext fun sk => ?_)
  rw [← Forger.eval_runLogWith_rename_state (adversary n []) (fun w => w) (signer sk) (oracle sk)
    represent (step sk), PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨msg, tag⟩, log⟩ => ?_)
  simp [Function.comp_apply, hfresh msg tag log, Bool.and_right_comm]

private theorem logOracle_restrict_eq_signingPairOracle (M : MACScheme) (n : ℕ) (sk : List Bool)
    (request : Unit × List Bool) (log : List (List Bool × List Bool)) :
    (ProbComp.eval (ProbOracleComp.logOracle
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n) sk) request.2 log)).map
        (fun (a, log') => (a, List.reverse log')) =
      ProbComp.eval (M.signingPairOracle n sk request (List.reverse log)) := by
  cases hadm : request.2.length == M.msgLen n <;>
    simp [ProbOracleComp.logOracle, signingPairOracle, signingPairOracleOn, hadm, pmf_norm,
      show (default : List Bool) = [] from rfl]

private theorem logOracle_restrict_oneTime_eq_oneTimeSigningPairOracle (M : MACScheme) (n : ℕ)
    (sk : List Bool) (request : Unit × List Bool) (log : List (List Bool × List Bool)) :
    (ProbComp.eval (ProbOracleComp.logOracle
        (((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime sk) request.2 log)).map
        (fun (a, log') => (a, List.reverse log')) =
      ProbComp.eval (M.oneTimeSigningPairOracle n sk request (List.reverse log)) := by
  cases hadm : request.2.length == M.msgLen n <;> cases log <;>
    simp [ProbOracleComp.logOracle, oneTimeSigningPairOracle, signingPairOracleOn, hadm, pmf_norm,
      show (default : List Bool) = [] from rfl]

/-- At each parameter `n`, `M.sufCmaGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `(Signer.ofSign M.sign).restrict (·.length == M.msgLen n)`, which tags
`M.msgLen n`-bit messages only, and freshness `freshPair`. -/
theorem sufCmaGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufCmaGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) freshPair adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.signingPairOracle n) List.reverse
    (M.logOracle_restrict_eq_signingPairOracle n) freshPair
    (fun msg tag pairs => !pairs.contains (msg, tag))
    (fun _ _ _ => by simp [freshPair]) adversary n).symm

/-- At each parameter `n`, `M.sufOneTimeGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime`,
which answers the first `M.msgLen n`-bit query and refuses every other query, and freshness
`freshPair`. -/
theorem sufOneTimeGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufOneTimeGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime freshPair adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.oneTimeSigningPairOracle n) List.reverse
    (M.logOracle_restrict_oneTime_eq_oneTimeSigningPairOracle n) freshPair
    (fun msg tag pairs => !pairs.contains (msg, tag))
    (fun _ _ _ => by simp [freshPair]) adversary n).symm

/-- At each parameter `n`, `M.eufCmaGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `(Signer.ofSign M.sign).restrict (·.length == M.msgLen n)`, and
freshness `freshMessage`. -/
theorem eufCmaGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.eufCmaGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) freshMessage adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.signingOracle n)
    (fun log => (log.map Prod.fst).reverse)
    (fun _ request _ => by
      cases hadm : request.2.length == M.msgLen n <;>
        simp [ProbOracleComp.logOracle, signingOracle, SignatureScheme.signingOracleOn, hadm,
          pmf_norm, show (default : List Bool) = [] from rfl])
    freshMessage (fun msg _ msgs => !msgs.contains msg)
    (fun _ _ _ => by simp [freshMessage]) adversary n).symm

/-- At each parameter `n`, `M.eufOneTimeGame adversary n` has the distribution of `forgeExperiment`
with `PK = Unit`, the policy `((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime`,
and freshness `freshMessage`. -/
theorem eufOneTimeGame_eq_forgeExperiment (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.eufOneTimeGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime freshMessage
        adversary n) :=
  (M.eval_toForgeExperiment_eq_map _ (M.oneTimeSigningOracle n)
    (fun log => (log.map Prod.fst).reverse)
    (fun _ request log => by
      cases hadm : request.2.length == M.msgLen n <;> cases log <;>
        simp [ProbOracleComp.logOracle, oneTimeSigningOracle,
          SignatureScheme.oneTimeSigningOracleOn, hadm, pmf_norm,
          show (default : List Bool) = [] from rfl])
    freshMessage (fun msg _ msgs => !msgs.contains msg)
    (fun _ _ _ => by simp [freshMessage]) adversary n).symm

private theorem run_limitToOneQuery_eq_oneTimeSigningPairOracle (M : MACScheme)
    (bound : ℕ → ℕ → ℕ) (n : ℕ) (sk : List Bool)
    (hbound : ∀ msg tag, tag ∈ (ProbComp.eval (M.sign sk msg)).support →
      tag.length ≤ bound n msg.length)
    (prog : FunctionOracleComp Unit (List Bool × List Bool)) :
    ProbComp.eval (Prod.map Prod.fst id <$> ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (M.signingPairOracle n sk))
      ((OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (SignatureScheme.oneTimeFilterHandler (fun n m => m.length == M.msgLen n) bound
            (n, [])))
        prog).run false)).run [])) =
    ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
        (M.oneTimeSigningPairOracle n sk)) prog).run []) := by
  rw [ProbComp.eval_map, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  refine (congrArg (PMF.map _) (ProbOracleComp.runWith_run_interpret_map
    (SignatureScheme.oneTimeFilterHandler (fun n m => m.length == M.msgLen n) bound (n, []))
    (fun q s => ProbComp.eval (M.signingPairOracle n sk q s))
    (fun q s => ProbComp.eval (M.oneTimeSigningPairOracle n sk q s))
    (fun queriedPairs => !queriedPairs.isEmpty) id (fun ⟨⟨⟩, msg⟩ queriedPairs => by
      rw [ProbOracleComp.runWith_eq_run_interpret]
      change _ = ((OracleComp.interpret (m := StateT (List (List Bool × List Bool)) PMF) _
        (SignatureScheme.oneTimeFilterHandler (fun n m => m.length == M.msgLen n) bound (n, [])
          ((), msg) (!queriedPairs.isEmpty))).run queriedPairs).map _
      cases queriedPairs with
      | nil =>
        cases hadm : msg.length == M.msgLen n
        · simp [oneTimeSigningPairOracle, signingPairOracleOn, SignatureScheme.oneTimeFilterHandler,
            hadm, OracleComp.interpret_pure, StateT.run_pure, pmf_norm]
        · simp only [oneTimeSigningPairOracle, signingPairOracle, signingPairOracleOn, hadm,
            List.isEmpty_nil, Bool.and_self, Bool.not_true, SignatureScheme.oneTimeFilterHandler,
            Bool.false_eq_true, ↓reduceIte, Functor.map_map, OracleComp.interpret_map,
            StateT.run_map, ProbOracleComp.interpret_query, pmf_norm]
          simp only [StateT.run, pmf_norm]
          refine PMF.bind_congr_on_support _ _ _ fun tag htag => ?_
          simp [List.take_of_length_le (hbound msg tag htag)]
      | cons _ _ =>
        simp [oneTimeSigningPairOracle, signingPairOracleOn, SignatureScheme.oneTimeFilterHandler,
          OracleComp.interpret_pure, StateT.run_pure, pmf_norm])
    prog [])).trans ?_
  rw [PMF.map_comp]
  exact (congrArg (PMF.map · _) (funext fun _ => rfl : _ = id)).trans (PMF.map_id _)

private theorem eval_toForgeExperiment_limitToOneQuery (M : MACScheme)
    (bound : ℕ → ℕ → ℕ) (n : ℕ)
    (hbound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg tag,
      tag ∈ (ProbComp.eval (M.sign sk msg)).support → tag.length ≤ bound n msg.length)
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (adversary : Forger) :
    ProbComp.eval
        (M.toForgeExperiment ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) fresh
          (SignatureScheme.limitToOneQuery (fun n m => m.length == M.msgLen n) bound
            adversary) n) =
      ProbComp.eval
        (M.toForgeExperiment ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime
          fresh adversary n) := by
  simp only [toForgeExperiment, forgeExperiment, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun sk hsk => ?_
  congr 1
  refine Cslib.Probability.PMF.map_injective
      (f := fun p : (List Bool × List Bool) × List (List Bool × List Bool) => (p.1, p.2.reverse))
      (fun _ _ h => Prod.ext (Prod.mk.inj h).1 (List.reverse_injective (Prod.mk.inj h).2)) ?_
  rw [Forger.toTyped, Forger.toTyped,
    Forger.eval_runLogWith_rename_state _ (fun w => w) _ (M.signingPairOracle n sk) List.reverse
      (M.logOracle_restrict_eq_signingPairOracle n sk),
    Forger.eval_runLogWith_rename_state _ (fun w => w) _ (M.oneTimeSigningPairOracle n sk)
      List.reverse (M.logOracle_restrict_oneTime_eq_oneTimeSigningPairOracle n sk)]
  dsimp only [List.reverse_nil]
  rw [SignatureScheme.limitToOneQuery, OracleComp.interpret_map, StateT.run_map]
  exact M.run_limitToOneQuery_eq_oneTimeSigningPairOracle bound n sk (hbound sk hsk)
    (adversary n [])

private theorem oneTime_of_full_forge (M : MACScheme)
    {fullGame oneTimeGame : Forger → ℕ → ProbComp Bool}
    (fresh : List Bool → List Bool → List (List Bool × List Bool) → Bool)
    (hfull : ∀ adversary n, ProbComp.eval (fullGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)) fresh adversary n))
    (hone : ∀ adversary n, ProbComp.eval (oneTimeGame adversary n) =
      ProbComp.eval (M.toForgeExperiment
        ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime fresh adversary n))
    (h : Game.Indistinguishable (fun A n => ProbComp.eval (fullGame A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits))) :
    Game.Indistinguishable (fun A n => ProbComp.eval (oneTimeGame A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits)) := by
  obtain ⟨bound, hbound_poly, htagBound⟩ := M.exists_oneTimeTagBound
  refine h.of_succProbability_reduction
    (SignatureScheme.limitToOneQuery (fun n m => m.length == M.msgLen n) bound)
    (fun _ => SignatureScheme.isOraclePPT_limitToOneQuery (by fun_prop) hbound_poly)
    fun adversary _ n => le_of_eq <| congrArg Game.succProbability <| by
      rw [hone, hfull,
        M.eval_toForgeExperiment_limitToOneQuery bound n (htagBound n) fresh adversary]

/-- Full EUF-CMA security implies one-time EUF-CMA security for any `MACScheme`. -/
theorem EUFCMA.oneTimeEUFCMA {M : MACScheme} (h : M.EUFCMA) : M.OneTimeEUFCMA :=
  M.oneTime_of_full_forge freshMessage M.eufCmaGame_eq_forgeExperiment
    M.eufOneTimeGame_eq_forgeExperiment h

/-- Full strong unforgeability (`SUFCMA`) implies one-time strong unforgeability (`OneTimeSUFCMA`)
for any `MACScheme`. -/
theorem SUFCMA.oneTimeSUFCMA {M : MACScheme} (h : M.SUFCMA) : M.OneTimeSUFCMA :=
  M.oneTime_of_full_forge freshPair M.sufCmaGame_eq_forgeExperiment
    M.sufOneTimeGame_eq_forgeExperiment h

/-- **Quantitative EUF-CMA vs. SUF-CMA bound**: for every `MACScheme`, adaptive forger, and
security parameter `n`, the fresh-message EUF-CMA forgery probability is at most the strong
fresh-pair SUF-CMA forgery probability. -/
theorem succProbability_eufCmaGame_le_sufCmaGame (M : MACScheme)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)) := by
  rw [M.eufCmaGame_eq_forgeExperiment, M.sufCmaGame_eq_forgeExperiment]
  exact succProbability_forgeExperiment_freshMessage_le
    (keyGen := ((), ·) <$> M.keyGen n)
    (signer := (Signer.ofSign M.sign).restrict (·.length == M.msgLen n))
    (verify := fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
    (fun () => adversary.toTyped n [])

/-- **Quantitative one-time EUF-CMA vs. one-time SUF-CMA bound**: for every `MACScheme`, adaptive
forger, and security parameter `n`, the one-time fresh-message forgery probability is at most the
one-time fresh-pair forgery probability. -/
theorem succProbability_eufOneTimeGame_le_sufOneTimeGame (M : MACScheme)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n)) ≤
      Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n)) := by
  rw [M.eufOneTimeGame_eq_forgeExperiment, M.sufOneTimeGame_eq_forgeExperiment]
  exact succProbability_forgeExperiment_freshMessage_le
    (keyGen := ((), ·) <$> M.keyGen n)
    (signer := ((Signer.ofSign M.sign).restrict (·.length == M.msgLen n)).oneTime)
    (verify := fun () sk msg tag => (msg.length == M.msgLen n) && M.verify sk msg tag)
    (fun () => adversary.toTyped n [])

/-- Strong unforgeability (`SUFCMA`) implies ordinary fresh-message unforgeability (`EUFCMA`) for
every `MACScheme`. -/
theorem SUFCMA.eufCma {M : MACScheme} (h : M.SUFCMA) : M.EUFCMA :=
  h.of_succProbability_le fun adversary _ => M.succProbability_eufCmaGame_le_sufCmaGame adversary

/-- Strong one-time unforgeability (`OneTimeSUFCMA`) implies ordinary fresh-message one-time
unforgeability (`OneTimeEUFCMA`) for every `MACScheme`. -/
theorem OneTimeSUFCMA.oneTimeEUFCMA {M : MACScheme} (h : M.OneTimeSUFCMA) : M.OneTimeEUFCMA :=
  h.of_succProbability_le fun adversary _ =>
    M.succProbability_eufOneTimeGame_le_sufOneTimeGame adversary

/-- Strong unforgeability (`SUFCMA`) implies one-time unforgeability (`OneTimeEUFCMA`) for every
`MACScheme`. -/
theorem SUFCMA.oneTimeEUFCMA {M : MACScheme} (h : M.SUFCMA) : M.OneTimeEUFCMA :=
  h.eufCma.oneTimeEUFCMA

private theorem toForgeExperiment_freshPair_eq_freshMessage_of_unique_tag (M : MACScheme)
    {signer : Signer (List Bool) (List Bool) (List Bool)}
    (hsigner : ∀ sk log m program, signer sk log m = some program → program = M.sign sk m)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.toForgeExperiment signer freshPair adversary n) =
      ProbComp.eval (M.toForgeExperiment signer freshMessage adversary n) := by
  refine forgeExperiment_freshPair_eq_freshMessage_of_unique
    (fun keys hkeys msg tag hver log program hprog tag' htag' => ?_)
    (fun () => adversary.toTyped n [])
  rcases keys with ⟨⟨⟩, sk⟩
  supp_cases hkeys with ⟨sk, hsk, rfl⟩
  simp only [Bool.and_eq_true, beq_iff_eq] at hver
  exact huniq n sk hsk msg hver.1 tag tag' hver.2 (hsigner sk log msg program hprog ▸ htag')

/-- For any `MACScheme` whose valid tags on `M.msgLen n`-bit messages under supported secret keys
agree with every tag in the support of `M.sign`, the `sufCmaGame` and `eufCmaGame` distributions
are identical. -/
theorem eval_sufCmaGame_eq_eufCmaGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufCmaGame adversary n) =
      ProbComp.eval (M.eufCmaGame adversary n) := by
  rw [M.sufCmaGame_eq_forgeExperiment, M.eufCmaGame_eq_forgeExperiment]
  refine M.toForgeExperiment_freshPair_eq_freshMessage_of_unique_tag
    (fun _ _ _ _ h => by
      unfold Signer.restrict Signer.ofSign at h
      split_ifs at h
      exact (Option.some.inj h).symm) huniq adversary n

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, the SUF-CMA and EUF-CMA forgery
probabilities are equal for every forger and security parameter `n`. -/
theorem succProbability_sufCmaGame_eq_eufCmaGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.sufCmaGame adversary n)) =
      Game.succProbability (ProbComp.eval (M.eufCmaGame adversary n)) :=
  congrArg Game.succProbability (M.eval_sufCmaGame_eq_eufCmaGame_of_unique_tag huniq adversary n)

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, strong unforgeability (`SUFCMA`) is
equivalent to ordinary fresh-message unforgeability (`EUFCMA`). -/
theorem sufCma_iff_eufCma_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag) :
    M.SUFCMA ↔ M.EUFCMA :=
  ⟨SUFCMA.eufCma, fun h => h.of_succProbability_le fun adversary _ n =>
    (M.succProbability_sufCmaGame_eq_eufCmaGame_of_unique_tag huniq adversary n).le⟩

/-- For any `MACScheme` whose valid tags on `M.msgLen n`-bit messages under supported secret keys
agree with every tag in the support of `M.sign`, the `sufOneTimeGame` and `eufOneTimeGame`
distributions are identical. -/
theorem eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufOneTimeGame adversary n) =
      ProbComp.eval (M.eufOneTimeGame adversary n) := by
  rw [M.sufOneTimeGame_eq_forgeExperiment, M.eufOneTimeGame_eq_forgeExperiment]
  refine M.toForgeExperiment_freshPair_eq_freshMessage_of_unique_tag
    (fun _ _ _ _ h => by
      unfold Signer.oneTime Signer.restrict Signer.ofSign at h
      split_ifs at h
      exact (Option.some.inj h).symm) huniq adversary n

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, the `sufOneTimeGame` and
`eufOneTimeGame` forgery probabilities are equal for every forger and security parameter `n`. -/
theorem succProbability_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag)
    (adversary : Forger) (n : ℕ) :
    Game.succProbability (ProbComp.eval (M.sufOneTimeGame adversary n)) =
      Game.succProbability (ProbComp.eval (M.eufOneTimeGame adversary n)) :=
  congrArg Game.succProbability
    (M.eval_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag huniq adversary n)

/-- For a `MACScheme` with unique valid tags per `(sk, msg)`, strong one-time unforgeability
(`OneTimeSUFCMA`) is equivalent to ordinary fresh-message one-time unforgeability
(`OneTimeEUFCMA`). -/
theorem oneTimeSUFCMA_iff_oneTimeEUFCMA_of_unique_tag (M : MACScheme)
    (huniq : ∀ n sk, sk ∈ (ProbComp.eval (M.keyGen n)).support →
      ∀ msg, msg.length = M.msgLen n → ∀ tag tag',
      M.verify sk msg tag = true →
      tag' ∈ (ProbComp.eval (M.sign sk msg)).support → tag' = tag) :
    M.OneTimeSUFCMA ↔ M.OneTimeEUFCMA :=
  ⟨OneTimeSUFCMA.oneTimeEUFCMA, fun h => h.of_succProbability_le fun adversary _ n =>
    (M.succProbability_sufOneTimeGame_eq_eufOneTimeGame_of_unique_tag huniq adversary n).le⟩

/-! ### Schedule reindexing of a `MACScheme` (`reindex`, `reindexForger`) -/

/-- Reindex a `MACScheme` along a polynomial-time parameter schedule `ℓ : ℕ → ℕ`: at security
parameter `n`, `M.reindex ℓ hℓ` samples keys via `M.keyGen (ℓ n)` and authenticates messages of
length `M.msgLen (ℓ n)`. -/
noncomputable def reindex (M : MACScheme) (ℓ : ℕ → ℕ)
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) : MACScheme where
  msgLen n := M.msgLen (ℓ n)
  msgLen_polyTime := M.computableInPolyTime_msgLen_comp hℓ
  keyGen n := M.keyGen (ℓ n)
  sign := M.sign
  verify := M.verify
  keyGen_ppt := M.isPPTOn_keyGen_comp hℓ
  sign_ppt := M.sign_ppt
  verify_polyTime := M.verify_polyTime
  verify_sign := fun n sk hsk msg hmsg tag htag =>
    M.verify_sign (ℓ n) sk hsk msg hmsg tag htag

/-- Wrap a forger `adversary` against `M.reindex ℓ hℓ` into a forger against `M`: given unary
parameter `m` and auxiliary input `aux`, recover `n := GeneratorReindex.parameter ℓ m`; if
`ℓ n == m`, run `adversary n aux`, and otherwise return `([], [])` without querying the oracle. -/
def reindexForger (ℓ : ℕ → ℕ) (adversary : Forger) : Forger :=
  fun m aux =>
    let n := GeneratorReindex.parameter ℓ m
    if ℓ n == m then
      adversary n aux
    else
      pure ([], [])

/-- At any parameter `m = ℓ n` of a strictly monotone schedule `ℓ`, `reindexForger ℓ adversary`
executes `adversary n`. -/
@[simp]
theorem reindexForger_apply_of_strictMono {ℓ : ℕ → ℕ} (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) (aux : List Bool) :
    reindexForger ℓ adversary (ℓ n) aux = adversary n aux := by
  simp [reindexForger, GeneratorReindex.parameter_apply_of_strictMono hmono]

/-- `reindexForger ℓ adversary` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_reindexForger {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) {adversary : Forger}
    (hadversary : IsOraclePPT (encProd encBits encBits) adversary) :
    IsOraclePPT (encProd encBits encBits) (reindexForger ℓ adversary) := by
  realize_ppt [reindexForger]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).sufCmaGame adversary n` is identical to
`M.sufCmaGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem sufCmaGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).sufCmaGame adversary n =
      M.sufCmaGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold sufCmaGame signingPairOracle signingPairOracleOn reindex
  rw [reindexForger_apply_of_strictMono hmono]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).sufOneTimeGame adversary n` is identical
to `M.sufOneTimeGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem sufOneTimeGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).sufOneTimeGame adversary n =
      M.sufOneTimeGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold sufOneTimeGame oneTimeSigningPairOracle signingPairOracleOn reindex
  rw [reindexForger_apply_of_strictMono hmono]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).eufCmaGame adversary n` is identical to
`M.eufCmaGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem eufCmaGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).eufCmaGame adversary n =
      M.eufCmaGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold eufCmaGame signingOracle reindex
  rw [reindexForger_apply_of_strictMono hmono]

/-- For a strictly monotone schedule `ℓ`, `(M.reindex ℓ hℓ).eufOneTimeGame adversary n` is
identical to `M.eufOneTimeGame (reindexForger ℓ adversary) (ℓ n)`. -/
@[simp]
theorem eufOneTimeGame_reindex (M : MACScheme) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (adversary : Forger) (n : ℕ) :
    (M.reindex ℓ hℓ).eufOneTimeGame adversary n =
      M.eufOneTimeGame (reindexForger ℓ adversary) (ℓ n) := by
  unfold eufOneTimeGame oneTimeSigningOracle reindex
  rw [reindexForger_apply_of_strictMono hmono]

private theorem indistinguishable_reindex {G G' : Forger → ℕ → ProbComp Bool}
    {ℓ : ℕ → ℕ} (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ)
    (hgame : ∀ adversary n, G' adversary n = G (reindexForger ℓ adversary) (ℓ n))
    (h : Game.Indistinguishable (fun A n => ProbComp.eval (G A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits))) :
    Game.Indistinguishable (fun A n => ProbComp.eval (G' A n))
      (fun _ _ => PMF.pure false) (IsOraclePPT (encProd encBits encBits)) := by
  apply Game.Indistinguishable.of_negligible_succProbability
  intro adversary hadversary
  refine ((h.negligible_succProbability (reindexForger ℓ adversary)
    (isOraclePPT_reindexForger hℓ hadversary)).comp_polynomiallyLowerBounded
      (.mono_of_le .id hmono.id_le)).congr fun n => ?_
  rw [hgame adversary n]

/-- Strong unforgeability (`SUFCMA`) is preserved under reindexing along any strictly monotone
plain polynomial-time schedule `ℓ`. -/
theorem SUFCMA.reindex {M : MACScheme} (h : M.SUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).SUFCMA :=
  indistinguishable_reindex hℓ hmono (M.sufCmaGame_reindex hℓ hmono) h

/-- Strong one-time unforgeability (`OneTimeSUFCMA`) is preserved under reindexing along any
strictly monotone plain polynomial-time schedule `ℓ`. -/
theorem OneTimeSUFCMA.reindex {M : MACScheme} (h : M.OneTimeSUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).OneTimeSUFCMA :=
  indistinguishable_reindex hℓ hmono (M.sufOneTimeGame_reindex hℓ hmono) h

/-- Ordinary fresh-message unforgeability (`EUFCMA`) is preserved under reindexing along any
strictly monotone plain polynomial-time schedule `ℓ`. -/
theorem EUFCMA.reindex {M : MACScheme} (h : M.EUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).EUFCMA :=
  indistinguishable_reindex hℓ hmono (M.eufCmaGame_reindex hℓ hmono) h

/-- One-time unforgeability (`OneTimeEUFCMA`) is preserved under reindexing along any strictly
monotone plain polynomial-time schedule `ℓ`. -/
theorem OneTimeEUFCMA.reindex {M : MACScheme} (h : M.OneTimeEUFCMA) {ℓ : ℕ → ℕ}
    (hℓ : ComputableInPolyTime ℓ encUnary encUnary) (hmono : StrictMono ℓ) :
    (M.reindex ℓ hℓ).OneTimeEUFCMA :=
  indistinguishable_reindex hℓ hmono (M.eufOneTimeGame_reindex hℓ hmono) h

end MACScheme

end Cslib.Crypto
