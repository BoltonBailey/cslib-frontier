/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Ciphertext integrity (`INT-CTXT`) and Boneh–Shoup nonce-based AEAD

This module defines ciphertext integrity for deterministic nonce-based ciphers with associated data
(`NonceCipher`), in two canonical forms:

1. **Single-forgery ciphertext integrity (`IntCtxtState`, `intCtxtOracle`, `intCtxtWins`,
   `intCtxtExperiment`, `ciGame`, `CiphertextIntegrity`, [BonehShoup2023], Section 9.5, Attack
   Game 9.3 and Definition 9.8, printed p. 379):** the adversary queries only the encryption oracle
   (totalized without `[Inhabited C]`: returning `none` models aborting with no forgery attempt)
   and outputs `Option (Forgery C D N)`. At the word level (`ciGame`, `CiphertextIntegrity`),
   queries are adapted via `encQueryCodec` and outputs are certified against
   `encSilentOption (encForgery encBits encBits encBits)`, winning iff `ok`, `validNonce f.nonce`,
   `f ∉ log`, and `(E.decrypt k f.ct f.ad f.nonce).isSome`.
2. **Multi-verification-query ciphertext integrity (`VerifyIntCtxtState`, `verifyIntCtxtOracle`,
   `verifyIntCtxtExperiment`, `verifyIntCtxtGame`, `INTCTXT`):** the adversary has adaptive access
   to both an encryption channel (`EncQuery ↦ Option C`, enforcing `validMsg`, `validNonce`, and
   pairwise distinct nonces) and a verification channel (`DecQuery ↦ Bool`, accepting a fresh
   valid-nonce triple `(c, d, N)` not previously returned by the encryption oracle when
   `E.decrypt k c d N` returns `some _`). Any out-of-domain or repeated-nonce encryption query sets
   `ok := false` and returns `none`; verification queries on replayed triples, invalid nonces, or
   once `ok = false` return `false` without latching `forged`. The experiment outputs
   `ok && forged`.

Together with `NonceCipher.INDCPAAD`, single-forgery `CiphertextIntegrity` gives Boneh–Shoup's
nonce-based AEAD notion (`NonceCipher.AEAD`, [BonehShoup2023], Section 9.5, Definition 9.9,
printed p. 379). The explicit uniform strict oracle-PPT reduction `ciToIntCtxtAdversary` proves
that multi-query `INTCTXT` implies single-forgery `CiphertextIntegrity` with exact winning
probability equality (`succProbability_ciGame_eq_verifyIntCtxtGame`,
`INTCTXT.ciphertextIntegrity`).

## Main definitions

* `Cslib.Crypto.NonceCipher.IntCtxtState`, `Cslib.Crypto.NonceCipher.intCtxtOracle`,
  `Cslib.Crypto.NonceCipher.intCtxtWins`, `Cslib.Crypto.NonceCipher.intCtxtExperiment`,
  `Cslib.Crypto.NonceCipher.ciGame`, `Cslib.Crypto.NonceCipher.CiphertextIntegrity`,
  `Cslib.Crypto.NonceCipher.AEAD`: Boneh–Shoup Attack Game 9.3 and Definitions 9.8–9.9.
* `Cslib.Crypto.NonceCipher.VerifyIntCtxtState`, `Cslib.Crypto.NonceCipher.verifyIntCtxtOracle`,
  `Cslib.Crypto.NonceCipher.verifyIntCtxtExperiment`,
  `Cslib.Crypto.NonceCipher.verifyIntCtxtGame`, `Cslib.Crypto.NonceCipher.INTCTXT`:
  multi-verification-query nonce-based ciphertext integrity.
* `Cslib.Crypto.NonceCipher.ciToIntCtxtHandler`, `Cslib.Crypto.NonceCipher.ciToIntCtxtAdversary`:
  explicit reduction from single-forgery `CiphertextIntegrity` to multi-query `INTCTXT`.

## Main results

* `Cslib.Crypto.NonceCipher.eval_intCtxtExperiment`,
  `Cslib.Crypto.NonceCipher.eval_verifyIntCtxtExperiment`: `ProbOracleComp.runWith`
  output-distribution equations.
* `Cslib.Crypto.NonceCipher.isOraclePPT_ciToIntCtxtAdversary`: strict oracle-PPT certificate for
  `ciToIntCtxtAdversary`.
* `Cslib.Crypto.NonceCipher.eval_verifyIntCtxtGame_ciToIntCtxtAdversary`,
  `Cslib.Crypto.NonceCipher.succProbability_ciGame_eq_verifyIntCtxtGame`,
  `Cslib.Crypto.NonceCipher.INTCTXT.ciphertextIntegrity`: multi-query `INTCTXT` implies
  single-forgery `CiphertextIntegrity`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 6.2 (Attack Game 6.2, printed p. 221, verification-query integrity analogue) and
  Section 9.5 (Attack Game 9.3 and Definitions 9.7–9.9, printed pp. 378–379).
-/

public section

namespace Cslib.Crypto.NonceCipher

open Probability Turing.MultiTapeTM
open scoped NNReal

section Typed

variable {K M D C N : Type}

/-! ### Single-forgery Boneh–Shoup Attack Game 9.3 (`intCtxtExperiment`) -/

/-- Challenger state for `NonceCipher.intCtxtExperiment`. -/
structure IntCtxtState (C D N : Type) where
  /-- `true` while every encryption query so far was admissible and used a fresh nonce. -/
  ok : Bool
  /-- Nonces already used in admitted encryption queries. -/
  seen : List N
  /-- Transcript of admitted `(ct, ad, nonce)` encryption replies. -/
  log : List (Forgery C D N)
  deriving DecidableEq

/-- Stateful encryption oracle for nonce-based ciphertext integrity ([BonehShoup2023], Section 9.5,
Attack Game 9.3, printed p. 379). Admits `q` when `st.ok`, `validMsg q.msg`, `validNonce q.nonce`,
and `q.nonce ∉ st.seen`; otherwise latches `ok := false` and returns `none` without invoking
`E.encrypt`. -/
@[expose] def intCtxtOracle [DecidableEq N] (E : NonceCipher K M D C N)
    (validMsg : M → Bool) (validNonce : N → Bool) (k : K) (q : EncQuery M D N) :
    StateT (IntCtxtState C D N) ProbComp (Option C)
  | st =>
    if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seen) then
      let c := E.encrypt k q.msg q.ad q.nonce
      pure (some c, ⟨true, q.nonce :: st.seen, ⟨c, q.ad, q.nonce⟩ :: st.log⟩)
    else
      pure (none, ⟨false, st.seen, st.log⟩)

/-- Predicate checking whether a candidate forgery `opt` wins nonce-based INT-CTXT under key `k`
and final challenger state `st`. -/
@[expose] def intCtxtWins [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K)
    (opt : Option (Forgery C D N)) (st : IntCtxtState C D N) : Bool :=
  match opt with
  | none => false
  | some f =>
    st.ok && validNonce f.nonce && decide (f ∉ st.log) && (E.decrypt k f.ct f.ad f.nonce).isSome

/-- Aborting without a candidate forgery (`none`) never wins INT-CTXT. -/
@[simp, scoped grind =]
theorem intCtxtWins_none [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K) (st : IntCtxtState C D N) :
    E.intCtxtWins validNonce k none st = false := rfl

/-- Evaluating `intCtxtWins` on a concrete candidate forgery `some f`. -/
@[simp, scoped grind =]
theorem intCtxtWins_some [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validNonce : N → Bool) (k : K) (f : Forgery C D N)
    (st : IntCtxtState C D N) :
    E.intCtxtWins validNonce k (some f) st =
      (st.ok && validNonce f.nonce && decide (f ∉ st.log) &&
        (E.decrypt k f.ct f.ad f.nonce).isSome) := rfl

/-- Nonce-based ciphertext-integrity (`INT-CTXT`) experiment ([BonehShoup2023], Section 9.5,
Attack Game 9.3, printed p. 379). Samples `k ← sampleKey`, runs `adversary` against
`E.intCtxtOracle`, and accepts iff `adversary` outputs `some f` with `ok = true`,
`validNonce f.nonce = true`, `f ∉ log`, and `(E.decrypt k f.ct f.ad f.nonce).isSome`. Returning
`none` models aborting with no forgery attempt and requires no `[Inhabited C]`. -/
@[expose] def intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ProbComp Bool := do
  let k ← sampleKey
  let (out, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.intCtxtOracle validMsg validNonce k))
      adversary).run ⟨true, [], []⟩
  return E.intCtxtWins validNonce k out st

/-- Output distribution of `NonceCipher.intCtxtExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_intCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (fun _ : EncQuery M D N => Option C) (Option (Forgery C D N))) :
    ProbComp.eval (E.intCtxtExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.intCtxtOracle validMsg validNonce k q st))
          adversary ⟨true, [], []⟩).map fun (out, st) => E.intCtxtWins validNonce k out st := by
  simp only [intCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

/-! ### Multi-verification-query `INT-CTXT` -/

/-- State of the two-channel multi-verification-query `INT-CTXT` challenger: `ok` tracks
nonce-respecting and domain admissibility of encryption queries, `forged` latches whether a fresh
valid-nonce verification query succeeded while `ok = true`, `seenNonces` records used encryption
nonces, and `log` records all returned `(ct, ad, nonce)` triples. -/
structure VerifyIntCtxtState (C D N : Type) where
  /-- Whether all encryption queries so far satisfied domain and unique-nonce rules. -/
  ok : Bool
  /-- Whether a fresh valid-nonce verification query has succeeded while `ok = true`. -/
  forged : Bool
  /-- Nonces already used in encryption queries. -/
  seenNonces : List N
  /-- `(ct, ad, nonce)` triples returned by earlier encryption queries. -/
  log : List (DecQuery C D N)

/-- Stateful two-channel oracle for `NonceCipher.verifyIntCtxtExperiment`:
* `Sum.inl q` (encryption): if `st.ok`, `validMsg q.msg`, `validNonce q.nonce`, and
  `q.nonce ∉ st.seenNonces`, encrypt `ct := E.encrypt k q.msg q.ad q.nonce`, log
  `⟨ct, q.ad, q.nonce⟩`, and return `some ct`; otherwise set `ok := false` and return `none`.
* `Sum.inr q` (verification): if `st.ok`, `validNonce q.nonce`, and `q ∉ st.log`, compute
  `accepted := (E.decrypt k q.ct q.ad q.nonce).isSome`, latch `forged := st.forged || accepted`,
  and return `accepted`; otherwise return `false` without altering `st`. -/
@[expose]
def verifyIntCtxtOracle [DecidableEq C] [DecidableEq D] [DecidableEq N]
    (E : NonceCipher K M D C N) (validMsg : M → Bool) (validNonce : N → Bool) (k : K)
    (query : EncQuery M D N ⊕ DecQuery C D N) :
    StateT (VerifyIntCtxtState C D N) ProbComp
      (Sum.elim (fun _ => Option C) (fun _ => Bool) query) :=
  fun st =>
    match query with
    | Sum.inl q =>
      if st.ok && validMsg q.msg && validNonce q.nonce && decide (q.nonce ∉ st.seenNonces) then
        let ct := E.encrypt k q.msg q.ad q.nonce
        pure (some ct,
          ⟨true, st.forged, q.nonce :: st.seenNonces, ⟨ct, q.ad, q.nonce⟩ :: st.log⟩)
      else
        pure (none, ⟨false, st.forged, st.seenNonces, st.log⟩)
    | Sum.inr q =>
      if st.ok && validNonce q.nonce && decide (q ∉ st.log) then
        let accepted := (E.decrypt k q.ct q.ad q.nonce).isSome
        pure (accepted, ⟨true, st.forged || accepted, st.seenNonces, st.log⟩)
      else
        pure (false, st)

/-- Typed multi-verification-query `INT-CTXT` experiment: sample `k ← sampleKey`, run `adversary`
from `⟨true, false, [], []⟩` against `E.verifyIntCtxtOracle validMsg validNonce k`, and output
`st.ok && st.forged`. -/
@[expose]
noncomputable def verifyIntCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    {α : Type} (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (Sum.elim (fun _ : EncQuery M D N => Option C)
      (fun _ : DecQuery C D N => Bool)) α) : ProbComp Bool := do
  let k ← sampleKey
  let (_, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (E.verifyIntCtxtOracle validMsg validNonce k))
      adversary).run ⟨true, false, [], []⟩
  return (st.ok && st.forged)

/-- Output distribution of `NonceCipher.verifyIntCtxtExperiment` via `ProbOracleComp.runWith`. -/
theorem eval_verifyIntCtxtExperiment [DecidableEq C] [DecidableEq D] [DecidableEq N]
    {α : Type} (E : NonceCipher K M D C N) (sampleKey : ProbComp K)
    (validMsg : M → Bool) (validNonce : N → Bool)
    (adversary : ProbOracleComp (Sum.elim (fun _ : EncQuery M D N => Option C)
      (fun _ : DecQuery C D N => Bool)) α) :
    ProbComp.eval (E.verifyIntCtxtExperiment sampleKey validMsg validNonce adversary) =
      (ProbComp.eval sampleKey).bind fun k =>
        (ProbOracleComp.runWith
          (fun q st => ProbComp.eval (E.verifyIntCtxtOracle validMsg validNonce k q st))
          adversary ⟨true, false, [], []⟩).map fun (_, st) => st.ok && st.forged := by
  simp only [verifyIntCtxtExperiment, ProbComp.eval_bind, ProbComp.eval_pure]
  refine congrArg (PMF.bind (ProbComp.eval sampleKey)) (funext fun k => ?_)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, PMF.map]
  rfl

end Typed

/-! ### Word-level games and asymptotic security predicates -/

/-- Word-level multi-verification-query `INT-CTXT` game, adapting a two-channel adversary via
`intCtxtTwoChannelCodec`. -/
@[expose]
noncomputable def verifyIntCtxtGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Bool Bool) : ProbComp Bool :=
  E.verifyIntCtxtExperiment sampleKey validMsg validNonce (intCtxtTwoChannelCodec.adapt adversary)

/-- Asymptotic multi-verification-query ciphertext integrity (`INT-CTXT`) for a family of
word-level nonce-based ciphers with associated data: every uniform strict `IsOraclePPT encBool`
two-channel adversary has negligible probability of forging a fresh valid-nonce ciphertext. This
multi-verification-query word-level totalization (adapted via `intCtxtTwoChannelCodec`) is novel to
this library; it extends single-forgery `CiphertextIntegrity` ([BonehShoup2023], Section 9.5,
Attack Game 9.3 and Definition 9.8, printed p. 379) with adaptive verification queries as in
Section 6.2 (Attack Game 6.2, printed p. 221) and implies `CiphertextIntegrity`
(`INTCTXT.ciphertextIntegrity`). -/
@[expose]
def INTCTXT (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).verifyIntCtxtGame (sampleKey n) (validMsg n) (validNonce n)
      (A n [])))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encBool)

/-- `INTCTXT` yields negligible forging probability in `verifyIntCtxtGame`. -/
theorem INTCTXT.negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : INTCTXT E sampleKey validMsg validNonce)
    (A : ℕ → List Bool → FunctionOracleComp Bool Bool) (hA : IsOraclePPT encBool A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).verifyIntCtxtGame (sampleKey n) (validMsg n) (validNonce n) (A n [])))) := by
  simpa only [Game.advantage_pure_false] using h A hA

/-- Establish `INTCTXT` from negligible forging probability for every oracle-PPT adversary. -/
theorem INTCTXT.of_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : ℕ → List Bool → FunctionOracleComp Bool Bool, IsOraclePPT encBool A →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        ((E n).verifyIntCtxtGame (sampleKey n) (validMsg n) (validNonce n) (A n []))))) :
    INTCTXT E sampleKey validMsg validNonce := by
  intro A hA
  simpa only [Game.advantage_pure_false] using h A hA

/-- Word-level single-forgery ciphertext-integrity game ([BonehShoup2023], Section 9.5, Attack
Game 9.3, printed p. 379), adapting an encryption-channel forger via `encQueryCodec`. -/
@[expose]
noncomputable def ciGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (adversary : FunctionOracleComp Unit
      (Option (Forgery (List Bool) (List Bool) (List Bool)))) :
    ProbComp Bool :=
  E.intCtxtExperiment sampleKey validMsg validNonce (encQueryCodec.adapt adversary)

/-- Asymptotic single-forgery ciphertext integrity for a family of word-level nonce-based ciphers
with associated data ([BonehShoup2023], Section 9.5, Attack Game 9.3 and Definition 9.8, printed
p. 379): every uniform strict `IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))`
forger has negligible winning probability in `ciGame`. Fixing both `encQueryCodec` and `encForgery`
avoids free codec/decoder parameters and guarantees full coverage of all valid bit-string
forgeries. -/
@[expose]
def CiphertextIntegrity
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n) (A n [])))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)))

/-- `CiphertextIntegrity` yields negligible winning probability in `ciGame`. -/
theorem CiphertextIntegrity.negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : CiphertextIntegrity E sampleKey validMsg validNonce)
    (A : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))))
    (hA : IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) A) :
    Negligible (fun n => Game.succProbability (ProbComp.eval
      ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n) (A n [])))) := by
  simpa only [Game.advantage_pure_false] using h A hA

/-- Establish `CiphertextIntegrity` from negligible winning probability for every oracle-PPT
forger. -/
theorem CiphertextIntegrity.of_negligible
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    (h : ∀ A : ℕ → List Bool →
        FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))),
      IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) A →
      Negligible (fun n => Game.succProbability (ProbComp.eval
        ((E n).ciGame (sampleKey n) (validMsg n) (validNonce n) (A n []))))) :
    CiphertextIntegrity E sampleKey validMsg validNonce := by
  intro A hA
  simpa only [Game.advantage_pure_false] using h A hA

/-- Nonce-based authenticated encryption with associated data ([BonehShoup2023], Section 9.5,
Definition 9.9, printed p. 379): the cipher satisfies both `INDCPAAD` (Definition 9.7) and
`CiphertextIntegrity` (Definition 9.8). -/
@[expose]
def AEAD (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (valid : ℕ → List Bool → List Bool → Bool)
    (validMsg validNonce : ℕ → List Bool → Bool) : Prop :=
  INDCPAAD E sampleKey valid validNonce ∧ CiphertextIntegrity E sampleKey validMsg validNonce

/-! ### Multi-query `INTCTXT` implies single-forgery `CiphertextIntegrity` -/

/-- Stateless handler forwarding decodable `EncQuery` requests to channel `false` of an
`INT-CTXT` oracle, truncating replies to `ctBound q.msg.length + 1`. -/
@[expose]
noncomputable def ciToIntCtxtHandler (ctBound : ℕ → ℕ) (request : Unit × List Bool) :
    StateT Unit (FunctionOracleComp Bool) (List Bool) :=
  fun _ =>
    match decodeEncQuery request.2 with
    | none => pure ([], ())
    | some q =>
      (fun ct => (ct, ())) <$>
        (List.take (ctBound q.msg.length + 1) <$> ProbOracleComp.query (false, request.2))

/-- Reduction from single-forgery `ciGame` to multi-query `verifyIntCtxtGame`: run `adversary n []`
against `ciToIntCtxtHandler (ctBound n)`, then submit its output candidate forgery (when `some`)
to the verification channel `true`. -/
@[expose]
noncomputable def ciToIntCtxtAdversary (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool)))) :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (ciToIntCtxtHandler (ctBound n)))
      (adversary n [])).run ()
    match out.1 with
    | none => return false
    | some cand =>
      let _ ← List.take 1 <$>
        ProbOracleComp.query (true, encForgery encBits encBits encBits cand)
      return false

private theorem ciToIntCtxtHandler_eq_ite (ctBound : ℕ → ℕ) (request : Unit × List Bool)
    (u : Unit) :
    ciToIntCtxtHandler ctBound request u =
      let msg := undelimit request.2
      let rest := dropDelimited request.2
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit msg ++ delimit ad ++ nonce == request.2 then
        (fun ct => (ct, ())) <$>
          (List.take (ctBound msg.length + 1) <$> ProbOracleComp.query (false, request.2))
      else
        pure ([], ()) := by
  unfold ciToIntCtxtHandler
  rw [decodeEncQuery_eq_ite]
  dsimp only
  split_ifs <;> rfl

/-- `ciToIntCtxtAdversary` preserves uniform strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_ciToIntCtxtAdversary {ctBound : ℕ → ℕ → ℕ}
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool)))}
    (hadversary : IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) adversary) :
    IsOraclePPT encBool (ciToIntCtxtAdversary ctBound adversary) := by
  have hhandler : IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) (encFinEnum Unit) (encFinEnum Unit))
      (encProd encBits (encFinEnum Unit))
      (fun ((caller, req, st) : (ℕ × List Bool) × (Unit × List Bool) × Unit) =>
        ciToIntCtxtHandler (ctBound caller.1) req st) := by
    simp_rw [ciToIntCtxtHandler_eq_ite]
    realize_ppt [encHandlerCall]
  have _ := hadversary.run_interpret_preprocess_open_of_finite
    (input := encProd encUnary encBits) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encFinEnum Unit)
    (handler := fun caller : ℕ × List Bool => ciToIntCtxtHandler (ctBound caller.1))
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => ()) (by realize_ppt) hhandler (.const ())
  realize_ppt [ciToIntCtxtAdversary]

/-- Running `ciToIntCtxtAdversary` in `verifyIntCtxtGame` has the exact same output distribution as
running `adversary` in `ciGame`, whenever `ctBound n` bounds ciphertext lengths on supported keys
and valid queries. -/
theorem eval_verifyIntCtxtGame_ciToIntCtxtAdversary
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))))
    (n : ℕ) (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n)) :
    ProbComp.eval (E.verifyIntCtxtGame sampleKey validMsg validNonce
        (ciToIntCtxtAdversary ctBound adversary n [])) =
      ProbComp.eval (E.ciGame sampleKey validMsg validNonce (adversary n [])) := by
  simp only [verifyIntCtxtGame, ciGame, eval_verifyIntCtxtExperiment, eval_intCtxtExperiment,
    ciToIntCtxtAdversary]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [intCtxtTwoChannelCodec.runWith_adapt, encQueryCodec.runWith_adapt]
  let oOuter : Bool × List Bool →
      StateT (VerifyIntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    intCtxtTwoChannelCodec.functionOracle (fun q st =>
      ProbComp.eval (E.verifyIntCtxtOracle validMsg validNonce k q st))
  let oTarget : Unit × List Bool →
      StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
    encQueryCodec.functionOracle (fun q st =>
      ProbComp.eval (E.intCtxtOracle validMsg validNonce k q st))
  let embed : IntCtxtState (List Bool) (List Bool) (List Bool) →
      Unit × VerifyIntCtxtState (List Bool) (List Bool) (List Bool) :=
    fun st => ((), ⟨st.ok, false, st.seen, st.log⟩)
  have hstep : ∀ req (st : IntCtxtState (List Bool) (List Bool) (List Bool)),
      (oTarget req st).map (fun (a, st') => (a, embed st')) =
        (ProbOracleComp.runWith oOuter
          ((ciToIntCtxtHandler (ctBound n) req).run (embed st).1) (embed st).2).map
            fun ((a, s'), e') => (a, s', e') := by
    intro req st
    dsimp only [ciToIntCtxtHandler, StateT.run, embed]
    cases hdec : decodeEncQuery req.2 with
    | none =>
      have hq : encQueryCodec.decodeQuery req = none := hdec
      dsimp only [oTarget]
      rw [encQueryCodec.functionOracle_stateT_of_none _ hq]
      simp only [runWith_norm, pmf_norm]
    | some q =>
      have hqOut : intCtxtTwoChannelCodec.decodeQuery (false, req.2) = some (Sum.inl q) := by
        simp [intCtxtTwoChannelCodec, hdec]
      have hqTar : encQueryCodec.decodeQuery req = some q := hdec
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      dsimp only [oOuter, oTarget]
      rw [intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hqOut,
        encQueryCodec.functionOracle_stateT_of_some _ hqTar]
      dsimp only [verifyIntCtxtOracle, intCtxtOracle]
      split_ifs with hcond
      · simp only [pmf_norm, Prod.map, id_eq, intCtxtTwoChannelCodec_encodeReply_inl,
          encQueryCodec_encodeReply]
        simp only [Bool.and_eq_true] at hcond
        rw [take_encSilentOption_some_of_le (hct k hk q.msg q.ad q.nonce hcond.1.1.2 hcond.1.2)]
      · simp only [pmf_norm, Prod.map, id_eq, intCtxtTwoChannelCodec_encodeReply_inl,
          encQueryCodec_encodeReply, encSilentOption_none, List.take_nil]
  have hsim := (ProbOracleComp.runWith_run_interpret (ciToIntCtxtHandler (ctBound n)) oOuter
      (adversary n []) () ⟨true, false, [], []⟩).trans
    (congrArg (PMF.map fun ⟨a, b, c⟩ => ((a, b), c))
      (ProbOracleComp.runWith_map_state oTarget _ embed hstep (adversary n []) ⟨true, [], []⟩).symm)
  dsimp only [oOuter, oTarget] at hsim
  simp only [ProbOracleComp.runWith_bind, hsim, pmf_norm, embed]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨opt, st⟩ _ => ?_
  cases opt with
  | none =>
    simp only [runWith_norm, pmf_norm, intCtxtWins_none, Bool.and_false]
  | some cand =>
    have hqDec : intCtxtTwoChannelCodec.decodeQuery
        (true, encForgery encBits encBits encBits cand) = some (Sum.inr cand) := by
      simp [intCtxtTwoChannelCodec]
    simp only [runWith_norm, pmf_norm]
    rw [intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hqDec]
    simp only [verifyIntCtxtOracle, intCtxtWins_some, pmf_norm]
    cases st.ok <;> cases validNonce cand.nonce <;> cases decide (cand ∉ st.log) <;> simp

/-- Exact concrete winning-probability equality between single-forgery `ciGame` and multi-query
`verifyIntCtxtGame` via `ciToIntCtxtAdversary`. -/
theorem succProbability_ciGame_eq_verifyIntCtxtGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (validMsg validNonce : List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))))
    (n : ℕ) (hct : E.CiphertextLengthLE sampleKey validMsg validNonce (ctBound n)) :
    Game.succProbability (ProbComp.eval (E.ciGame sampleKey validMsg validNonce (adversary n []))) =
      Game.succProbability (ProbComp.eval (E.verifyIntCtxtGame sampleKey validMsg validNonce
        (ciToIntCtxtAdversary ctBound adversary n []))) := by
  rw [eval_verifyIntCtxtGame_ciToIntCtxtAdversary E sampleKey validMsg validNonce ctBound
    adversary n hct]

/-- Multi-verification-query `INTCTXT` implies single-forgery `CiphertextIntegrity` whenever
ciphertext lengths are bounded by a polynomial-time schedule `ctBound`. -/
theorem INTCTXT.ciphertextIntegrity
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ}
    (hctPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hint : INTCTXT E sampleKey validMsg validNonce) :
    CiphertextIntegrity E sampleKey validMsg validNonce := by
  apply CiphertextIntegrity.of_negligible
  intro adversary hadversary
  have hneg := hint.negligible (ciToIntCtxtAdversary ctBound adversary)
    (isOraclePPT_ciToIntCtxtAdversary hctPoly hadversary)
  refine hneg.congr fun n => ?_
  exact (succProbability_ciGame_eq_verifyIntCtxtGame (E n) (sampleKey n) (validMsg n)
    (validNonce n) ctBound adversary n (hct n)).symm

end Cslib.Crypto.NonceCipher
