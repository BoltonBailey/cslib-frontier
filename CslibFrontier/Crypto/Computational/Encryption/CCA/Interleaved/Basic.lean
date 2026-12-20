/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.Encryption.CCA
public import CslibFrontier.Languages.Probabilistic.Iteration
public import CslibFrontier.Crypto.Encoding
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Interleaved-query multi-challenge CCA model and implication to 1CCA

This module defines the combined encryption-and-decryption query interface, stateful oracle,
round-structured adversary class, experiment, and security predicates for fully adaptive
interleaved-query multi-challenge CCA security ([Boneh and Shoup, Section 12.1, Attack Game 12.1
and Definition 12.1, printed pp. 467–468][BonehShoup2023]; see also
[Katz and Lindell, Section 12.2][KatzLindell2020]), together with the direct implication to
single-challenge **1CCA** security (Definition 12.2).

* The challenger generates `(pk, sk) ← keyGen n`, fixes the secret challenge bit `bit : Bool`, and
  initializes the forbidden challenge-ciphertext list `S = []`.
* In each adaptive round, the adversary (given `pk`, its saved state, and the previous oracle
  response, and with adaptive access to `interleavedDecryptOracle` rejecting ciphertexts in `S`)
  submits a combined query `q : CCAQuery Msg (List Bool)` to `interleavedCcaOracle`:
  - **Encryption / challenge query** (`.challenge m₀ m₁`): if `valid n pk m₀ m₁` holds, the
    challenger encrypts `if bit then m₁ else m₀`, prepends the resulting ciphertext `ct` to `S`,
    and returns `Sum.inl (some ct)` (`true :: ct`); otherwise it returns `Sum.inl none` (`[]`)
    with `S` unchanged.
  - **Decryption query** (`.decrypt c`): if `c ∈ S` (where `S` is the list of challenge ciphertexts
    produced *so far*), the challenger rejects with `Sum.inr none` (`[]`); otherwise it returns
    `Sum.inr (decrypt n sk c)` with `S` unchanged.
* After `adversary.numRounds n` adaptive rounds, `finish` runs against `interleavedDecryptOracle`
  on the final forbidden list `S` and outputs a bit `Bool`.

## Main definitions

* `Cslib.Crypto.Encryption.CCAQuery`, `Cslib.Crypto.Encryption.CCAResponse`,
  `Cslib.Crypto.Encryption.encCCAQuery`, `Cslib.Crypto.Encryption.encodeCCAResponseWord`:
  sum-like query and response types for the combined encryption-and-decryption CCA oracle, the
  injective bit-string encoding of queries, and the bit-word encoding of response payloads (which
  drops the `Sum` tag and is not injective).
* `Cslib.Crypto.Encryption.interleavedDecryptOracle`,
  `Cslib.Crypto.Encryption.interleavedCcaOracle`,
  `Cslib.Crypto.Encryption.interleavedCcaFunctionOracle`: forbidden-list decryption oracle and
  stateful interleaved CCA oracle tracking the list `S : List (List Bool)` of challenge
  ciphertexts generated so far.
* `Cslib.Crypto.Encryption.InterleavedCCA2AdversaryOf`,
  `Cslib.Crypto.Encryption.InterleavedCCA2Adversary`,
  `Cslib.Crypto.Encryption.WordInterleavedCCA2Adversary`,
  `Cslib.Crypto.Encryption.InterleavedCCA2AdversaryOf.IsPPT`,
  `Cslib.Crypto.Encryption.InterleavedCCA2AdversaryOf.IsQueryBounded`:
  adaptive interleaved-query multi-challenge CCA adversaries, uniform strict PPT certificates, and
  per-stage query bounds.
* `Cslib.Crypto.Encryption.InterleavedLoopState`, `Cslib.Crypto.Encryption.interleavedRoundStep`,
  `Cslib.Crypto.Encryption.interleavedCca2GameOn`, `Cslib.Crypto.Encryption.interleavedCca2Game`:
  inter-round loop state, single adaptive round transition, and the interleaved multi-challenge
  CCA experiment.
* `Cslib.Crypto.Encryption.INDCCA2InterleavedOn`, `Cslib.Crypto.Encryption.INDCCA2InterleavedOf`,
  `Cslib.Crypto.Encryption.INDCCA2Interleaved`, `Cslib.Crypto.Encryption.WordINDCCA2Interleaved`:
  interleaved multi-challenge CCA security predicates.
* `Cslib.Crypto.Encryption.CCA2AdversaryOf.toInterleaved`: direct embedding of a single-challenge
  1CCA adversary as a 1-round interleaved adversary.

## Main results

* `Cslib.Crypto.Encryption.InterleavedCCA2AdversaryOf.IsQueryBounded.mono`,
  `Cslib.Crypto.Encryption.CCA2AdversaryOf.IsQueryBounded.toInterleaved`:
  query-budget monotonicity and 1-round single-to-interleaved query preservation.
* `Cslib.Crypto.Encryption.isPPT_toInterleaved`,
  `Cslib.Crypto.Encryption.eval_interleavedCca2GameOn_toInterleaved`,
  `Cslib.Crypto.Encryption.INDCCA2InterleavedOn.indcca2On`:
  interleaved multi-challenge CCA security implies single-challenge 1CCA security (by embedding
  1CCA adversaries as 1-round interleaved adversaries).

## Implementation notes

* `CCAQuery.toOptionPair`, `CCAQuery.isChallenge`, `CCAQuery.challengePair`,
  `CCAQuery.decryptCiphertext`, `encCCAQuery_apply`, `encodeCCAResponseWord_*`,
  `computableInPolyTime_*`, `interleavedDecryptOracle_nil`, `interleavedDecryptOracle_singleton`,
  `interleavedCcaOracle_*`, `encInterleavedLoopState`, and `initInterleavedLoopState` provide the
  `@[simp]` / `@[fun_prop]` interface used by the reduction and hybrid proofs.
* `InterleavedCCA2AdversaryOf.IsQueryBounded` is defined as a `Prop`-valued `structure` with named
  fields `numRounds_le`, `step`, and `finish` matching `InterleavedCCA2AdversaryOf.IsPPT`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 12.1 (Attack Game 12.1, Definitions 12.1–12.2, printed
  pp. 467–468).
* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 12.2.
-/

public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-! ### Combined encryption-and-decryption CCA queries and responses -/

/-- A single query to the combined interleaved CCA challenger ([BonehShoup2023], Section 12.1,
Attack Game 12.1, printed pp. 467–468): either an encryption / challenge query
`.challenge m₀ m₁` on a pair of candidate plaintexts, or a decryption query `.decrypt c` on a
candidate ciphertext. -/
inductive CCAQuery (Plaintext Ciphertext : Type) : Type
  /-- Submit a challenge plaintext pair `(m₀, m₁)` to the left-or-right encryption oracle. -/
  | challenge (m₀ m₁ : Plaintext)
  /-- Submit a candidate ciphertext `c` to the decryption oracle. -/
  | decrypt (c : Ciphertext)
  deriving DecidableEq, Repr

/-- Response from the combined interleaved CCA challenger: `Sum.inl (some c*)` (or `Sum.inl none`
on an inadmissible challenge pair) for an encryption query, and `Sum.inr (some m)` (or
`Sum.inr none` on decryption rejection or a forbidden challenge ciphertext `c ∈ S`) for a
decryption query. -/
abbrev CCAResponse (Plaintext Ciphertext : Type) : Type :=
  Option Ciphertext ⊕ Option Plaintext

/-- Represent a `CCAQuery Msg (List Bool)` as `Option (Msg × Msg) × List Bool`, mapping
`.challenge m₀ m₁` to `(some (m₀, m₁), [])` and `.decrypt c` to `(none, c)`. -/
@[expose] def CCAQuery.toOptionPair {Msg : Type} :
    CCAQuery Msg (List Bool) → Option (Msg × Msg) × List Bool
  | .challenge m₀ m₁ => (some (m₀, m₁), [])
  | .decrypt c => (none, c)

/-- Test whether a `CCAQuery` is an encryption / challenge query. -/
@[expose] def CCAQuery.isChallenge {Plaintext Ciphertext : Type} :
    CCAQuery Plaintext Ciphertext → Bool
  | .challenge _ _ => true
  | .decrypt _ => false

/-- Extract the challenge message pair `(m₀, m₁)` from `.challenge m₀ m₁`, or `(default, default)`
on `.decrypt _`. -/
@[expose] def CCAQuery.challengePair {Plaintext Ciphertext : Type} [Inhabited Plaintext] :
    CCAQuery Plaintext Ciphertext → Plaintext × Plaintext
  | .challenge m₀ m₁ => (m₀, m₁)
  | .decrypt _ => (default, default)

/-- Extract the ciphertext `c` from `.decrypt c`, or `[]` on `.challenge _ _`. -/
@[expose] def CCAQuery.decryptCiphertext {Plaintext : Type} :
    CCAQuery Plaintext (List Bool) → List Bool
  | .challenge _ _ => []
  | .decrypt c => c

@[simp] theorem CCAQuery.isChallenge_challenge {Plaintext Ciphertext : Type}
    (m₀ m₁ : Plaintext) :
    (CCAQuery.challenge m₀ m₁ : CCAQuery Plaintext Ciphertext).isChallenge = true := rfl

@[simp] theorem CCAQuery.isChallenge_decrypt {Plaintext Ciphertext : Type}
    (c : Ciphertext) :
    (CCAQuery.decrypt c : CCAQuery Plaintext Ciphertext).isChallenge = false := rfl

@[simp] theorem CCAQuery.challengePair_challenge {Plaintext Ciphertext : Type}
    [Inhabited Plaintext] (m₀ m₁ : Plaintext) :
    (CCAQuery.challenge m₀ m₁ : CCAQuery Plaintext Ciphertext).challengePair = (m₀, m₁) := rfl

@[simp] theorem CCAQuery.challengePair_decrypt {Plaintext Ciphertext : Type}
    [Inhabited Plaintext] (c : Ciphertext) :
    (CCAQuery.decrypt c : CCAQuery Plaintext Ciphertext).challengePair = (default, default) := rfl

@[simp] theorem CCAQuery.decryptCiphertext_challenge {Plaintext : Type}
    (m₀ m₁ : Plaintext) :
    (CCAQuery.challenge m₀ m₁ : CCAQuery Plaintext (List Bool)).decryptCiphertext = [] := rfl

@[simp] theorem CCAQuery.decryptCiphertext_decrypt {Plaintext : Type}
    (c : List Bool) :
    (CCAQuery.decrypt c : CCAQuery Plaintext (List Bool)).decryptCiphertext = c := rfl

/-- Injective bit-string encoding of `CCAQuery Msg (List Bool)` via `CCAQuery.toOptionPair` and
`encProd (encSilentOption (encProd encMsg encMsg)) encBits`. -/
@[expose] def encCCAQuery {Msg : Type} (encMsg : Msg ↪ List Bool) :
    CCAQuery Msg (List Bool) ↪ List Bool where
  toFun q := encProd (encSilentOption (encProd encMsg encMsg)) encBits q.toOptionPair
  inj' := by
    intro q₁ q₂ h
    have hinj := (encProd (encSilentOption (encProd encMsg encMsg)) encBits).inj' h
    cases q₁ <;> cases q₂ <;> simp_all [CCAQuery.toOptionPair]

@[simp] theorem encCCAQuery_apply {Msg : Type} (encMsg : Msg ↪ List Bool)
    (q : CCAQuery Msg (List Bool)) :
    encCCAQuery encMsg q =
      encProd (encSilentOption (encProd encMsg encMsg)) encBits q.toOptionPair := rfl

/-- Encode the payload of a `CCAResponse Out (List Bool)` as an optional bit word
(`encSilentOption encBits` on encryption responses and `encSilentOption encOut` on decryption
responses). -/
@[expose] def encodeCCAResponseWord {Out : Type} (encOut : Out ↪ List Bool) :
    CCAResponse Out (List Bool) → List Bool
  | Sum.inl ctOpt => encSilentOption encBits ctOpt
  | Sum.inr outOpt => encSilentOption encOut outOpt

@[simp] theorem encodeCCAResponseWord_inl_some {Out : Type} (encOut : Out ↪ List Bool)
    (ct : List Bool) :
    encodeCCAResponseWord encOut (Sum.inl (some ct)) = true :: ct := rfl

@[simp] theorem encodeCCAResponseWord_inl_none {Out : Type} (encOut : Out ↪ List Bool) :
    encodeCCAResponseWord encOut (Sum.inl none) = [] := rfl

@[simp] theorem encodeCCAResponseWord_inr {Out : Type} (encOut : Out ↪ List Bool)
    (outOpt : Option Out) :
    encodeCCAResponseWord encOut (Sum.inr outOpt) = encSilentOption encOut outOpt := rfl

/-- `CCAQuery.toOptionPair` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_toOptionPair {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ComputableInPolyTime (CCAQuery.toOptionPair (Msg := Msg))
      (encCCAQuery encMsg) (encProd (encSilentOption (encProd encMsg encMsg)) encBits) :=
  .of_eq fun _ => rfl

/-- Constructing `.challenge m₀ m₁` from `(m₀, m₁)` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ccaQuery_challenge {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ComputableInPolyTime
      (fun p : Msg × Msg => (CCAQuery.challenge p.1 p.2 : CCAQuery Msg (List Bool)))
      (encProd encMsg encMsg) (encCCAQuery encMsg) :=
  ((ComputableInPolyTime.optionSome (encProd encMsg encMsg)).prod
    (.const ([] : List Bool))).of_enc_eq fun _ => rfl

/-- Constructing `.decrypt c` from `c : List Bool` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_ccaQuery_decrypt {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ComputableInPolyTime
      (CCAQuery.decrypt (Plaintext := Msg) (Ciphertext := List Bool))
      encBits (encCCAQuery encMsg) :=
  ((ComputableInPolyTime.const (none : Option (Msg × Msg))).prod
    (by fun_prop)).of_enc_eq fun _ => rfl

/-- `CCAQuery.isChallenge` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_isChallenge {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ComputableInPolyTime (CCAQuery.isChallenge (Plaintext := Msg) (Ciphertext := List Bool))
      (encCCAQuery encMsg) encBool :=
  (((computableInPolyTime_toOptionPair encMsg).fst').optionIsSome).of_enc_eq
    fun q => by cases q <;> rfl

/-- `CCAQuery.challengePair` is computable in plain polynomial time when `[Inhabited Msg]`. -/
@[fun_prop]
theorem computableInPolyTime_challengePair {Msg : Type} [Inhabited Msg]
    (encMsg : Msg ↪ List Bool) :
    ComputableInPolyTime
      (CCAQuery.challengePair (Plaintext := Msg) (Ciphertext := List Bool))
      (encCCAQuery encMsg) (encProd encMsg encMsg) :=
  (((computableInPolyTime_toOptionPair encMsg).fst').optionGetDWithInput
    (ComputableInPolyTime.const (default, default))).of_enc_eq fun q => by cases q <;> rfl

/-- `CCAQuery.decryptCiphertext` is computable in plain polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_decryptCiphertext {Msg : Type} (encMsg : Msg ↪ List Bool) :
    ComputableInPolyTime (CCAQuery.decryptCiphertext (Plaintext := Msg))
      (encCCAQuery encMsg) encBits :=
  ((computableInPolyTime_toOptionPair encMsg).snd').of_enc_eq fun q => by cases q <;> rfl

/-! ### Stateful interleaved CCA oracle (`interleavedCcaOracle`) -/

/-- Decryption oracle for the interleaved multi-challenge CCA game ([BonehShoup2023], Section 12.1,
Attack Game 12.1 and Definition 12.1, printed pp. 467–468): reject any decryption query matching
one of the forbidden challenge ciphertexts (`decide (request.2 ∈ cts)`) with `[]`
(`encSilentOption encOut none`), and answer all other queries `request.2 ∉ cts` with
`encSilentOption encOut (decrypt n sk request.2)`. -/
@[expose] def interleavedDecryptOracle {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (sk : List Bool) (cts : List (List Bool)) (request : Unit × List Bool) :
    StateT Unit ProbComp (List Bool) :=
  fun s =>
    if decide (request.2 ∈ cts) then
      pure ([], s)
    else
      pure (encSilentOption encOut (decrypt n sk request.2), s)

/-- On the empty challenge-ciphertext list `[]`, `interleavedDecryptOracle` coincides with the
unrestricted Phase 1 decryption oracle `cca2Phase1Oracle`. -/
@[simp] theorem interleavedDecryptOracle_nil {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (sk : List Bool) :
    interleavedDecryptOracle encOut decrypt n sk [] =
      cca2Phase1Oracle encOut decrypt n sk := by
  funext request s
  simp [interleavedDecryptOracle, cca2Phase1Oracle]

/-- On a singleton challenge list `[ct]`, `interleavedDecryptOracle` coincides with
`cca2Phase2Oracle`. -/
@[simp] theorem interleavedDecryptOracle_singleton {Out : Type} (encOut : Out ↪ List Bool)
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (sk ct : List Bool) :
    interleavedDecryptOracle encOut decrypt n sk [ct] =
      cca2Phase2Oracle encOut decrypt n sk ct := by
  funext request s
  simp [interleavedDecryptOracle, cca2Phase2Oracle]

/-- Stateful combined encryption-and-decryption oracle for the interleaved multi-challenge CCA
experiment ([BonehShoup2023], Section 12.1, Attack Game 12.1, printed pp. 467–468), tracking the
list `S : List (List Bool)` of challenge ciphertexts produced *so far*:
* On `.challenge m₀ m₁`: if `valid n pk m₀ m₁` holds, encrypt `if bit then m₁ else m₀` under `pk`,
  prepend the resulting challenge ciphertext `ct` to `S`, and return `Sum.inl (some ct)`;
  otherwise return `Sum.inl none` with `S` unchanged.
* On `.decrypt c`: if `c ∈ S` (among challenge ciphertexts generated so far), reject with
  `Sum.inr none` and leave `S` unchanged; otherwise return `Sum.inr (decrypt n sk c)` with `S`
  unchanged. -/
@[expose] noncomputable def interleavedCcaOracle {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (pk sk : List Bool) (bit : Bool)
    (query : CCAQuery Msg (List Bool)) :
    StateT (List (List Bool)) ProbComp (CCAResponse Out (List Bool)) := fun S =>
  match query with
  | .challenge m₀ m₁ =>
    if valid n pk m₀ m₁ then do
      let ct ← encrypt n pk (if bit then m₁ else m₀)
      return (Sum.inl (some ct), ct :: S)
    else
      return (Sum.inl none, S)
  | .decrypt c =>
    if decide (c ∈ S) then
      return (Sum.inr none, S)
    else
      return (Sum.inr (decrypt n sk c), S)

/-- Word-encoded response wrapper around `interleavedCcaOracle`, returning the bit-encoded reply
`encodeCCAResponseWord encOut resp` alongside the updated challenge-ciphertext list `S'`. -/
@[expose] noncomputable def interleavedCcaFunctionOracle {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (pk sk : List Bool) (bit : Bool)
    (query : CCAQuery Msg (List Bool)) :
    StateT (List (List Bool)) ProbComp (List Bool) := fun S => do
  let out ← interleavedCcaOracle valid encrypt decrypt n pk sk bit query S
  return (encodeCCAResponseWord encOut out.1, out.2)

@[simp] theorem interleavedCcaOracle_challenge_valid {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (pk sk : List Bool) (bit : Bool) (m₀ m₁ : Msg) (S : List (List Bool))
    (hvalid : valid n pk m₀ m₁ = true) :
    interleavedCcaOracle valid encrypt decrypt n pk sk bit (.challenge m₀ m₁) S =
      (do
        let ct ← encrypt n pk (if bit then m₁ else m₀)
        return (Sum.inl (some ct), ct :: S)) := by
  simp only [interleavedCcaOracle, hvalid, ↓reduceIte]

@[simp] theorem interleavedCcaOracle_challenge_invalid {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (pk sk : List Bool) (bit : Bool) (m₀ m₁ : Msg) (S : List (List Bool))
    (hvalid : valid n pk m₀ m₁ = false) :
    interleavedCcaOracle valid encrypt decrypt n pk sk bit (.challenge m₀ m₁) S =
      pure (Sum.inl none, S) := by
  simp only [interleavedCcaOracle, hvalid, Bool.false_eq_true, ↓reduceIte]

@[simp] theorem interleavedCcaOracle_decrypt_mem {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (pk sk : List Bool) (bit : Bool) (c : List Bool) (S : List (List Bool))
    (hmem : c ∈ S) :
    interleavedCcaOracle valid encrypt decrypt n pk sk bit (.decrypt c) S =
      pure (Sum.inr none, S) := by
  simp only [interleavedCcaOracle, hmem, decide_true, ↓reduceIte]

@[simp] theorem interleavedCcaOracle_decrypt_not_mem {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (n : ℕ) (pk sk : List Bool) (bit : Bool) (c : List Bool) (S : List (List Bool))
    (hmem : c ∉ S) :
    interleavedCcaOracle valid encrypt decrypt n pk sk bit (.decrypt c) S =
      pure (Sum.inr (decrypt n sk c), S) := by
  simp only [interleavedCcaOracle, hmem, decide_false, Bool.false_eq_true, ↓reduceIte]

/-! ### Adaptive interleaved-query multi-challenge CCA adversaries and experiments -/

/-- An adaptive interleaved-query multi-challenge CCA adversary over challenge message space `Msg`
([BonehShoup2023], Section 12.1, Attack Game 12.1, printed pp. 467–468):
* `numRounds n` is the number of adaptive combined-oracle rounds at security parameter `n`.
* In each round, `step n pk state lastReply` receives the unary security parameter `n`, the public
  key `pk`, the adversary's saved state word `state`, and the encoded response `lastReply` from the
  previous round (`[]` in round `0`), may make adaptive decryption queries against the current
  forbidden challenge-ciphertext list `S`, and outputs `(query, nextState) :
  CCAQuery Msg (List Bool) × List Bool`, where `query` is either `.challenge m₀ m₁` or `.decrypt c`.
* After `numRounds n` rounds, `finish n pk state lastReply` receives `(n, pk, state, lastReply)`,
  may make adaptive decryption queries against the final forbidden list `S`, and outputs a
  distinguishing bit `Bool`. -/
structure InterleavedCCA2AdversaryOf (Msg : Type) where
  /-- Number of adaptive combined-oracle rounds at security parameter `n`. -/
  numRounds : ℕ → ℕ
  /-- One adaptive round: given `(n, pk, state, lastReply)`, interact with the current decryption
  oracle (rejecting `S`) and emit a combined query `CCAQuery Msg (List Bool)` together with the
  updated state word. -/
  step : ℕ → List Bool → List Bool → List Bool →
    FunctionOracleComp Unit (CCAQuery Msg (List Bool) × List Bool)
  /-- Final guessing stage: given `(n, pk, state, lastReply)`, interact with the current decryption
  oracle (rejecting `S`) and output a distinguishing bit `Bool`. -/
  finish : ℕ → List Bool → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- An adaptive interleaved-query multi-challenge CCA adversary for single-bit messages (`Bool`). -/
abbrev InterleavedCCA2Adversary : Type := InterleavedCCA2AdversaryOf Bool

/-- An adaptive interleaved-query multi-challenge CCA adversary for bit-word messages
(`List Bool`). -/
abbrev WordInterleavedCCA2Adversary : Type := InterleavedCCA2AdversaryOf (List Bool)

/-- Uniform strict PPT admissibility for an `InterleavedCCA2AdversaryOf Msg` over message encoding
`encMsg`:
* `numRounds` is computable in polynomial time on the unary security parameter `n`.
* `step` is uniformly strict oracle PPT on `(n, pk, state, lastReply)`.
* `finish` is uniformly strict oracle PPT on `(n, pk, state, lastReply)`.
* `step_length_le`: the encoded `(query, nextState)` output of `step n pk state lastReply`
  is bounded by a polynomial in `(n, pk.length)` (ensuring that the state passed across polynomially
  many adaptive rounds remains polynomially bounded without telescope blowup). -/
structure InterleavedCCA2AdversaryOf.IsPPT {Msg : Type} (encMsg : Msg ↪ List Bool)
    (adversary : InterleavedCCA2AdversaryOf Msg) : Prop where
  /-- The round budget `numRounds` is computable in polynomial time on unary `n`. -/
  numRounds : ComputableInPolyTime adversary.numRounds encUnary encUnary
  /-- Each adaptive round `step` is uniformly strict oracle PPT. -/
  step : IsOraclePPTOn
    (encProd encUnary (encProd encBits (encProd encBits encBits)))
    (encProd (encCCAQuery encMsg) encBits)
    (fun ⟨n, pk, state, lastReply⟩ => adversary.step n pk state lastReply)
  /-- The final guessing stage `finish` is uniformly strict oracle PPT. -/
  finish : IsOraclePPTOn
    (encProd encUnary (encProd encBits (encProd encBits encBits)))
    encBool
    (fun ⟨n, pk, state, lastReply⟩ => adversary.finish n pk state lastReply)
  /-- Uniform polynomial bound on the encoded `(query, nextState)` output of `step` across rounds in
  terms of `(n, pk.length)`. -/
  step_length_le : ∃ cs ds : ℕ, ∀ n pk state lastReply out,
    out ∈ OracleComp.support (adversary.step n pk state lastReply) →
    (encProd (encCCAQuery encMsg) encBits out).length ≤ cs * (n + pk.length + 2) ^ ds

/-- Native uniform strict oracle PPT admissibility for a bit interleaved CCA adversary. -/
abbrev InterleavedCCA2Adversary.IsPPT (adversary : InterleavedCCA2Adversary) : Prop :=
  InterleavedCCA2AdversaryOf.IsPPT encBool adversary

/-- Native uniform strict oracle PPT admissibility for a bit-word interleaved CCA adversary. -/
abbrev WordInterleavedCCA2Adversary.IsPPT (adversary : WordInterleavedCCA2Adversary) : Prop :=
  InterleavedCCA2AdversaryOf.IsPPT encBits adversary

/-- Per-stage query bound for an `InterleavedCCA2AdversaryOf Msg`: at security parameter `n`, the
number of rounds is at most `qRounds n`, each `step` call makes at most `qStep n` inner decryption
queries, and `finish` makes at most `qFinish n` inner decryption queries. -/
structure InterleavedCCA2AdversaryOf.IsQueryBounded {Msg : Type}
    (adversary : InterleavedCCA2AdversaryOf Msg) (qRounds qStep qFinish : ℕ → ℕ) : Prop where
  /-- At security parameter `n`, the adversary runs at most `qRounds n` adaptive rounds. -/
  numRounds_le : ∀ n, adversary.numRounds n ≤ qRounds n
  /-- Each adaptive round `step` makes at most `qStep n` inner decryption queries. -/
  step : ∀ n pk state lastReply,
    ProbOracleComp.IsQueryBounded (adversary.step n pk state lastReply) (qStep n)
  /-- The final guessing stage `finish` makes at most `qFinish n` inner decryption queries. -/
  finish : ∀ n pk state lastReply,
    ProbOracleComp.IsQueryBounded (adversary.finish n pk state lastReply) (qFinish n)

/-- Enlarging round, step, and final query budgets preserves
`InterleavedCCA2AdversaryOf.IsQueryBounded`. -/
theorem InterleavedCCA2AdversaryOf.IsQueryBounded.mono {Msg : Type}
    {adversary : InterleavedCCA2AdversaryOf Msg}
    {qRounds qStep qFinish qRounds' qStep' qFinish' : ℕ → ℕ}
    (hQ : adversary.IsQueryBounded qRounds qStep qFinish)
    (hR : ∀ n, qRounds n ≤ qRounds' n) (hS : ∀ n, qStep n ≤ qStep' n)
    (hF : ∀ n, qFinish n ≤ qFinish' n) :
    adversary.IsQueryBounded qRounds' qStep' qFinish' where
  numRounds_le n := le_trans (hQ.numRounds_le n) (hR n)
  step n pk st reply := (hQ.step n pk st reply).mono (hS n)
  finish n pk st reply := (hQ.finish n pk st reply).mono (hF n)

/-- Loop state carried between adaptive rounds of `interleavedCca2GameOn`:
* `state : List Bool` is the adversary's saved state word,
* `lastReply : List Bool` is the encoded oracle response from the previous round, and
* `forbidden : List (List Bool)` is the list of challenge ciphertexts generated so far. -/
structure InterleavedLoopState where
  /-- The adversary's saved state word. -/
  state : List Bool
  /-- The encoded oracle response from the previous round. -/
  lastReply : List Bool
  /-- The list of forbidden challenge ciphertexts generated so far. -/
  forbidden : List (List Bool)
  deriving DecidableEq, Inhabited

/-- Standard bit-string encoding of `InterleavedLoopState`, encoding `(state, lastReply, forbidden)`
in field order as `encProd encBits (encProd encBits (encList encBits))`. -/
enc_structure encInterleavedLoopState : InterleavedLoopState where
  state : encBits, lastReply : encBits, forbidden : (encList encBits)

/-- Initial loop state `⟨[], [], []⟩` before round `0`. -/
@[expose] def initInterleavedLoopState : InterleavedLoopState := ⟨[], [], []⟩

/-- One closed adaptive round of the interleaved CCA experiment at challenge bit `roundBit`:
1. Run `adversary.step n pk st.state st.lastReply` against
   `interleavedDecryptOracle encOut decrypt n sk st.forbidden` (which rejects any decryption query
   in the current forbidden challenge set `S = st.forbidden`).
2. Execute the returned combined query `q : CCAQuery Msg (List Bool)` against
   `interleavedCcaFunctionOracle valid encOut encrypt decrypt n pk sk roundBit q st.forbidden` to
   obtain the encoded response `reply` and updated forbidden challenge set `S'`.
3. Return the updated loop state `(state', reply, S')`. -/
@[expose] noncomputable def interleavedRoundStep {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : InterleavedCCA2AdversaryOf Msg)
    (n : ℕ) (pk sk : List Bool) (roundBit : Bool)
    (st : InterleavedLoopState) : ProbComp InterleavedLoopState := do
  let ((query, nextState), _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (interleavedDecryptOracle encOut decrypt n sk st.forbidden))
    (adversary.step n pk st.state st.lastReply)).run ()
  let (reply, forbidden') ← interleavedCcaFunctionOracle valid encOut encrypt decrypt n pk sk
      roundBit query st.forbidden
  return ⟨nextState, reply, forbidden'⟩

/-- The fully adaptive interleaved-query multi-challenge CCA experiment
([BonehShoup2023], Section 12.1, Attack Game 12.1 and Definition 12.1, printed pp. 467–468):
sample `(pk, sk) ← keyGen n`, iterate `interleavedRoundStep` for `adversary.numRounds n` rounds
from `([], [], [])`, and run `adversary.finish` against `interleavedDecryptOracle` with the final
forbidden challenge-ciphertext set `S`. -/
@[expose] noncomputable def interleavedCca2GameOn {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : InterleavedCCA2AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let finalSt ← OracleComp.iterate (adversary.numRounds n)
    (interleavedRoundStep valid encOut encrypt decrypt adversary n keys.1 keys.2 bit)
    initInterleavedLoopState
  let guessOut ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (interleavedDecryptOracle encOut decrypt n keys.2 finalSt.forbidden))
    (adversary.finish n keys.1 finalSt.state finalSt.lastReply)).run ()
  return guessOut.1

/-- Unrestricted interleaved-query multi-challenge CCA experiment
(`valid := fun _ _ _ _ => true`). -/
noncomputable abbrev interleavedCca2Game {Msg Out : Type}
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : InterleavedCCA2AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  interleavedCca2GameOn (fun _ _ _ _ => true) encOut keyGen encrypt decrypt adversary bit n

/-- Fully adaptive interleaved-query multi-challenge CCA security
([BonehShoup2023], Section 12.1, Attack Game 12.1 and Definition 12.1, printed pp. 467–468;
[KatzLindell2020], Section 12.2) with respect to challenge-pair admissibility predicate `valid`,
message encoding `encMsg`, and decryption output encoding `encOut`: every round-structured
`InterleavedCCA2AdversaryOf Msg` satisfying `InterleavedCCA2AdversaryOf.IsPPT encMsg` has
negligible advantage between the two experiments of `interleavedCca2GameOn`. -/
@[expose] def INDCCA2InterleavedOn {Msg Out : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out) : Prop :=
  Game.Indistinguishable
    (fun adversary n =>
      ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary false n))
    (fun adversary n =>
      ProbComp.eval (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary true n))
    (InterleavedCCA2AdversaryOf.IsPPT encMsg)

/-- Unrestricted interleaved-query multi-challenge CCA security (`valid := fun _ _ _ _ => true`). -/
abbrev INDCCA2InterleavedOf {Msg Out : Type} (encMsg : Msg ↪ List Bool) (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out) : Prop :=
  INDCCA2InterleavedOn (fun _ _ _ _ => true) encMsg encOut keyGen encrypt decrypt

/-- Interleaved-query multi-challenge CCA security for single-bit encryption (`Msg = Bool`,
`Out = Bool`). -/
abbrev INDCCA2Interleaved (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Bool) : Prop :=
  INDCCA2InterleavedOf encBool encBool keyGen encrypt decrypt

/-- Interleaved-query multi-challenge CCA security for bit-word encryption (`Msg = List Bool`,
`Out = List Bool`) under Attack Game 12.1's equal-length challenge rule
`m₀.length == m₁.length`. -/
abbrev WordINDCCA2Interleaved (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option (List Bool)) : Prop :=
  INDCCA2InterleavedOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encBits
    keyGen encrypt decrypt

/-! ### Relationship 1: Interleaved CCA2 implies single-challenge 1CCA -/

/-- Embed a single-challenge `CCA2AdversaryOf Msg` as a 1-round `InterleavedCCA2AdversaryOf Msg`
([BonehShoup2023], Section 12.1, Definition 12.2, printed p. 468):
* In Round 0 (`S = []`), `step` runs `adversary.choose n pk` (which makes Phase 1 decryption queries
  against `interleavedDecryptOracle ... [] = cca2Phase1Oracle`) and submits
  `.challenge choice.msg₀ choice.msg₁` along with the saved state `choice.state`.
* In `finish` (`S = [ct]` when `valid n pk m₀ m₁ = true`), if `lastReply` begins with `true`
  (`lastReply = true :: ct`), `finish` runs `adversary.guess n state lastReply.tail` against
  `interleavedDecryptOracle ... [ct] = cca2Phase2Oracle ... ct`; otherwise (`lastReply = []`),
  `finish` returns `false`. -/
@[expose] def CCA2AdversaryOf.toInterleaved {Msg : Type}
    (adversary : CCA2AdversaryOf Msg) : InterleavedCCA2AdversaryOf Msg where
  numRounds _ := 1
  step n pk _ _ := do
    let choice ← adversary.choose n pk
    return (.challenge choice.msg₀ choice.msg₁, choice.state)
  finish n _ state lastReply :=
    if lastReply.headD false then
      adversary.guess n state lastReply.tail
    else
      pure false

/-- `CCA2AdversaryOf.toInterleaved` preserves uniform strict oracle PPT admissibility. -/
theorem isPPT_toInterleaved {Msg : Type} {encMsg : Msg ↪ List Bool}
    {adversary : CCA2AdversaryOf Msg} (hA : adversary.IsPPT encMsg) :
    adversary.toInterleaved.IsPPT encMsg where
  numRounds := .const 1
  step := by realize_ppt [CCA2AdversaryOf.toInterleaved]
  finish := by realize_ppt [CCA2AdversaryOf.toInterleaved]
  step_length_le := by
    obtain ⟨cs, ds, hlen⟩ := (hA.choose.on.map
      (f := fun c => (CCAQuery.challenge c.msg₀ c.msg₁, c.state)) (by fun_prop)).length_le
    refine ⟨cs * 2 ^ ds, ds, fun n pk _ _ out hout => ?_⟩
    obtain ⟨State, oracle, s, s', hmem⟩ :=
      (ProbOracleComp.mem_support_iff_exists (hne := fun _ => ⟨[]⟩)).mp hout
    rw [Nat.mul_assoc, ← Nat.mul_pow]
    exact (hlen (n, pk) State oracle s s' out (by
      simpa only [CCA2AdversaryOf.toInterleaved, bind_pure_comp,
        ProbOracleComp.runWith_eq_run_interpret] using hmem)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by enc_len) _))

/-- Embedding a `1CCA` adversary with per-stage budgets `(Q₁, Q₂)` via
`CCA2AdversaryOf.toInterleaved` yields a `1`-round interleaved adversary with step budget `Q₁` and
finalization budget `Q₂`. -/
theorem CCA2AdversaryOf.IsQueryBounded.toInterleaved {Msg : Type}
    {adversary : CCA2AdversaryOf Msg} {Q₁ Q₂ : ℕ → ℕ} (hQ : adversary.IsQueryBounded Q₁ Q₂) :
    (adversary.toInterleaved).IsQueryBounded (fun _ => 1) Q₁ Q₂ where
  numRounds_le _ := le_rfl
  step n pk _ _ := (hQ.1 n pk).bind_pure
  finish n _ _ lastReply := by
    rcases lastReply with _ | ⟨_ | _, _⟩ <;>
      simp [CCA2AdversaryOf.toInterleaved, hQ.2, OracleComp.IsCostBounded.pure]

/-- Running `interleavedCca2GameOn` on `adversary.toInterleaved` has the exact same output
distribution as running `cca2GameOn` on `adversary`. -/
theorem eval_interleavedCca2GameOn_toInterleaved {Msg Out : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encOut : Out ↪ List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encrypt : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decrypt : ℕ → List Bool → List Bool → Option Out)
    (adversary : CCA2AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (interleavedCca2GameOn valid encOut keyGen encrypt decrypt adversary.toInterleaved bit n) =
    ProbComp.eval
      (cca2GameOn valid encOut keyGen encrypt decrypt adversary bit n) := by
  simp only [interleavedCca2GameOn, cca2GameOn, CCA2AdversaryOf.toInterleaved,
    OracleComp.iterate_succ, OracleComp.iterate_zero, initInterleavedLoopState,
    interleavedRoundStep, interleavedCcaFunctionOracle, interleavedCcaOracle,
    interleavedDecryptOracle_nil, runWith_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ =>
    PMF.bind_congr_on_support _ _ _ fun ⟨⟨⟨m₀, m₁⟩, state⟩, ⟨⟩⟩ _ => ?_
  cases valid n keys.1 m₀ m₁ <;>
    simp [interleavedDecryptOracle_singleton, runWith_norm, pmf_norm, PMF.map]

/-- **Interleaved multi-challenge CCA security implies single-challenge 1CCA security**
([BonehShoup2023], Section 12.1, Definition 12.2, printed p. 468). -/
theorem INDCCA2InterleavedOn.indcca2On {Msg Out : Type}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encMsg : Msg ↪ List Bool} {encOut : Out ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encrypt : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decrypt : ℕ → List Bool → List Bool → Option Out}
    (h : INDCCA2InterleavedOn valid encMsg encOut keyGen encrypt decrypt) :
    INDCCA2On valid encMsg encOut keyGen encrypt decrypt := fun adversary hA => by
  simpa only [eval_interleavedCca2GameOn_toInterleaved] using
    h adversary.toInterleaved (isPPT_toInterleaved hA)

end Cslib.Crypto.Encryption
