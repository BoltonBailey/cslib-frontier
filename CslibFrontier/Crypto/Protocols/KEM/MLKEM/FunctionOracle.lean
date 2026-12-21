/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.WordBridge
public import CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.QueryBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.CoinTape.Substitution
import CslibFrontier.Foundations.Control.Monad.StateT
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Marginal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level ML-KEM random-oracle IND-CCA2 game, PPT simulator, and saved-coin bridge

This module states the classical-ROM IND-CCA2 experiment for the ML-KEM-style transform
`MLKEMTransform` on the word-level PKE family `WordPKE` (`mlkemRomIndCcaGameWord`,
`MLKEMROMINDCCA`), gives the polynomial-time simulator that runs an `MLKEMWordOp` adversary against
the word-level FO oracles `CCAOp` (`mlkemToFoWordAdversary`, `isOraclePPT_mlkemToFoWordAdversary`),
and identifies the word game at each parameter with the typed game `mlkemRoIndCcaGame` of
`CslibFrontier.Crypto.Protocols.KEM.MLKEM.FOTransform` played by the saved-coin replay of the
adversary (`exists_mlkemSavedCoins`, `eval_mlkemRomIndCcaGameWord_eq`). These are the word-level
game, the reduction's efficiency certificate, and the typed bridge from which the asymptotic ML-KEM
IND-CCA2 theorem (#5204) is assembled; the semantic simulation of `mlkemToFoWordAdversary` against
`WordPKE.romIndCcaGameWord` is not proved here.

The ROM IND-CCA game is the KEM game of [HofheinzHoevelmannsKiltz2017], §2.2, Definition 2.4 and
Figure 4, with the two random oracles `G(m ‖ H(pk))` and `J(z ‖ c)` of the implicit-rejection
transform underlying ML-KEM ([NISTFIPS203], §6, Algorithms 16–18, and §7, Algorithms 19–21, which
specify the algorithms but no security game). The typed caches are represented as word caches
(`mlkemCacheRep`) by `CslibFrontier.Languages.Probabilistic.RandomOracle.Represents`.

## Model boundary

The word-level experiment deviates from FIPS 203 byte strings in the following deliberate ways:

* pairs `m ‖ H(ek)` and `z ‖ c` are the framed pair encoding `encMLKEMPair`, not byte
  concatenation;
* `G` returns the pair `(K, r)` of a key and encryption coins directly, rather than a 32-byte seed
  expanded by `PRF` and `SamplePolyCBD`;
* `G` answers only canonical pairs `encMLKEMPair (m, h)` with `|m| = msgLen n` and `|h| = hkLen n`,
  and `J` only canonical pairs `encMLKEMPair (z, c)` with `|z| = seedLen n` and `|c| ≤ ctLen n`;
  any other query is answered with `[]` and leaves the caches unchanged;
* decapsulation rejects a word longer than `ctLen n` before any oracle call, answering `[]`;
* `H` is a fixed function of the public key, and the bridge requires
  `(H n pk).length = hkLen n` so that honest encapsulation queries `G` inside its domain;
* `MLKEMROMINDCCA` compares the two worlds `b = false` and `b = true`, so its advantage is twice
  the hidden-bit advantage `|Pr[b' = b] - 1/2|`.

## Implementation notes

* **Query validity structures**: `ValidMLKEMGQuery` and `ValidMLKEMJQuery` package the decoded
  canonicality and length invariants of `isMLKEMGQuery` and `isMLKEMJQuery` as named `Prop` fields
  (`isMLKEMGQuery_eq_true_iff`, `isMLKEMJQuery_eq_true_iff`) used across both this module and
  `CslibFrontier.Crypto.Protocols.KEM.MLKEM.Security`.
* **Simulator resource invariant**: `MLKEMWordCachesBounded` and `MLKEMWordStepBound` capture the
  per-call cache-value and reply-length bounds needed by
  `run_interpret_preprocess_open_of_polyBounded` in `isOraclePPT_mlkemToFoWordAdversary`.
* **Saved-coin bridge**: `mlkemCacheRep` and `mlkemTypedQuery` connect each word-level oracle call
  to its typed counterpart via `RandomOracle.Represents`, identifying `mlkemRomIndCcaGameWord` with
  `mlkemRoIndCcaGame` under `mlkemSavedCoinAdversary`.

## Main definitions

* `Cslib.Crypto.MLKEM.MLKEMWordRO`, `Cslib.Crypto.MLKEM.MLKEMWordOp`: the word random oracles
  `G`, `J` and the adversary operations `G`, `J`, `decaps`.
* `Cslib.Crypto.MLKEM.encMLKEMWordCache`: the encoding of the word caches `MLKEMROCache` over
  words.
* `Cslib.Crypto.MLKEM.ValidMLKEMGQuery`, `Cslib.Crypto.MLKEM.ValidMLKEMJQuery`: named canonicality
  and length invariants for word-level `G` and `J` queries.
* `Cslib.Crypto.MLKEM.mlkemGSample`: the lazy sampler of `G`, a uniform key and uniform coins.
* `Cslib.Crypto.MLKEM.mlkemWordRO`, `Cslib.Crypto.MLKEM.mlkemKeyGenWord`,
  `Cslib.Crypto.MLKEM.mlkemEncapsWord`, `Cslib.Crypto.MLKEM.mlkemDecapsWord`,
  `Cslib.Crypto.MLKEM.mlkemCcaFunctionOracle`: the word-level transform and its oracles.
* `Cslib.Crypto.MLKEM.mlkemRomIndCcaGameWord`, `Cslib.Crypto.MLKEM.MLKEMROMINDCCA`: the word-level
  ROM IND-CCA2 experiment and security notion.
* `Cslib.Crypto.MLKEM.mlkemToFoWordHandler`, `Cslib.Crypto.MLKEM.mlkemToFoWordAdversary`: the
  simulator running an `MLKEMWordOp` adversary against the FO oracles `CCAOp`.
* `Cslib.Crypto.MLKEM.mlkemCacheRep`, `Cslib.Crypto.MLKEM.mlkemTypedQuery`,
  `Cslib.Crypto.MLKEM.mlkemSavedCoinAdversary`, `Cslib.Crypto.MLKEM.MLKEMReplays`: the typed view
  of a coin-tape replay.

## Main results

* `Cslib.Crypto.MLKEM.isOraclePPT_mlkemToFoWordAdversary`: the simulator is a uniform strict oracle
  PPT adversary.
* `Cslib.Crypto.MLKEM.mlkemSavedCoinAdversary_queryBounds`: the typed view makes polynomially many
  queries.
* `Cslib.Crypto.MLKEM.exists_mlkemSavedCoins`: every uniform strict oracle PPT adversary has a
  saved-coin replay machine.
* `Cslib.Crypto.MLKEM.eval_mlkemRomIndCcaGameWord_eq`: the word game is the typed game played by
  the saved-coin replay.
* `Cslib.Crypto.MLKEM.represents_mlkemRo_G`, `Cslib.Crypto.MLKEM.represents_mlkemRo_J`: one call of
  the typed lazy oracles `G`, `J` represents the function oracle `mlkemWordRO` at the canonical
  word.

## References

* [D. Hofheinz, K. Hövelmanns, E. Kiltz, *A Modular Analysis of the Fujisaki–Okamoto
  Transformation*][HofheinzHoevelmannsKiltz2017], §2.2, Definition 2.4 and Figure 4.
* [NIST, *Module-Lattice-Based Key-Encapsulation Mechanism Standard*][NISTFIPS203], §6
  (Algorithms 16–18) and §7 (Algorithms 19–21).
-/

public section

open Cslib Cslib.Crypto Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.FujisakiOkamoto
open Cslib.Probability Cslib.Probability.PMF
open Cslib.RandomOracle (Represents Represents.pure Represents.bind Represents.map_left
  Represents.map_right Represents.congr_fun represents_zoomMemoize)
open Turing.MultiTapeTM

namespace Cslib.Crypto.MLKEM

/-- The two random oracles of the word-level `MLKEMTransform` experiment: `G(m ‖ H(pk))` and
`J(z ‖ c)`. -/
inductive MLKEMWordRO where
  /-- Key/coin derivation oracle `G`. -/
  | G
  /-- Implicit-rejection oracle `J`. -/
  | J
  deriving DecidableEq

instance : Fintype MLKEMWordRO := ⟨{.G, .J}, fun x => by cases x <;> simp⟩

/-- Oracle operations of a word-level `MLKEMTransform` ROM IND-CCA2 adversary. -/
inductive MLKEMWordOp where
  /-- Query `G`. -/
  | G
  /-- Query `J`. -/
  | J
  /-- Query decapsulation. -/
  | decaps
  deriving DecidableEq

instance : Fintype MLKEMWordOp := ⟨{.G, .J, .decaps}, fun x => by cases x <;> simp⟩

instance : FinEnum MLKEMWordOp :=
  FinEnum.ofList [.G, .J, .decaps] (fun x => by cases x <;> simp)

/-- Canonical encoding of a pair `(a, b)` of words: the first component is framed, the second is
appended raw (`encProd encBits encBits`). -/
abbrev encMLKEMPair : List Bool × List Bool ↪ List Bool := encProd encBits encBits

/-- Total decoder for `encMLKEMPair`. -/
@[expose] def mlkemPairDecoder : Decoder encMLKEMPair := Decoder.bits.pair Decoder.bits

/-- Word-level `G` query domain test: canonical `encMLKEMPair (m, h)` with `|m| = msgLen n` and
`|h| = hkLen n`. -/
@[expose] def isMLKEMGQuery (P : WordPKE) (hkLen : ℕ → ℕ) (n : ℕ) (w : List Bool) : Bool :=
  let p := mlkemPairDecoder.decode w
  encMLKEMPair p == w && p.1.length == P.msgLen n && p.2.length == hkLen n

/-- Word-level `J` query domain test: canonical `encMLKEMPair (z, c)` with `|z| = seedLen n` and
`|c| ≤ ctLen n`. -/
@[expose] def isMLKEMJQuery (P : WordPKE) (seedLen : ℕ → ℕ) (n : ℕ) (w : List Bool) : Bool :=
  let p := mlkemPairDecoder.decode w
  encMLKEMPair p == w && p.1.length == seedLen n && decide (p.2.length ≤ P.ctLen n)

/-- Canonicality and component-length invariants of a valid word-level `G` query. -/
structure ValidMLKEMGQuery (P : WordPKE) (hkLen : ℕ → ℕ) (n : ℕ) (w : List Bool) : Prop where
  /-- `w` equals the canonical pair encoding of its decoded pair. -/
  canonical : encMLKEMPair (mlkemPairDecoder.decode w) = w
  /-- The decoded message has length `P.msgLen n`. -/
  msg_length : (mlkemPairDecoder.decode w).1.length = P.msgLen n
  /-- The decoded public-key hash has length `hkLen n`. -/
  hk_length : (mlkemPairDecoder.decode w).2.length = hkLen n

/-- Canonicality and component-length invariants of a valid word-level `J` query. -/
structure ValidMLKEMJQuery (P : WordPKE) (seedLen : ℕ → ℕ) (n : ℕ) (w : List Bool) : Prop where
  /-- `w` equals the canonical pair encoding of its decoded pair. -/
  canonical : encMLKEMPair (mlkemPairDecoder.decode w) = w
  /-- The decoded seed has length `seedLen n`. -/
  seed_length : (mlkemPairDecoder.decode w).1.length = seedLen n
  /-- The decoded ciphertext has length at most `P.ctLen n`. -/
  ct_length : (mlkemPairDecoder.decode w).2.length ≤ P.ctLen n

theorem isMLKEMGQuery_eq_true_iff {P : WordPKE} {hkLen : ℕ → ℕ} {n : ℕ} {w : List Bool} :
    isMLKEMGQuery P hkLen n w = true ↔ ValidMLKEMGQuery P hkLen n w := by
  simp only [isMLKEMGQuery, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

theorem isMLKEMJQuery_eq_true_iff {P : WordPKE} {seedLen : ℕ → ℕ} {n : ℕ} {w : List Bool} :
    isMLKEMJQuery P seedLen n w = true ↔ ValidMLKEMJQuery P seedLen n w := by
  simp only [isMLKEMJQuery, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩⟩

/-- Encoding of the word caches as the framed tuple of the `G` cache (keys and values
`encMLKEMPair (m, h)` and `encMLKEMPair (k, r)`) and the `J` cache (keys `encMLKEMPair (z, c)`,
values raw key words), in this field order. -/
enc_structure encMLKEMWordCache : MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool)
    (List Bool) (List Bool) where
  gCache : (encMemoCache encMLKEMPair encMLKEMPair), jCache : (encMemoCache encMLKEMPair encBits)

/-- The lazy sampler of `G` at parameter `n`: a uniform key of length `keyLen n` and uniform coins
of length `coinLen n`. -/
@[expose] noncomputable def mlkemGSample (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let k ← BitString.sampleList (keyLen n)
  let r ← BitString.sampleList (P.coinLen n)
  pure (k, r)

/-- Lazily sampled `(G, J)` word random oracles at parameter `n`. -/
@[expose] noncomputable def mlkemWordRO (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) :
    MLKEMWordRO × List Bool →
      StateT (MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
        ProbComp (List Bool)
  | (.G, w) =>
    if isMLKEMGQuery P hkLen n w then
      encMLKEMPair <$> RandomOracle.zoomStateT MLKEMROCache.gCache
        (fun st c => { st with gCache := c })
        (memoize (fun _ => mlkemGSample P keyLen n) (mlkemPairDecoder.decode w))
    else pure []
  | (.J, w) =>
    if isMLKEMJQuery P seedLen n w then
      RandomOracle.zoomStateT MLKEMROCache.jCache (fun st c => { st with jCache := c })
        (memoize (fun _ => BitString.sampleList (keyLen n)) (mlkemPairDecoder.decode w))
    else pure []

/-- Run a word program against `mlkemWordRO`. -/
@[expose] noncomputable def withMLKEMRO (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    {α : Type} (prog : FunctionOracleComp MLKEMWordRO α) :
    StateT (MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
      ProbComp α :=
  OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (mlkemWordRO P hkLen seedLen keyLen n)) prog

/-- Word-level `MLKEMTransform.keyGenWith`: samples `(pk, sk) ← P.keyGen n` and seed `z`. -/
@[expose] noncomputable def mlkemKeyGenWord (P : WordPKE) (seedLen : ℕ → ℕ)
    (H : ℕ → List Bool → List Bool) (n : ℕ) :
    ProbComp (List Bool ×
      MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool)) := do
  let (pk, sk) ← P.keyGen n
  let z ← BitString.sampleList (seedLen n)
  return (pk, { sk := sk, pk := pk, pkHash := H n pk, seed := z })

/-- Word-level `MLKEMTransform.encapsWith`: samples `m`, queries `(K, r) = G(m, H(pk))`, and
outputs `(Enc(pk, m; r), K)`. -/
@[expose] noncomputable def mlkemEncapsWord (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (keyLen : ℕ → ℕ) (n : ℕ) (pk : List Bool) :
    FunctionOracleComp MLKEMWordRO (List Bool × List Bool) := do
  let m ← ProbOracleComp.sample (BitString.sampleList (P.msgLen n))
  let w ← ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
    (.G, encMLKEMPair (m, H n pk))
  let (k, r) := mlkemPairDecoder.decode w
  return (P.encDet n pk m (r.take (P.coinLen n)), k.take (keyLen n))

/-- Word-level `MLKEMTransform.decapsWith`: rejects words longer than `ctLen n`, decrypts with
`(P.toExplicitCoin n).dec`, checks re-encryption against `G(m', H(pk))`, and rejects implicitly
via `J(z, c)`. -/
@[expose] noncomputable def mlkemDecapsWord (P : WordPKE) (keyLen : ℕ → ℕ) (n : ℕ)
    (dk : MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool))
    (c : List Bool) :
    FunctionOracleComp MLKEMWordRO (Option (List Bool)) :=
  if c.length ≤ P.ctLen n then
    match (P.toExplicitCoin n).dec dk.sk c with
    | none =>
      (some ∘ List.take (keyLen n)) <$>
        ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
          (.J, encMLKEMPair (dk.seed, c))
    | some m' => do
      let w ← ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
        (.G, encMLKEMPair (m', dk.pkHash))
      let (k', r') := mlkemPairDecoder.decode w
      if P.encDet n dk.pk m' (r'.take (P.coinLen n)) = c then
        return some (k'.take (keyLen n))
      else
        (some ∘ List.take (keyLen n)) <$>
          ProbOracleComp.query (spec := fun _ : MLKEMWordRO × List Bool => List Bool)
            (.J, encMLKEMPair (dk.seed, c))
  else pure none

/-- Adversary oracle handler in `mlkemRomIndCcaGameWord`: `G` and `J` are `mlkemWordRO`, and
decapsulation answers the challenge ciphertext `cStar` with `[]` and any other word with the
`encSilentOption` encoding of `mlkemDecapsWord`. -/
@[expose] noncomputable def mlkemCcaFunctionOracle (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    (n : ℕ) (dk : MLKEMTransform.DecapsKey (List Bool) (List Bool) (List Bool) (List Bool))
    (cStar : List Bool) (request : MLKEMWordOp × List Bool) :
    StateT (MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
      ProbComp (List Bool) :=
  match request with
  | (.G, w) => mlkemWordRO P hkLen seedLen keyLen n (.G, w)
  | (.J, w) => mlkemWordRO P hkLen seedLen keyLen n (.J, w)
  | (.decaps, c) =>
    if c = cStar then pure []
    else encSilentOption encBits <$>
      withMLKEMRO P hkLen seedLen keyLen n (mlkemDecapsWord P keyLen n dk c)

/-- **The word-level ROM IND-CCA2 experiment for `MLKEMTransform`**: the KEM game of
[HofheinzHoevelmannsKiltz2017], §2.2, Definition 2.4 and Figure 4, with the oracles `G` and `J`
of `mlkemWordRO`, the punctured decapsulation oracle `mlkemCcaFunctionOracle`, and challenge
`encKEMChallenge (pk, K_b, c*)` where `K_false` is the encapsulated key and `K_true` is uniform.
See the module docstring for the word-level model boundary. -/
@[expose] noncomputable def mlkemRomIndCcaGameWord (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool)
    (b : Bool) (n : ℕ) : ProbComp Bool := do
  let (pk, dk) ← mlkemKeyGenWord P seedLen H n
  let ((cStar, kReal), st) ← (withMLKEMRO P hkLen seedLen keyLen n
    (mlkemEncapsWord P H keyLen n pk)).run {}
  let kRand ← BitString.sampleList (keyLen n)
  let (guess, _) ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (mlkemCcaFunctionOracle P hkLen seedLen keyLen n dk cStar))
    (A n (Encryption.encKEMChallenge (pk, if b then kRand else kReal, cStar)))).run st
  return guess

/-- **Random-oracle IND-CCA2 security of the word-level `MLKEMTransform` family** against
uniform strict oracle PPT adversaries: the two worlds of `mlkemRomIndCcaGameWord` are
indistinguishable (so the advantage is twice the hidden-bit advantage). See the module docstring
for the word-level model boundary. -/
@[expose] def MLKEMROMINDCCA (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A false n))
    (fun A n => ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A true n))
    (IsOraclePPT encBool)

/-- Total decoder for `Encryption.encKEMChallenge` bitstring words. -/
@[expose] def mlkemChallengeDecoder : Decoder Encryption.encKEMChallenge :=
  Decoder.bits.pair (Decoder.bits.pair Decoder.bits)

/-- Open handler translating `MLKEMWordOp` calls into `CCAOp` calls for `WordPKE.romIndCcaGameWord`:
a `G` query `(m, h)` with `h = H(pk)` is answered from the FO oracles `G(m)` and
`H(false, m, Enc(pk, m; r))`, any other `G` query and every `J` query from the private caches of
`mlkemWordRO`, and decapsulation from the FO decapsulation oracle. -/
@[expose] noncomputable def mlkemToFoWordHandler (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (caller : ℕ × List Bool) (request : MLKEMWordOp × List Bool)
    (st : MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    FunctionOracleComp CCAOp
      (List Bool ×
        MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :=
  let n := caller.1
  let pk := (mlkemChallengeDecoder.decode caller.2).1
  match request with
  | (.G, w) =>
    let mh := mlkemPairDecoder.decode w
    if isMLKEMGQuery P hkLen n w && mh.2 == H n pk then do
      let r ← List.take (P.coinLen n) <$>
        ProbOracleComp.query (spec := fun _ : CCAOp × List Bool => List Bool) (.G, mh.1)
      let k ← List.take (keyLen n) <$>
        ProbOracleComp.query (spec := fun _ : CCAOp × List Bool => List Bool)
          (.H, encHQuery (false, mh.1, P.encDet n pk mh.1 r))
      return (encMLKEMPair (k, r), st)
    else ProbOracleComp.sample (mlkemWordRO P hkLen seedLen keyLen n (.G, w) st)
  | (.J, w) => ProbOracleComp.sample (mlkemWordRO P hkLen seedLen keyLen n (.J, w) st)
  | (.decaps, c) => do
    let reply ← List.take (keyLen n + 1) <$>
      ProbOracleComp.query (spec := fun _ : CCAOp × List Bool => List Bool) (.decaps, c)
    return (reply, st)

/-- `CCAOp` adversary wrapping an `MLKEMWordOp` adversary via `mlkemToFoWordHandler`. -/
@[expose] noncomputable def mlkemToFoWordAdversary (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool) :
    ℕ → List Bool → FunctionOracleComp CCAOp Bool := fun n ch => do
  let res ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
      (mlkemToFoWordHandler P H hkLen seedLen keyLen (n, ch))) (A n ch)).run {}
  return res.1

/-! ### Efficiency of the simulator -/

section Efficiency

/-- The `G` and `J` caches of the word-level experiment: `MLKEMROCache` over words. -/
private abbrev WCache : Type :=
  MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)

/-- The word caches hold values of size at most linear in `V`. -/
private structure MLKEMWordCachesBounded (V : ℕ) (st : WCache) : Prop where
  gCache_le : ∀ e ∈ st.gCache, (encMLKEMPair e.2).length ≤ 3 * V + 2
  jCache_le : ∀ e ∈ st.jCache, e.2.length ≤ V

/-- Single-step invariant preserved by `mlkemWordRO` and `mlkemToFoWordHandler`: cache value
bounds are preserved, the reply length is linear in `|w| + V`, and cache encoding growth is
bounded by the same linear budget. -/
private structure MLKEMWordStepBound (V : ℕ) (w : List Bool) (st : WCache)
    (res : List Bool × WCache) : Prop where
  caches : MLKEMWordCachesBounded V res.2
  reply_le : res.1.length ≤ 8 * w.length + 12 * V + 14
  cache_le : (encMLKEMWordCache res.2).length ≤
    (encMLKEMWordCache st).length + 8 * w.length + 12 * V + 14

private theorem mlkemWordRO_support (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (o : MLKEMWordRO) (w : List Bool) (st : WCache) {V : ℕ} (hcoin : P.coinLen n ≤ V)
    (hkey : keyLen n ≤ V) (hinv : MLKEMWordCachesBounded V st) (res : List Bool × WCache)
    (hres : res ∈ (ProbComp.eval (mlkemWordRO P hkLen seedLen keyLen n (o, w) st)).support) :
    MLKEMWordStepBound V w st res := by
  cases o <;> simp only [mlkemWordRO] at hres <;> split_ifs at hres with hq
  · supp_cases hres [StateT.map_apply, RandomOracle.eval_zoomStateT_memoize] with
      ⟨_, ⟨⟨kr, g'⟩, hg', rfl⟩, rfl⟩
    obtain ⟨_, hg'', hgrow⟩ := memoize_call_size_le _ _ _ _ _ _ hinv.gCache_le (fun p hp => by
      supp_cases hp [mlkemGSample] with ⟨k, hk, r, hr, rfl⟩
      enc_len [BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hk),
        BitString.length_of_mem_support_uniformList (BitString.eval_sampleList _ ▸ hr)]) _ hg'
    rw [(isMLKEMGQuery_eq_true_iff.mp hq).canonical] at hgrow
    exact ⟨⟨hg'', hinv.jCache_le⟩, by lia, by enc_len [encMLKEMWordCache_apply] at hgrow ⊢⟩
  · exact (by simpa [StateT.pure_apply] using hres : res = ([], st)) ▸ ⟨hinv, by simp, by lia⟩
  · supp_cases hres [RandomOracle.eval_zoomStateT_memoize] with ⟨⟨k, j'⟩, hj', rfl⟩
    obtain ⟨hval, hj'', hgrow⟩ := memoize_call_size_le encMLKEMPair encBits _ _ _ V
      (by simpa only [encBits_apply] using hinv.jCache_le) (fun v hv => by
        simpa only [encBits_apply, BitString.length_of_mem_support_uniformList
          (BitString.eval_sampleList _ ▸ hv)] using hkey) _ hj'
    simp only [encBits_apply, (isMLKEMJQuery_eq_true_iff.mp hq).canonical] at hval hj'' hgrow
    exact ⟨⟨hinv.gCache_le, hj''⟩, by lia, by enc_len [encMLKEMWordCache_apply] at hgrow ⊢⟩
  · exact (by simpa [StateT.pure_apply] using hres : res = ([], st)) ▸ ⟨hinv, by simp, by lia⟩

private theorem mlkemToFoWordHandler_support (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (caller : ℕ × List Bool) (request : MLKEMWordOp × List Bool)
    (st : WCache) {V : ℕ} (hcoin : P.coinLen caller.1 ≤ V) (hkey : keyLen caller.1 ≤ V)
    (hinv : MLKEMWordCachesBounded V st) (result : List Bool × WCache)
    (hresult : result ∈
      OracleComp.support (mlkemToFoWordHandler P H hkLen seedLen keyLen caller request st)) :
    MLKEMWordStepBound V request.2 st result := by
  rcases request with ⟨_ | _ | _, w⟩ <;> simp only [mlkemToFoWordHandler] at hresult
  · split_ifs at hresult
    · supp_cases hresult with ⟨r, ⟨r0, -, rfl⟩, k, ⟨k0, -, rfl⟩, rfl⟩
      exact ⟨hinv, by enc_len [List.length_take], by lia⟩
    · exact mlkemWordRO_support P hkLen seedLen keyLen caller.1 .G w st hcoin hkey hinv _
        (ProbOracleComp.support_sample _ ▸ hresult)
  · exact mlkemWordRO_support P hkLen seedLen keyLen caller.1 .J w st hcoin hkey hinv _
      (ProbOracleComp.support_sample _ ▸ hresult)
  · supp_cases hresult with ⟨reply, ⟨r0, -, rfl⟩, rfl⟩
    exact ⟨hinv, by grind [List.length_take_le], by lia⟩

/-- Inputs of one simulator call: caller `(n, challenge)`, operation and payload, and the word
caches. -/
private abbrev HIn : Type := (ℕ × List Bool) × (MLKEMWordOp × List Bool) × WCache

/-- Input encoding of one simulator call: caller `(1ⁿ, challenge)`, operation and payload, and the
word caches. -/
private abbrev hEnc : HIn ↪ List Bool :=
  encHandlerCall (encProd encUnary encBits) (encFinEnum MLKEMWordOp) encMLKEMWordCache

/-- The domain tests of `G` and `J` are polynomial-time. -/
private theorem computableInPolyTime_isMLKEMQuery {P : WordPKE} (hP : P.IsEfficient)
    {hkLen seedLen : ℕ → ℕ} (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary) :
    ComputableInPolyTime (fun x : HIn => isMLKEMGQuery P hkLen x.1.1 x.2.1.2) hEnc encBool ∧
      ComputableInPolyTime (fun x : HIn => isMLKEMJQuery P seedLen x.1.1 x.2.1.2) hEnc encBool := by
  obtain ⟨hmsg, _, hct, _, _, _⟩ := hP
  have := mlkemPairDecoder.computableInPolyTime
  have hcanon : ComputableInPolyTime
      (fun x : HIn => encMLKEMPair (mlkemPairDecoder.decode x.2.1.2) == x.2.1.2) hEnc encBool :=
    ComputableInPolyTime.beq (by polytime) (by polytime)
  exact ⟨(hcanon.bool_and' (by polytime)).bool_and' (by polytime),
    (hcanon.bool_and' (by polytime)).bool_and' (by polytime)⟩

/-- One call of `mlkemWordRO` on a computed request and cache is uniform strict PPT. -/
private theorem isPPTOn_mlkemWordRO {P : WordPKE} (hP : P.IsEfficient)
    {hkLen seedLen keyLen : ℕ → ℕ} (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkey : ComputableInPolyTime keyLen encUnary encUnary) (o : MLKEMWordRO) :
    IsPPTOn hEnc (encProd encBits encMLKEMWordCache)
      (fun x : HIn =>
        mlkemWordRO P hkLen seedLen keyLen x.1.1 (o, x.2.1.2) x.2.2) := by
  have := hP.coinLen
  have := mlkemPairDecoder.computableInPolyTime
  obtain ⟨hG, hJ⟩ := computableInPolyTime_isMLKEMQuery hP hhk hseed
  have hnil : IsPPTOn hEnc (encProd encBits encMLKEMWordCache) fun x : HIn => pure ([], x.2.2) := by
    realize_ppt
  cases o
  · refine (IsPPTOn.cond hG ((IsPPTOn.memoize (keyEncoding := encMLKEMPair)
      (valueEncoding := encMLKEMPair) (compute := fun x _ => mlkemGSample P keyLen x.1.1)
      (query := fun x => mlkemPairDecoder.decode x.2.1.2) (cache := fun x => x.2.2.gCache)
      (by realize_ppt [mlkemGSample]) (by polytime) (by polytime)).map_with
      (f := fun x p => (encMLKEMPair p.1, { x.2.2 with gCache := p.2 })) (by polytime))
      hnil).congr fun x => by
        split_ifs <;> simp [mlkemWordRO, *, RandomOracle.zoomStateT, StateT.map_apply,
          StateT.pure_apply, bind_pure_comp]
  · refine (IsPPTOn.cond hJ ((IsPPTOn.memoize (keyEncoding := encMLKEMPair)
      (valueEncoding := encBits) (compute := fun x _ => BitString.sampleList (keyLen x.1.1))
      (query := fun x => mlkemPairDecoder.decode x.2.1.2) (cache := fun x => x.2.2.jCache)
      (by realize_ppt) (by polytime) (by polytime)).map_with
      (f := fun x p => (p.1, { x.2.2 with jCache := p.2 })) (by polytime))
      hnil).congr fun x => by
        split_ifs <;> simp [mlkemWordRO, *, RandomOracle.zoomStateT, StateT.pure_apply,
          bind_pure_comp]

/-- **Polynomial-time reduction wrapper**: if `A` is a uniform strict oracle PPT adversary
against `MLKEMWordOp`, then `mlkemToFoWordAdversary P H hkLen seedLen keyLen A` is a uniform
strict oracle PPT adversary against `CCAOp`. -/
theorem isOraclePPT_mlkemToFoWordAdversary {P : WordPKE} (hP : P.IsEfficient)
    {H : ℕ → List Bool → List Bool}
    (hH : ComputableInPolyTime (fun p : ℕ × List Bool => H p.1 p.2)
      (encProd encUnary encBits) encBits)
    {hkLen seedLen keyLen : ℕ → ℕ}
    (hhk : ComputableInPolyTime hkLen encUnary encUnary)
    (hseed : ComputableInPolyTime seedLen encUnary encUnary)
    (hkey : ComputableInPolyTime keyLen encUnary encUnary)
    {A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool} (hA : IsOraclePPT encBool A) :
    IsOraclePPT encBool (mlkemToFoWordAdversary P H hkLen seedLen keyLen A) := by
  have ⟨_, hcoinLen, _, _, hencDet, _⟩ := hP
  have := mlkemPairDecoder.computableInPolyTime
  have := mlkemChallengeDecoder.computableInPolyTime
  have hG := isPPTOn_mlkemWordRO hP hhk hseed hkey .G
  have hJ := isPPTOn_mlkemWordRO hP hhk hseed hkey .J
  have hisG := (computableInPolyTime_isMLKEMQuery hP hhk hseed).1
  exact (IsOraclePPTOn.bind_with
    (hA.on.run_interpret_preprocess_open_of_polyBounded (prepare := id) (initial := fun _ => {})
      (resources := fun c w => 8 * w.length + 12 * (P.coinLen c.1 + keyLen c.1) + 14) .id'
      ((IsOraclePPTOn.finite_cases (output := encProd encBits encMLKEMWordCache)
        (tagEncoding := encFinEnum MLKEMWordOp) (tag := fun x => x.2.1.1)
        (branch := fun op x =>
          mlkemToFoWordHandler P H hkLen seedLen keyLen x.1 (op, x.2.1.2) x.2.2)
        (by polytime) fun op => by
          cases op <;> realize_ppt [mlkemToFoWordHandler]).congr fun _ _ _ _ => rfl)
      (.const _) (fun c st => MLKEMWordCachesBounded (P.coinLen c.1 + keyLen c.1) st)
      (fun _ => ⟨by simp, by simp⟩) (ComputableInPolyTime.polyBounded (by polytime))
      fun c req st hst res hres =>
        let h := mlkemToFoWordHandler_support P H hkLen seedLen keyLen c req st
          (Nat.le_add_right _ _) (Nat.le_add_left _ _) hst res hres
        ⟨h.caches, h.reply_le, by linarith [h.cache_le]⟩)
    (by realize_ppt)).isOraclePPT

end Efficiency

/-! ### Typed view of a coin-tape replay -/

/-- Key embedding `(m, h)` for `G` cache entries from typed bitstrings to `List Bool` pairs. -/
@[expose] def mlkemGKeyEmb (mLen hkLen : ℕ) :
    BitString mLen × BitString hkLen ↪ List Bool × List Bool :=
  (BitString.ofFnEmb mLen).prodMap (BitString.ofFnEmb hkLen)

/-- Key embedding `(z, c)` for `J` cache entries from typed types to `List Bool` pairs. -/
@[expose] def mlkemJKeyEmb (P : WordPKE) (zLen n : ℕ) :
    BitString zLen × P.Ciphertext n ↪ List Bool × List Bool :=
  (BitString.ofFnEmb zLen).prodMap (Function.Embedding.subtype _)

/-- The typed caches `MLKEMROCache` of the game at parameter `n` as word caches. -/
@[expose] def mlkemCacheRep (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (st : MLKEMROCache (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n))) :
    MLKEMROCache (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  gCache := st.gCache.map fun e =>
    (mlkemGKeyEmb (P.msgLen n) (hkLen n) e.1, Prod.map List.ofFn List.ofFn e.2)
  jCache := st.jCache.map fun e => (mlkemJKeyEmb P (seedLen n) n e.1, List.ofFn e.2)

/-- Single-query word-to-typed translator from `MLKEMWordOp` into typed `MLKEMROResp`. -/
@[expose] noncomputable def mlkemTypedQuery (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ) :
    MLKEMWordOp → List Bool →
      OracleComp (MLKEMROResp (M := BitString (P.msgLen n)) (Hk := BitString (hkLen n))
        (Z := BitString (seedLen n)) (CT := P.Ciphertext n) (BitString (P.coinLen n))
        (BitString (keyLen n))) (List Bool)
  | .G, w =>
    if isMLKEMGQuery P hkLen n w then
      let p := mlkemPairDecoder.decode w
      (fun kr : BitString (keyLen n) × BitString (P.coinLen n) =>
        encMLKEMPair (List.ofFn kr.1, List.ofFn kr.2)) <$>
        OracleComp.query (spec := MLKEMROResp (M := BitString (P.msgLen n))
          (Hk := BitString (hkLen n)) (Z := BitString (seedLen n)) (CT := P.Ciphertext n)
          (BitString (P.coinLen n)) (BitString (keyLen n)))
          (MLKEMROQuery.G (BitString.ofList _ p.1, BitString.ofList _ p.2))
    else pure []
  | .J, w =>
    if isMLKEMJQuery P seedLen n w then
      let p := mlkemPairDecoder.decode w
      List.ofFn <$>
        OracleComp.query (spec := MLKEMROResp (M := BitString (P.msgLen n))
          (Hk := BitString (hkLen n)) (Z := BitString (seedLen n)) (CT := P.Ciphertext n)
          (BitString (P.coinLen n)) (BitString (keyLen n)))
          (MLKEMROQuery.J (BitString.ofList _ p.1, P.toCiphertext n p.2))
    else pure []
  | .decaps, w =>
    if w.length ≤ P.ctLen n then
      (fun k => encSilentOption encBits (Option.map List.ofFn k)) <$>
        OracleComp.query (spec := MLKEMROResp (M := BitString (P.msgLen n))
          (Hk := BitString (hkLen n)) (Z := BitString (seedLen n)) (CT := P.Ciphertext n)
          (BitString (P.coinLen n)) (BitString (keyLen n)))
          (MLKEMROQuery.decaps (P.toCiphertext n w))
    else pure []

/-- Typed adversary executing a `MultiTapePTM` with pre-sampled saved coin tape. -/
@[expose] noncomputable def mlkemSavedCoinAdversary (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (c d keyC keyD n : ℕ) :
    MLKEMRandomizedROAdversary (List Bool) (BitString (P.msgLen n)) (BitString (P.coinLen n))
      (BitString (hkLen n)) (BitString (seedLen n)) (P.Ciphertext n) (BitString (keyLen n)) where
  Coins := List Bool
  coins := BitString.sampleList (savedCoinBudget c d keyC keyD n)
  run tape := fun ⟨pk, ct, key⟩ =>
    if (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)).length ≤ keyC * (n + 1) ^ keyD then
      Decoder.bool.decode <$> machine.runCoins (mlkemTypedQuery P hkLen seedLen keyLen n)
        (tape.take (c * ((encProd encUnary encBits
          (n, Encryption.encKEMChallenge (pk, List.ofFn key, ct.val))).length + 1) ^ d))
        (encProd encUnary encBits (n, Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)))
    else pure false

/-- Query-budget bound for `mlkemSavedCoinAdversary` against `savedCoinBudget`. -/
theorem mlkemSavedCoinAdversary_queryBounds (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (c d keyC keyD n : ℕ) :
    (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).QueryBounds
      (savedCoinBudget c d keyC keyD n) (savedCoinBudget c d keyC keyD n) := by
  intro ω
  have htotal (ch) : OracleComp.IsQueryBounded
      ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run ω ch)
      (savedCoinBudget c d keyC keyD n) := by
    simp only [mlkemSavedCoinAdversary]
    split_ifs with hlen
    · refine (OracleComp.isCostBounded_map_iff _ _ _).mpr <|
        (_root_.Turing.MultiTapePTM.isCostBounded_runCoins machine _ 1 (fun op w => ?_) _ _).mono <|
          by simpa only [Nat.mul_one] using
            (List.length_take_le _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hlen)
      cases op <;> simp only [mlkemTypedQuery] <;> split <;> first
        | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (.query _)
        | exact .pure _ _
    · exact .pure _ _
  constructor <;> exact fun ch => (htotal ch).of_le fun q => by cases q <;> simp

/-- Saved-coin replay property relating word-level `A` and `MultiTapePTM` `machine` on
arbitrary represented handlers (`RandomOracle.Represents`), on every challenge word of
`WordPKE.challengeWords`. -/
@[expose] def MLKEMReplays (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)
    (A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ) : Prop :=
  ∀ (pk : List Bool) (ct : P.Ciphertext n) (key : BitString (keyLen n)),
    (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val), ()) ∈
      (ProbComp.eval (WordPKE.challengeWords P keyLen n)).support →
    ∀ {σ σ' : Type} (rep : σ' → σ)
      (handler' : (q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
        (BitString (seedLen n)) (P.Ciphertext n)) →
        StateT σ' ProbComp (MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q))
      (handler : MLKEMWordOp × List Bool → StateT σ ProbComp (List Bool)),
      (∀ op w, Represents rep id
        (OracleComp.interpret handler' (mlkemTypedQuery P hkLen seedLen keyLen n op w))
        (handler (op, w))) →
      ∀ s : σ',
        ProbOracleComp.runWith (fun q st => ProbComp.eval (handler q st))
            (A n (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val))) (rep s) =
          (ProbComp.eval (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine
              c d keyC keyD n).coins).bind
            fun ω => (ProbComp.eval ((OracleComp.interpret handler'
              ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run
                ω ⟨pk, ct, key⟩)).run s)).map fun p => (p.1, rep p.2)

/-- Saved-coin extraction theorem for uniform strict oracle PPT `MLKEMWordOp` adversaries. -/
theorem exists_mlkemSavedCoins {P : WordPKE} (hP : P.IsEfficient)
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkLen seedLen : ℕ → ℕ)
    {A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool} (hA : IsOraclePPT encBool A) :
    ∃ (k : ℕ) (Control : Type) (_ : Finite Control)
      (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ),
      ∀ n, MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD := by
  obtain ⟨k, Control, hfinite, machine, c, d, keyC, keyD, hkeys, -, -, hrun⟩ :=
    hA.exists_savedCoins_of_keyGen (WordPKE.isPPTOn_challengeWords hP hkeyLen)
  refine ⟨k, Control, hfinite, machine, c, d, keyC, keyD,
    fun n pk ct key hmem σ σ' rep handler' handler hstep s => ?_⟩
  have hlen := hkeys n _ hmem
  rw [← PMF.map_map_eq_self (ProbOracleComp.runWith _ _ _) (f := Prod.map encBool id)
    (g := Prod.map Decoder.bool.decode id) fun _ => Prod.ext (Decoder.bool.decode_enc _) rfl,
    ← ProbOracleComp.runWith_map, hrun n _ hlen, PMF.map_bind]
  simp only [mlkemSavedCoinAdversary, BitString.eval_sampleList]
  congr 1 with ω : 1
  simp only [hlen, ↓reduceIte, OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
    PMF.map_comp]
  rw [show ((fun p : Bool × σ' => (p.1, rep p.2)) ∘ fun p : List Bool × σ' =>
      (Decoder.bool.decode p.1, p.2)) =
      Prod.map Decoder.bool.decode id ∘ fun p : List Bool × σ' => (p.1, rep p.2) from rfl,
    ← PMF.map_comp]
  congr 1
  have hsub {ι : Type} {sp : OracleSpec ι} (f : MLKEMWordOp × List Bool → OracleComp sp (List Bool))
      (tape inp) : OracleComp.interpret f (machine.runCoins
        (fun op w => OracleComp.query (spec := fun _ : MLKEMWordOp × List Bool => List Bool)
          (op, w)) tape inp) = machine.runCoins (fun op w => f (op, w)) tape inp := by
    simp only [_root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  rw [← hsub (fun q => mlkemTypedQuery P hkLen seedLen keyLen n q.1 q.2),
    ← hsub ProbOracleComp.query, OracleComp.interpret_interpret,
    OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
    ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  simpa only [ProbOracleComp.interpret_query] using
    (OracleComp.run_interpret_map_state _ _ rep (fun q st => hstep q.1 q.2 st) _ s).symm

/-! ### The word game as the typed game -/

section Bridge

variable (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ) (n : ℕ)

private theorem eval_mlkemGSample_eq_bind :
    ProbComp.eval (mlkemGSample P keyLen n) =
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun k =>
        (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).bind fun r =>
          PMF.pure (List.ofFn k, List.ofFn r) := by
  simp [mlkemGSample, BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn, pmf_norm,
    _root_.PMF.map]

/-- One `G` call: the typed lazy oracle at `(m, h)` represents the function oracle `mlkemWordRO` at
the canonical word `encMLKEMPair (m, h)`, replies read as `encMLKEMPair (K, r)`. -/
theorem represents_mlkemRo_G
    (dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (m : BitString (P.msgLen n)) (h : BitString (hkLen n)) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n)
      (fun kr => encMLKEMPair (List.ofFn kr.1, List.ofFn kr.2))
      (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n))) dk' cStar
        (MLKEMROQuery.G (m, h)))
      (mlkemWordRO P hkLen seedLen keyLen n (.G, encMLKEMPair (List.ofFn m, List.ofFn h))) := by
  simp only [mlkemWordRO, isMLKEMGQuery, mlkemPairDecoder.decode_enc, List.length_ofFn,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact (represents_zoomMemoize (instKey := instBEqOfDecidableEq)
    (mlkemCacheRep P hkLen seedLen keyLen n) MLKEMROCache.gCache
    (fun st c => { st with gCache := c }) MLKEMROCache.gCache (fun st c => { st with gCache := c })
    (mlkemGKeyEmb (P.msgLen n) (hkLen n)) (fun kr => (List.ofFn kr.1, List.ofFn kr.2))
    (fun _ => rfl) (fun _ _ => rfl) _ _ (by
      simp [eval_mlkemGSample_eq_bind, Seq.seq, pmf_norm, _root_.PMF.map])
    (m, h)).map_right (g := encMLKEMPair)

/-- One `J` call: the typed lazy oracle at `(z, c)` represents the function oracle `mlkemWordRO` at
the canonical word `encMLKEMPair (z, c)`, replies read by `List.ofFn`. -/
theorem represents_mlkemRo_J
    (dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (z' : BitString (seedLen n)) (c : P.Ciphertext n) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n) List.ofFn
      (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n))) dk' cStar
        (MLKEMROQuery.J (z', c)))
      (mlkemWordRO P hkLen seedLen keyLen n (.J, encMLKEMPair (List.ofFn z', c.val))) := by
  simp only [mlkemWordRO, isMLKEMJQuery, mlkemPairDecoder.decode_enc, List.length_ofFn, c.property,
    beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte]
  exact represents_zoomMemoize (instKey := instBEqOfDecidableEq)
    (mlkemCacheRep P hkLen seedLen keyLen n) MLKEMROCache.jCache
    (fun st c' => { st with jCache := c' }) MLKEMROCache.jCache
    (fun st c' => { st with jCache := c' }) (mlkemJKeyEmb P (seedLen n) n) List.ofFn
    (fun _ => rfl) (fun _ _ => rfl) _ _
    (by rw [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn]) (z', c)

private theorem represents_mlkemCcaFunctionOracle (pk sk : List Bool)
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (pkHash : BitString (hkLen n)) (z : BitString (seedLen n)) (cStar : P.Ciphertext n)
    (op : MLKEMWordOp) (w : List Bool) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n) id
      (OracleComp.interpret
        (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
          { sk := sk, pk := pk, pkHash := pkHash, seed := z } cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n op w))
      (mlkemCcaFunctionOracle P hkLen seedLen keyLen n
        { sk := sk, pk := pk, pkHash := List.ofFn pkHash, seed := List.ofFn z }
        cStar.val (op, w)) := by
  let dk' : MLKEMTransform.DecapsKey _ _ _ _ := { sk := sk, pk := pk, pkHash := pkHash, seed := z }
  let p := mlkemPairDecoder.decode w
  cases op <;> simp only [mlkemTypedQuery, mlkemCcaFunctionOracle]
  · split_ifs with hq
    · obtain ⟨hcan, hm, hh⟩ := isMLKEMGQuery_eq_true_iff.mp hq
      simpa only [p, OracleComp.interpret_map, OracleComp.interpret_query, BitString.ofFn_ofList hm,
        BitString.ofFn_ofList hh, Prod.mk.eta, hcan, id_eq] using
        Represents.map_left (f := id) (represents_mlkemRo_G P hkLen seedLen keyLen n dk' cStar
          (BitString.ofList _ p.1) (BitString.ofList _ p.2))
    · simpa [mlkemWordRO, hq] using Represents.pure (f := id) []
  · split_ifs with hq
    · obtain ⟨hcan, hz, hc⟩ := isMLKEMJQuery_eq_true_iff.mp hq
      simpa only [p, OracleComp.interpret_map, OracleComp.interpret_query, BitString.ofFn_ofList hz,
        WordPKE.toCiphertext_val hc, Prod.mk.eta, hcan, id_eq] using
        Represents.map_left (f := id) (g := List.ofFn)
          (represents_mlkemRo_J P hkLen seedLen keyLen n dk' cStar
            (BitString.ofList _ p.1) (P.toCiphertext n p.2))
    · simpa [mlkemWordRO, hq] using Represents.pure (f := id) []
  · by_cases hw : w.length ≤ P.ctLen n
    · simp only [hw, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query]
      let decF := fun o : Option (BitString (keyLen n)) => encSilentOption encBits (o.map List.ofFn)
      refine Represents.map_left (g := decF) ?_
      by_cases hc : w = cStar.val
      · subst hc
        simpa [mlkemRoHandler, Subtype.ext (WordPKE.toCiphertext_val hw), decF] using
          Represents.pure (f := decF) none
      have hc' : P.toCiphertext n w ≠ cStar :=
        fun h => hc (by rw [← h, WordPKE.toCiphertext_val hw])
      have hJ := Represents.map_left (f := decF) (g := some) <|
        ((WordPKE.toCiphertext_val hw ▸ represents_mlkemRo_J P hkLen seedLen keyLen n dk' cStar
          dk'.seed (P.toCiphertext n w)).map_right
          (g := fun a : List Bool => encSilentOption encBits (some (a.take (keyLen n))))).congr_fun
          fun k => by simp [decF, encSilentOption_some, List.take_of_length_le]
      dsimp only [mlkemRoHandler, mlkemDecapsM, withMLKEMRO, mlkemDecapsWord, WordPKE.finitePKE,
        WordPKE.toExplicitCoin] at hJ ⊢
      simp only [hc, hc', hw, ↓reduceIte, WordPKE.toCiphertext_val hw]
      cases P.dec n sk w with
      | none => simpa [ProbOracleComp.interpret_query, ← comp_map, Function.comp_def] using hJ
      | some m =>
        by_cases hm : m.length = P.msgLen n
        · obtain ⟨m, rfl⟩ : ∃ m', m = List.ofFn m' := ⟨_, (BitString.ofFn_ofList hm).symm⟩
          simp only [Option.bind_some, Option.filter_some, hm, beq_iff_eq, ↓reduceIte,
            BitString.ofList_ofFn, OracleComp.interpret_bind, apply_ite (OracleComp.interpret _),
            OracleComp.interpret_pure, OracleComp.interpret_map, OracleComp.interpret_query,
            ProbOracleComp.interpret_query, id_eq, map_bind]
          refine Represents.bind
            (represents_mlkemRo_G P hkLen seedLen keyLen n dk' cStar m dk'.pkHash) fun kr => ?_
          have hfe := WordPKE.toCiphertext_inj
            (hfit _ _ (List.length_ofFn (f := m)) (List.length_ofFn (f := kr.2))) hw
          simp only [mlkemPairDecoder.decode_enc,
            List.take_of_length_le (Nat.le_of_eq List.length_ofFn)]
          by_cases h : P.encDet n pk (List.ofFn m) (List.ofFn kr.2) = w
          · simpa [hfe.mpr h, h, decF] using Represents.pure (f := decF) (some kr.1)
          · simpa [mt hfe.mp h, h, ← comp_map, Function.comp_def] using hJ
        · simpa [hm, Option.filter_some, ProbOracleComp.interpret_query, ← comp_map,
            Function.comp_def] using hJ
    · simpa [hw, show w ≠ cStar.val from fun h => hw (h ▸ cStar.property), withMLKEMRO,
        mlkemDecapsWord] using Represents.pure (f := id) []

variable {P hkLen seedLen keyLen n}

private theorem eval_withMLKEMRO_encaps {H : ℕ → List Bool → List Bool}
    (hHlen : ∀ n pk, (H n pk).length = hkLen n) (pk : List Bool) :
    ProbComp.eval ((withMLKEMRO P hkLen seedLen keyLen n
      (mlkemEncapsWord P H keyLen n pk)).run {}) =
      (ProbComp.eval (ProbComp.uniform (BitString (P.msgLen n)))).bind fun mStar =>
      (ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))).bind fun kReal =>
      (ProbComp.eval (ProbComp.uniform (BitString (P.coinLen n)))).bind fun rStar =>
        PMF.pure ((P.encDet n pk (List.ofFn mStar) (List.ofFn rStar), List.ofFn kReal),
          mlkemCacheRep P hkLen seedLen keyLen n
            { gCache := [((mStar, BitString.ofList (hkLen n) (H n pk)), (kReal, rStar))],
              jCache := [] }) := by
  simp only [withMLKEMRO, ProbOracleComp.eval_run_interpret_eq_runWith, mlkemEncapsWord,
    ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
    BitString.uniformList_eq_map_ofFn, PMF.bind_map]
  congr 1 with mStar : 1
  simp only [Function.comp_def, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure, mlkemWordRO, isMLKEMGQuery, mlkemPairDecoder.decode_enc,
    List.length_ofFn, hHlen n pk, beq_self_eq_true, Bool.and_self, ↓reduceIte,
    StateT.map_apply, ProbComp.eval_map, RandomOracle.eval_zoomStateT_memoize, memoize,
    List.lookup, eval_mlkemGSample_eq_bind, pmf_norm]
  simp [mlkemCacheRep, mlkemGKeyEmb, BitString.ofFn_ofList (hHlen n pk), List.take_of_length_le]

/-- Distributional equality between `mlkemRomIndCcaGameWord` and `mlkemRoIndCcaGame` under the
saved-coin adversary `mlkemSavedCoinAdversary`. -/
theorem eval_mlkemRomIndCcaGameWord_eq {H : ℕ → List Bool → List Bool}
    (hfit : P.CiphertextFits) (hHlen : ∀ n pk, (H n pk).length = hkLen n)
    {A : ℕ → List Bool → FunctionOracleComp MLKEMWordOp Bool} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp) (c d keyC keyD : ℕ)
    (hreplay : MLKEMReplays P hkLen seedLen keyLen n A machine c d keyC keyD) (b : Bool) :
    ProbComp.eval (mlkemRomIndCcaGameWord P H hkLen seedLen keyLen A b n) =
      ProbComp.eval ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).play
        (mlkemRoIndCcaGame (P.finitePKE n) (ProbComp.uniform (BitString (P.msgLen n)))
          (ProbComp.uniform (BitString (seedLen n))) (ProbComp.uniform (BitString (keyLen n)))
          (fun pk => BitString.ofList (hkLen n) (H n pk))) b) := by
  simp only [mlkemRomIndCcaGameWord, mlkemKeyGenWord, MLKEMRandomizedROAdversary.play,
    mlkemRoIndCcaGame, MLKEMTransform.keyGenWith, WordPKE.finitePKE, BitString.eval_sampleList,
    BitString.uniformList_eq_map_ofFn, pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine
    c d keyC keyD n).coins)]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  simp only [eval_withMLKEMRO_encaps hHlen pk, ProbOracleComp.eval_run_interpret_eq_runWith,
    pmf_norm]
  pmf_swap
  rename_i z mStar rStar kReal kRand
  let cStar := P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))
  have hct : cStar.val = P.encDet n pk (List.ofFn mStar) (List.ofFn rStar) :=
    WordPKE.toCiphertext_val (hfit n pk sk hkeys _ _ List.length_ofFn List.length_ofFn)
  have hrep := hreplay pk cStar (if b then kRand else kReal)
    (by simpa only [hct] using WordPKE.mem_support_challengeWords hkeys mStar rStar _)
    (mlkemCacheRep P hkLen seedLen keyLen n) _ _
    (represents_mlkemCcaFunctionOracle P hkLen seedLen keyLen n pk sk (hfit n pk sk hkeys)
      (BitString.ofList (hkLen n) (H n pk)) z cStar)
    { gCache := [((mStar, BitString.ofList (hkLen n) (H n pk)), (kReal, rStar))], jCache := [] }
  rw [hct, BitString.ofFn_ofList (hHlen n pk), apply_ite List.ofFn] at hrep
  simp only [hrep, PMF.bind_bind, PMF.bind_map]
  rfl

end Bridge

end Cslib.Crypto.MLKEM
