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
import CslibFrontier.Tactic.PPT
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

private theorem isMLKEMGQuery_encMLKEMPair {P : WordPKE} {hkLen : ℕ → ℕ} {n : ℕ} {m h : List Bool}
    (hm : m.length = P.msgLen n) (hh : h.length = hkLen n) :
    isMLKEMGQuery P hkLen n (encMLKEMPair (m, h)) = true := by
  simp only [isMLKEMGQuery, mlkemPairDecoder.decode_enc, hm, hh, beq_self_eq_true, Bool.and_self]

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
  · -- Valid `G` query: bound sampled `(k, r)` encoding length and memoization growth.
    rw [StateT.map_apply, ProbComp.eval_map, RandomOracle.eval_zoomStateT_memoize] at hres
    supp_cases hres with ⟨_, ⟨⟨kr, g'⟩, hg', rfl⟩, rfl⟩
    obtain ⟨hval, hg'', hgrow⟩ := memoize_call_size_le encMLKEMPair encMLKEMPair
      (fun _ => ProbComp.eval (mlkemGSample P keyLen n)) (mlkemPairDecoder.decode w) st.gCache
      (3 * V + 2) hinv.gCache_le (fun p hp => by
        simp only [mlkemGSample] at hp
        supp_cases hp with ⟨k, hk, r, hr, rfl⟩
        rw [BitString.eval_sampleList] at hk hr
        enc_len [BitString.length_of_mem_support_uniformList hk,
          BitString.length_of_mem_support_uniformList hr]) _ hg'
    rw [(isMLKEMGQuery_eq_true_iff.mp hq).canonical] at hgrow
    dsimp only
    exact ⟨⟨hg'', hinv.jCache_le⟩, by lia, by enc_len [encMLKEMWordCache_apply] at hgrow ⊢⟩
  · rw [StateT.pure_apply] at hres
    supp_cases hres
    exact ⟨hinv, by simp, by lia⟩
  · -- Valid `J` query: bound sampled key length and memoization growth.
    rw [RandomOracle.eval_zoomStateT_memoize] at hres
    supp_cases hres with ⟨⟨k, j'⟩, hj', rfl⟩
    obtain ⟨hval, hj'', hgrow⟩ := memoize_call_size_le encMLKEMPair encBits
      (fun _ => ProbComp.eval (BitString.sampleList (keyLen n))) (mlkemPairDecoder.decode w)
      st.jCache V (by simpa only [encBits_apply] using hinv.jCache_le) (fun v hv => by
        rw [BitString.eval_sampleList] at hv
        simpa only [encBits_apply, BitString.length_of_mem_support_uniformList hv] using hkey)
      _ hj'
    simp only [encBits_apply, (isMLKEMJQuery_eq_true_iff.mp hq).canonical] at hval hj'' hgrow
    exact ⟨⟨hinv.gCache_le, hj''⟩, by lia, by enc_len [encMLKEMWordCache_apply] at hgrow ⊢⟩
  · rw [StateT.pure_apply] at hres
    supp_cases hres
    exact ⟨hinv, by simp, by lia⟩

private theorem mlkemToFoWordHandler_support (P : WordPKE) (H : ℕ → List Bool → List Bool)
    (hkLen seedLen keyLen : ℕ → ℕ) (caller : ℕ × List Bool) (request : MLKEMWordOp × List Bool)
    (st : WCache) {V : ℕ} (hcoin : P.coinLen caller.1 ≤ V) (hkey : keyLen caller.1 ≤ V)
    (hinv : MLKEMWordCachesBounded V st) (result : List Bool × WCache)
    (hresult : result ∈
      OracleComp.support (mlkemToFoWordHandler P H hkLen seedLen keyLen caller request st)) :
    MLKEMWordStepBound V request.2 st result := by
  obtain ⟨n, ch⟩ := caller
  obtain ⟨op, w⟩ := request
  cases op <;> simp only [mlkemToFoWordHandler] at hresult
  · split_ifs at hresult
    · supp_cases hresult with ⟨r, ⟨r0, -, rfl⟩, k, ⟨k0, -, rfl⟩, rfl⟩
      have hk : (List.take (keyLen n) k0).length ≤ V := (List.length_take_le _ _).trans hkey
      have hr : (List.take (P.coinLen n) r0).length ≤ V := (List.length_take_le _ _).trans hcoin
      exact ⟨hinv, by enc_len, by lia⟩
    · rw [ProbOracleComp.support_sample] at hresult
      exact mlkemWordRO_support P hkLen seedLen keyLen n .G w st hcoin hkey hinv _ hresult
  · rw [ProbOracleComp.support_sample] at hresult
    exact mlkemWordRO_support P hkLen seedLen keyLen n .J w st hcoin hkey hinv _ hresult
  · supp_cases hresult with ⟨reply, ⟨r0, -, rfl⟩, rfl⟩
    have hl : (List.take (keyLen n + 1) r0).length ≤ V + 1 :=
      (List.length_take_le _ _).trans (Nat.succ_le_succ hkey)
    exact ⟨hinv, by lia, by lia⟩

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
    ComputableInPolyTime (fun x : ℕ × List Bool => isMLKEMGQuery P hkLen x.1 x.2)
        (encProd encUnary encBits) encBool ∧
      ComputableInPolyTime (fun x : ℕ × List Bool => isMLKEMJQuery P seedLen x.1 x.2)
        (encProd encUnary encBits) encBool := by
  have := hP.msgLen
  have := hP.ctLen
  have := mlkemPairDecoder.computableInPolyTime
  have hcanon : ComputableInPolyTime
      (fun x : ℕ × List Bool => encMLKEMPair (mlkemPairDecoder.decode x.2) == x.2)
      (encProd encUnary encBits) encBool := ComputableInPolyTime.beq (by polytime) (by polytime)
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
  obtain ⟨hisG, hisJ⟩ := computableInPolyTime_isMLKEMQuery hP hhk hseed
  have hG : ComputableInPolyTime (fun x : HIn => isMLKEMGQuery P hkLen x.1.1 x.2.1.2) hEnc
      encBool := hisG.comp (g := fun x : HIn => (x.1.1, x.2.1.2)) (by polytime)
  have hJ : ComputableInPolyTime (fun x : HIn => isMLKEMJQuery P seedLen x.1.1 x.2.1.2) hEnc
      encBool := hisJ.comp (g := fun x : HIn => (x.1.1, x.2.1.2)) (by polytime)
  cases o
  · -- Realize lazy memoization of `G` conditionally on `isMLKEMGQuery`.
    have hmem := IsPPTOn.memoize (input := hEnc) (keyEncoding := encMLKEMPair)
      (valueEncoding := encMLKEMPair) (compute := fun x _ => mlkemGSample P keyLen x.1.1)
      (query := fun x => mlkemPairDecoder.decode x.2.1.2) (cache := fun x => x.2.2.gCache)
      (by realize_ppt [mlkemGSample]) (by polytime) (by polytime)
    have hcall := hmem.map_with (right := encProd encBits encMLKEMWordCache)
      (f := fun x p => (encMLKEMPair p.1, { x.2.2 with gCache := p.2 })) (by polytime)
    refine (IsPPTOn.cond hG hcall (by realize_ppt : IsPPTOn hEnc (encProd encBits encMLKEMWordCache)
      fun x : HIn => pure ([], x.2.2))).congr fun x => ?_
    split_ifs <;> simp [mlkemWordRO, *, RandomOracle.zoomStateT, StateT.map_apply,
      StateT.pure_apply, bind_pure_comp]
  · -- Realize lazy memoization of `J` conditionally on `isMLKEMJQuery`.
    have hmem := IsPPTOn.memoize (input := hEnc) (keyEncoding := encMLKEMPair)
      (valueEncoding := encBits) (compute := fun x _ => BitString.sampleList (keyLen x.1.1))
      (query := fun x => mlkemPairDecoder.decode x.2.1.2) (cache := fun x => x.2.2.jCache)
      (by ppt) (by polytime) (by polytime)
    have hcall := hmem.map_with (right := encProd encBits encMLKEMWordCache)
      (f := fun x p => (p.1, { x.2.2 with jCache := p.2 })) (by polytime)
    refine (IsPPTOn.cond hJ hcall (by realize_ppt : IsPPTOn hEnc (encProd encBits encMLKEMWordCache)
      fun x : HIn => pure ([], x.2.2))).congr fun x => ?_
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
  have hisG : ComputableInPolyTime
      (fun x : HIn =>
        isMLKEMGQuery P hkLen x.1.1 x.2.1.2) hEnc encBool :=
    (computableInPolyTime_isMLKEMQuery hP hhk hseed).1.comp (g := fun x : HIn => (x.1.1, x.2.1.2))
      (by polytime)
  -- Show the open handler `mlkemToFoWordHandler` is uniform strict oracle PPT by operation cases.
  have hHandler : IsOraclePPTOn hEnc (encProd encBits encMLKEMWordCache)
      (fun x : HIn =>
        mlkemToFoWordHandler P H hkLen seedLen keyLen x.1 x.2.1 x.2.2) := by
    refine (IsOraclePPTOn.finite_cases (tagEncoding := encFinEnum MLKEMWordOp)
      (tag := fun x => x.2.1.1)
      (branch := fun op x => mlkemToFoWordHandler P H hkLen seedLen keyLen x.1 (op, x.2.1.2) x.2.2)
      (by polytime) fun op => ?_).congr fun x _ _ _ => rfl
    cases op <;> realize_ppt [mlkemToFoWordHandler]
  -- Compose `A` with `mlkemToFoWordHandler` using the linear cache-growth invariant.
  have hrun := hA.on.run_interpret_preprocess_open_of_polyBounded
    (operationEncoding := encFinEnum MLKEMWordOp) (stateEncoding := encMLKEMWordCache)
    (handler := mlkemToFoWordHandler P H hkLen seedLen keyLen)
    (prepare := id) (initial := fun _ => {})
    (resources := fun c w => 8 * w.length + 12 * (P.coinLen c.1 + keyLen c.1) + 14)
    .id' hHandler (.const _) (fun c st => MLKEMWordCachesBounded (P.coinLen c.1 + keyLen c.1) st)
    (fun _ => ⟨by simp, by simp⟩) (ComputableInPolyTime.polyBounded (by polytime))
    (fun c request st hst result hresult => by
      have hstep := mlkemToFoWordHandler_support P H hkLen seedLen keyLen c request st
        (Nat.le_add_right _ _) (Nat.le_add_left _ _) hst result hresult
      exact ⟨hstep.caches, hstep.reply_le, by linarith [hstep.cache_le]⟩)
  exact (IsOraclePPTOn.bind_with hrun (by realize_ppt)).isOraclePPT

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

private theorem isQueryBounded_mlkemTypedQuery (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    (n : ℕ) (op : MLKEMWordOp) (w : List Bool) :
    OracleComp.IsQueryBounded (mlkemTypedQuery P hkLen seedLen keyLen n op w) 1 := by
  cases op <;> simp only [mlkemTypedQuery] <;> split
  all_goals
    first
    | exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (OracleComp.IsCostBounded.query _)
    | exact .pure _ _

/-- Query-budget bound for `mlkemSavedCoinAdversary` against `savedCoinBudget`. -/
theorem mlkemSavedCoinAdversary_queryBounds (P : WordPKE) (hkLen seedLen keyLen : ℕ → ℕ)
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (c d keyC keyD n : ℕ) :
    (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).QueryBounds
      (savedCoinBudget c d keyC keyD n) (savedCoinBudget c d keyC keyD n) := by
  intro ω
  have htotal (ch : KEM.Challenge (List Bool) (P.Ciphertext n) (BitString (keyLen n))) :
      OracleComp.IsQueryBounded
        ((mlkemSavedCoinAdversary P hkLen seedLen keyLen machine c d keyC keyD n).run ω ch)
        (savedCoinBudget c d keyC keyD n) := by
    obtain ⟨pk, ct, key⟩ := ch
    simp only [mlkemSavedCoinAdversary]
    split
    · rename_i hlen
      apply (OracleComp.isCostBounded_map_iff _ _ _).mpr
      apply (_root_.Turing.MultiTapePTM.isCostBounded_runCoins machine
        (mlkemTypedQuery P hkLen seedLen keyLen n) 1
        (isQueryBounded_mlkemTypedQuery P hkLen seedLen keyLen n) _ _).mono
      simp only [Nat.mul_one]
      exact (List.length_take_le _ _).trans (clock_le_savedCoinBudget c d keyC keyD n hlen)
    · exact .pure _ _
  exact ⟨fun ch => (htotal ch).of_le fun q => by cases q <;> simp,
    fun ch => (htotal ch).of_le fun q => by cases q <;> simp⟩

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

private theorem run_runCoins_mlkemTypedQuery {P : WordPKE} {hkLen seedLen keyLen : ℕ → ℕ}
    {σ σ' : Type} (n : ℕ) (rep : σ' → σ)
    (handler' : (q : MLKEMROQuery (BitString (P.msgLen n)) (BitString (hkLen n))
      (BitString (seedLen n)) (P.Ciphertext n)) →
      StateT σ' ProbComp (MLKEMROResp (BitString (P.coinLen n)) (BitString (keyLen n)) q))
    (handler : MLKEMWordOp × List Bool → StateT σ ProbComp (List Bool))
    (hstep : ∀ op w, Represents rep id
      (OracleComp.interpret handler' (mlkemTypedQuery P hkLen seedLen keyLen n op w))
      (handler (op, w)))
    {k : ℕ} {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control MLKEMWordOp)
    (tape input : List Bool) (s : σ') :
    (ProbComp.eval ((OracleComp.interpret handler'
        (machine.runCoins (mlkemTypedQuery P hkLen seedLen keyLen n) tape input)).run s)).map
        (fun p => (p.1, rep p.2)) =
      ProbOracleComp.runWith (fun q st => ProbComp.eval (handler q st))
        (machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input) (rep s) := by
  let W := machine.runCoins
    (fun op w => OracleComp.query (spec := fun _ : MLKEMWordOp × List Bool => List Bool) (op, w))
    tape input
  have h₁ : machine.runCoins (mlkemTypedQuery P hkLen seedLen keyLen n) tape input =
      OracleComp.interpret (fun q => mlkemTypedQuery P hkLen seedLen keyLen n q.1 q.2) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  have h₂ : machine.runCoins (fun op w => ProbOracleComp.query (op, w)) tape input =
      OracleComp.interpret (fun q => ProbOracleComp.query q) W := by
    simp only [W, _root_.Turing.MultiTapePTM.interpret_runCoins, OracleComp.interpret_query]
  rw [h₁, h₂, OracleComp.interpret_interpret,
    OracleComp.map_run_interpret ProbComp.isMonadHom_eval,
    ProbOracleComp.runWith_eq_run_interpret, OracleComp.interpret_interpret]
  simp only [ProbOracleComp.interpret_query]
  exact OracleComp.run_interpret_map_state _ _ rep (fun q st => hstep q.1 q.2 st) W s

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
  refine ⟨k, Control, hfinite, machine, c, d, keyC, keyD, ?_⟩
  intro n pk ct key hmem σ σ' rep handler' handler hstep s
  have hlen : (Encryption.encKEMChallenge (pk, List.ofFn key, ct.val)).length ≤
      keyC * (n + 1) ^ keyD := hkeys n _ hmem
  have hdecode (x : PMF (Bool × σ)) :
      (x.map (Prod.map encBool id)).map (Prod.map Decoder.bool.decode id) = x :=
    PMF.map_map_eq_self x fun _ => Prod.ext (Decoder.bool.decode_enc _) rfl
  rw [← hdecode (ProbOracleComp.runWith _ _ _), ← ProbOracleComp.runWith_map, hrun n _ hlen,
    PMF.map_bind]
  simp only [mlkemSavedCoinAdversary, BitString.eval_sampleList]
  congr 1 with ω : 1
  simp only [hlen, ↓reduceIte, OracleComp.interpret_map, StateT.run_map, ProbComp.eval_map,
    PMF.map_comp, ← run_runCoins_mlkemTypedQuery n rep handler' handler hstep]
  rfl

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
  have hq : isMLKEMGQuery P hkLen n (encMLKEMPair (List.ofFn m, List.ofFn h)) = true :=
    isMLKEMGQuery_encMLKEMPair (by simp) (by simp)
  have hd : (ProbComp.eval (Prod.mk <$> ProbComp.uniform (BitString (keyLen n)) <*>
      ProbComp.uniform (BitString (P.coinLen n)))).map
      (fun kr => (List.ofFn kr.1, List.ofFn kr.2)) = ProbComp.eval (mlkemGSample P keyLen n) := by
    rw [eval_mlkemGSample_eq_bind]
    simp [Seq.seq, pmf_norm, _root_.PMF.map]
  simp only [mlkemWordRO, hq, ↓reduceIte, mlkemPairDecoder.decode_enc]
  exact (represents_zoomMemoize (instKey := instBEqOfDecidableEq)
    (mlkemCacheRep P hkLen seedLen keyLen n) MLKEMROCache.gCache
    (fun st c => { st with gCache := c }) MLKEMROCache.gCache
    (fun st c => { st with gCache := c }) (mlkemGKeyEmb (P.msgLen n) (hkLen n))
    (fun kr => (List.ofFn kr.1, List.ofFn kr.2)) (fun _ => rfl) (fun _ _ => rfl) _ _ hd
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
  have hq : isMLKEMJQuery P seedLen n (encMLKEMPair (List.ofFn z', c.val)) = true := by
    simp only [isMLKEMJQuery, mlkemPairDecoder.decode_enc, List.length_ofFn, c.property,
      beq_self_eq_true, decide_true, Bool.and_self]
  simp only [mlkemWordRO, hq, ↓reduceIte, mlkemPairDecoder.decode_enc]
  exact represents_zoomMemoize (instKey := instBEqOfDecidableEq)
    (mlkemCacheRep P hkLen seedLen keyLen n) MLKEMROCache.jCache
    (fun st c' => { st with jCache := c' }) MLKEMROCache.jCache
    (fun st c' => { st with jCache := c' }) (mlkemJKeyEmb P (seedLen n) n) List.ofFn
    (fun _ => rfl) (fun _ _ => rfl) (ProbComp.uniform (BitString (keyLen n)))
    (BitString.sampleList (keyLen n))
    (by rw [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn]) (z', c)

private theorem represents_mlkemRo_J_wrap
    (dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (w : List Bool) (hw : w.length ≤ P.ctLen n) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n)
      (fun o => encSilentOption encBits (Option.map List.ofFn o))
      (some <$> mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
        dk' cStar (.J (dk'.seed, P.toCiphertext n w)))
      (encSilentOption encBits <$> ((some ∘ List.take (keyLen n)) <$>
        mlkemWordRO P hkLen seedLen keyLen n (.J, encMLKEMPair (List.ofFn dk'.seed, w)))) := by
  have hJ := represents_mlkemRo_J P hkLen seedLen keyLen n dk' cStar dk'.seed
    (P.toCiphertext n w)
  rw [WordPKE.toCiphertext_val hw] at hJ
  refine Represents.map_left ?_
  rw [← comp_map]
  exact hJ.map_right.congr_fun fun k => by
    simp [encSilentOption_some, List.take_of_length_le]

private theorem represents_mlkemDecaps_some
    (dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)))
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n dk'.pk m r).length ≤ P.ctLen n)
    (cStar : P.Ciphertext n) (w : List Bool) (hw : w.length ≤ P.ctLen n)
    (m : BitString (P.msgLen n)) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n)
      (fun o => encSilentOption encBits (Option.map List.ofFn o))
      (do
        let derived ← mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
          dk' cStar (.G (m, dk'.pkHash))
        if (P.finitePKE n).encDet dk'.pk m derived.2 = P.toCiphertext n w then
          return some derived.1
        else
          some <$> mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
            dk' cStar (.J (dk'.seed, P.toCiphertext n w)))
      (encSilentOption encBits <$> (do
        let w_1 ← mlkemWordRO P hkLen seedLen keyLen n
          (.G, encMLKEMPair (List.ofFn m, List.ofFn dk'.pkHash))
        let (k', r') := mlkemPairDecoder.decode w_1
        if P.encDet n dk'.pk (List.ofFn m) (r'.take (P.coinLen n)) = w then
          return some (k'.take (keyLen n))
        else
          (some ∘ List.take (keyLen n)) <$>
            mlkemWordRO P hkLen seedLen keyLen n
              (.J, encMLKEMPair (List.ofFn dk'.seed, w)))) := by
  rw [map_bind]
  refine Represents.bind (represents_mlkemRo_G P hkLen seedLen keyLen n dk' cStar m dk'.pkHash)
    fun kr => ?_
  have hfe : (P.finitePKE n).encDet dk'.pk m kr.2 = P.toCiphertext n w ↔
      P.encDet n dk'.pk (List.ofFn m) (List.ofFn kr.2) = w :=
    WordPKE.toCiphertext_inj (hfit _ _ (List.length_ofFn (f := m))
      (List.length_ofFn (f := kr.2))) hw
  simp only [mlkemPairDecoder.decode_enc, List.take_of_length_le (Nat.le_of_eq List.length_ofFn)]
  by_cases h : P.encDet n dk'.pk (List.ofFn m) (List.ofFn kr.2) = w
  · simp only [hfe.mpr h, h, ↓reduceIte, map_pure]
    exact Represents.pure (some kr.1)
  · simp only [mt hfe.mp h, h, ↓reduceIte]
    exact represents_mlkemRo_J_wrap P hkLen seedLen keyLen n dk' cStar w hw

private theorem finitePKE_dec_toCiphertext {sk w : List Bool} (hw : w.length ≤ P.ctLen n) :
    (P.finitePKE n).dec sk (P.toCiphertext n w) =
      ((P.toExplicitCoin n).dec sk w).map (BitString.ofList (P.msgLen n)) := by
  simp only [WordPKE.finitePKE, WordPKE.toExplicitCoin, WordPKE.toCiphertext_val hw]
  cases P.dec n sk w with
  | none => rfl
  | some m => by_cases h : m.length = P.msgLen n <;> simp [h]

private theorem represents_ite_nil {ι : Type} {spec : OracleSpec ι} {σ σ' : Type}
    {rep : σ' → σ} {handler : (q : ι) → StateT σ' ProbComp (spec q)}
    {cond : Bool} {q : ι} {f : spec q → List Bool} {rhs : StateT σ ProbComp (List Bool)}
    (ht : cond = true → Represents rep f (handler q) rhs)
    (hf : cond = false → rhs = pure []) :
    Represents rep id
      (OracleComp.interpret handler (if cond then f <$> OracleComp.query q else pure [])) rhs := by
  split_ifs with hq
  · simp only [OracleComp.interpret_map, OracleComp.interpret_query]
    exact Represents.map_left (ht hq)
  · simp only [OracleComp.interpret_pure, hf (Bool.eq_false_iff.mpr hq)]
    exact Represents.pure (f := id) []

private theorem represents_mlkemTypedQuery_G (dk' : MLKEMTransform.DecapsKey (List Bool)
      (List Bool) (BitString (hkLen n)) (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (w : List Bool) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n) id
      (OracleComp.interpret (mlkemRoHandler (P.finitePKE n)
        (ProbComp.uniform (BitString (keyLen n))) dk' cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n .G w))
      (mlkemWordRO P hkLen seedLen keyLen n (.G, w)) := by
  refine represents_ite_nil (fun hq => ?_) (fun hq => by simp [mlkemWordRO, hq])
  obtain ⟨hcan, hm, hh⟩ := isMLKEMGQuery_eq_true_iff.mp hq
  simpa only [BitString.ofFn_ofList hm, BitString.ofFn_ofList hh, Prod.mk.eta, hcan] using
    represents_mlkemRo_G P hkLen seedLen keyLen n dk' cStar
      (BitString.ofList _ (mlkemPairDecoder.decode w).1)
      (BitString.ofList _ (mlkemPairDecoder.decode w).2)

private theorem represents_mlkemTypedQuery_J (dk' : MLKEMTransform.DecapsKey (List Bool)
      (List Bool) (BitString (hkLen n)) (BitString (seedLen n)))
    (cStar : P.Ciphertext n) (w : List Bool) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n) id
      (OracleComp.interpret (mlkemRoHandler (P.finitePKE n)
        (ProbComp.uniform (BitString (keyLen n))) dk' cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n .J w))
      (mlkemWordRO P hkLen seedLen keyLen n (.J, w)) := by
  refine represents_ite_nil (fun hq => ?_) (fun hq => by simp [mlkemWordRO, hq])
  obtain ⟨hcan, hz, hc⟩ := isMLKEMJQuery_eq_true_iff.mp hq
  simpa only [BitString.ofFn_ofList hz, WordPKE.toCiphertext_val hc, Prod.mk.eta, hcan] using
    represents_mlkemRo_J P hkLen seedLen keyLen n dk' cStar
      (BitString.ofList _ (mlkemPairDecoder.decode w).1)
      (P.toCiphertext n (mlkemPairDecoder.decode w).2)

private theorem represents_mlkemTypedQuery_decaps (pk sk : List Bool)
    (hfit : ∀ m r, m.length = P.msgLen n → r.length = P.coinLen n →
      (P.encDet n pk m r).length ≤ P.ctLen n)
    (pkHash : BitString (hkLen n)) (z : BitString (seedLen n)) (cStar : P.Ciphertext n)
    (w : List Bool) :
    Represents (mlkemCacheRep P hkLen seedLen keyLen n) id
      (OracleComp.interpret
        (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
          { sk := sk, pk := pk, pkHash := pkHash, seed := z } cStar)
        (mlkemTypedQuery P hkLen seedLen keyLen n .decaps w))
      (mlkemCcaFunctionOracle P hkLen seedLen keyLen n
        { sk := sk, pk := pk, pkHash := List.ofFn pkHash, seed := List.ofFn z }
        cStar.val (.decaps, w)) := by
  let dk' : MLKEMTransform.DecapsKey (List Bool) (List Bool) (BitString (hkLen n))
      (BitString (seedLen n)) := { sk := sk, pk := pk, pkHash := pkHash, seed := z }
  simp only [mlkemTypedQuery, mlkemCcaFunctionOracle]
  -- Reject words longer than `ctLen n` before invoking `mlkemDecapsWord`.
  by_cases hw : w.length ≤ P.ctLen n
  swap
  · have hc : w ≠ cStar.val := fun h => hw (h ▸ cStar.property)
    simp only [hw, hc, ↓reduceIte, OracleComp.interpret_pure, withMLKEMRO, mlkemDecapsWord,
      map_pure, encSilentOption_none]
    exact Represents.pure (f := id) []
  simp only [hw, ↓reduceIte, OracleComp.interpret_map, OracleComp.interpret_query]
  refine Represents.map_left ?_
  -- Handle challenge puncturing `w = cStar`, then split on PKE decryption outcome.
  by_cases hc : w = cStar.val
  · subst hc
    simp only [mlkemRoHandler, Subtype.ext (WordPKE.toCiphertext_val hw), ↓reduceIte]
    exact Represents.pure (f := fun o => encSilentOption encBits (Option.map List.ofFn o)) none
  have hc' : P.toCiphertext n w ≠ cStar := fun h => hc (by rw [← h, WordPKE.toCiphertext_val hw])
  have hJ := represents_mlkemRo_J_wrap P hkLen seedLen keyLen n dk' cStar w hw
  dsimp only [mlkemRoHandler, mlkemDecapsM, withMLKEMRO, mlkemDecapsWord]
  simp only [hc, hc', hw, ↓reduceIte, finitePKE_dec_toCiphertext P n hw]
  cases hD : (P.toExplicitCoin n).dec sk w with
  | none =>
    simp only [Option.map_none, OracleComp.interpret_map, OracleComp.interpret_query,
      ProbOracleComp.interpret_query]
    exact hJ
  | some m =>
    have hm : m.length = P.msgLen n := beq_iff_eq.mp (Option.filter_eq_some_iff.mp hD).2
    obtain ⟨m, rfl⟩ : ∃ m', m = List.ofFn m' := ⟨_, (BitString.ofFn_ofList hm).symm⟩
    simpa only [Option.map_some, BitString.ofList_ofFn, OracleComp.interpret_bind,
      apply_ite (OracleComp.interpret _), OracleComp.interpret_pure, OracleComp.interpret_map,
      OracleComp.interpret_query, ProbOracleComp.interpret_query, mlkemRoHandler, id_eq] using
      represents_mlkemDecaps_some P hkLen seedLen keyLen n dk' hfit cStar w hw m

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
  cases op
  · exact represents_mlkemTypedQuery_G P hkLen seedLen keyLen n _ cStar w
  · exact represents_mlkemTypedQuery_J P hkLen seedLen keyLen n _ cStar w
  · exact represents_mlkemTypedQuery_decaps P hkLen seedLen keyLen n pk sk hfit pkHash z cStar w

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
  -- Evaluate the message draw first, then unfold the fresh `G(mStar, H n pk)` lookup.
  rw [withMLKEMRO, ProbOracleComp.eval_run_interpret_eq_runWith]
  dsimp only [mlkemEncapsWord]
  simp only [ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList,
    BitString.uniformList_eq_map_ofFn, PMF.bind_map]
  congr 1 with mStar : 1
  have hGword : isMLKEMGQuery P hkLen n (encMLKEMPair (List.ofFn mStar, H n pk)) = true :=
    isMLKEMGQuery_encMLKEMPair (by simp) (hHlen n pk)
  simp only [Function.comp_def, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
    ProbOracleComp.runWith_pure]
  simp only [mlkemWordRO, hGword, ↓reduceIte, mlkemPairDecoder.decode_enc]
  simp only [StateT.map_apply, ProbComp.eval_map, RandomOracle.eval_zoomStateT_memoize, memoize,
    List.lookup]
  rw [eval_mlkemGSample_eq_bind]
  simp only [pmf_norm, mlkemPairDecoder.decode_enc]
  congr 1 with kReal : 1
  congr 1 with rStar : 1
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
  -- Align key generation, seed, encapsulation, and random-key draws across both games.
  unfold mlkemRomIndCcaGameWord mlkemKeyGenWord MLKEMRandomizedROAdversary.play
    mlkemRoIndCcaGame MLKEMTransform.keyGenWith WordPKE.finitePKE
  simp only [BitString.eval_sampleList, BitString.uniformList_eq_map_ofFn, pmf_norm]
  rw [PMF.bind_comm (ProbComp.eval (mlkemSavedCoinAdversary P hkLen seedLen keyLen machine
    c d keyC keyD n).coins)]
  apply PMF.bind_congr_on_support
  rintro ⟨pk, sk⟩ hkeys
  have hfit' := hfit n pk sk hkeys
  have hHpk := BitString.ofFn_ofList (hHlen n pk)
  simp only [eval_withMLKEMRO_encaps hHlen pk, ProbOracleComp.eval_run_interpret_eq_runWith,
    pmf_norm]
  pmf_swap
  rename_i z mStar rStar kReal kRand
  -- Apply saved-coin replay `hreplay` with the represented cache map `mlkemCacheRep`.
  have hct := WordPKE.toCiphertext_val (P := P) (n := n)
    (hfit' (List.ofFn mStar) (List.ofFn rStar) (by simp) (by simp))
  have hrep := hreplay pk (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar)))
    (if b then kRand else kReal)
    (by simpa only [hct] using WordPKE.mem_support_challengeWords hkeys mStar rStar _)
    (mlkemCacheRep P hkLen seedLen keyLen n)
    (mlkemRoHandler (P.finitePKE n) (ProbComp.uniform (BitString (keyLen n)))
      { sk := sk, pk := pk, pkHash := BitString.ofList (hkLen n) (H n pk), seed := z }
      (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))))
    (mlkemCcaFunctionOracle P hkLen seedLen keyLen n
      { sk := sk, pk := pk, pkHash := List.ofFn (BitString.ofList (hkLen n) (H n pk)),
        seed := List.ofFn z }
      (P.toCiphertext n (P.encDet n pk (List.ofFn mStar) (List.ofFn rStar))).val)
    (represents_mlkemCcaFunctionOracle P hkLen seedLen keyLen n pk sk hfit' _ z _)
    { gCache := [((mStar, BitString.ofList (hkLen n) (H n pk)), (kReal, rStar))], jCache := [] }
  rw [hct, hHpk, apply_ite List.ofFn] at hrep
  rw [hrep, PMF.bind_bind]
  congr 1 with ω : 1
  rw [PMF.bind_map]
  rfl

end Bridge

end Cslib.Crypto.MLKEM
