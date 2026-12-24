/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.SchnorrSignature.Security
public import CslibFrontier.Crypto.Protocols.EdDSABUFF.Security
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Computational.DiscreteLog.Concrete
import CslibFrontier.Crypto.Protocols.SigmaProtocol.ForkingReduction.ModChallenge
import CslibFrontier.Foundations.Data.List.LookupBEq
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop.ROReprogram
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Asymptotic Uniform Strict-PPT SUF-CMA of Canonical Key-Prefixed Prime-Order Schnorr

This module proves asymptotic uniform strict-PPT strong existential unforgeability under
chosen-message attack (`ROMSignature.SUFCMA`) for canonical-encoding randomized prime-order
key-prefixed Schnorr signatures (`eddsaStrictNativeROMScheme`, enforcing canonical identity-key
rejection `pk ≠ F.encode d 0`, canonical pair framing, and canonical scalar encoding
`z = (ofBits z % q).bits`, the abstract prime-order analogue of RFC 8032's `S < L` check) under
`PrimeOrderGroupFamily.DiscreteLog`:

```
theorem sufCma_eddsaStrictNativeROMScheme
    (hDL : F.DiscreteLog fun n => PMF.pure (description n)) … :
    ROMSignature.SUFCMA (fun n => encBitString (width n))
      (fun n => eddsaStrictNativeROMScheme F n (description n) (width n))
```

1. **Canonical Verification (`eddsaStrictVerifyBits`)**: checks canonical identity-key rejection
   `pk != F.encode d 0`, canonical framing `sig == encProd encBits encBits (t, z)`, canonical
   scalar representation `z == (ofBits z % F.order d).bits`, and algebraic Schnorr verification
   `F.encodeSchnorrVerify d pk t roOut z` (`computableInPolyTime_eddsaStrictVerifyBits`). Under
   any canonical public key `F.encode d u`, `eddsaStrictVerifyBits_unique` proves that
   `(t, roOut)` uniquely determines the entire signature word `sig`, upgrading fresh-pair
   `(msg, sig)` forgeries to fresh `(msg, t)` hash points.
2. **Certified Query-Remapping Reduction (`eddsaToSchnorrForger`)**:
   `wordSufCmaGame_eddsaStrictNativeROMScheme_eq` equates `wordSufCmaGame` of
   `eddsaStrictNativeROMScheme` (framed hash `encEdDSAHashQuery (R, pk, msg)`) with
   `wordSufCmaGame` of `schnorrStrictNativeROMScheme` (hash `encProd (msg, R)`) through the
   certified strict oracle-PPT reduction `eddsaToSchnorrForger`
   (`isOraclePPT_eddsaToSchnorrForger`).
3. **Certified Native Two-Pass SUF-CMA Forking Adversary (`schnorrSufForkingAdversary`)**:
   Extending `CslibFrontier.Crypto.Computational.SchnorrSignature.ForkPass` so signing calls log
   `encProd encBits encBits (msg, t)` and the final check enforces identity-key rejection,
   canonical verification, and `(msg, t)`-freshness via `F.schnorrForkResolve`,
   `schnorrSufForkingAdversary` is certified uniform strict PPT
   (`isPPTOn_schnorrSufForkingAdversary`) and directly reduces `wordSufCmaGame` of
   `schnorrStrictNativeROMScheme` (and hence `eddsaStrictNativeROMScheme`) to `F.DiscreteLog`
   (`sufCma_schnorrStrictNativeROMScheme`, `sufCma_eddsaStrictNativeROMScheme`), for any
   polynomial-time challenge width `width` with negligible `1 / 2 ^ width n` (with **no**
   `2 ^ width n ≤ F.order (description n)` cap, via
   `ForkingReduction.succProbability_fork_isSome_le_of_mod_extract`).

## Scope

`sufCma_eddsaStrictNativeROMScheme` proves asymptotic `ROMSignature.SUFCMA` for a **randomized,
prime-order, framed-hash key-prefixed Schnorr scheme with canonical pair/scalar encoding** over a
growing `PrimeOrderGroupFamily`, **not** full RFC 8032 Ed25519. Specifically,
`eddsaStrictNativeROMScheme` differs from `Ed25519.sign` / `Ed25519.verify` in the following
respects (full RFC 8032 Ed25519 computational SUF-CMA remains open):

* **Randomized nonces:** signing draws fresh random nonces via `F.sampleExp n d` rather than
  deterministic `r = SHA-512(prefix ∥ msg) mod L` sharing the same hash function `H` as the
  challenge.
* **Prime-order key generation:** keys come from `eddsaKeyGen` (`F.sampleNonzeroExp n d`,
  rejecting `sk = 0`), not SHA-512 key expansion plus RFC 8032 `clampScalar`.
* **Prime-order group family without cofactor 8:** operates over an abstract
  `PrimeOrderGroupFamily` with no cofactor-8 verification equation and no bridge to
  `Ed25519.sign` / `Ed25519.verify` or `EdDSABUFF.Taxonomy.verifyStrict`.
* **Framed hash queries:** `encEdDSAHashQuery ⟨R, pk, msg⟩` uses `encProd` / `delimit` framing
  rather than raw byte concatenation `R ∥ pk ∥ msg`.
* **Fixed deterministic description schedule:** fixes one group description
  `PMF.pure (description n)` per security parameter `n` (`ROMSignature.SUFCMA` gives uniform word
  forgers only `(1^n, pk)` and withholds `description n` unless `description` is
  `ComputableInPolyTime`; randomized setups are not covered).
* **Asymptotic growing family only (no fixed-curve instantiation):** `F.DiscreteLog` and
  asymptotic `ROMSignature.SUFCMA` require `F.order (description n)` to grow super-polynomially in
  `n`. On any constant group description `description := fun _ => d₀` (such as fixed Ed25519,
  Ristretto255, P-256, P-384, or BLS12-381 G1), `F.DiscreteLog` is provably `False` (via
  `F.dlogZeroGuesser`), and an `EdDSABUFF` concrete reduction (together with explicit fixed-curve
  control overhead beyond `CslibFrontier.Crypto.Computational.DiscreteLog.Concrete` and
  `CslibFrontier.Crypto.Computational.SchnorrSignature.Concrete`) is not yet formalized. Because
  `PrimeOrderGroupFamily` carries no `isElem` decoder, `eddsaStrictVerifyBits` rejects only the
  canonical identity encoding `F.encode d 0` (honest-key `SUFCMA` is unaffected because
  `eddsaKeyGen` always emits canonical `F.encode d (α • g)` with `α ≠ 0`). By contrast,
  `sufCma_schnorrStrictNativeROMScheme` and `sufCma_eddsaStrictNativeROMScheme` impose no
  `2 ^ width n ≤ q` upper bound on `width n`, accommodating oversized challenge hashes (analogous
  to 512-bit SHA-512 reduced modulo `ell25519`) over growing prime-order group families.

## Main definitions

* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaStrictVerifyBits`: canonical-scalar,
  identity-key-rejecting signature verifier.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaStrictNativeROMScheme`,
  `Cslib.Crypto.Protocols.EdDSABUFF.schnorrStrictEncodedROMScheme`,
  `Cslib.Crypto.Protocols.EdDSABUFF.schnorrStrictNativeROMScheme`: native word-level key-prefixed
  and plain Schnorr ROM schemes enforcing nonzero keys and canonical scalar encoding.
* `Cslib.Crypto.Protocols.EdDSABUFF.schnorrSufForkingAdversary`: certified native two-pass SUF-CMA
  forking discrete-logarithm adversary.

## Main results

* `Cslib.Crypto.Protocols.EdDSABUFF.computableInPolyTime_eddsaStrictVerifyBits`: polynomial-time
  certificate for `eddsaStrictVerifyBits`.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaStrictVerifyBits_unique`: canonical scalar uniqueness.
* `Cslib.Crypto.Protocols.EdDSABUFF.eddsaStrictVerifyBits_schnorrSignCoins`,
  `Cslib.Crypto.Protocols.EdDSABUFF.eddsaStrictNativeROMScheme_correct`: canonical-scalar signing
  verification and honest completeness of `eddsaStrictNativeROMScheme`.
* `Cslib.Crypto.Protocols.EdDSABUFF.wordSufCmaGame_eddsaStrictNativeROMScheme_eq`: exact SUF-CMA
  equivalence between key-prefixed and plain canonical Schnorr via `eddsaToSchnorrForger`.
* `Cslib.Crypto.Protocols.EdDSABUFF.isPPTOn_schnorrSufForkingAdversary`: uniform strict-PPT
  certificate for the native two-pass SUF-CMA forking adversary.
* `Cslib.Crypto.Protocols.EdDSABUFF.sufCma_schnorrStrictNativeROMScheme`,
  `Cslib.Crypto.Protocols.EdDSABUFF.sufCma_eddsaStrictNativeROMScheme`: asymptotic uniform
  strict-PPT `ROMSignature.SUFCMA` under `PrimeOrderGroupFamily.DiscreteLog` without
  `2 ^ width n ≤ q`.

## References

* [S. Josefsson and I. Liusvaara, *Edwards-Curve Digital Signature Algorithm (EdDSA)*, RFC 8032,
  January 2017][JosefssonLiusvaara2017], Sections 5.1.6–5.1.7.
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 19.6.1 (printed pp. 784-787, PDF pp. 798-801) and
  Section 19.12, Exercise 19.17(a) (printed p. 815, PDF p. 829).
* J. Brendel, C. Cremers, D. Jackson, and M. Zhao, *The Provable Security of Ed25519: Theory and
  Practice*, IEEE S&P 2021 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.EdDSABUFF

open Cslib Cslib.Crypto Cslib.Crypto.PrimeOrderGroupFamily Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.ROMSignature Cslib.Crypto.Protocols.SigmaProtocol
open Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal NNReal

/-! ### 1. Canonical-Scalar Verification and Strict Native ROM Schemes -/

/-- Canonical-scalar, canonical-identity-key-rejecting Schnorr/EdDSA verification on encoded
signature words: checks `pk != F.encode d 0`, canonical pair framing
`sig == encProd encBits encBits (t, z)`, canonical scalar representation
`z == (ofBits z % F.order d).bits`, and algebraic Schnorr verification. -/
@[expose] def eddsaStrictVerifyBits (F : PrimeOrderGroupFamily) (d : F.Desc)
    (pk _msg sig roOut : List Bool) : Bool :=
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  (pk != F.encode d 0) && (sig == encProd encBits encBits tz) &&
    (tz.2 == (ofBits tz.2 % F.order d).bits) &&
    F.encodeSchnorrVerify d pk tz.1 roOut tz.2

/-- `eddsaStrictVerifyBits` is computable in plain polynomial time. -/
theorem computableInPolyTime_eddsaStrictVerifyBits (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun (d, pk, msg, sig, roOut) => eddsaStrictVerifyBits F d pk msg sig roOut)
      (encProd F.encDesc (encProd encBits (encProd encBits (encProd encBits encBits))))
      encBool := by
  have hdec := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hofBits : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  have hver := F.computableInPolyTime_schnorrSigVerifyBits
  have heq : (fun (d, pk, msg, sig, roOut) => eddsaStrictVerifyBits F d pk msg sig roOut) =
      fun (d, pk, msg, sig, roOut) =>
        let tz := (Decoder.bits.pair Decoder.bits).decode sig
        (pk != F.encode d 0) && (sig == encProd encBits encBits tz) &&
          (tz.2 == (ofBits tz.2 % F.order d).bits) &&
          F.schnorrSigVerifyBits (d, pk, msg, tz, roOut) := rfl
  rw [heq]
  realize_ppt

/-- Canonical-scalar verification has unique valid signature words: under a canonical public key
`F.encode d u`, two accepting signatures sharing the same commitment word `t` and challenge `roOut`
must be equal bit-for-bit. -/
theorem eddsaStrictVerifyBits_unique (F : PrimeOrderGroupFamily) (d : F.Desc) (u : F.Carrier d)
    {msg₁ msg₂ sig₁ sig₂ roOut : List Bool}
    (h1 : eddsaStrictVerifyBits F d (F.encode d u) msg₁ sig₁ roOut = true)
    (h2 : eddsaStrictVerifyBits F d (F.encode d u) msg₂ sig₂ roOut = true)
    (ht : ((Decoder.bits.pair Decoder.bits).decode sig₁).1 =
      ((Decoder.bits.pair Decoder.bits).decode sig₂).1) :
    sig₁ = sig₂ := by
  simp only [eddsaStrictVerifyBits, Bool.and_eq_true, beq_iff_eq,
    F.encodeSchnorrVerify_eq_true_iff] at h1 h2
  obtain ⟨⟨⟨_, hsig1⟩, hz1⟩, heq1⟩ := h1
  obtain ⟨⟨⟨_, hsig2⟩, hz2⟩, heq2⟩ := h2
  rw [ht] at heq1
  have hsub := F.encode_injective d (heq1.symm.trans heq2)
  have hsmul : (ofBits ((Decoder.bits.pair Decoder.bits).decode sig₁).2 : ZMod (F.order d)) •
      F.generator d =
      (ofBits ((Decoder.bits.pair Decoder.bits).decode sig₂).2 : ZMod (F.order d)) •
        F.generator d := sub_left_inj.mp hsub
  have hmod : ofBits ((Decoder.bits.pair Decoder.bits).decode sig₁).2 % F.order d =
      ofBits ((Decoder.bits.pair Decoder.bits).decode sig₂).2 % F.order d := by
    have hzeq := congrArg ZMod.val (F.smul_generator_injective d hsmul)
    simpa only [ZMod.val_natCast] using hzeq
  have hzEq : ((Decoder.bits.pair Decoder.bits).decode sig₁).2 =
      ((Decoder.bits.pair Decoder.bits).decode sig₂).2 := by
    rw [hz1, hz2, hmod]
  rw [hsig1, hsig2, Prod.ext ht hzEq]

/-- Any signature word generated by `F.schnorrSignCoins` from a valid nonzero key pair
`sk • F.generator d = pk` (`pk ≠ 0`) and canonical scalar encoding passes
`eddsaStrictVerifyBits`. -/
theorem eddsaStrictVerifyBits_schnorrSignCoins (F : PrimeOrderGroupFamily) (d : F.Desc)
    {sk : ZMod (F.order d)} {pk : F.Carrier d} (hpk : sk • F.generator d = pk) (hpk_ne : pk ≠ 0)
    (msg : List Bool) (r : ZMod (F.order d)) (c : List Bool) :
    eddsaStrictVerifyBits F d (F.encode d pk) msg
      (encProd encBits encBits
        (F.schnorrSignCoins (d, F.encScalar d sk, msg, F.encScalar d r, c))) c = true := by
  have hbase := eddsaVerifyBits_schnorrSignCoins F d hpk hpk_ne msg r c
  simp only [eddsaVerifyBits, Bool.and_eq_true, (Decoder.bits.pair Decoder.bits).decode_enc,
    PrimeOrderGroupFamily.schnorrSigVerifyBits, F.schnorrSignCoins_encScalar] at hbase
  have hcanon : F.encScalar d (r + (ofBits c : ZMod (F.order d)) * sk) =
      (ofBits (F.encScalar d (r + (ofBits c : ZMod (F.order d)) * sk)) % F.order d).bits := by
    change (r + (ofBits c : ZMod (F.order d)) * sk).val.bits =
      (ofBits (r + (ofBits c : ZMod (F.order d)) * sk).val.bits % F.order d).bits
    rw [ofBits_bits, Nat.mod_eq_of_lt (ZMod.val_lt _)]
  simp only [eddsaStrictVerifyBits, Bool.and_eq_true, (Decoder.bits.pair Decoder.bits).decode_enc,
    beq_self_eq_true, hbase.1, hbase.2, and_true, F.schnorrSignCoins_encScalar, ← hcanon]

/-- Native word-level canonical key-prefixed Schnorr ROM scheme over a `PrimeOrderGroupFamily`,
using the strict-PPT nonzero key generator `eddsaKeyGen`, randomized nonce sampler `F.sampleExp`,
framed hash input `encEdDSAHashQuery (R, pk, msg)`, and canonical-scalar identity-key-rejecting
verification `eddsaStrictVerifyBits`. -/
noncomputable def eddsaStrictNativeROMScheme (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) :
    Scheme (List Bool) (List Bool × List Bool) (List Bool) (List Bool) (List Bool) (BitString m)
    where
  keyGen := (ProbComp.eval (eddsaKeyGen F n d)).map fun keys => (keys.1, keys)
  SignCoins := ZMod (F.order d)
  signCoins _ _ := (ProbComp.eval (F.sampleExp n d)).map Nat.cast
  sign keys msg r :=
    let R := F.schnorrCommitBits (d, F.encScalar d r)
    (fun c => encProd encBits encBits
      (F.schnorrSignCoins (d, keys.2, msg, F.encScalar d r, List.ofFn c))) <$>
      OracleComp.query (encEdDSAHashQuery ⟨R, keys.1, msg⟩)
  verify pk msg sig :=
    let tz := (Decoder.bits.pair Decoder.bits).decode sig
    (fun c => eddsaStrictVerifyBits F d pk msg sig (List.ofFn c)) <$>
      OracleComp.query (encEdDSAHashQuery ⟨tz.1, pk, msg⟩)

private lemma memoize_instBEq_eq {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    (f : α → PMF β) (a : α) (cache : List (α × β)) :
    @Cslib.memoize α β PMF _ instBEqOfDecidableEq f a cache =
      Cslib.memoize f a cache := by
  unfold Cslib.memoize
  rw [List.lookup_beq_congr instBEqOfDecidableEq _ a cache]

/-- Honest completeness of `eddsaStrictNativeROMScheme`: every signature generated by the native
canonical key-prefixed Schnorr scheme verifies under the shared random oracle. -/
theorem eddsaStrictNativeROMScheme_correct (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) : (eddsaStrictNativeROMScheme F n d m).Correct :=
  eddsaROMScheme_correct_of_verifyBits F n d m (eddsaStrictVerifyBits F d) fun hx msg r c =>
    eddsaStrictVerifyBits_schnorrSignCoins F d rfl
      (fun h => hx (F.smul_generator_injective d (h.trans (zero_smul _ _).symm))) msg r c

/-- Canonical-scalar Schnorr ROM scheme parameterized by key and nonce laws (for statistical
transport from actual samplers to ideal uniform samplers). -/
noncomputable def schnorrStrictEncodedROMScheme (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d))) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString m) where
  keyGen := keyLaw
  SignCoins := ZMod (F.order d)
  signCoins _ _ := nonceLaw
  sign sk msg r :=
    let R := F.schnorrCommitBits (d, F.encScalar d r)
    (fun c => encProd encBits encBits
      (F.schnorrSignCoins (d, sk, msg, F.encScalar d r, List.ofFn c))) <$>
      OracleComp.query (encProd encBits encBits (msg, R))
  verify pk msg sig :=
    let tz := (Decoder.bits.pair Decoder.bits).decode sig
    (fun c => eddsaStrictVerifyBits F d pk msg sig (List.ofFn c)) <$>
      OracleComp.query (encProd encBits encBits (msg, tz.1))

/-- Native word-level canonical Schnorr ROM scheme (nonzero key sampler `eddsaKeyGen`, randomized
nonce sampler `sampleExp`, and canonical identity-key-rejecting verification
`eddsaStrictVerifyBits`). -/
noncomputable abbrev schnorrStrictNativeROMScheme (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) :
    Scheme (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (BitString m) :=
  schnorrStrictEncodedROMScheme F d m (ProbComp.eval (eddsaKeyGen F n d))
    ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)

/-! ### 2. Exact SUF-CMA Equivalence Between EdDSA and Schnorr via `eddsaToSchnorrForger` -/

private lemma eddsaStrict_logged_step_comm (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m cap : ℕ) (hm : m ≤ cap) {pk sk : List Bool}
    (hsigCap : ∀ msg (r : ZMod (F.order d)) (c : BitString m),
      (encProd encBits encBits
        (F.schnorrSignCoins (d, sk, msg, F.encScalar d r, List.ofFn c))).length ≤ cap)
    (req : Bool × List Bool)
    (st : List (List Bool × List Bool) × List (List Bool × BitString m)) :
    let φ : List Bool ↪ List Bool := ⟨eddsaToSchnorrQuery pk, eddsaToSchnorrQuery_injective pk⟩
    let mapSt : List (List Bool × List Bool) × List (List Bool × BitString m) →
        List (List Bool × List Bool) × List (List Bool × BitString m) :=
      Prod.map id (List.map (Prod.map φ id))
    (wordLoggedHandler (encBitString m) (eddsaStrictNativeROMScheme F n d m) (pk, sk) req st).map
        (Prod.map id mapSt) =
      ProbOracleComp.runWith
        (wordLoggedHandler (encBitString m) (schnorrStrictNativeROMScheme F n d m) sk)
        (if req.1 then List.take cap <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (true, φ req.2)
         else List.take cap <$>
            ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2))
        (mapSt st) := by
  intro φ mapSt
  rcases req with ⟨op, word⟩
  rcases st with ⟨pairs, cache⟩
  cases op with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.runWith_map,
      ProbOracleComp.runWith_query, wordLoggedHandler, forgerWorldImpl, OracleComp.sumHandler,
      eddsaStrictNativeROMScheme, schnorrStrictNativeROMScheme, schnorrStrictEncodedROMScheme,
      OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, pmf_norm, mapSt,
      Prod.map_apply, id_eq]
    refine congrArg (PMF.bind _) (funext fun r => ?_)
    have hcomm := oracle_map_cache φ
      (encEdDSAHashQuery ⟨F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d))), pk, word⟩)
      cache
    have hq : φ (encEdDSAHashQuery
          ⟨F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d))), pk, word⟩) =
        encProd encBits encBits
          (word, F.schnorrCommitBits (d, F.encScalar d (r : ZMod (F.order d)))) :=
      eddsaToSchnorrQuery_encEdDSAHashQuery _ _ _
    rw [hq] at hcomm
    dsimp only [StateT.run]
    simp only [pmf_norm, ← hcomm, Function.comp_def]
    refine congrArg (PMF.bind _) (funext fun ⟨c, cache'⟩ => ?_)
    simp only [Prod.map_apply, id_eq,
      List.take_of_length_le (hsigCap word (r : ZMod (F.order d)) c)]
  | true =>
    simp only [↓reduceIte, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
      wordLoggedHandler, mapSt, Prod.map_apply, id_eq, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.map_bind, PMF.pure_map]
    have hcomm := oracle_map_cache φ word cache
    rw [← hcomm, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun ⟨c, cache'⟩ => ?_)
    have hlen : (encBitString m c).length ≤ cap := by
      simpa only [encBitString_apply, List.length_ofFn] using hm
    simp only [Function.comp_def, Prod.map_apply, id_eq, List.take_of_length_le hlen]

/-- **Exact SUF-CMA Game Equality**: whenever `cap n` dominates both `m`-bit challenges and encoded
signatures, `wordSufCmaGame` of `eddsaStrictNativeROMScheme` equals `wordSufCmaGame` of
`schnorrStrictNativeROMScheme` on the certified reduction `eddsaToSchnorrForger cap forger`. -/
theorem wordSufCmaGame_eddsaStrictNativeROMScheme_eq (F : PrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (m : ℕ) (cap : ℕ → ℕ) (hm : m ≤ cap n)
    (hsigCap : ∀ keys ∈ (ProbComp.eval (eddsaKeyGen F n d)).support,
      ∀ msg (r : ZMod (F.order d)) (c : BitString m),
        (encProd encBits encBits
          (F.schnorrSignCoins (d, keys.2, msg, F.encScalar d r, List.ofFn c))).length ≤ cap n)
    (forger : ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool)) :
    wordSufCmaGame (encBitString m) (eddsaStrictNativeROMScheme F n d m) (forger n) =
      wordSufCmaGame (encBitString m) (schnorrStrictNativeROMScheme F n d m)
        (eddsaToSchnorrForger cap forger n) := by
  simp only [wordSufCmaGame, worldGame, eval_world_worldRealize, runWith_runLogged_routeWordProgram,
    eddsaToSchnorrForger, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_map]
  change ((ProbComp.eval (eddsaKeyGen F n d)).map fun keys => (keys.1, keys)).bind _ =
    (ProbComp.eval (eddsaKeyGen F n d)).bind _
  rw [PMF.bind_map]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ⟨pk, sk⟩ hkeys => ?_
  let φ : List Bool ↪ List Bool := ⟨eddsaToSchnorrQuery pk, eddsaToSchnorrQuery_injective pk⟩
  let mapSt : List (List Bool × List Bool) × List (List Bool × BitString m) →
      List (List Bool × List Bool) × List (List Bool × BitString m) :=
    Prod.map id (List.map (Prod.map φ id))
  dsimp only [Function.comp_def]
  rw [ProbOracleComp.runWith_simulate_eta]
  have hrun := ProbOracleComp.runWith_map_state
    (wordLoggedHandler (encBitString m) (eddsaStrictNativeROMScheme F n d m) (pk, sk))
    (fun req st => ProbOracleComp.runWith
      (wordLoggedHandler (encBitString m) (schnorrStrictNativeROMScheme F n d m) sk)
      (if req.1 then List.take (cap n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool)
            (true, eddsaToSchnorrQuery pk req.2)
       else List.take (cap n) <$>
          ProbOracleComp.query (spec := fun _ : Bool × List Bool => List Bool) (false, req.2)) st)
    mapSt (eddsaStrict_logged_step_comm F n d m (cap n) hm (hsigCap (pk, sk) hkeys))
    (forger n pk) ([], [])
  change (ProbOracleComp.runWith _ (forger n pk) ([], [])).bind _ =
    (ProbOracleComp.runWith _ (forger n pk) (mapSt ([], []))).bind _
  rw [← hrun, PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun ⟨⟨msg, sig⟩, pairs, cache⟩ => ?_)
  simp only [Function.comp_def, Prod.map_apply, id_eq, mapSt, eddsaStrictNativeROMScheme,
    schnorrStrictNativeROMScheme, schnorrStrictEncodedROMScheme,
    OracleComp.interpret_map, OracleComp.interpret_query, StateT.run_map, PMF.monad_map_eq_map,
    PMF.bind_map]
  dsimp only [StateT.run]
  have hver := oracle_map_cache φ
    (encEdDSAHashQuery ⟨((Decoder.bits.pair Decoder.bits).decode sig).1, pk, msg⟩) cache
  have hq : φ (encEdDSAHashQuery ⟨((Decoder.bits.pair Decoder.bits).decode sig).1, pk, msg⟩) =
      encProd encBits encBits (msg, ((Decoder.bits.pair Decoder.bits).decode sig).1) :=
    eddsaToSchnorrQuery_encEdDSAHashQuery _ _ _
  rw [hq] at hver
  rw [← hver, PMF.bind_map]
  rfl

/-! ### 3. Certified Native Two-Pass SUF-CMA Forking Adversary -/

/-- One call of the native SUF-CMA forking pass: hash calls delegate verbatim to `schnorrForkStep`;
signing calls log the commitment-bound hash point `encProd encBits encBits (msg, t)` rather than
just `msg`, matching `UniqueResponses`-based `(msg, t)`-freshness. -/
private def schnorrSufForkStep (banks : SchnorrForkBanks) (request : Bool × List Bool)
    (state : SchnorrForkState) : List Bool × SchnorrForkState :=
  let (hash, word) := request
  if hash then schnorrForkStep banks (true, word) state
  else
    let (t, challenge, z) := banks.transcripts.getD state.used ([], [], [])
    let pt := encProd encBits encBits (word, t)
    (encProd encBits encBits (t, z),
      ⟨⟨pt, challenge, 0⟩ :: state.table, pt :: state.log, state.count, state.used + 1⟩)

private abbrev SufStepInput := SchnorrForkBanks × (Bool × List Bool) × SchnorrForkState

private abbrev encSufStepInput : SufStepInput ↪ List Bool :=
  encProd encSchnorrForkBanks (encProd (encProd encBool encBits) encSchnorrForkState)

private def sufForkSignFrom (p : SufStepInput × (List Bool × List Bool × List Bool)) :
    List Bool × SchnorrForkState :=
  let pt := encProd encBits encBits (p.1.2.1.2, p.2.1)
  (encProd encBits encBits (p.2.1, p.2.2.2),
    ⟨⟨pt, p.2.2.1, 0⟩ :: p.1.2.2.table, pt :: p.1.2.2.log, p.1.2.2.count, p.1.2.2.used + 1⟩)

private theorem computableInPolyTime_schnorrSufForkStep :
    ComputableInPolyTime
      (fun (banks, request, state) => schnorrSufForkStep banks request state)
      encSufStepInput (encProd encBits encSchnorrForkState) := by
  have hsign : ComputableInPolyTime sufForkSignFrom
      (encProd encSufStepInput (encProd encBits (encProd encBits encBits)))
      (encProd encBits encSchnorrForkState) := by
    have : ComputableInPolyTime
        (fun p : SufStepInput × (List Bool × List Bool × List Bool) =>
          (encProd encBits encBits) (p.2.1, p.2.2.2))
        (encProd encSufStepInput (encProd encBits (encProd encBits encBits))) encBits :=
      ComputableInPolyTime.encoding_comp (by fun_prop)
    have : ComputableInPolyTime
        (fun p : SufStepInput × (List Bool × List Bool × List Bool) =>
          (encProd encBits encBits) (p.1.2.1.2, p.2.1))
        (encProd encSufStepInput (encProd encBits (encProd encBits encBits))) encBits :=
      ComputableInPolyTime.encoding_comp (by fun_prop)
    unfold sufForkSignFrom
    fun_prop
  have hread := ComputableInPolyTime.listGetDWithInput
    (show ComputableInPolyTime (fun x : SufStepInput => x.1.transcripts) encSufStepInput
      (encList (encProd encBits (encProd encBits encBits))) by fun_prop)
    (show ComputableInPolyTime (fun x : SufStepInput => x.2.2.used) encSufStepInput
      encUnary by fun_prop) ([], [], [])
  have hfun : (fun x : SufStepInput => schnorrSufForkStep x.1 x.2.1 x.2.2) =
      fun x => if x.2.1.1 then schnorrForkStep x.1 (true, x.2.1.2) x.2.2
        else sufForkSignFrom (x, x.1.transcripts.getD x.2.2.used ([], [], [])) := by
    funext ⟨_, ⟨hash, _⟩, _⟩
    cases hash <;> rfl
  rw [hfun]
  exact ComputableInPolyTime.ite'
    (show ComputableInPolyTime (fun x : SufStepInput => x.2.1.1) encSufStepInput encBool by
      fun_prop)
    (computableInPolyTime_schnorrForkStep.comp
      (show ComputableInPolyTime (fun x : SufStepInput => (x.1, (true, x.2.1.2), x.2.2))
        encSufStepInput encSufStepInput by fun_prop))
    (hsign.comp (ComputableInPolyTime.id'.prod hread))

private theorem forkInvariant_schnorrSufForkStep (banks : SchnorrForkBanks)
    (request : Bool × List Bool) (state : SchnorrForkState) (h : ForkInvariant banks state) :
    ForkInvariant banks (schnorrSufForkStep banks request state).2 ∧
      (schnorrSufForkStep banks request state).1.length ≤
        2 * (encSchnorrForkBanks banks).length + 1 ∧
      (encSchnorrForkState (schnorrSufForkStep banks request state).2).length ≤
        (encSchnorrForkState state).length +
          60 * ((encSchnorrForkBanks banks).length + request.2.length + 1) := by
  obtain ⟨transcripts, answers⟩ := banks
  obtain ⟨hash, word⟩ := request
  obtain ⟨table, log, count, used⟩ := state
  have hbanks : (encList (encProd encBits (encProd encBits encBits)) transcripts).length +
      (encList encBits answers).length ≤ (encSchnorrForkBanks ⟨transcripts, answers⟩).length := by
    enc_len [encSchnorrForkBanks_apply]
  cases hash with
  | false =>
    have hmem : (encProd encBits (encProd encBits encBits)
        (transcripts.getD used ([], [], []))).length ≤
        (encList (encProd encBits (encProd encBits encBits)) transcripts).length + 2 := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : transcripts[used]? with
      | none => simp
      | some tr =>
        have := length_le_encList_of_mem (encProd encBits (encProd encBits encBits))
          (List.mem_of_getElem? hget)
        simp only [Option.getD_some]
        omega
    simp only [schnorrSufForkStep, Bool.false_eq_true, ite_false]
    generalize transcripts.getD used ([], [], []) = tr at hmem ⊢
    obtain ⟨t, ch, z⟩ := tr
    refine ⟨?_, by enc_len at hmem ⊢,
      by enc_len [encSchnorrForkState_apply, encSchnorrForkEntry_apply] at hmem ⊢⟩
    intro entry hentry
    rcases List.mem_cons.mp hentry with rfl | hentry
    · dsimp only
      enc_len at hmem ⊢
    · exact h entry hentry
  | true =>
    obtain ⟨h1, h2, h3⟩ := forkTableBounded_schnorrForkStep_hash transcripts answers (by omega) word
      ⟨table, log, count, used⟩ h
    simp only [schnorrSufForkStep, ite_true]
    exact ⟨h1, h2, by omega⟩

private noncomputable def schnorrSufForkRun {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (input : SchnorrForkPassInput) : ProbComp ((List Bool × List Bool) × SchnorrForkState) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (fun request state => pure (schnorrSufForkStep input.banks request state)))
    (savedWordReplay machine (fun op word => ProbOracleComp.query (op, word)) c e keyC keyD
      (input.secParam, input.publicKey, input.tape))).run ⟨[], [], 0, 0⟩

private theorem isPPTOn_schnorrSufForkRun {k : ℕ} {Control : Type} [Finite Control]
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) :
    IsPPTOn encSchnorrForkPassInput (encProd (encProd encBits encBits) encSchnorrForkState)
      (schnorrSufForkRun machine c e keyC keyD) := by
  have hhandler : IsPPTOn
      (encProd encSchnorrForkPassInput (encProd (encProd encBool encBits) encSchnorrForkState))
      (encProd encBits encSchnorrForkState)
      (fun (caller, request, state) => pure (schnorrSufForkStep caller.banks request state)) :=
    (computableInPolyTime_schnorrSufForkStep.comp
      (show ComputableInPolyTime
        (fun x : SchnorrForkPassInput × (Bool × List Bool) × SchnorrForkState =>
          (x.1.banks, x.2.1, x.2.2)) _ _ by fun_prop)).isPPTOn
  refine (isOraclePPTOn_savedWordReplay machine c e keyC keyD).run_interpret_preprocess
    (input := encSchnorrForkPassInput) (operationEncoding := encBool)
    (stateEncoding := encSchnorrForkState)
    (handler := fun caller request state => pure (schnorrSufForkStep caller.banks request state))
    (prepare := fun caller : SchnorrForkPassInput =>
      (caller.secParam, caller.publicKey, caller.tape))
    (initial := fun _ => (⟨[], [], 0, 0⟩ : SchnorrForkState))
    (resources := fun caller word =>
      60 * ((encSchnorrForkPassInput caller).length + word.length + 1))
    (by fun_prop) hhandler (ComputableInPolyTime.const _)
    (fun caller state => ForkInvariant caller.banks state) (fun _ _ => by simp)
    (by fun_prop) ?_
  intro caller request state hstate result hresult
  simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hresult
  subst hresult
  obtain ⟨hinv, hreply, hgrowth⟩ :=
    forkInvariant_schnorrSufForkStep caller.banks request state hstate
  have hbanks : (encSchnorrForkBanks caller.banks).length ≤
      (encSchnorrForkPassInput caller).length := by
    enc_len [encSchnorrForkPassInput_apply]
  exact ⟨hinv, by omega, by omega⟩

private def schnorrSufForkFinish (F : PrimeOrderGroupFamily) (d : F.Desc) (pk : List Bool)
    (answers : List (List Bool)) (out : (List Bool × List Bool) × SchnorrForkState) :
    ℕ × List Bool × List Bool :=
  let ((msg, sig), state) := out
  let (t, z) := (Decoder.bits.pair Decoder.bits).decode sig
  let pt := encProd encBits encBits (msg, t)
  F.schnorrForkResolve d pk answers pt t z
    ((pk != F.encode d 0) && (sig == encProd encBits encBits (t, z)) &&
      (z == (ofBits z % F.order d).bits) && !state.log.contains pt) state

private theorem computableInPolyTime_schnorrSufForkFinish (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime (fun ((d, pk, answers), out) => schnorrSufForkFinish F d pk answers out)
      (encProd (encProd F.encDesc (encProd encBits (encList encBits)))
        (encProd (encProd encBits encBits) encSchnorrForkState))
      encSchnorrForkPassOutput := by
  have hdecode := (Decoder.bits.pair Decoder.bits).computableInPolyTime
  have hres := F.computableInPolyTime_schnorrForkResolve
  have hofBits : ComputableInPolyTime ofBits encBits encNat := ComputableInPolyTime.bitsToNat
  unfold schnorrSufForkFinish
  realize_ppt

private noncomputable def schnorrSufForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ) (d : F.Desc)
    (input : SchnorrForkPassInput) : ProbComp (ℕ × List Bool × List Bool) :=
  schnorrSufForkFinish F d input.publicKey input.banks.answers <$>
    schnorrSufForkRun machine c e keyC keyD input

private theorem isPPTOn_schnorrSufForkPass (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) :
    IsPPTOn (encProd F.encDesc encSchnorrForkPassInput) encSchnorrForkPassOutput
      (fun (d, input) => schnorrSufForkPass F machine c e keyC keyD d input) := by
  have hrun := isPPTOn_schnorrSufForkRun machine c e keyC keyD
  have hfin := computableInPolyTime_schnorrSufForkFinish F
  unfold schnorrSufForkPass
  realize_ppt

/-- **Certified Native Two-Pass SUF-CMA Forking Discrete-Logarithm Adversary**: runs
`schnorrSufForkPass` twice on shared saved coins and simulated transcripts with challenge answers
spliced at the first pass's named fork index, and extracts the discrete logarithm via
`F.schnorrForkOutput`. -/
noncomputable def schnorrSufForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (width : ℕ → ℕ) (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) := do
  let (d, pk) := input
  let budget := savedCoinBudget c e keyC keyD n
  let tape ← BitString.sampleList budget
  let transcripts ← OracleComp.replicate (budget + budget)
    (F.schnorrSimulatedTranscript n d pk (width n))
  let answers ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let answers' ← OracleComp.replicate (budget + 1) (BitString.sampleList (width n))
  let first ← schnorrSufForkPass F machine c e keyC keyD d ⟨n, pk, tape, ⟨transcripts, answers⟩⟩
  let second ← schnorrSufForkPass F machine c e keyC keyD d
    ⟨n, pk, tape, ⟨transcripts, answers.take (first.1 - 1) ++ answers'.drop (first.1 - 1)⟩⟩
  return F.schnorrForkOutput d answers answers' first second

/-- **Uniform strict-PPT certificate for `schnorrSufForkingAdversary`**. -/
theorem isPPTOn_schnorrSufForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    [Finite Control] (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => schnorrSufForkingAdversary F machine c e keyC keyD width input.1 input.2) := by
  have hsim : IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits encUnary)))
      encTranscript
      (fun x : ℕ × F.Desc × List Bool × ℕ =>
        F.schnorrSimulatedTranscript x.1 x.2.1 x.2.2.1 x.2.2.2) :=
    F.isPPTOn_schnorrSimulatedTranscript (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpass := isPPTOn_schnorrSufForkPass F machine c e keyC keyD
  have hout := F.computableInPolyTime_schnorrForkOutput
  unfold schnorrSufForkingAdversary
  realize_ppt

/-! ### 4. Pass Agreement, Unique-Responses Reduction, and Discrete-Log Extraction -/

private noncomputable def schnorrSufSigner (m : ℕ) :
    ForkingReduction.Signer (List Bool) (List Bool) (List Bool) (BitString m) (List Bool)
      (List Bool × BitString m × List Bool) where
  fallback := ([], fun _ => false, [])
  step := fun (t, c, z) msg =>
    let pt := encProd encBits encBits (msg, t)
    (encProd encBits encBits (t, z), some (pt, c, pt))

private def schnorrSufCheck (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ) (y : F.Carrier d) :
    ForkingReduction.Check (List Bool) (List Bool × List Bool) (BitString m) (List Bool)
      (List Bool) (List Bool) where
  point msg ts := encProd encBits encBits (msg, ts.1)
  accepts _ ts c z :=
    F.encodeSchnorrVerify d (F.encode d y) ts.1 (List.ofFn c) z &&
      (F.encode d y != F.encode d 0) &&
      (ts.2 == encProd encBits encBits (ts.1, z)) && (z == (ofBits z % F.order d).bits)
  fresh msg ts log := !log.contains (encProd encBits encBits (msg, ts.1))

private lemma schnorrSufCheck_rejectsProgrammed (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (y : F.Carrier d) :
    ForkingReduction.RejectsProgrammed (schnorrSufSigner m) (schnorrSufCheck F d m y) := by
  intro tr msg x c l hr msg' ts log hpt hl
  simp only [schnorrSufSigner, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, -, rfl⟩ := hr
  simp only [schnorrSufCheck] at hpt ⊢
  rw [hpt, Bool.not_eq_false', List.contains_eq_mem, decide_eq_true_eq]
  exact hl

private def decodeSufOut (sig : List Bool) : (List Bool × List Bool) × List Bool :=
  let tz := (Decoder.bits.pair Decoder.bits).decode sig
  ((tz.1, sig), tz.2)

private noncomputable def schnorrSufTypedRawStep {m : ℕ} (request : Bool × List Bool) :
    StateT (SchnorrTypedState m) (OracleComp (fun _ : List Bool => BitString m)) (List Bool) :=
  OracleComp.interpret (ForkingReduction.handler (schnorrSufSigner m))
    (wordQuery (encBitString m) request.1 request.2)

private lemma schnorrSufForkStep_nativeState {m : ℕ}
    (trs : List (List Bool × BitString m × List Bool)) (answers : List (BitString m))
    (default : BitString m) (st : SchnorrTypedState m) (used : ℕ)
    (hsamples : st.samples = trs.drop used) (hused : used < trs.length)
    (hcount : st.count < answers.length) (request : Bool × List Bool) :
    let run := OracleComp.runWithAnswers default
      ((schnorrSufTypedRawStep request).run st) (answers.drop st.count)
    schnorrSufForkStep ⟨trs.map transcriptWords, answers.map List.ofFn⟩ request
        (forkNativeState st used) =
      (run.1.1, forkNativeState run.1.2 (used + 1)) ∧ run.1.2.samples = trs.drop (used + 1) ∧
      run.1.2.count = st.count + run.2.length ∧ run.2.length ≤ 1 := by
  obtain ⟨op, word⟩ := request
  cases op with
  | true =>
    have hraw : schnorrSufTypedRawStep (m := m) (true, word) =
        List.ofFn <$> ForkingReduction.handler (schnorrSufSigner m) (Sum.inr word) := by
      simp only [schnorrSufTypedRawStep, wordQuery, interp_norm]
      rfl
    rw [hraw]
    exact schnorrForkStep_hash_nativeState _ (trs.map transcriptWords) trs answers default st used
      hsamples hcount word
  | false =>
    obtain ⟨tr, htr⟩ : ∃ tr, trs[used]? = some tr := ⟨trs[used], List.getElem?_eq_getElem hused⟩
    have hhead : st.samples.headD (schnorrSufSigner m).fallback = tr := by
      rw [hsamples, List.headD_eq_head?_getD, List.head?_drop, htr, Option.getD_some]
    have htail : st.samples.tail = trs.drop (used + 1) := by rw [hsamples, List.tail_drop]
    obtain ⟨t, c, z⟩ := tr
    have hget : (trs.map transcriptWords).getD used ([], [], []) = (t, List.ofFn c, z) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, htr]
      rfl
    have hraw : schnorrSufTypedRawStep (m := m) (false, word) =
        ForkingReduction.handler (schnorrSufSigner m) (Sum.inl word) := by
      simp only [schnorrSufTypedRawStep, wordQuery, interp_norm]
    simp only [hraw, ForkingReduction.handler, StateT.run, OracleComp.runWithAnswers_pure, hhead]
    simp only [schnorrSufSigner, ForkingReduction.State.record]
    refine ⟨?_, htail, by simp, by simp⟩
    simp only [schnorrSufForkStep, Bool.false_eq_true, ite_false, forkNativeState, hget,
      List.map_cons, forkNativeEntry, forkPositionTag]

private noncomputable def schnorrSufForkingProgram (F : PrimeOrderGroupFamily) (d : F.Desc) {m : ℕ}
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    (s : F.Carrier d × A.Coins × List (List Bool × BitString m × List Bool)) :
    OracleComp (fun _ : List Bool => BitString m)
      (Option ℕ × ForkingReduction.Outcome (List Bool) (List Bool × List Bool) (BitString m)
        (List Bool)) :=
  ForkingReduction.program (schnorrSufSigner m) (schnorrSufCheck F d m s.1)
    (Prod.map id decodeSufOut <$> A.forge (F.encode d s.1) s.2.1) s.2.2

private lemma eval_schnorrSufForkPass (F : PrimeOrderGroupFamily) {m k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (y : F.Carrier d) (coins : List Bool)
    (trs : List (List Bool × BitString m × List Bool))
    (htrs : savedCoinBudget c e keyC keyD n ≤ trs.length)
    (answers : Fin (savedCoinBudget c e keyC keyD n + 1) → BitString m) (default : BitString m) :
    ProbComp.eval (schnorrSufForkPass F machine c e keyC keyD d
        ⟨n, F.encode d y, coins, ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩⟩) =
      PMF.pure (forkRunWords (OracleComp.forkingAlgorithm default
        (savedCoinBudget c e keyC keyD n + 1)
        (schnorrSufForkingProgram F d (savedCoinForger machine (encBitString m) c e keyC keyD n))
        (y, coins, trs) answers)) := by
  let rawProg : OracleComp RawWordSpec (List Bool × List Bool) :=
    savedWordReplay machine (fun op word => OracleComp.query (spec := RawWordSpec) (op, word))
      c e keyC keyD (n, F.encode d y, coins)
  have hR : OracleComp.IsQueryBounded rawProg (savedCoinBudget c e keyC keyD n) :=
    isQueryBounded_savedWordReplay machine _ (fun _ _ => OracleComp.IsCostBounded.query _)
      c e keyC keyD n (F.encode d y) coins
  simpa only [schnorrSufForkPass, schnorrSufForkRun, interpret_sumHandler_savedWordReplay,
    schnorrSufForkingProgram, forkNativeHandler, rawProg, OracleComp.forkingAlgorithm] using
    eval_forkPass_of_raw (schnorrSufSigner m) (schnorrSufCheck F d m y) decodeSufOut
      (schnorrSufForkStep ⟨trs.map transcriptWords, (List.ofFn answers).map List.ofFn⟩)
      schnorrSufTypedRawStep
      (schnorrSufForkFinish F d (F.encode d y) ((List.ofFn answers).map List.ofFn))
      trs htrs answers default rawProg hR
      (fun st used hsamples hused hcount req =>
        schnorrSufForkStep_nativeState trs (List.ofFn answers) default st used hsamples hused
          hcount req)
      (Prod.map id decodeSufOut <$>
        (savedCoinForger machine (encBitString m) c e keyC keyD n).forge (F.encode d y) coins)
      (fun st => by
        simp only [savedCoinForger, rawProg]
        rw [savedWordReplay_eq_interpret, OracleComp.interpret_map, OracleComp.interpret_interpret,
          StateT.run_map]
        rfl)
      fun msg sig st used queries hcount hlt => by
        rcases htz : (Decoder.bits.pair Decoder.bits).decode sig with ⟨t, z⟩
        have hfin := forkResolve_nativeState (schnorrSufCheck F d m y) (List.ofFn answers) default
          msg (t, sig) z
          (fun ch => F.encodeSchnorrVerify d (F.encode d y) t ch z &&
            (F.encode d y != F.encode d 0) &&
            (sig == encProd encBits encBits (t, z)) && (z == (ofBits z % F.order d).bits))
          (!st.log.contains (encProd encBits encBits (msg, t))) st used (fun _ => rfl) rfl
          queries hcount hlt
        rw [List.length_ofFn] at hfin
        simpa only [schnorrSufForkFinish, decodeSufOut, htz, schnorrForkResolve, forkResolve,
          Bool.and_assoc, forkNativeState, schnorrSufCheck] using hfin

private noncomputable def schnorrSufCoins (F : PrimeOrderGroupFamily) {k : ℕ} {Control : Type}
    (_machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD n : ℕ)
    (d : F.Desc) (m : ℕ) (y : F.Carrier d) :
    PMF (F.Carrier d × List Bool × List (List Bool × BitString m × List Bool)) :=
  (BitString.uniformList (savedCoinBudget c e keyC keyD n)).bind fun s =>
    ((PMF.iid (simulateConversation (schnorrSampledSimulate n d (m := m)) y)
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n)).map
      List.ofFn).map fun trs => (y, s, trs)

private lemma map_eval_schnorrSufForkingAdversary (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ) (n : ℕ) (d : F.Desc) (y : F.Carrier d) :
    (ProbComp.eval
        (schnorrSufForkingAdversary F machine c e keyC keyD width n (d, F.encode d y))).map
        (fun guess => (ofBits guess : ZMod (F.order d))) =
      (Probability.Forking.fork (schnorrSufCoins F machine c e keyC keyD n d (width n) y)
        (OracleComp.forkingAlgorithm (fun _ => false) (savedCoinBudget c e keyC keyD n + 1)
          (schnorrSufForkingProgram F d
            (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))).map fun
        | none => 0
        | some (_, ((_, out), _), ((_, out'), _)) =>
          extractNat (F.order d) (ofBits (List.ofFn out.challenge)) (ofBits out.response)
            (ofBits (List.ofFn out'.challenge)) (ofBits out'.response) := by
  let B := savedCoinBudget c e keyC keyD n
  let alg := OracleComp.forkingAlgorithm (fun _ => false) (B + 1)
    (schnorrSufForkingProgram F d
      (savedCoinForger machine (encBitString (width n)) c e keyC keyD n))
  simp only [schnorrSufForkingAdversary, schnorrSufCoins, Probability.Forking.fork,
    BitString.eval_sampleList, F.eval_replicate_schnorrSimulatedTranscript,
    ProbComp.eval_replicate_sampleList, pmf_norm]
  refine congrArg (PMF.bind _) (funext fun tape =>
    congrArg (PMF.bind _) (funext fun trsFn =>
      congrArg (PMF.bind _) (funext fun answers =>
        congrArg (PMF.bind _) (funext fun answers' => ?_))))
  refine (eval_schnorrTwoPassFork_of_pass d alg (y, tape, List.ofFn trsFn) answers answers'
    (fun ans => schnorrSufForkPass F machine c e keyC keyD d
      ⟨n, F.encode d y, tape, ⟨(List.ofFn trsFn).map transcriptWords, ans⟩⟩)
    (fun ans => eval_schnorrSufForkPass F machine c e keyC keyD n d y tape (List.ofFn trsFn)
      (by simp) ans (fun _ => false))).trans (congrArg PMF.pure ?_)
  dsimp only [alg, B]
  generalize h : Probability.Forking.onTapes _ (y, tape, List.ofFn trsFn) answers answers' = res
  have h' : Probability.Forking.onTapes
      (OracleComp.forkingAlgorithm (fun _ => false) (savedCoinBudget c e keyC keyD n + 1)
        (schnorrSufForkingProgram F d
          (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))
      (y, tape, List.ofFn trsFn) answers answers' = res := h
  rw [h']
  cases res <;> rfl

private lemma fork_le_discreteLogGame_add_schnorrSuf (F : PrimeOrderGroupFamily) {k : ℕ}
    {Control : Type} (machine : _root_.Turing.MultiTapePTM k Bool Control Bool)
    (c e keyC keyD : ℕ) (width : ℕ → ℕ) (description : ℕ → F.Desc) (n : ℕ) :
    let d := description n
    let B := savedCoinBudget c e keyC keyD n
    let first := (schnorrKeyGen (q := F.order d) (F.generator d)).bind fun key =>
      schnorrSufCoins F machine c e keyC keyD n d (width n) key.2
    (Probability.Forking.fork first
      (OracleComp.forkingAlgorithm (fun _ => false) (B + 1)
        (schnorrSufForkingProgram F d
          (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)))).map
        Option.isSome true ≤
      F.discreteLogGame (fun m => PMF.pure (description m))
        (schnorrSufForkingAdversary F machine c e keyC keyD width) n true +
        (((F.order d : ℝ≥0)⁻¹ + (2 ^ width n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  intro d B first
  let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
  have hfork : Probability.Forking.fork first
      (OracleComp.forkingAlgorithm (fun _ => false) (B + 1) (schnorrSufForkingProgram F d A)) =
      (schnorrKeyGen (q := F.order d) (F.generator d)).bind fun key =>
        Probability.Forking.fork (schnorrSufCoins F machine c e keyC keyD n d (width n) key.2)
          (OracleComp.forkingAlgorithm (fun _ => false) (B + 1)
            (schnorrSufForkingProgram F d A)) := by
    simp only [first, Probability.Forking.fork, PMF.monad_bind_eq_bind, PMF.bind_bind]
  have hdl : F.discreteLogGame (fun m => PMF.pure (description m))
      (schnorrSufForkingAdversary F machine c e keyC keyD width) n =
      (schnorrKeyGen (q := F.order d) (F.generator d)).bind fun key =>
        ((ProbComp.eval (schnorrSufForkingAdversary F machine c e keyC keyD width n
            (d, F.encode d key.2))).map (fun guess => (ofBits guess : ZMod (F.order d)))).map
          fun x => decide (x • F.generator d = key.2) := by
    simp only [discreteLogGame, schnorrKeyGen, pmf_norm, Function.comp_def,
      (F.smul_generator_injective d).eq_iff, d]
    rfl
  rw [hfork, PMF.map_bind, hdl]
  refine Probability.PMF.bind_apply_le_add_const_on_support _ _ fun key _ => ?_
  rw [map_eval_schnorrSufForkingAdversary, PMF.map_comp,
    ← ENNReal.coe_toNNReal (a := (PMF.map Option.isSome _) true) (PMF.apply_ne_top _ _),
    ← ENNReal.coe_toNNReal (a := (PMF.map (_ ∘ _) _) true) (PMF.apply_ne_top _ _),
    ← ENNReal.coe_add, ENNReal.coe_le_coe]
  exact ForkingReduction.succProbability_fork_isSome_le_of_mod_extract (q := F.order d)
    (schnorrSufCoins F machine c e keyC keyD n d (width n) key.2)
    (schnorrSufSigner (width n)) (fun s => schnorrSufCheck F d (width n) s.1)
    (fun s => schnorrSufCheck_rejectsProgrammed F d (width n) s.1)
    (fun s => Prod.map id decodeSufOut <$> A.forge (F.encode d s.1) s.2.1) (fun s => s.2.2)
    (Q := B + 1) (fun _ => false) _
    fun r hr j idx₁ out₁ log₁ idx₂ out₂ log₂ hreq hcne => by
      subst hreq
      obtain ⟨s, hs, hpt, _, hv, hv'⟩ := ForkingReduction.exists_of_mem_support_fork
        (first := schnorrSufCoins F machine c e keyC keyD n d (width n) key.2)
        (schnorrSufSigner (width n)) (fun s => schnorrSufCheck F d (width n) s.1)
        (fun s => schnorrSufCheck_rejectsProgrammed F d (width n) s.1)
        (fun s => Prod.map id decodeSufOut <$> A.forge (F.encode d s.1) s.2.1)
        (fun s => s.2.2) hr
      supp_cases hs [schnorrSufCoins]
      have ht : out₁.commitment.1 = out₂.commitment.1 :=
        (Prod.mk.inj ((encProd encBits encBits).injective hpt)).2
      simp only [schnorrSufCheck, Bool.and_eq_true] at hv hv'
      have hacc₂ := hv'.1.1.1
      rw [← ht] at hacc₂
      simpa only [Function.comp_apply, PrimeOrderGroupFamily.schnorrWordExtract,
        decide_eq_true_eq] using
        F.schnorrWordExtract_smul_eq_of_accepts d hcne hv.1.1.1 hacc₂

/-! ### 5. Statistical Sampler Transport and Unique-Responses `(msg, t)`-Freshness Hop -/

private lemma runLoggedForger_eq_interpret_logged (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (keyLaw : PMF (List Bool × List Bool)) (nonceLaw : PMF (ZMod (F.order d))) (sk : List Bool)
    {α : Type}
    (prog : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α) :
    ProbOracleComp.runWith
      (forgerWorldImpl (schnorrStrictEncodedROMScheme F d m keyLaw nonceLaw) sk)
      (runLoggedForger (liftOracleForger prog)) [] =
    ((OracleComp.interpret
      (show (req : List Bool ⊕ List Bool) →
          StateT (List (List Bool × List Bool) × List (List Bool × BitString m)) PMF
            (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m) req) from
        fun req st => (ProbOracleComp.runWith
          (forgerWorldImpl (schnorrStrictEncodedROMScheme F d m keyLaw nonceLaw) sk)
          (logSigning req st.1) st.2).map fun ((a, p'), c') => (a, (p', c')))
      prog).run ([], [])).map fun (a, p, c) => ((a, p), c) := by
  rw [runLoggedForger, ProbOracleComp.runWith_run_interpret, liftOracleForger,
    ProbOracleComp.runWith_interpret, OracleComp.runWith_eq_run_interpret]
  congr 1
  refine congrArg (fun (h : (req : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × BitString m)) PMF
        (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m) req)) =>
    (OracleComp.interpret h prog).run ([], [])) ?_
  funext req ⟨pairs, cache⟩
  exact ProbOracleComp.runWith_query _ req (pairs, cache)

private lemma closeTo_runWith_schnorrStrictEncodedROMScheme (F : PrimeOrderGroupFamily)
    (d : F.Desc) (n m : ℕ) (keyLaw : PMF (List Bool × List Bool)) (sk : List Bool) {α : Type}
    (program : OracleComp (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m)) α)
    {Qs : ℕ} (h : OracleComp.IsCostBounded signingCost program Qs)
    (state : List (List Bool × List Bool) × List (List Bool × BitString m)) :
    CloseTo
      (OracleComp.runWith
        (fun req st => (ProbOracleComp.runWith
            (forgerWorldImpl (schnorrStrictEncodedROMScheme F d m keyLaw
              ((ProbComp.eval (F.sampleExp n d)).map Nat.cast)) sk)
            (logSigning req st.1) st.2).map fun ((a, p'), c') => (a, (p', c')))
        program state)
      (OracleComp.runWith
        (fun req st => (ProbOracleComp.runWith
            (forgerWorldImpl (schnorrStrictEncodedROMScheme F d m keyLaw
              (PMF.uniformOfFintype (ZMod (F.order d)))) sk)
            (logSigning req st.1) st.2).map fun ((a, p'), c') => (a, (p', c')))
        program state)
      (Qs * (1 / 2 ^ n : ℝ≥0)) := by
  apply h.closeTo_runWith
  intro q st
  cases q with
  | inl msg =>
    have hstep := (F.closeTo_uniform_sampleExp n d).symm.bind_left (fun r =>
      (ROMSignature.oracle (BitString m)
        (encProd encBits encBits (msg, F.schnorrCommitBits (d, F.encScalar d r))) st.2).bind
        fun ⟨c, cache'⟩ =>
          let sig := encProd encBits encBits
            (F.schnorrSignCoins (d, sk, msg, F.encScalar d r, List.ofFn c))
          PMF.pure (sig, ((msg, sig) :: st.1, cache')))
    simp only [signingCost, Nat.cast_one, one_mul, logSigning, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, forgerWorldImpl,
      OracleComp.sumHandler, schnorrStrictEncodedROMScheme, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, pmf_norm, Function.comp_def]
    dsimp only [StateT.run]
    simpa only [pmf_norm, Function.comp_def] using hstep
  | inr word =>
    simp only [signingCost, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _

private noncomputable def schnorrStrictIdealKeyLaw (F : PrimeOrderGroupFamily) (d : F.Desc) :
    PMF (List Bool × List Bool) :=
  (schnorrKeyGen (F.generator d)).map fun key => (F.encode d key.2, F.encScalar d key.1)

private lemma closeTo_sufCmaGame_schnorrStrictNativeROMScheme (F : PrimeOrderGroupFamily)
    (n : ℕ) (d : F.Desc) (m : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m))
    {Qs Qro : ℕ} (hA : A.CallBounded Qs Qro) :
    CloseTo (ROMSignature.sufCmaGame (schnorrStrictNativeROMScheme F n d m) A)
      (ROMSignature.sufCmaGame
        (schnorrStrictEncodedROMScheme F d m (schnorrStrictIdealKeyLaw F d)
          (PMF.uniformOfFintype (ZMod (F.order d)))) A)
      (((Qs + 1 : ℕ) * (1 / 2 ^ n : ℝ≥0) + (F.order d : ℝ≥0)⁻¹ : ℝ≥0)) := by
  have hkey : CloseTo (ProbComp.eval (eddsaKeyGen F n d)) (schnorrStrictIdealKeyLaw F d)
      ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) := by
    simpa only [schnorrStrictIdealKeyLaw, schnorrKeyGen, PrimeOrderGroupFamily.schnorrIdealKeyGen,
      PMF.map_comp, Function.comp_def] using closeTo_eddsaKeyGen_schnorrIdealKeyGen F n d
  have h1 : CloseTo (ROMSignature.sufCmaGame (schnorrStrictNativeROMScheme F n d m) A)
      (ROMSignature.sufCmaGame
        (schnorrStrictEncodedROMScheme F d m (ProbComp.eval (eddsaKeyGen F n d))
          (PMF.uniformOfFintype (ZMod (F.order d)))) A)
      (Qs * (1 / 2 ^ n : ℝ≥0)) := by
    simp only [ROMSignature.sufCmaGame, eval_world_worldRealize, schnorrStrictNativeROMScheme,
      PMF.monad_bind_eq_bind]
    refine CloseTo.bind_right _ fun key _ => CloseTo.bind_right _ fun s _ => ?_
    rw [runLoggedForger_eq_interpret_logged, runLoggedForger_eq_interpret_logged,
      ← OracleComp.runWith_eq_run_interpret, ← OracleComp.runWith_eq_run_interpret]
    exact ((closeTo_runWith_schnorrStrictEncodedROMScheme F d n m
      (ProbComp.eval (eddsaKeyGen F n d)) key.2 (A.forge key.1 s) (hA key.1 s).1 ([], [])).map
      _).bind_left _
  have h2 : CloseTo
      (ROMSignature.sufCmaGame
        (schnorrStrictEncodedROMScheme F d m (ProbComp.eval (eddsaKeyGen F n d))
          (PMF.uniformOfFintype (ZMod (F.order d)))) A)
      (ROMSignature.sufCmaGame
        (schnorrStrictEncodedROMScheme F d m (schnorrStrictIdealKeyLaw F d)
          (PMF.uniformOfFintype (ZMod (F.order d)))) A)
      ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) := by
    simp only [ROMSignature.sufCmaGame, schnorrStrictEncodedROMScheme, PMF.monad_bind_eq_bind]
    exact hkey.bind_left _
  have hsum : (Qs : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + ((F.order d : ℝ≥0)⁻¹ + 1 / 2 ^ n : ℝ≥0) =
      ((Qs + 1 : ℕ) : ℝ≥0) * (1 / 2 ^ n : ℝ≥0) + (F.order d : ℝ≥0)⁻¹ := by
    push_cast
    ring
  have htr := h1.trans h2
  rw [← ENNReal.coe_natCast Qs, ← ENNReal.coe_mul, ← ENNReal.coe_add, hsum] at htr
  exact htr

private noncomputable def schnorrStrictLazyHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : ℕ) (key : ZMod (F.order d) × F.Carrier d) :
    (req : List Bool ⊕ List Bool) →
      StateT (List (List Bool × BitString m) × List (List Bool)) PMF
        (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m) req) :=
  RandomOracle.lazyProgramHandler (Reply := fun _ : List Bool => List Bool)
    (PMF.uniformOfFintype (BitString m)) (fun _ : List Bool => true)
    (fun _ h _ => Bool.noConfusion h)
    (fun _ => (F.schnorrWordSigma d m).commit key.1 key.2)
    (fun msg ts => encProd encBits encBits (msg, ts.1))
    (fun msg ts c log =>
      (encProd encBits encBits (ts.1, (F.schnorrWordSigma d m).respond key.1 key.2 ts.2 c),
        encProd encBits encBits (msg, ts.1) :: log))

private noncomputable def schnorrStrictLoggedHandler (F : PrimeOrderGroupFamily) (d : F.Desc)
    (m : ℕ) (key : ZMod (F.order d) × F.Carrier d) :
    (req : List Bool ⊕ List Bool) →
      StateT (List (List Bool × List Bool) × List (List Bool × BitString m)) PMF
        (ForgerSpec (List Bool) (List Bool) (List Bool) (BitString m) req) :=
  fun req st =>
    (ProbOracleComp.runWith
      (forgerWorldImpl
        (schnorrStrictEncodedROMScheme F d m (schnorrStrictIdealKeyLaw F d)
          (PMF.uniformOfFintype (ZMod (F.order d))))
        (F.encScalar d key.1))
      (logSigning req st.1) st.2).map fun ((a, p'), c') => (a, (p', c'))

private lemma schnorrStrict_sign_invariant (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    {key : ZMod (F.order d) × F.Carrier d} (hpk : key.1 • F.generator d = key.2)
    (hpk_ne : key.2 ≠ 0) :
    ∀ (req : List Bool ⊕ List Bool)
      (st : List (List Bool × List Bool) × List (List Bool × BitString m)),
      (∀ p ∈ st.1, ∃ c : BitString m,
        st.2.lookup (encProd encBits encBits
          (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2).1)) = some c ∧
        eddsaStrictVerifyBits F d (F.encode d key.2) p.1 p.2 (List.ofFn c) = true) →
      ∀ out st', (out, st') ∈ (schnorrStrictLoggedHandler F d m key req st).support →
      ∀ p ∈ st'.1, ∃ c : BitString m,
        st'.2.lookup (encProd encBits encBits
          (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2).1)) = some c ∧
        eddsaStrictVerifyBits F d (F.encode d key.2) p.1 p.2 (List.ofFn c) = true := by
  rintro (msg | x) ⟨pairs, cache⟩ hinv out ⟨pairs', cache'⟩ hmem
  · simp only [schnorrStrictLoggedHandler, logSigning, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, forgerWorldImpl,
      OracleComp.sumHandler, schnorrStrictEncodedROMScheme, OracleComp.interpret_map,
      OracleComp.interpret_query, StateT.run_map, pmf_norm] at hmem
    dsimp only [StateT.run] at hmem
    simp only [pmf_norm, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hmem
    obtain ⟨r, -, ⟨c, cache₁⟩, hc, hEq⟩ := hmem
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq
    have hlk := RandomOracle.mem_support_memoize_lookup _ _
      (by
        simpa only [ROMSignature.oracle, memoize_instBEq_eq] using hc)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · refine ⟨c, ?_, eddsaStrictVerifyBits_schnorrSignCoins F d hpk hpk_ne msg r (List.ofFn c)⟩
      rw [(Decoder.bits.pair Decoder.bits).decode_enc, F.schnorrSignCoins_encScalar]
      simpa only [F.schnorrCommitBits_encScalar] using hlk.1
    · obtain ⟨c', hc', hacc⟩ := hinv p hp'
      exact ⟨c', hlk.2.1 _ _ hc', hacc⟩
  · simp only [schnorrStrictLoggedHandler, logSigning, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, forgerWorldImpl,
      OracleComp.sumHandler, StateT.run, pmf_norm, PMF.mem_support_bind_iff,
      PMF.mem_support_pure_iff] at hmem
    obtain ⟨⟨ch, cache₁⟩, hd, hEq⟩ := hmem
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj hEq
    have hlk := RandomOracle.mem_support_memoize_lookup _ _
      (by
        simpa only [ROMSignature.oracle, StateT.run, memoize_instBEq_eq] using hd)
    intro p hp
    obtain ⟨c', hc', hacc⟩ := hinv p hp
    exact ⟨c', hlk.2.1 _ _ hc', hacc⟩

private lemma schnorrStrict_sim_lazyHandler (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (key : ZMod (F.order d) × F.Carrier d)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) (s : A.Coins) :
    ((OracleComp.interpret (schnorrStrictLoggedHandler F d m key)
        (A.forge (F.encode d key.2) s)).run ([], [])).map
      (fun (res, pairs, cache) =>
        ((res.1, decodeSufOut res.2),
          (cache, pairs.map fun p =>
            encProd encBits encBits (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2).1)))) =
    (OracleComp.interpret (schnorrStrictLazyHandler F d m key)
      (Prod.map id decodeSufOut <$> A.forge (F.encode d key.2) s)).run ([], []) := by
  let proj : List (List Bool × List Bool) × List (List Bool × BitString m) →
      List (List Bool × BitString m) × List (List Bool) :=
    fun (pairs, cache) =>
      (cache, pairs.map fun p =>
        encProd encBits encBits (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2).1))
  have hstep : ∀ (req : List Bool ⊕ List Bool)
      (st : List (List Bool × List Bool) × List (List Bool × BitString m)),
      (schnorrStrictLoggedHandler F d m key req st).map (Prod.map id proj) =
      schnorrStrictLazyHandler F d m key req (proj st) := by
    rintro (msg | x) ⟨pairs, cache⟩
    · simp only [schnorrStrictLoggedHandler, logSigning, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, forgerWorldImpl,
        OracleComp.sumHandler, schnorrStrictEncodedROMScheme, OracleComp.interpret_map,
        OracleComp.interpret_query, StateT.run_map, schnorrStrictLazyHandler,
        RandomOracle.lazyProgramHandler, ↓reduceDIte, ROMSignature.oracle,
        PrimeOrderGroupFamily.schnorrWordSigma, proj, pmf_norm]
      dsimp only [StateT.run]
      refine congrArg (PMF.bind _) (funext fun r => ?_)
      simp only [F.schnorrCommitBits_encScalar, F.schnorrSignCoins_encScalar,
        (Decoder.bits.pair Decoder.bits).decode_enc, Prod.map_apply, id_eq, List.map_cons, pmf_norm]
      rw [memoize_instBEq_eq]
      rfl
    · simp only [schnorrStrictLoggedHandler, logSigning, ProbOracleComp.runWith_bind,
        ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, forgerWorldImpl,
        OracleComp.sumHandler, schnorrStrictLazyHandler, RandomOracle.lazyProgramHandler,
        ROMSignature.oracle, StateT.run, proj, pmf_norm]
      rw [memoize_instBEq_eq, ← PMF.bind_pure_comp]
      rfl
  have h0 := OracleComp.run_interpret_map_state (schnorrStrictLoggedHandler F d m key)
    (schnorrStrictLazyHandler F d m key) proj hstep (A.forge (F.encode d key.2) s) ([], [])
  have h0' : ((OracleComp.interpret (schnorrStrictLoggedHandler F d m key)
      (A.forge (F.encode d key.2) s)).run ([], [])).map (fun (a, s') => (a, proj s')) =
      (OracleComp.interpret (schnorrStrictLazyHandler F d m key)
        (A.forge (F.encode d key.2) s)).run ([], []) := h0
  rw [OracleComp.interpret_map, StateT.run_map, PMF.monad_map_eq_map, ← h0', PMF.map_comp]
  rfl

private lemma sufCma_schnorrStrictIdeal_le_mrGame (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) :
    ROMSignature.sufCmaGame
        (schnorrStrictEncodedROMScheme F d m (schnorrStrictIdealKeyLaw F d)
          (PMF.uniformOfFintype (ZMod (F.order d)))) A true ≤
      ((schnorrKeyGen (F.generator d)).bind fun key => A.coins.bind fun s =>
        ((OracleComp.interpret (schnorrStrictLazyHandler F d m key)
            (Prod.map id decodeSufOut <$> A.forge (F.encode d key.2) s)).run ([], [])).bind
          (ForkingReduction.finishGame (schnorrSufCheck F d m key.2))) true := by
  simp only [ROMSignature.sufCmaGame, eval_world_worldRealize, schnorrStrictIdealKeyLaw,
    schnorrStrictEncodedROMScheme, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun key hkey =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun s _ => ?_
  have hpk : key.1 • F.generator d = key.2 := mem_support_schnorrKeyGen hkey
  change ((ProbOracleComp.runWith
      (forgerWorldImpl (schnorrStrictEncodedROMScheme F d m (schnorrStrictIdealKeyLaw F d)
        (PMF.uniformOfFintype (ZMod (F.order d)))) (F.encScalar d key.1))
      (runLoggedForger (liftOracleForger (A.forge (F.encode d key.2) s))) []).bind _) true ≤ _
  rw [runLoggedForger_eq_interpret_logged, ← schnorrStrict_sim_lazyHandler F d m key A s,
    PMF.bind_map, PMF.bind_map]
  by_cases hpk_ne : key.2 = 0
  · refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨⟨msg, sig⟩, pairs, cache⟩ _ => ?_
    simp only [Function.comp_def, eddsaStrictVerifyBits, hpk_ne,
      bne_self_eq_false, Bool.false_and, OracleComp.interpret_map, OracleComp.interpret_query,
      StateT.run_map, pmf_norm, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      zero_le]
  · refine Probability.PMF.bind_apply_mono_on_support _ _ fun ⟨⟨msg, sig⟩, pairs, cache⟩ hx => ?_
    have hinv := OracleComp.run_interpret_invariant (schnorrStrictLoggedHandler F d m key)
      (fun st => ∀ p ∈ st.1, ∃ c : BitString m,
        st.2.lookup (encProd encBits encBits
          (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2).1)) = some c ∧
        eddsaStrictVerifyBits F d (F.encode d key.2) p.1 p.2 (List.ofFn c) = true)
      (schnorrStrict_sign_invariant F d m hpk hpk_ne) (A.forge (F.encode d key.2) s) ([], [])
      (fun _ h => by simp at h) (msg, sig) (pairs, cache) hx
    simp only [Function.comp_def, ForkingReduction.finishGame,
      schnorrSufCheck, decodeSufOut, OracleComp.interpret_map, OracleComp.interpret_query,
      StateT.run_map, pmf_norm]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun r hr => ?_
    rw [List.contains_beq_congr (@instBEqProd _ _ instBEqOfDecidableEq instBEqOfDecidableEq)]
    by_cases hwin : (eddsaStrictVerifyBits F d (F.encode d key.2) msg sig (List.ofFn r.1) &&
        !pairs.contains (msg, sig)) = true
    · have hpair := Bool.and_eq_true_iff.mp hwin
      have hfresh : (!(pairs.map fun p =>
          encProd encBits encBits (p.1, ((Decoder.bits.pair Decoder.bits).decode p.2).1)).contains
          (encProd encBits encBits
            (msg, ((Decoder.bits.pair Decoder.bits).decode sig).1))) = true := by
        simp only [Bool.not_eq_true', Bool.eq_false_iff, List.contains_eq_mem] at hpair ⊢
        intro hmap
        obtain ⟨⟨m', sig'⟩, hmem, hEq⟩ := List.mem_map.mp (of_decide_eq_true hmap)
        obtain ⟨rfl, ht⟩ := Prod.mk.inj ((encProd encBits encBits).injective hEq)
        obtain ⟨c', hc', hacc'⟩ := hinv _ hmem
        rw [ht] at hc'
        have hlk' : @List.lookup (List Bool) (BitString m) instBEqOfDecidableEq
            (encProd encBits encBits
              (m', ((Decoder.bits.pair Decoder.bits).decode sig).1)) cache = some c' := by
          rwa [List.lookup_beq_congr instBEqOfDecidableEq]
        rw [run_oracle_of_lookup_eq_some hlk', PMF.mem_support_pure_iff] at hr
        have hceq : c' = r.1 := (Prod.mk.inj hr).1.symm
        subst hceq
        have hsigEq := eddsaStrictVerifyBits_unique F d key.2 hacc' hpair.1 ht
        subst hsigEq
        exact hpair.2 (decide_eq_true hmem)
      have hstrict := hpair.1
      simp only [eddsaStrictVerifyBits, Bool.and_eq_true] at hstrict
      simp only [Function.comp_apply, hwin, hfresh, Bool.and_true, hstrict.1.1.1, hstrict.1.1.2,
        hstrict.1.2, hstrict.2, le_rfl]
    · rw [Bool.eq_false_iff.mpr hwin]
      simp

private lemma schnorrStrict_reprogram_le (F : PrimeOrderGroupFamily) (d : F.Desc) (m : ℕ)
    {key : ZMod (F.order d) × F.Carrier d} (hpk : key.1 • F.generator d = key.2)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) (s : A.Coins) :
    ((OracleComp.interpret (schnorrStrictLazyHandler F d m key)
        (Prod.map id decodeSufOut <$> A.forge (F.encode d key.2) s)).run ([], [])).bind
        (ForkingReduction.finishGame (schnorrSufCheck F d m key.2)) true ≤
      ((PMF.iid (simulateConversation (F.schnorrWordSimulate d (m := m)) key.2) (Qs + Qro)).map
        List.ofFn).bind (fun trs =>
          ((OracleComp.interpret OracleComp.countingUniform
            (schnorrSufForkingProgram F d A (key.2, s, trs))).run 0).map
              fun ((_, out), _) => out.won) true +
        (Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ := by
  have hov :
      RandomOracle.overwriteProgramHandler (Reply := fun _ : List Bool => List Bool)
        (PMF.uniformOfFintype (BitString m)) (fun _ : List Bool => true)
        (fun _ h _ => Bool.noConfusion h)
        (fun _ => (F.schnorrWordSigma d m).commit key.1 key.2)
        (fun msg ts => encProd encBits encBits (msg, ts.1))
        (fun msg ts c log =>
          (encProd encBits encBits (ts.1, (F.schnorrWordSigma d m).respond key.1 key.2 ts.2 c),
            encProd encBits encBits (msg, ts.1) :: log)) =
      fun q' st => (simulateConversation (F.schnorrWordSimulate d (m := m)) key.2).bind fun v =>
        ForkingReduction.gameHandler (schnorrSufSigner m) v q' st := by
    funext q' ⟨cache, log⟩
    cases q' with
    | inl msg =>
      simp only [pmf_norm, RandomOracle.overwriteProgramHandler, ↓reduceDIte,
        ForkingReduction.gameHandler, schnorrSufSigner, ForkingReduction.recordGame,
        simulateConversation, (F.schnorrWordSigma_specialHVZK d m).transcript_eq key.1 key.2 hpk,
        SigmaProtocol.transcript]
      rw [PMF.bind_comm]
    | inr x =>
      simp only [RandomOracle.overwriteProgramHandler, ForkingReduction.gameHandler,
        PMF.bind_const, ROMSignature.oracle]
      rw [memoize_instBEq_eq]
  have hQ : OracleComp.IsQueryBounded (Prod.map id decodeSufOut <$> A.forge (F.encode d key.2) s)
      (Qs + Qro) :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA.isQueryBounded (F.encode d key.2) s)
  have hS : OracleComp.IsCostBounded signingCost
      (Prod.map id decodeSufOut <$> A.forge (F.encode d key.2) s) Qs :=
    (OracleComp.isCostBounded_map_iff _ _ _).mpr (hA (F.encode d key.2) s).1
  have hrhs := congrArg (fun h =>
    ((OracleComp.interpret h (Prod.map id decodeSufOut <$> A.forge (F.encode d key.2) s)).run
      ([], [])).bind (ForkingReduction.finishGame (schnorrSufCheck F d m key.2))) hov
  rw [← hQ.run_interpret_presample (simulateConversation (F.schnorrWordSimulate d (m := m)) key.2)
      (schnorrSufSigner m).fallback (ForkingReduction.gameHandler (schnorrSufSigner m)) ([], []),
    PMF.bind_bind] at hrhs
  refine le_trans ?_ (le_of_eq (congrArg (· + (Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹)
    (congrArg (fun p : PMF Bool => p true) (hrhs.trans (congrArg (PMF.bind _) <|
      funext fun _ => by
        rw [PMF.bind_map, schnorrSufForkingProgram, ForkingReduction.map_run_program]
        rfl)))))
  rw [schnorrStrictLazyHandler]
  ro_reprogram using [
    fun _ _ => RandomOracle.map_comp_apply_le_of_injective
      (fun _ _ h => (Prod.mk.inj ((encProd encBits encBits).injective h)).2)
      (F.schnorrWordSigma_commit_map_fst_le d m key.1 key.2),
    hS.of_le fun q' => by cases q' <;> rfl, hQ]

private lemma schnorrStrict_run_bind_finishGame_le (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (m : ℕ) {key : ZMod (F.order d) × F.Carrier d} (hpk : key.1 • F.generator d = key.2)
    (A : Forger (List Bool) (List Bool) (List Bool) (List Bool) (BitString m)) {Qs Qro : ℕ}
    (hA : A.CallBounded Qs Qro) (s : A.Coins) :
    ((OracleComp.interpret (schnorrStrictLazyHandler F d m key)
        (Prod.map id decodeSufOut <$> A.forge (F.encode d key.2) s)).run ([], [])).bind
        (ForkingReduction.finishGame (schnorrSufCheck F d m key.2)) true ≤
      ((PMF.iid (simulateConversation (schnorrSampledSimulate n d (m := m)) key.2) (Qs + Qro)).map
        List.ofFn).bind (fun trs =>
          ((OracleComp.interpret OracleComp.countingUniform
            (schnorrSufForkingProgram F d A (key.2, s, trs))).run 0).map
              fun ((_, out), _) => out.won) true +
        (Qs * (Qs + Qro) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ +
        ((Qs + Qro : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) := by
  have hsimApply := ((CloseTo.iid (closeTo_simulateConversation_schnorrSampledSimulate n d key.2)
    (Qs + Qro)).map List.ofFn).bind_left (fun trs =>
      ((OracleComp.interpret OracleComp.countingUniform
        (schnorrSufForkingProgram F d A (key.2, s, trs))).run 0).map
          fun ((_, out), _) => out.won) {true}
  simp only [PMF.toOuterMeasure_apply_singleton] at hsimApply
  exact (schnorrStrict_reprogram_le F d m hpk A hA s).trans
    ((add_le_add hsimApply le_rfl).trans_eq (by ac_rfl))

/-! ### 6. Certified Uniform Strict-PPT `SUF-CMA` Headlines under `DiscreteLog` -/

private lemma sufCma_schnorrStrictNative_pointwise_le {F : PrimeOrderGroupFamily}
    {description : ℕ → F.Desc} {width : ℕ → ℕ} {k : ℕ} {Control : Type}
    (machine : _root_.Turing.MultiTapePTM k Bool Control Bool) (c e keyC keyD : ℕ)
    (n : ℕ)
    (hcall : (savedCoinForger machine (encBitString (width n)) c e keyC keyD n).CallBounded
      (savedCoinBudget c e keyC keyD n) (savedCoinBudget c e keyC keyD n)) :
    (Game.succProbability (ROMSignature.sufCmaGame
        (schnorrStrictNativeROMScheme F n (description n) (width n))
        (savedCoinForger machine (encBitString (width n)) c e keyC keyD n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) *
          ((F.order (description n) : ℝ≥0)⁻¹ : ℝ) +
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) * (1 / 2 ^ n : ℝ) +
        (savedCoinBudget c e keyC keyD n + 1) * (1 / 2 ^ width n : ℝ) +
        √((savedCoinBudget c e keyC keyD n + 1) *
          (Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
              (schnorrSufForkingAdversary F machine c e keyC keyD width) n) +
            ((F.order (description n) : ℝ≥0)⁻¹ : ℝ) + (1 / 2 ^ width n : ℝ))) +
        ((savedCoinBudget c e keyC keyD n + 1) * (1 / 2 ^ n : ℝ) +
          ((F.order (description n) : ℝ≥0)⁻¹ : ℝ)) := by
  let d := description n
  let B := savedCoinBudget c e keyC keyD n
  let A := savedCoinForger machine (encBitString (width n)) c e keyC keyD n
  let first := (schnorrKeyGen (q := F.order d) (F.generator d)).bind fun key =>
    schnorrSufCoins F machine c e keyC keyD n d (width n) key.2
  have hworld := Game.coe_succProbability_le_add_of_advantage_le
    (NNReal.coe_le_coe.mpr (Game.closeTo_iff_advantage_le.mp
      (closeTo_sufCmaGame_schnorrStrictNativeROMScheme F n d (width n) A hcall)))
  have hA' : ROMSignature.sufCmaGame
      (schnorrStrictEncodedROMScheme F d (width n) (schnorrStrictIdealKeyLaw F d)
        (PMF.uniformOfFintype (ZMod (F.order d)))) A true ≤
      first.bind (fun s => ((OracleComp.interpret OracleComp.countingUniform
        (schnorrSufForkingProgram F d A s)).run 0).map fun ((_, out), _) => out.won) true +
      ((B * (B + B) : ℕ) * (F.order d : ℝ≥0∞)⁻¹ + ((B + B : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0)) := by
    refine (sufCma_schnorrStrictIdeal_le_mrGame F d (width n) A).trans ?_
    simp only [first, schnorrSufCoins, pmf_norm]
    refine Probability.PMF.bind_apply_le_add_const_on_support _ _ fun key hkey =>
      Probability.PMF.bind_apply_le_add_const_on_support _ _ fun s _ => ?_
    refine (schnorrStrict_run_bind_finishGame_le F n d (width n)
      (mem_support_schnorrKeyGen hkey) A hcall s).trans_eq ?_
    simp only [B, PMF.bind_map, Function.comp_def, add_assoc]
    congr 2
  have h1_fin : ((B * (B + B) : ℕ) : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero))
  have h2_fin : ((B + B : ℕ) : ℝ≥0∞) * (1 / 2 ^ n : ℝ≥0) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have hfork := ForkingReduction.toReal_le_add_sqrt_fork_of_le first (schnorrSufSigner (width n))
    (fun s => schnorrSufCheck F d (width n) s.1)
    (fun s => schnorrSufCheck_rejectsProgrammed F d (width n) s.1)
    (fun s => Prod.map id decodeSufOut <$> A.forge (F.encode d s.1) s.2.1) (fun s => s.2.2)
    (fun s => (OracleComp.isCostBounded_map_iff _ _ _).mpr (hcall (F.encode d s.1) s.2.1).2)
    (fallback := fun _ => false) (ENNReal.add_ne_top.mpr ⟨h1_fin, h2_fin⟩)
    hA' (fork_le_discreteLogGame_add_schnorrSuf F machine c e keyC keyD width description n)
    (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, ENNReal.coe_ne_top⟩)
  ennreal_to_real at hfork
  have hcard : (Fintype.card (BitString (width n)) : ℝ) = (2 : ℝ) ^ width n := by simp [BitString]
  rw [hcard] at hfork
  simp only [Game.coe_succProbability, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_pow,
    NNReal.coe_ofNat, NNReal.coe_natCast, NNReal.coe_inv, one_div] at hfork hworld ⊢
  push_cast at hfork hworld
  dsimp only [d, B, A] at hfork hworld
  rw [div_eq_mul_inv] at hfork
  simp_rw [← add_assoc] at hfork
  linarith [hfork, hworld]

/-- **Asymptotic Uniform Strict-PPT `SUF-CMA` of Canonical Prime-Order Schnorr under
`DiscreteLog`**: over any growing `PrimeOrderGroupFamily` with polynomially bounded encoded
descriptions and any polynomial-time challenge width `width` having negligible `1 / 2 ^ width n`
(with **no** `2 ^ width n ≤ F.order (description n)` cap), `schnorrStrictNativeROMScheme`
(nonzero keys via `eddsaKeyGen`, randomized nonces via `sampleExp`, identity-key rejection and
canonical pair/scalar checks via `eddsaStrictVerifyBits`) is `ROMSignature.SUFCMA` against every
uniform strict oracle-PPT word forger via `schnorrSufForkingAdversary`. See `## Scope` for
asymptotic growing-family boundaries. -/
theorem sufCma_schnorrStrictNativeROMScheme {F : PrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.SUFCMA (fun n => encBitString (width n))
      (fun n => schnorrStrictNativeROMScheme F n (description n) (width n)) := by
  refine ROMSignature.SUFCMA.of_negligible fun program hprogram => ?_
  obtain ⟨gC, gD, hgLen⟩ := (isPPTOn_eddsaKeyGen F).length_le
  obtain ⟨keyC, keyD, hkeyBound⟩ := polynomiallyBounded_iff_le.mp
    (show PolynomiallyBounded fun n =>
        gC * ((encProd encUnary F.encDesc (n, description n)).length + 1) ^ gD by
      simp only [length_encProd, encUnary_apply, List.length_replicate]
      fun_prop)
  obtain ⟨k, Control, hfinite, machine, c, e, _, hgame⟩ :=
    exists_sufCmaGame_savedCoinForger (gen := fun n => eddsaKeyGen F n (description n))
      (fun n keys hkeys => (length_le_encProd_left encBits encBits keys).trans
        ((hgLen (n, description n) keys hkeys).trans (hkeyBound n))) hprogram
  have hadv := isPPTOn_schnorrSufForkingAdversary F machine c e keyC keyD hwidth
  have hbreak := hDL _ hadv
  have hinvQ := hDL.negligible_inv_order
  have hbudget := polynomiallyBounded_savedCoinBudget c e keyC keyD
  have hbound : ∀ n, (Game.succProbability (wordSufCmaGame (encBitString (width n))
      (schnorrStrictNativeROMScheme F n (description n) (width n)) (program n)) : ℝ) ≤
      savedCoinBudget c e keyC keyD n *
          (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) *
          ((F.order (description n) : ℝ≥0)⁻¹ : ℝ) +
        (savedCoinBudget c e keyC keyD n + savedCoinBudget c e keyC keyD n) * (1 / 2 ^ n : ℝ) +
        (savedCoinBudget c e keyC keyD n + 1) * (1 / 2 ^ width n : ℝ) +
        √((savedCoinBudget c e keyC keyD n + 1) *
          (Game.succProbability (F.discreteLogGame (fun m => PMF.pure (description m))
              (schnorrSufForkingAdversary F machine c e keyC keyD width) n) +
            ((F.order (description n) : ℝ≥0)⁻¹ : ℝ) + (1 / 2 ^ width n : ℝ))) +
        ((savedCoinBudget c e keyC keyD n + 1) * (1 / 2 ^ n : ℝ) +
          ((F.order (description n) : ℝ≥0)⁻¹ : ℝ)) := by
    intro n
    obtain ⟨hcall, hEqGame⟩ := hgame n (BitString (width n)) (encBitString (width n))
      (schnorrStrictNativeROMScheme F n (description n) (width n)) rfl
    rw [hEqGame]
    exact sufCma_schnorrStrictNative_pointwise_le machine c e keyC keyD n hcall
  negligible using hbound

/-- **Asymptotic Uniform Strict-PPT `SUF-CMA` of Canonical Prime-Order Key-Prefixed Schnorr
(`eddsaStrictNativeROMScheme`) under `DiscreteLog`**: over any growing `PrimeOrderGroupFamily`
with polynomially bounded encoded descriptions and any polynomial-time challenge width `width`
having negligible `1 / 2 ^ width n` (with **no** `2 ^ width n ≤ F.order (description n)` cap),
`eddsaStrictNativeROMScheme` (nonzero keys via `eddsaKeyGen`, randomized nonces via `sampleExp`,
framed hash `encEdDSAHashQuery (R, pk, msg)`, and canonical identity-key-rejecting verifier
`eddsaStrictVerifyBits`) is `ROMSignature.SUFCMA` against every uniform strict oracle-PPT word
forger via `eddsaToSchnorrForger` and `schnorrSufForkingAdversary`. See `## Scope` for
differences from full RFC 8032 Ed25519 and non-instantiability on constant-order curves. -/
theorem sufCma_eddsaStrictNativeROMScheme {F : PrimeOrderGroupFamily}
    {description : ℕ → F.Desc}
    (hDL : F.DiscreteLog fun n => PMF.pure (description n))
    (hdescription : PolynomiallyBounded fun n => (F.encDesc (description n)).length)
    {width : ℕ → ℕ} (hwidth : ComputableInPolyTime width encUnary encUnary)
    (hchallenge : Negligible fun n => (1 / 2 ^ width n : ℝ≥0)) :
    ROMSignature.SUFCMA (fun n => encBitString (width n))
      (fun n => eddsaStrictNativeROMScheme F n (description n) (width n)) := by
  have hschnorr := sufCma_schnorrStrictNativeROMScheme hDL hdescription hwidth hchallenge
  obtain ⟨c, e, hcapBound⟩ := exists_poly_replyCap hdescription hwidth
  let cap : ℕ → ℕ := fun n => width n + c * (n + 1) ^ e
  have hcapPoly : ComputableInPolyTime cap encUnary encUnary := by
    dsimp only [cap]
    fun_prop
  refine ROMSignature.SUFCMA.of_negligible fun forger hforger => ?_
  have hred := hschnorr.negligible (eddsaToSchnorrForger cap forger)
    (isOraclePPT_eddsaToSchnorrForger hcapPoly hforger)
  refine hred.congr fun n => ?_
  rw [wordSufCmaGame_eddsaStrictNativeROMScheme_eq F n (description n) (width n) cap
    (Nat.le_add_right _ _) (hcapBound n)]

end Cslib.Crypto.Protocols.EdDSABUFF
