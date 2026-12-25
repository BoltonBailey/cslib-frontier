/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pairing.BDN
public import CslibFrontier.Crypto.Computational.Signature.WordRandomOracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
import CslibFrontier.Crypto.Computational.Pairing.BLSSecurity
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.RandomOracle.Invariant
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level KOSK unweighted BLS multi-signature security from co-CDH

This module formalizes the word-level knowledge-of-secret-key (KOSK) unweighted BLS multi-signature
unforgeability step in the random-oracle model, certifying the reduction from KOSK multi-signatures
to single-signer native BLS signatures (`Cslib.Crypto.BDN.koskToBlsWord`,
`Cslib.Crypto.BDN.isOraclePPT_koskToBlsWord`) and composing with
`Cslib.Crypto.PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`
([BonehShoup2023], Section 15.5.1, Theorem 15.1, pp. 627–629) to obtain asymptotic unforgeability
under the existing co-Computational Diffie–Hellman assumption `PrimeOrderGroupFamily.CoCDH`
(introducing no new hardness assumptions).

This is an **intermediate KOSK step** (after [Boldyreva2003]), **not** the full plain-public-key
or proof-of-possession multi-signature theorem of [BonehDrijversNeven2018]:

* The forger directly outputs co-signer secret keys (`KoskWordOutput.coSignerSks`); proof-of-
  possession (PoP) registration and verification and the plain-public-key forking reduction
  (`Pairing.BDN.Forking`) are not formalized here.
* Composing with `CoCDH.eufCma_blsNativeROMScheme` fixes a deterministic polynomial-time sequence
  of group descriptions `description : ℕ → P.G₀.Desc` (`fun n => PMF.pure (description n)`).

`runWith_koskToBlsWord_eq_koskToBls` connects the certified word-level program `koskToBlsWord` to
the fixed-group typed ROM reduction `Cslib.Crypto.BDN.koskToBls` on every explicit-coin word
forger and every key in the support of `schnorrSigKeyGen`.

## Main definitions

* `Cslib.Crypto.BDN.KoskWordInput`, `Cslib.Crypto.BDN.encKoskWordInput`: public input
  `(1ⁿ, d, pk)` for word-level KOSK multi-signature forgers.
* `Cslib.Crypto.BDN.KoskWordOutput`, `Cslib.Crypto.BDN.encKoskWordOutput`: word-level KOSK
  forgery output `(mult, coSignerSks, msg, sig)`.
* `Cslib.Crypto.BDN.KoskWordForger`, `Cslib.Crypto.BDN.KoskWordForger.IsOraclePPT`: uniform
  strict oracle-PPT word-level KOSK forger interface over the BLS `Sign`/`H₀` channels.
* `Cslib.Crypto.BDN.koskAggKeyWord`, `Cslib.Crypto.BDN.koskWordVerify`,
  `Cslib.Crypto.BDN.koskFunctionOracle`, `Cslib.Crypto.BDN.koskWordGame`,
  `Cslib.Crypto.BDN.KoskWordUnforgeable`: word-level unweighted KOSK verification and adaptive ROM
  unforgeability game.
* `Cslib.Crypto.BDN.koskToBlsWord`: explicit uniform strict oracle-PPT reduction from word-level
  KOSK unweighted multi-signature forgery to native single-signer BLS EUF-CMA.

## Main results

* `Cslib.Crypto.BDN.koskWordVerify_eq_true_iff`, `Cslib.Crypto.BDN.koskWordVerify_honest`,
  `Cslib.Crypto.BDN.koskWordVerify_eq_false_of_not_isElem₁`,
  `Cslib.Crypto.BDN.koskWordVerify_eq_false_of_pk_zero`,
  `Cslib.Crypto.BDN.koskWordVerify_eq_false_of_not_isElem₀_digest`,
  `Cslib.Crypto.BDN.koskWordVerify_eq_false_of_not_isElem₀_sig`,
  `Cslib.Crypto.BDN.koskWordVerify_eq_false_of_mult_eq_zero`,
  `Cslib.Crypto.BDN.koskWordVerify_eq_false_of_order_le_mult`,
  `Cslib.Crypto.BDN.koskWordVerify_eq_false_of_coSignerSk_ge`: exact characterization, honest
  correctness, and subgroup/scalar-bound rejection theorems for word-level KOSK verification.
* `Cslib.Crypto.BDN.isOraclePPT_koskToBlsWord`: uniform strict oracle-PPT certificate for
  `koskToBlsWord`.
* `Cslib.Crypto.BDN.succProbability_koskWordGame_le_bls`: concrete zero-loss reduction bound from
  `koskWordGame` to `wordEufCmaGame` of `blsNativeROMScheme`.
* `Cslib.Crypto.BDN.runWith_koskToBlsWord_eq_koskToBls`: exact joint-law equality linking
  `koskToBlsWord` to the typed reduction `koskToBls`.
* `Cslib.Crypto.BDN.CoCDH.koskWordUnforgeable`: asymptotic word-level KOSK unweighted
  multi-signature unforgeability under `PrimeOrderGroupFamily.CoCDH` (intermediate KOSK step).

## References

* [A. Boldyreva, *Threshold Signatures, Multisignatures and Blind Signatures Based on the
  Gap-Diffie-Hellman-Group Signature Scheme*, PKC 2003][Boldyreva2003].
* [D. Boneh, M. Drijvers, G. Neven, *Compact Multi-Signatures for Smaller Blockchains*,
  ASIACRYPT 2018][BonehDrijversNeven2018].
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 15.5.1 (Theorem 15.1, pp. 627–629).
-/

public section

namespace Cslib.Crypto.BDN

open Cslib.Probability Cslib.Crypto.Protocols Cslib.Crypto.Protocols.ROMSignature
open Turing.MultiTapeTM
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Word-level KOSK interface and verification -/

/-- Public input `(1ⁿ, d, pk)` passed to word-level KOSK multi-signature forgers. -/
structure KoskWordInput (P : PairingGroupFamily) where
  /-- Security parameter, encoded in unary. -/
  secParam : ℕ
  /-- Pairing group description `d`. -/
  groupParameters : P.G₀.Desc
  /-- Encoded challenge public key `pk ∈ G₁`. -/
  signerPK : List Bool

/-- Canonical framed encoding of `KoskWordInput`: unary `secParam`, `P.G₀.encDesc` group
parameters, and bit-string `signerPK`. -/
enc_structure encKoskWordInput (P : PairingGroupFamily) : KoskWordInput P where
  secParam : encUnary,
  groupParameters : P.G₀.encDesc,
  signerPK : encBits

/-- Word-level output of a KOSK unweighted multi-signature forger: challenge-key multiplicity
`mult`, revealed co-signer secret keys `coSignerSks` (binary naturals read modulo the group order),
forged message `msg`, and candidate unweighted multi-signature word `sig`. -/
structure KoskWordOutput where
  /-- Multiplicity of the challenge key in the key list (binary natural number). -/
  mult : ℕ
  /-- Revealed co-signer secret keys (binary naturals read modulo `P.G₀.order d`). -/
  coSignerSks : List ℕ
  /-- Forged message word. -/
  msg : List Bool
  /-- Candidate unweighted multi-signature word in `G₀`. -/
  sig : List Bool

/-- Canonical framed encoding of `KoskWordOutput`: binary `mult`, framed list of binary naturals
`coSignerSks`, and bit strings `msg` and `sig`. -/
enc_structure encKoskWordOutput : KoskWordOutput where
  mult : encNat,
  coSignerSks : (encList encNat),
  msg : encBits,
  sig : encBits

/-- A word-level KOSK unweighted BLS multi-signature forger receiving `(n, d, pk)`, querying the
native BLS channels (`false` = `Sign`, `true` = `H₀`), and outputting a `KoskWordOutput` carrying
co-signer secret keys directly (proof-of-possession registration and verification are not
formalized here). -/
abbrev KoskWordForger (P : PairingGroupFamily) : Type :=
  ℕ → (d : P.G₀.Desc) → List Bool → FunctionOracleComp Bool KoskWordOutput

/-- A word-level KOSK forger is uniform strict oracle-PPT when one oracle-PPT program handles
`encKoskWordInput P` and outputs `encKoskWordOutput`. -/
@[expose] def KoskWordForger.IsOraclePPT {P : PairingGroupFamily} (A : KoskWordForger P) : Prop :=
  IsOraclePPTOn (encKoskWordInput P) encKoskWordOutput
    (fun x => A x.secParam x.groupParameters x.signerPK)

/-- Encoded unweighted aggregate key `mult • pk + coSignerSks.sum • g₁` in `G₁`. -/
@[expose] def koskAggKeyWord (P : PairingGroupFamily) (d : P.G₀.Desc) (pk : List Bool)
    (mult : ℕ) (coSignerSks : List ℕ) : List Bool :=
  P.G₁.add (d, P.G₁.smul (d, mult, pk),
    P.G₁.smul (d, coSignerSks.sum, P.G₁.encode d (P.G₁.generator d)))

/-- Word-level verification of a KOSK unweighted multi-signature output against challenge public
key `pk` and encoded digest `hWord = encode (H₀(out.msg))`: checks canonical non-identity `G₁`
membership of `pk`, canonical `G₀` membership of `hWord` and `out.sig`, canonical scalar bounds
`0 < out.mult < P.G₀.order d` and `out.coSignerSks.all (· < P.G₀.order d)`, and the pairing
equation `e(h, aggKey) = e(sig, g₁)`. -/
@[expose] def koskWordVerify (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk hWord : List Bool) (out : KoskWordOutput) : Bool :=
  let q := P.G₀.order d
  P.isElem₁ (d, pk) && (pk != P.G₁.encode d 0) &&
    P.isElem₀ (d, hWord) && P.isElem₀ (d, out.sig) &&
    decide (0 < out.mult) && decide (out.mult < q) &&
    out.coSignerSks.all (fun s => decide (s < q)) &&
    decide (P.pairEncoded (d, hWord,
        koskAggKeyWord P.toPairingGroupFamily d pk out.mult out.coSignerSks) =
      P.pairEncoded (d, out.sig, P.G₁.encode d (P.G₁.generator d)))

private theorem sum_map_natCast_smul {q : ℕ} {G : Type*} [AddCommMonoid G] [Module (ZMod q) G]
    (xs : List ℕ) (x : G) :
    ((xs.map (Nat.cast : ℕ → ZMod q)).map (· • x)).sum = (xs.sum : ZMod q) • x := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_smul, ih]

private theorem koskAggKeyWord_encode (P : PairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₁.Carrier d) (mult : ℕ) (coSignerSks : List ℕ) :
    koskAggKeyWord P d (P.G₁.encode d u) mult coSignerSks =
      P.G₁.encode d (keyAgg (fun _ _ => (1 : ZMod (P.G₀.order d)))
        (koskKeys u mult (coSignerSks.map Nat.cast))) := by
  simp only [koskAggKeyWord, P.G₁.smul_encode, P.G₁.add_encode, keyAgg, koskKeys, one_smul,
    List.map_id', List.sum_append, List.sum_replicate, Nat.cast_smul_eq_nsmul,
    sum_map_natCast_smul]

/-- Exact characterization of `koskWordVerify`: it accepts `(pk, hWord, out)` if and only if `pk`
decodes canonically to a nonzero `u ∈ G₁`, `hWord` and `out.sig` decode canonically to `h, σ ∈ G₀`,
`0 < out.mult < P.G₀.order d`, every entry of `out.coSignerSks` is strictly less than
`P.G₀.order d`, and `multiVerify` holds for
`koskKeys u out.mult (out.coSignerSks.map Nat.cast)`. -/
theorem koskWordVerify_eq_true_iff (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk hWord : List Bool) (out : KoskWordOutput) :
    koskWordVerify P d pk hWord out = true ↔
      ∃ (u : P.G₁.Carrier d) (h σ : P.G₀.Carrier d),
        P.decode₁ d pk = some u ∧ u ≠ 0 ∧
        P.decode₀ d hWord = some h ∧ P.decode₀ d out.sig = some σ ∧
        0 < out.mult ∧ out.mult < P.G₀.order d ∧
        (∀ s ∈ out.coSignerSks, s < P.G₀.order d) ∧
        multiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => 1)
          (koskKeys u out.mult (out.coSignerSks.map Nat.cast)) h σ := by
  simp only [koskWordVerify, Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨helemPk, hpkNe⟩, helemH⟩, helemSig⟩, hmPos⟩, hmLt⟩, hsks⟩, hpair⟩
    obtain ⟨u, hdecPk, hencPk⟩ := P.G₁Dec.exists_decode_eq_some_of_isElem helemPk
    obtain ⟨h, hdecH, hencH⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem helemH
    obtain ⟨σ, hdecSig, hencSig⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem helemSig
    change P.G₁.Carrier d at u
    change P.decode₁ d pk = some u at hdecPk
    change P.G₁.encode d u = pk at hencPk
    change P.G₀.Carrier d at h σ
    change P.decode₀ d hWord = some h at hdecH
    change P.G₀.encode d h = hWord at hencH
    change P.decode₀ d out.sig = some σ at hdecSig
    change P.G₀.encode d σ = out.sig at hencSig
    have huNe : u ≠ 0 := fun hu0 => hpkNe (by rw [← hencPk, hu0])
    rw [← hencPk, ← hencH, ← hencSig, koskAggKeyWord_encode, P.pairEncoded_encode,
      P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hpair
    exact ⟨u, h, σ, hdecPk, huNe, hdecH, hdecSig, hmPos, hmLt, hsks, hpair.symm⟩
  · rintro ⟨u, h, σ, hdecPk, huNe, hdecH, hdecSig, hmPos, hmLt, hsks, hver⟩
    have hencPk : pk = P.G₁.encode d u := P.encode₁_eq_of_decode₁_eq_some hdecPk
    have hencH : hWord = P.G₀.encode d h := P.encode_eq_of_decode₀_eq_some hdecH
    have hencSig : out.sig = P.G₀.encode d σ := P.encode_eq_of_decode₀_eq_some hdecSig
    refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, hmPos⟩, hmLt⟩, hsks⟩, ?_⟩
    · rw [hencPk]
      exact P.G₁Dec.isElem_encode d u
    · rw [hencPk]
      exact fun heq => huNe (P.G₁.encode_injective d heq)
    · rw [hencH]
      exact P.toDecodableG₀.isElem_encode d h
    · rw [hencSig]
      exact P.toDecodableG₀.isElem_encode d σ
    · rw [hencPk, hencH, hencSig, koskAggKeyWord_encode, P.pairEncoded_encode,
        P.pairEncoded_encode]
      exact congrArg (P.GT.encode d) hver.symm

/-- **Correctness** of `koskWordVerify`: an honest unweighted aggregate of `mult` shares from
nonzero secret key `α` and canonical co-signer shares from `coSignerSks` verifies whenever
`0 < mult < P.G₀.order d` and every co-signer secret key is strictly less than `P.G₀.order d`. -/
theorem koskWordVerify_honest (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (α : ZMod (P.G₀.order d)) (hα : α ≠ 0) (mult : ℕ) (coSignerSks : List ℕ) (msg : List Bool)
    (h : P.G₀.Carrier d) (hmultPos : 0 < mult) (hmultLt : mult < P.G₀.order d)
    (hsks : ∀ s ∈ coSignerSks, s < P.G₀.order d) :
    koskWordVerify P d (P.G₁.encode d (α • P.G₁.generator d)) (P.G₀.encode d h)
      ⟨mult, coSignerSks, msg,
        P.G₀.encode d
          (((mult : ZMod (P.G₀.order d)) * α + (coSignerSks.sum : ZMod (P.G₀.order d))) • h)⟩ =
      true := by
  rw [koskWordVerify_eq_true_iff]
  have hpkNe : α • P.G₁.generator d ≠ 0 := fun h0 =>
    hα (P.G₁.toFamily.smul_generator_injective d (by simpa only [zero_smul] using h0))
  refine ⟨α • P.G₁.generator d, h, _, P.decode₁_encode d _, hpkNe, P.decode₀_encode d _,
    P.decode₀_encode d _, hmultPos, hmultLt, hsks, ?_⟩
  simp only [multiVerify, keyAgg, koskKeys, one_smul, List.map_id', List.sum_append,
    List.sum_replicate, ← Nat.cast_smul_eq_nsmul (ZMod (P.G₀.order d)), sum_map_natCast_smul,
    add_smul, mul_smul, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]

/-- `koskWordVerify` rejects any public key word outside the canonical `G₁` prime-order subgroup
(blocking torsion-key forgery and non-subgroup key substitution). -/
theorem koskWordVerify_eq_false_of_not_isElem₁ (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk hWord : List Bool) (out : KoskWordOutput) (hpk : P.isElem₁ (d, pk) = false) :
    koskWordVerify P d pk hWord out = false := by
  simp only [koskWordVerify, hpk, Bool.false_and]

/-- `koskWordVerify` rejects the encoded identity public key `P.G₁.encode d 0`. -/
theorem koskWordVerify_eq_false_of_pk_zero (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (hWord : List Bool) (out : KoskWordOutput) :
    koskWordVerify P d (P.G₁.encode d 0) hWord out = false := by
  simp only [koskWordVerify, bne_self_eq_false, Bool.and_false, Bool.false_and]

/-- `koskWordVerify` rejects any digest word `hWord` outside the canonical `G₀` subgroup. -/
theorem koskWordVerify_eq_false_of_not_isElem₀_digest (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (pk hWord : List Bool) (out : KoskWordOutput)
    (hh : P.isElem₀ (d, hWord) = false) :
    koskWordVerify P d pk hWord out = false := by
  simp only [koskWordVerify, hh, Bool.and_false, Bool.false_and]

/-- `koskWordVerify` rejects any signature word `out.sig` outside the canonical `G₀` subgroup. -/
theorem koskWordVerify_eq_false_of_not_isElem₀_sig (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (pk hWord : List Bool) (out : KoskWordOutput)
    (hsig : P.isElem₀ (d, out.sig) = false) :
    koskWordVerify P d pk hWord out = false := by
  simp only [koskWordVerify, hsig, Bool.and_false, Bool.false_and]

/-- `koskWordVerify` rejects zero challenge-key multiplicity (`out.mult = 0`). -/
theorem koskWordVerify_eq_false_of_mult_eq_zero (P : BiDecodablePairingGroupFamily) (d : P.G₀.Desc)
    (pk hWord : List Bool) (out : KoskWordOutput) (hmult : out.mult = 0) :
    koskWordVerify P d pk hWord out = false := by
  simp only [koskWordVerify, hmult, Nat.lt_irrefl, decide_false, Bool.and_false, Bool.false_and]

/-- `koskWordVerify` rejects any non-canonical challenge-key multiplicity `out.mult ≥ P.G₀.order d`
(blocking both zero-modulo-order multiplicity and `+ P.G₀.order d` scalar-shift malleability). -/
theorem koskWordVerify_eq_false_of_order_le_mult (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (pk hWord : List Bool) (out : KoskWordOutput)
    (hmult : P.G₀.order d ≤ out.mult) :
    koskWordVerify P d pk hWord out = false := by
  have hlt : ¬ out.mult < P.G₀.order d := Nat.not_lt.mpr hmult
  simp only [koskWordVerify, hlt, decide_false, Bool.and_false, Bool.false_and]

/-- `koskWordVerify` rejects any output with a non-canonical co-signer secret key
`s ≥ P.G₀.order d` in `out.coSignerSks` (blocking `+ P.G₀.order d` scalar-shift malleability). -/
theorem koskWordVerify_eq_false_of_coSignerSk_ge (P : BiDecodablePairingGroupFamily)
    (d : P.G₀.Desc) (pk hWord : List Bool) (out : KoskWordOutput)
    (hsk : ∃ s ∈ out.coSignerSks, P.G₀.order d ≤ s) :
    koskWordVerify P d pk hWord out = false := by
  obtain ⟨s, hsMem, hsGe⟩ := hsk
  have hall : out.coSignerSks.all (fun x => decide (x < P.G₀.order d)) = false :=
    List.all_eq_false.mpr ⟨s, hsMem, by simpa only [decide_eq_true_eq] using Nat.not_lt.mpr hsGe⟩
  simp only [koskWordVerify, hall, Bool.and_false, Bool.false_and]

private theorem koskGameVerify_extract (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (u : P.G₁.Carrier d) (h : P.G₀.Carrier d) (out : KoskWordOutput)
    (hv : (P.isElem₀ (d, out.sig) && decide (out.mult % P.G₀.order d ≠ 0) &&
      decide (P.pairEncoded (d, P.G₀.encode d h,
          koskAggKeyWord P.toPairingGroupFamily d (P.G₁.encode d u) out.mult out.coSignerSks) =
        P.pairEncoded (d, out.sig, P.G₁.encode d (P.G₁.generator d)))) = true) :
    ∃ σ : P.G₀.Carrier d, P.decode₀ d out.sig = some σ ∧
      (out.mult : ZMod (P.G₀.order d)) ≠ 0 ∧
      multiVerify (P.pair d) (P.G₁.generator d) (fun _ _ => 1)
        (koskKeys u out.mult (out.coSignerSks.map Nat.cast)) h σ := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, koskAggKeyWord_encode] at hv
  obtain ⟨σ, hdec, henc⟩ := P.toDecodableG₀.exists_decode_eq_some_of_isElem hv.1.1
  change P.G₀.Carrier d at σ
  change P.decode₀ d out.sig = some σ at hdec
  change P.G₀.encode d σ = out.sig at henc
  have hm : (out.mult : ZMod (P.G₀.order d)) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    exact hv.1.2
  have hpair := hv.2
  rw [← henc, P.pairEncoded_encode, P.pairEncoded_encode, (P.GT.encode_injective d).eq_iff] at hpair
  exact ⟨σ, hdec, hm, hpair.symm⟩

/-! ### Word-level KOSK ROM unforgeability game -/

/-- Stateful oracle for the word-level KOSK unweighted multi-signature game, maintaining
`(cache, signed)` over the native BLS signing channel (`false`) and shared random oracle `H₀`
(`true`). -/
@[expose] noncomputable def koskFunctionOracle (P : DecodablePairingGroupFamily) (n : ℕ)
    (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)] (sk : List Bool) :
    Bool × List Bool →
      StateT (List (List Bool × P.G₀.Carrier d) × List (List Bool)) PMF (List Bool)
  | (false, m), (cache, signed) => do
      let (σ, cache') ← forgerWorldImpl (P.blsNativeROMScheme n d) sk (.inl m) cache
      return (σ, (cache', m :: signed))
  | (true, m), (cache, signed) => do
      let (h, cache') ← ROMSignature.oracle (P.G₀.Carrier d) m cache
      return (P.G₀.encode d h, (cache', signed))

/-- Adaptive word-level ROM KOSK unweighted multi-signature game (intermediate model step after
[Boldyreva2003]; proof-of-possession registration/verification and plain-public-key forking from
[BonehDrijversNeven2018] are not formalized here): samples native BLS keys at `description n`,
runs `A` with `Sign` and `H₀` via `koskFunctionOracle`, evaluates `H₀(out.msg)`, and accepts when
`out.sig` is a canonical `G₀` encoding, `out.mult % P.G₀.order d ≠ 0`, the pairing equation holds
against the honestly generated `pk` and `P.G₀.encode d hStar`, and `out.msg` was never queried to
`Sign`. On any `BiDecodablePairingGroupFamily`, `koskWordVerify` implies this game check, so
unforgeability in `koskWordGame` is strictly stronger than under `koskWordVerify`. -/
@[expose] noncomputable def koskWordGame (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (A : KoskWordForger P.toPairingGroupFamily) (n : ℕ) : Game := do
  let d := description n
  let (pk, sk) ← ProbComp.eval (P.G₁.toFamily.schnorrSigKeyGen n d)
  let (out, (cache, signed)) ←
    ProbOracleComp.runWith (koskFunctionOracle P n d sk) (A n d pk) ([], [])
  let (hStar, _) ← ROMSignature.oracle (P.G₀.Carrier d) out.msg cache
  return P.isElem₀ (d, out.sig) && decide (out.mult % P.G₀.order d ≠ 0) &&
    decide (P.pairEncoded (d, P.G₀.encode d hStar,
        koskAggKeyWord P.toPairingGroupFamily d pk out.mult out.coSignerSks) =
      P.pairEncoded (d, out.sig, P.G₁.encode d (P.G₁.generator d))) &&
    !signed.contains out.msg

/-- Intermediate word-level KOSK unforgeability notion for unweighted BLS multi-signatures (after
[Boldyreva2003]; not full plain-PK or PoP BDN security from [BonehDrijversNeven2018]): every
uniform strict oracle-PPT KOSK forger wins `koskWordGame` with negligible probability. -/
@[expose] def KoskWordUnforgeable (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))] : Prop :=
  ∀ A : KoskWordForger P.toPairingGroupFamily, A.IsOraclePPT →
    Negligible fun n => Game.succProbability (koskWordGame P description A n)

/-! ### Certified uniform strict oracle-PPT reduction to single-signer native BLS -/

private structure KoskExtractInput (P : PairingGroupFamily) where
  groupParameters : P.G₀.Desc
  forged : KoskWordOutput
  digestWord : List Bool

private enc_structure encKoskExtractInput (P : PairingGroupFamily) : KoskExtractInput P where
  groupParameters : P.G₀.encDesc,
  forged : encKoskWordOutput,
  digestWord : encBits

/-- Word-level KOSK signature extractor computing
`mult⁻¹ • (sig - (coSignerSks.sum) • h)` on encoded `G₀` elements via Fermat inversion
`powMod q (mult % q) (q - 2)`. Non-canonical `out.sig` maps to `encode 0`, and `mult % q = 0`
maps to `0 • _ = encode 0`, matching `BDN.koskToBls` on every input. -/
private def koskExtractWord (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (out : KoskWordOutput) (hWord : List Bool) : List Bool :=
  let q := P.G₀.order d
  let sigWord := if P.isElem₀ (d, out.sig) then out.sig else P.G₀.encode d 0
  let negCoSig := P.G₀.smul (d, q - out.coSignerSks.sum % q, hWord)
  let diff := P.G₀.add (d, sigWord, negCoSig)
  let invMult := if out.mult % q = 0 then 0 else powMod q (out.mult % q) (q - 2)
  P.G₀.smul (d, invMult, diff)

private theorem koskExtractWord_encode (P : DecodablePairingGroupFamily) (d : P.G₀.Desc)
    (out : KoskWordOutput) (h : P.G₀.Carrier d) :
    koskExtractWord P d out (P.G₀.encode d h) =
      P.G₀.encode d
        ((out.mult : ZMod (P.G₀.order d))⁻¹ •
          ((P.decode₀ d out.sig).getD 0 -
            ((out.coSignerSks.map (Nat.cast : ℕ → ZMod (P.G₀.order d))).map (· • h)).sum)) := by
  have : Fact (P.G₀.order d).Prime := ⟨P.G₀.prime_order d⟩
  dsimp only [koskExtractWord]
  have hsig : (if P.isElem₀ (d, out.sig) then out.sig else P.G₀.encode d 0) =
      P.G₀.encode d ((P.decode₀ d out.sig).getD 0) :=
    (P.toDecodableG₀.encode_decode_getD d out.sig (0 : P.G₀.Carrier d)).symm
  have hinv :
      ((if out.mult % P.G₀.order d = 0 then 0
          else powMod (P.G₀.order d) (out.mult % P.G₀.order d) (P.G₀.order d - 2) : ℕ) :
        ZMod (P.G₀.order d)) = (out.mult : ZMod (P.G₀.order d))⁻¹ := by
    split_ifs with h0
    · have hz : (out.mult : ZMod (P.G₀.order d)) = 0 :=
        (ZMod.natCast_eq_zero_iff out.mult (P.G₀.order d)).mpr (Nat.dvd_of_mod_eq_zero h0)
      rw [hz, inv_zero, Nat.cast_zero]
    · have hne : (out.mult : ZMod (P.G₀.order d)) ≠ 0 := by
        rwa [ne_eq, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      have hval : (out.mult : ZMod (P.G₀.order d)).val = out.mult % P.G₀.order d :=
        ZMod.val_natCast (P.G₀.order d) out.mult
      rw [← hval]
      exact powMod_sub_two_zmod (out.mult : ZMod (P.G₀.order d)) hne
  simp only [hsig, P.G₀.smul_encode, P.G₀.add_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul,
    ← sub_eq_add_neg, sum_map_natCast_smul, hinv]

attribute [local fun_prop] computableInPolyTime_powMod

@[local fun_prop]
private theorem computableInPolyTime_koskExtractWord (P : DecodablePairingGroupFamily)
    {α : Type} {enc : α ↪ List Bool}
    {d : α → P.G₀.Desc} {out : α → KoskWordOutput} {hWord : α → List Bool}
    (hd : ComputableInPolyTime d enc P.G₀.encDesc)
    (hout : ComputableInPolyTime out enc encKoskWordOutput)
    (hh : ComputableInPolyTime hWord enc encBits) :
    ComputableInPolyTime (fun a => koskExtractWord P (d a) (out a) (hWord a)) enc encBits := by
  have hbase : ComputableInPolyTime
      (fun x : KoskExtractInput P.toPairingGroupFamily =>
        koskExtractWord P x.groupParameters x.forged x.digestWord)
      (encKoskExtractInput P.toPairingGroupFamily) encBits := by
    realize_ppt [koskExtractWord]
  exact hbase.comp (by realize_ppt : ComputableInPolyTime
    (fun a => (⟨d a, out a, hWord a⟩ : KoskExtractInput P.toPairingGroupFamily))
    enc (encKoskExtractInput P.toPairingGroupFamily))

private noncomputable def koskToBlsWordImpl (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : KoskWordForger P.toPairingGroupFamily) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pk => do
    let d := description n
    let out ← A n d pk
    let hWord ← List.take (P.G₀.elemLenBound d) <$> ProbOracleComp.query (true, out.msg)
    let hClean := if P.isElem₀ (d, hWord) then hWord else P.G₀.encode d 0
    return (out.msg, koskExtractWord P d out hClean)

/-- Direct uniform strict oracle-PPT reduction from word-level KOSK unweighted multi-signature
unforgeability to single-signer native BLS EUF-CMA: runs `A` directly on the shared `Sign`/`H₀`
channels and invokes `BDN.koskToBls` (through explicit `decode₀`/`encode` codecs with
`P.G₀.elemLenBound d` reply truncation) to query `H₀(out.msg)` and extract the single-signer BLS
signature `mult⁻¹ • (sig - ∑ sk • h)`. -/
noncomputable def koskToBlsWord (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (A : KoskWordForger P.toPairingGroupFamily) :
    ℕ → List Bool → FunctionOracleComp Bool (List Bool × List Bool) :=
  fun n pk => do
    let d := description n
    let out ← A n d pk
    let pureForger : KoskForger P.toPairingGroupFamily d :=
      { Coins := Unit
        coins := PMF.pure ()
        forge := fun _ _ => pure
          ⟨out.mult, out.coSignerSks.map Nat.cast, out.msg, (P.decode₀ d out.sig).getD 0⟩ }
    let res ← OracleComp.interpret
      (fun q => match q with
        | .inl m => (fun w => (P.decode₀ d w).getD 0) <$>
            (List.take (P.G₀.elemLenBound d) <$> ProbOracleComp.query (false, m))
        | .inr m => (fun w => (P.decode₀ d w).getD 0) <$>
            (List.take (P.G₀.elemLenBound d) <$> ProbOracleComp.query (true, m)))
      ((koskToBls pureForger).forge 0 ())
    return (res.1, P.G₀.encode d res.2)

/-- `koskToBlsWord` is uniform strict oracle-PPT whenever `description` is computable in polynomial
time from unary `n` and `A` is uniform strict oracle-PPT. -/
theorem isOraclePPT_koskToBlsWord (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc)
    {A : KoskWordForger P.toPairingGroupFamily} (hA : A.IsOraclePPT) :
    IsOraclePPT (encProd encBits encBits) (koskToBlsWord P description A) := by
  have _ : IsOraclePPTOn (encProd encUnary encBits) encKoskWordOutput
      (fun p => A p.1 (description p.1) p.2) :=
    hA.preprocess (prepare := fun p : ℕ × List Bool =>
      (⟨p.1, description p.1, p.2⟩ : KoskWordInput P.toPairingGroupFamily))
      (by realize_ppt)
  have himpl : IsOraclePPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => koskToBlsWordImpl P description A p.1 p.2) := by
    realize_ppt [koskToBlsWordImpl]
  exact himpl.congr fun ⟨n, pk⟩ _ oracle st => by
    dsimp only [koskToBlsWordImpl, koskToBlsWord, koskToBls]
    simp only [interp_norm, runWith_norm, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ⟨out, st₁⟩ _ =>
      PMF.bind_congr_on_support _ _ _ fun ⟨w, st₂⟩ _ => ?_
    have hclean : (if P.isElem₀ (description n, List.take (P.G₀.elemLenBound (description n)) w)
        then List.take (P.G₀.elemLenBound (description n)) w
        else P.G₀.encode (description n) 0) =
        P.G₀.encode (description n)
          ((P.decode₀ (description n) (List.take (P.G₀.elemLenBound (description n)) w)).getD 0) :=
      (P.toDecodableG₀.encode_decode_getD (description n)
        (List.take (P.G₀.elemLenBound (description n)) w) (0 : P.G₀.Carrier (description n))).symm
    dsimp only
    rw [hclean, koskExtractWord_encode]

/-! ### Exact correspondence with `koskFunctionOracle` and `BDN.koskToBls` -/

private theorem runLogged_routeWord_map_koskFunctionOracle
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (sk : List Bool) (prog : FunctionOracleComp Bool (List Bool × List Bool)) :
    let digestEnc : P.G₀.Carrier d ↪ List Bool := ⟨P.G₀.encode d, P.G₀.encode_injective d⟩
    (ProbOracleComp.runWith (forgerWorldImpl (P.blsNativeROMScheme n d) sk)
        (runLoggedForger (routeWordProgram digestEnc prog)) []).map
      (fun res =>
        let (out, cache) := res
        let (msig, pairs) := out
        (msig, cache, pairs.map Prod.fst)) =
      ProbOracleComp.runWith (koskFunctionOracle P n d sk) prog ([], []) := by
  intro digestEnc
  rw [runWith_world_runLoggedForger, run_interpret_routeWordProgram]
  congr 1
  funext ⟨op, word⟩ ⟨cache, signed⟩
  cases op with
  | false =>
    simp only [koskFunctionOracle, wordQuery, handler, forgerWorldImpl, OracleComp.sumHandler,
      interp_norm, StateT.run, pmf_norm]
  | true =>
    simp only [koskFunctionOracle, wordQuery, digestEnc, interp_norm]
    simp only [handler, Functor.map, StateT.map, pmf_norm]
    rfl

private theorem runWith_koskFunctionOracle_liftRight {β : Type}
    (P : DecodablePairingGroupFamily) (n : ℕ) (d : P.G₀.Desc) [Fintype (P.G₀.Carrier d)]
    (α : ZMod (P.G₀.order d)) (p : OracleComp RawWordSpec β)
    (st : List (List Bool × P.G₀.Carrier d) × List (List Bool)) :
    ProbOracleComp.runWith (koskFunctionOracle P n d (P.G₁.toFamily.encScalar d α))
        (OracleComp.liftRight p) st =
      (OracleComp.interpret (handler (P.toPairingGroupFamily.blsTypedROMScheme d) α)
        (OracleComp.interpret
          (fun req => match req.1 with
            | false => P.G₀.encode d <$> OracleComp.query
                (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
                (Sum.inl req.2)
            | true => P.G₀.encode d <$> OracleComp.query
                (spec := ForgerSpec (List Bool) (List Bool) (P.G₀.Carrier d) (P.G₀.Carrier d))
                (Sum.inr req.2)) p)).run st := by
  have hsk : (ofBits (P.G₁.toFamily.encScalar d α) : ZMod (P.G₀.order d)) = α :=
    (congrArg Nat.cast (Decoder.nat.decode_enc α.val)).trans (ZMod.natCast_zmod_val α)
  rw [ProbOracleComp.runWith_liftRight, OracleComp.runWith_eq_run_interpret,
    OracleComp.interpret_interpret]
  congr 1
  congr 1
  funext ⟨op, word⟩ ⟨cache, signed⟩
  cases op with
  | false =>
    simp only [koskFunctionOracle, forgerWorldImpl, DecodablePairingGroupFamily.blsNativeROMScheme,
      PairingGroupFamily.blsTypedROMScheme, handler, interp_norm, StateT.run, pmf_norm,
      PMF.bind_const, hsk, P.G₀.smul_encode]
    simp only [Functor.map, StateT.map, pmf_norm]
  | true =>
    simp only [koskFunctionOracle, handler, interp_norm, pmf_norm]
    simp only [Functor.map, StateT.map, pmf_norm]

/-- **Exact joint-law equality between `koskToBlsWord` and `BDN.koskToBls`**: for every
`DecodablePairingGroupFamily`, description schedule `description`, parameter `n`, key exponent `α`
(covering every key pair in `schnorrSigKeyGen`'s support), coin-tape length `m`, and explicit-coin
word computation `forge`, running the certified word-level reduction `koskToBlsWord` against
`P.blsNativeROMScheme n (description n)` produces the exact joint distribution of
`(forgedMsg, forgedSigWord, hashCache, signedMsgs)` obtained by running the typed reduction
`BDN.koskToBls` on the decoded typed forger against `P.blsTypedROMScheme (description n)` and
encoding its output signature with `P.G₀.encode`. -/
theorem runWith_koskToBlsWord_eq_koskToBls (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) (n : ℕ) [Fintype (P.G₀.Carrier (description n))]
    (α : ZMod (P.G₀.order (description n))) (m : ℕ)
    (forge : List Bool → List Bool → OracleComp RawWordSpec KoskWordOutput) :
    (ProbOracleComp.runWith
        (forgerWorldImpl (P.blsNativeROMScheme n (description n))
          (P.G₁.toFamily.encScalar (description n) α))
        (runLoggedForger (routeWordProgram
          ⟨P.G₀.encode (description n), P.G₀.encode_injective (description n)⟩
          (koskToBlsWord P description
            (fun _ _ pk => do
              let r ← ProbOracleComp.sample (BitString.sampleList m)
              OracleComp.liftRight (forge pk r))
            n (P.G₁.encode (description n) (α • P.G₁.generator (description n))))))
        []).map
      (fun res =>
        let (out, cache) := res
        let (msig, pairs) := out
        (msig, cache, pairs.map Prod.fst)) =
    (let typedForger : KoskForger P.toPairingGroupFamily (description n) :=
      { Coins := List Bool
        coins := BitString.uniformList m
        forge := fun pk r =>
          (fun out => ⟨out.mult, out.coSignerSks.map Nat.cast, out.msg,
            (P.decode₀ (description n) out.sig).getD 0⟩) <$>
            OracleComp.interpret
              (fun req => match req.1 with
                | false => P.G₀.encode (description n) <$> OracleComp.query
                    (spec := ForgerSpec (List Bool) (List Bool)
                      (P.G₀.Carrier (description n)) (P.G₀.Carrier (description n)))
                    (Sum.inl req.2)
                | true => P.G₀.encode (description n) <$> OracleComp.query
                    (spec := ForgerSpec (List Bool) (List Bool)
                      (P.G₀.Carrier (description n)) (P.G₀.Carrier (description n)))
                    (Sum.inr req.2))
              (forge (P.G₁.encode (description n) pk) r) }
     ((koskToBls typedForger).coins.bind fun r =>
       (OracleComp.interpret
         (handler (P.toPairingGroupFamily.blsTypedROMScheme (description n)) α)
         ((koskToBls typedForger).forge
           (α • P.G₁.generator (description n)) r)).run ([], [])).map
       (fun res =>
         let (msig, st) := res
         ((msig.1, P.G₀.encode (description n) msig.2), st))) := by
  dsimp only
  have hlog := runLogged_routeWord_map_koskFunctionOracle P n (description n)
    (P.G₁.toFamily.encScalar (description n) α)
    (koskToBlsWord P description
      (fun _ _ pk => do
        let r ← ProbOracleComp.sample (BitString.sampleList m)
        OracleComp.liftRight (forge pk r))
      n (P.G₁.encode (description n) (α • P.G₁.generator (description n))))
  rw [hlog, koskToBls_eq]
  dsimp only [koskToBlsWord, koskToBls]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, BitString.eval_sampleList,
    interp_norm, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun r _ => ?_
  rw [runWith_koskFunctionOracle_liftRight]
  simp only [interp_norm, runWith_norm, StateT.run, koskFunctionOracle, handler, pmf_norm]
  simp only [Functor.map, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨out, cache, signed⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun hh _ => by
      rw [List.take_of_length_le (P.G₀.length_encode_le_elemLenBound (description n) hh.1),
        P.decode₀_encode, Option.getD_some]

/-! ### Concrete zero-loss bound and asymptotic KOSK unforgeability from co-CDH -/

/-- **Concrete zero-loss reduction from word-level KOSK unforgeability to native BLS EUF-CMA**:
for every `DecodablePairingGroupFamily`, description schedule `description`, word-level KOSK forger
`A`, and security parameter `n`, `koskWordGame` wins with probability at most `wordEufCmaGame` of
`koskToBlsWord` against `P.blsNativeROMScheme`. -/
theorem succProbability_koskWordGame_le_bls (P : DecodablePairingGroupFamily)
    (description : ℕ → P.G₀.Desc) [∀ n, Fintype (P.G₀.Carrier (description n))]
    (A : KoskWordForger P.toPairingGroupFamily) (n : ℕ) :
    Game.succProbability (koskWordGame P description A n) ≤
      Game.succProbability (wordEufCmaGame
        ⟨P.G₀.encode (description n), P.G₀.encode_injective _⟩
        (P.blsNativeROMScheme n (description n))
        (koskToBlsWord P description A n)) := by
  let d := description n
  apply Game.succProbability_mono
  simp only [koskWordGame, wordEufCmaGame, worldGame,
    eval_world_worldRealize, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  refine PMF.bind_apply_mono_on_support _ true fun keys hkeys => ?_
  supp_cases hkeys [PrimeOrderGroupFamily.eval_schnorrSigKeyGen] with ⟨α, -, rfl⟩
  change ZMod (P.G₀.order d) at α
  dsimp only
  have hlog := congrArg (·.bind fun res =>
      ((OracleComp.interpret (ROMSignature.oracle (P.G₀.Carrier d))
        ((P.blsNativeROMScheme n d).verify (P.G₁.encode d (α • P.G₁.generator d))
          res.1.1 res.1.2)).run res.2.1).bind fun ver =>
        PMF.pure (ver.1 && !res.2.2.contains res.1.1))
    (runLogged_routeWord_map_koskFunctionOracle P n d (P.G₁.toFamily.encScalar d α)
      (koskToBlsWord P description A n (P.G₁.encode d (α • P.G₁.generator d))))
  rw [PMF.bind_map] at hlog
  refine le_trans ?_ (le_of_eq (congrArg (fun μ : PMF Bool => μ true) hlog.symm))
  dsimp only [koskToBlsWord, koskToBls, d]
  simp only [ProbOracleComp.runWith_bind, interp_norm, runWith_norm, koskFunctionOracle, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun ⟨out, cache, signed⟩ _ => ?_
  refine PMF.bind_apply_mono_on_support _ true fun hh hhs => ?_
  have hlook := (@RandomOracle.mem_support_memoize_lookup _ _ instBEqOfDecidableEq _
    (fun _ => PMF.uniformOfFintype (P.G₀.Carrier (description n))) out.msg _ _ _ hhs).1
  simp only [DecodablePairingGroupFamily.blsNativeROMScheme, interp_norm,
    run_oracle_of_lookup_eq_some hlook, pmf_norm,
    List.take_of_length_le (P.G₀.length_encode_le_elemLenBound (description n) hh.1),
    P.decode₀_encode, Option.getD_some]
  simp only [PMF.pure_apply]
  split_ifs with h1 h2 h2'
  · exact le_rfl
  · exfalso
    have h1' : (P.isElem₀ (description n, out.sig) &&
        decide (out.mult % P.G₀.order (description n) ≠ 0) &&
        decide (P.pairEncoded (description n, P.G₀.encode (description n) hh.1,
            koskAggKeyWord P.toPairingGroupFamily (description n)
              (P.G₁.encode (description n) (α • P.G₁.generator (description n)))
              out.mult out.coSignerSks) =
          P.pairEncoded (description n, out.sig,
            P.G₁.encode (description n) (P.G₁.generator (description n))))) = true ∧
        (!signed.contains out.msg) = true := by
      simpa only [eq_comm (a := true), Bool.and_eq_true] using h1
    obtain ⟨σ, hdec, hm, hver⟩ := koskGameVerify_extract P (description n) _ _ out h1'.1
    have : Fact (P.G₀.order (description n)).Prime := ⟨P.G₀.prime_order (description n)⟩
    have hex := (koskExtract_verify (P.pair (description n)) (P.G₁.generator (description n))
      (List.Perm.refl _) hm hver).symm
    exact h2 (by
      rw [hdec, Option.getD_some,
        show ∀ x, P.isElem₀ (description n, P.G₀.encode (description n) x) = true from
          P.toDecodableG₀.isElem_encode (description n),
        P.pairEncoded_encode, P.pairEncoded_encode, hex]
      simp only [h1'.2, decide_true, Bool.and_true])
  · exact zero_le
  · exact zero_le

/-- **Asymptotic word-level KOSK unweighted BLS multi-signature unforgeability from co-CDH**
(intermediate KOSK step after [Boldyreva2003], composed with [BonehShoup2023], Theorem 15.1,
pp. 627–629; **not** the full plain-public-key or proof-of-possession multi-signature theorem of
[BonehDrijversNeven2018]): if `P.G₀.CoCDH P.G₁ (fun n => PMF.pure (description n))` holds for a
polynomial-time computable sequence of group descriptions `description`, then unweighted word-level
BLS multi-signatures satisfy `KoskWordUnforgeable` against every uniform strict oracle-PPT forger
in the random-oracle model, by zero-loss reduction (`koskToBlsWord`, `isOraclePPT_koskToBlsWord`)
to `PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme`.

Deviations from full multi-signature security in [BonehDrijversNeven2018]:

1. **KOSK model without PoP:** the forger outputs co-signer secret keys directly; proof-of-
   possession registration/verification and plain-public-key forking are not formalized here.
2. **Deterministic description family:** composing with `CoCDH.eufCma_blsNativeROMScheme` fixes a
   deterministic polynomial-time sequence `description` (`PMF.pure (description n)`). -/
theorem CoCDH.koskWordUnforgeable (P : DecodablePairingGroupFamily)
    {description : ℕ → P.G₀.Desc}
    [∀ n, Fintype (P.G₀.Carrier (description n))]
    (hCoCDH : P.G₀.CoCDH P.G₁ fun n => PMF.pure (description n))
    (hdesc : ComputableInPolyTime description encUnary P.G₀.encDesc) :
    KoskWordUnforgeable P description := by
  have hdescPB : PolynomiallyBounded fun n => (P.G₀.encDesc (description n)).length :=
    polynomiallyBounded_iff_le.mpr (by
      simpa only [encUnary_apply, List.length_replicate] using hdesc.polyBounded_length.exists_le)
  have hEuf := PrimeOrderGroupFamily.CoCDH.eufCma_blsNativeROMScheme P hCoCDH hdescPB
  intro A hA
  have hneg := hEuf.negligible (koskToBlsWord P description A)
    (isOraclePPT_koskToBlsWord P hdesc hA)
  negligible using fun n => succProbability_koskWordGame_le_bls P description A n

end Cslib.Crypto.BDN
