/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BBGHIBE
public import CslibFrontier.Crypto.Computational.Pairing.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.DiffieHellman.EncodingBounds
public import CslibFrontier.Crypto.Computational.DiffieHellman.PowerTable
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordArithmetic
public import CslibFrontier.Crypto.Computational.DiscreteLog.WordSub
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Languages.Probabilistic.Repeat
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level BBG '05 HIBE scheme, correctness, and efficiency

This module equips the algebraic BBG '05 constant-size-ciphertext HIBE construction
(`Cslib.Crypto.BBGHIBE`) with canonical hierarchical identity validation (`bbgValidIDNat`,
`decodeValidBBGID`), structured word-level keys and ciphertexts (`BBGWordMPK`, `BBGWordMSK`,
`BBGWordSK`, `BBGWordCT`), word-level setup, key-generation, validated delegation and encryption,
and `BiDecodablePairingGroupFamily` subgroup-validated decryption algorithms built on
`PrimeOrderGroupFamily.dotProductNat` and `PrimeOrderGroupFamily.cappedAddFold`, exact decryption
and delegation compatibility, and uniform strict-PPT certificates (`isPPTOn_bbgWordSetup`,
`computableInPolyTime_bbgWordDecrypt`).

The certified selective-ID IND-sID-CPA reduction and intermediate security step under the novel
asymmetric `BGWBroadcastEnc.DecisionBDHEHard` assumption live in
`CslibFrontier.Crypto.Computational.BBGHIBE.Security`.

## Main definitions

* `Cslib.Crypto.BBGHIBE.bbgValidIDNat`, `Cslib.Crypto.BBGHIBE.decodeValidBBGID`: canonical
  hierarchical identity validation and decoding.
* `Cslib.Crypto.BBGHIBE.BBGWordMPK`, `Cslib.Crypto.BBGHIBE.encBBGWordMPK`,
  `Cslib.Crypto.BBGHIBE.BBGWordMSK`, `Cslib.Crypto.BBGHIBE.encBBGWordMSK`,
  `Cslib.Crypto.BBGHIBE.BBGWordSK`, `Cslib.Crypto.BBGHIBE.encBBGWordSK`,
  `Cslib.Crypto.BBGHIBE.BBGWordCT`, `Cslib.Crypto.BBGHIBE.encBBGWordCT`: structured word-level
  keys and constant-size (3-element) ciphertexts.
* `Cslib.Crypto.BBGHIBE.bbgWordMPKOf`, `Cslib.Crypto.BBGHIBE.bbgWordSetup`,
  `Cslib.Crypto.BBGHIBE.bbgWordSecretKey`, `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet`,
  `Cslib.Crypto.BBGHIBE.bbgWordEncryptDet`, `Cslib.Crypto.BBGHIBE.bbgWordEncrypt`,
  `Cslib.Crypto.BBGHIBE.bbgWordDecrypt`: word-level BBG '05 HIBE algorithms.
* `Cslib.Crypto.BBGHIBE.bbgWordMPKOfTyped`, `Cslib.Crypto.BBGHIBE.bbgWordSKOfTyped`,
  `Cslib.Crypto.BBGHIBE.bbgTypedMSKOf`: bridges between typed and word-level BBG '05 objects.

## Main results

* `Cslib.Crypto.BBGHIBE.bbgValidIDNat_eq_true_iff`,
  `Cslib.Crypto.BBGHIBE.decodeValidBBGID_eq_some_iff`: correctness of canonical identity
  validation and decoding.
* `Cslib.Crypto.BBGHIBE.natCast_add_dotProductNat_eq_bbgIdSum`,
  `Cslib.Crypto.BBGHIBE.cappedAddFold_hash₀`, `Cslib.Crypto.BBGHIBE.cappedAddFold_hash₁`:
  algebraic bridge lemmas for modular dot-product and capped-fold identity hashes.
* `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet_eq_none_of_invalid`,
  `Cslib.Crypto.BBGHIBE.bbgWordEncryptDet_eq_none_of_invalid`,
  `Cslib.Crypto.BBGHIBE.bbgWordDecrypt_eq_none_of_invalid`: rejection of out-of-depth,
  malformed-tail, non-canonical-identity, and non-subgroup inputs.
* `Cslib.Crypto.BBGHIBE.bbgWordDecrypt_encryptDet`,
  `Cslib.Crypto.BBGHIBE.bbgWordDelegateDet_eq`: word-level decryption correctness and delegation
  compatibility with `bbgSecretKey`.
* `Cslib.Crypto.BBGHIBE.isPPTOn_bbgWordSetup`,
  `Cslib.Crypto.BBGHIBE.computableInPolyTime_bbgWordDecrypt`: uniform strict-PPT setup and
  polynomial-time decryption certificates.

## References

* [D. Boneh, X. Boyen, and E.-J. Goh, *Hierarchical Identity Based Encryption with Constant Size
  Ciphertext*][BonehBoyenGoh2005], EUROCRYPT 2005, LNCS 3494, pp. 440–456.
-/

public section

namespace Cslib.Crypto.BBGHIBE

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

attribute [local fun_prop] PairingGroupFamily.computableInPolyTime_pairEncoded

/-! ### Canonical hierarchical identities and word-level helpers -/

section WordHelpers

/-- Boolean validity check for a natural-number BBG '05 hierarchical identity `ids`:
depth `ids.length ≤ ℓ` and every component in `{1, ..., q - 1}`. -/
@[expose] def bbgValidIDNat (q ℓ : ℕ) (ids : List ℕ) : Bool :=
  decide (ids.length ≤ ℓ) && ids.all (fun x => decide (0 < x ∧ x < q))

/-- Characterization of `bbgValidIDNat q ℓ ids = true`. -/
theorem bbgValidIDNat_eq_true_iff {q ℓ : ℕ} {ids : List ℕ} :
    bbgValidIDNat q ℓ ids = true ↔ ids.length ≤ ℓ ∧ ∀ x ∈ ids, 0 < x ∧ x < q := by
  simp [bbgValidIDNat]

/-- Decode a canonical valid BBG '05 hierarchical identity word: a canonical `encList encNat` word
encoding `ids : List ℕ` of length `≤ ℓ` with every component in `{1, ..., q - 1}`. -/
@[expose] def decodeValidBBGID (q ℓ : ℕ) (w : List Bool) : Option (List ℕ) :=
  ((PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode w).elim none fun ids =>
    if bbgValidIDNat q ℓ ids then some ids else none

/-- Characterization of `decodeValidBBGID q ℓ w = some ids`. -/
theorem decodeValidBBGID_eq_some_iff {q ℓ : ℕ} {w : List Bool} {ids : List ℕ} :
    decodeValidBBGID q ℓ w = some ids ↔
      encList encNat ids = w ∧ ids.length ≤ ℓ ∧ ∀ x ∈ ids, 0 < x ∧ x < q := by
  let dec : PartialDecoder (encList encNat) :=
    PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)
  change (dec.decode w).elim none (fun ids =>
    if bbgValidIDNat q ℓ ids then some ids else none) = some ids ↔ _
  cases h : dec.decode w with
  | none =>
    simp only [Option.elim_none, reduceCtorEq, false_iff, not_and]
    intro heq
    rw [dec.decode_eq_none_iff] at h
    exact (h ⟨ids, heq⟩).elim
  | some ys =>
    have hys : encList encNat ys = w := (dec.decode_eq_some_iff w ys).mp h
    simp only [Option.elim_some]
    split_ifs with hc
    · obtain ⟨hlen, hall⟩ := bbgValidIDNat_eq_true_iff.mp hc
      simp only [Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨hys, hlen, hall⟩
      · rintro ⟨hw, _, _⟩
        exact (encList encNat).injective (hys.trans hw.symm)
    · simp only [false_iff]
      rintro ⟨hw, hlen, hall⟩
      have hyeq : ys = ids := (encList encNat).injective (hys.trans hw.symm)
      subst hyeq
      exact hc (bbgValidIDNat_eq_true_iff.mpr ⟨hlen, hall⟩)

/-- `decodeValidBBGID` is computable in polynomial time (binary `q`, unary `ℓ`). -/
@[fun_prop] theorem computableInPolyTime_decodeValidBBGID {γ : Type} {encIn : γ ↪ List Bool}
    {q ℓ : γ → ℕ} {w : γ → List Bool}
    (hq : ComputableInPolyTime q encIn encNat)
    (hℓ : ComputableInPolyTime ℓ encIn encUnary)
    (hw : ComputableInPolyTime w encIn encBits) :
    ComputableInPolyTime (fun a => decodeValidBBGID (q a) (ℓ a) (w a))
      encIn (encSilentOption (encList encNat)) := by
  have hdec : ComputableInPolyTime
      (fun a => (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).decode (w a))
      encIn (encSilentOption (encList encNat)) :=
    (PartialDecoder.list (PartialDecoder.ofDecoder Decoder.nat)).computable.comp hw
  have htest : ComputableInPolyTime
      (fun p : ℕ × ℕ => decide (0 < p.2 ∧ p.2 < p.1))
      (encProd encNat encNat) encBool := by realize_ppt
  have hall : ComputableInPolyTime
      (fun p : γ × List ℕ => p.2.all fun x => decide (0 < x ∧ x < q p.1))
      (encProd encIn (encList encNat)) encBool :=
    ComputableInPolyTime.allWith htest (hq.comp (by fun_prop)) (by fun_prop)
  have hcond : ComputableInPolyTime
      (fun p : γ × List ℕ =>
        decide (p.2.length ≤ ℓ p.1) && p.2.all fun x => decide (0 < x ∧ x < q p.1))
      (encProd encIn (encList encNat)) encBool :=
    (ComputableInPolyTime.unary_le' (by fun_prop) (hℓ.comp (by fun_prop))).bool_and' hall
  unfold decodeValidBBGID bbgValidIDNat
  exact hdec.optionElimWithInput (.const none)
    (ComputableInPolyTime.ite hcond
      ((ComputableInPolyTime.optionSome (encList encNat)).comp (by fun_prop)) (.const none))

/-- Casting `(δ : ZMod q) + dotProductNat q ids hs` into `ZMod q` equals `bbgIdSum` on
`ids.map Nat.cast` against `hs`. -/
theorem natCast_add_dotProductNat_eq_bbgIdSum (q δ : ℕ) (ids hs : List ℕ) :
    (δ : ZMod q) + (PrimeOrderGroupFamily.dotProductNat q ids hs : ZMod q) =
      bbgIdSum (δ : ZMod q) (fun i : Fin hs.length => (hs[i] : ZMod q)) (ids.map Nat.cast) := by
  rw [PrimeOrderGroupFamily.dotProductNat_cast, bbgIdSum_eq_sum_padID]
  congr 1
  induction ids generalizing hs with
  | nil => simp [bbgPadID]
  | cons a as ih =>
    cases hs with
    | nil => simp
    | cons b bs =>
      rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ih]
      simp only [List.length_cons, Fin.sum_univ_succ, bbgPadID, List.map_cons, Fin.getElem_fin,
        Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ,
        List.getElem_cons_zero, List.getElem_cons_succ]

end WordHelpers

/-! ### Word-level BBG '05 HIBE scheme, correctness, and efficiency -/

section WordScheme

variable (P : PairingGroupFamily)

/-- Word-level BBG '05 master public key over `P`. -/
@[ext] structure BBGWordMPK where
  /-- Public pairing-group descriptor `d`. -/
  desc : P.G₀.Desc
  /-- Encoded `α • g₁ ∈ G₁`. -/
  u₁ : List Bool
  /-- Encoded `β • g₀ ∈ G₀`. -/
  g₂ : List Bool
  /-- Encoded `δ • g₀ ∈ G₀`. -/
  h₀Zero : List Bool
  /-- Encoded list `[h_0 • g₀, …, h_{ℓ-1} • g₀]` in `G₀`. -/
  hsZero : List (List Bool)
  /-- Encoded `δ • g₁ ∈ G₁`. -/
  h₀One : List Bool
  /-- Encoded list `[h_0 • g₁, …, h_{ℓ-1} • g₁]` in `G₁`. -/
  hsOne : List (List Bool)

/-- Structured bit-string encoding of `BBGWordMPK P`. -/
enc_structure encBBGWordMPK (P : PairingGroupFamily) : BBGWordMPK P where
  desc : P.G₀.encDesc,
  u₁ : encBits,
  g₂ : encBits,
  h₀Zero : encBits,
  hsZero : (encList encBits),
  h₀One : encBits,
  hsOne : (encList encBits)

/-- Word-level BBG '05 master secret key storing `d` and binary exponents `(α, β, δ, h)`. -/
@[ext] structure BBGWordMSK where
  /-- Public pairing-group descriptor `d`. -/
  desc : P.G₀.Desc
  /-- Master exponent `α`. -/
  αNat : ℕ
  /-- Master exponent `β`. -/
  βNat : ℕ
  /-- Base hash exponent `δ`. -/
  δNat : ℕ
  /-- Per-level hash exponents `[h_0, …, h_{ℓ-1}]`. -/
  hNats : List ℕ

/-- Structured bit-string encoding of `BBGWordMSK P`. -/
enc_structure encBBGWordMSK (P : PairingGroupFamily) : BBGWordMSK P where
  desc : P.G₀.encDesc,
  αNat : encNat,
  βNat : encNat,
  δNat : encNat,
  hNats : (encList encNat)

/-- Word-level BBG '05 secret key `(a₀, a₁, bs)` as encoded `G₀` words. -/
@[ext] structure BBGWordSK where
  /-- Primary decryption component `(α * β + r * bbgIdSum δ h ID) • g₀`. -/
  a₀ : List Bool
  /-- Randomness component `r • g₀`. -/
  a₁ : List Bool
  /-- Delegation tail components `(r * h (k + j)) • g₀`. -/
  bs : List (List Bool)

/-- Structured bit-string encoding of `BBGWordSK`. -/
enc_structure encBBGWordSK : BBGWordSK where
  a₀ : encBits,
  a₁ : encBits,
  bs : (encList encBits)

/-- Word-level BBG '05 constant-size (3-element) ciphertext `(c₀, c₁, c₂)`. -/
@[ext] structure BBGWordCT where
  /-- Ephemeral base component `s • g₁ ∈ G₁`. -/
  c₀ : List Bool
  /-- Identity-hash component `s • bbgHash₁ mpk ID ∈ G₁`. -/
  c₁ : List Bool
  /-- Masked message component `s • e(mpk.g₂, mpk.u₁) + m ∈ G_T`. -/
  c₂ : List Bool

/-- Structured bit-string encoding of `BBGWordCT`. -/
enc_structure encBBGWordCT : BBGWordCT where
  c₀ : encBits,
  c₁ : encBits,
  c₂ : encBits

/-- Derive the word-level BBG '05 master public key from `(d, α, β, δ, hs)`. -/
@[expose] def bbgWordMPKOf (d : P.G₀.Desc) (α β δ : ℕ) (hs : List ℕ) : BBGWordMPK P where
  desc := d
  u₁ := P.G₁.toFamily.smul (d, α, P.G₁.encode d (P.G₁.generator d))
  g₂ := P.G₀.smul (d, β, P.G₀.encode d (P.G₀.generator d))
  h₀Zero := P.G₀.smul (d, δ, P.G₀.encode d (P.G₀.generator d))
  hsZero := hs.map fun h => P.G₀.smul (d, h, P.G₀.encode d (P.G₀.generator d))
  h₀One := P.G₁.toFamily.smul (d, δ, P.G₁.encode d (P.G₁.generator d))
  hsOne := hs.map fun h => P.G₁.toFamily.smul (d, h, P.G₁.encode d (P.G₁.generator d))

/-- Word-level BBG '05 setup: draw `d ← gen n`, exponents `α, β, δ` and `depth n` hash exponents
via `sampleExp n d`. -/
@[expose] noncomputable def bbgWordSetup (depth : ℕ → ℕ) (gen : ℕ → ProbComp P.G₀.Desc)
    (n : ℕ) : ProbComp (BBGWordMPK P × BBGWordMSK P) := do
  let d ← gen n
  let α ← P.G₀.sampleExp n d
  let β ← P.G₀.sampleExp n d
  let δ ← P.G₀.sampleExp n d
  let hs ← OracleComp.replicate (depth n) (P.G₀.sampleExp n d)
  return (bbgWordMPKOf P d α β δ hs, ⟨d, α, β, δ, hs⟩)

/-- Deterministic word-level BBG '05 secret key for `ids` with randomness `r`. -/
@[expose] def bbgWordSecretKey (msk : BBGWordMSK P) (ids : List ℕ) (r : ℕ) : BBGWordSK :=
  let d := msk.desc
  let q := P.G₀.order d
  let g₀ := P.G₀.encode d (P.G₀.generator d)
  let idSum := (msk.δNat + PrimeOrderGroupFamily.dotProductNat q ids msk.hNats) % q
  { a₀ := P.G₀.smul (d, (msk.αNat * msk.βNat + r * idSum) % q, g₀)
    a₁ := P.G₀.smul (d, r, g₀)
    bs := (List.range (msk.hNats.length - ids.length)).map fun j =>
      P.G₀.smul (d, (r * msk.hNats.getD (ids.length + j) 0) % q, g₀) }

/-- Deterministic word-level BBG '05 delegation from `ids` to `ids ++ [idNext]` with
rerandomization `t`, using only `mpk` and `sk`. Enforces depth bounds
(`ids.length < mpk.hsZero.length`), the exact tail-length invariant
`sk.bs.length = mpk.hsZero.length - ids.length` (implying `sk.bs ≠ []`), and canonical nonzero
identity components in `{1, ..., q - 1}` for both `ids` and `idNext`, returning `none`
otherwise. -/
@[expose] noncomputable def bbgWordDelegateDet (mpk : BBGWordMPK P) (ids : List ℕ) (sk : BBGWordSK)
    (idNext t : ℕ) : Option BBGWordSK :=
  let d := mpk.desc
  let q := P.G₀.order d
  if decide (ids.length < mpk.hsZero.length) &&
      (sk.bs.length == mpk.hsZero.length - ids.length) &&
      ids.all (fun x => decide (0 < x ∧ x < q)) &&
      decide (0 < idNext ∧ idNext < q) then
    let zero₀ := P.G₀.encode d 0
    let hash₀ := P.G₀.cappedAddFold (P.G₀.elemLenBound d) d mpk.h₀Zero
      ((List.range ids.length).map fun i =>
        P.G₀.smul (d, ids.getD i 0, mpk.hsZero.getD i zero₀))
    let hNext := mpk.hsZero.getD ids.length zero₀
    some
      { a₀ := P.G₀.add (d,
          P.G₀.add (d, sk.a₀, P.G₀.smul (d, idNext, sk.bs.getD 0 zero₀)),
          P.G₀.smul (d, t, P.G₀.add (d, hash₀, P.G₀.smul (d, idNext, hNext))))
        a₁ := P.G₀.add (d, sk.a₁, P.G₀.smul (d, t, P.G₀.encode d (P.G₀.generator d)))
        bs := (List.range (mpk.hsZero.length - (ids.length + 1))).map fun j =>
          P.G₀.add (d, sk.bs.tail.getD j zero₀,
            P.G₀.smul (d, t, mpk.hsZero.getD (ids.length + 1 + j) zero₀)) }
  else none

/-- `bbgWordDelegateDet` rejects over-depth identities, malformed delegation tails
(`sk.bs.length ≠ mpk.hsZero.length - ids.length`, in particular `sk.bs = []`), and non-canonical
or zero components in `ids` or `idNext`. -/
theorem bbgWordDelegateDet_eq_none_of_invalid (mpk : BBGWordMPK P) (ids : List ℕ) (sk : BBGWordSK)
    (idNext t : ℕ)
    (hbad : mpk.hsZero.length ≤ ids.length ∨
      sk.bs.length ≠ mpk.hsZero.length - ids.length ∨
      (∃ x ∈ ids, x = 0 ∨ P.G₀.order mpk.desc ≤ x) ∨
      idNext = 0 ∨ P.G₀.order mpk.desc ≤ idNext) :
    bbgWordDelegateDet P mpk ids sk idNext t = none := by
  dsimp only [bbgWordDelegateDet]
  split_ifs with h
  · exfalso
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at h
    rcases h with ⟨⟨⟨hlt, hlen⟩, hall⟩, hnext⟩
    rcases hbad with hge | hne | ⟨x, hx, hxbad⟩ | h0 | hq
    · omega
    · exact hne hlen
    · have := hall x hx
      omega
    · omega
    · omega
  · rfl

/-- Deterministic word-level BBG '05 constant-size encryption of `m` to `ids` with randomness `s`.
Enforces depth bounds (`ids.length ≤ mpk.hsOne.length`) and canonical nonzero identity components
in `{1, ..., q - 1}` (`bbgValidIDNat`), returning `none` on any invalid identity. -/
@[expose] noncomputable def bbgWordEncryptDet (mpk : BBGWordMPK P) (ids : List ℕ) (s : ℕ)
    (m : List Bool) : Option BBGWordCT :=
  let d := mpk.desc
  if bbgValidIDNat (P.G₀.order d) mpk.hsOne.length ids then
    let zero₁ := P.G₁.encode d 0
    let hash₁ := P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d mpk.h₀One
      ((List.range ids.length).map fun i =>
        P.G₁.toFamily.smul (d, ids.getD i 0, mpk.hsOne.getD i zero₁))
    some
      { c₀ := P.G₁.toFamily.smul (d, s, P.G₁.encode d (P.G₁.generator d))
        c₁ := P.G₁.toFamily.smul (d, s, hash₁)
        c₂ := P.GT.toFamily.add (d,
          P.GT.toFamily.smul (d, s, P.pairEncoded (d, mpk.g₂, mpk.u₁)), m) }
  else none

/-- `bbgWordEncryptDet` rejects over-depth identities (`mpk.hsOne.length < ids.length`) and
identities containing zero or non-canonical (`≥ q`) components. -/
theorem bbgWordEncryptDet_eq_none_of_invalid (mpk : BBGWordMPK P) (ids : List ℕ) (s : ℕ)
    (m : List Bool)
    (hbad : mpk.hsOne.length < ids.length ∨
      ∃ x ∈ ids, x = 0 ∨ P.G₀.order mpk.desc ≤ x) :
    bbgWordEncryptDet P mpk ids s m = none := by
  dsimp only [bbgWordEncryptDet]
  split_ifs with h
  · exfalso
    obtain ⟨hlen, hall⟩ := bbgValidIDNat_eq_true_iff.mp h
    rcases hbad with hgt | ⟨x, hx, hxbad⟩
    · omega
    · have := hall x hx
      omega
  · rfl

/-- Probabilistic word-level BBG '05 encryption drawing `s ← sampleExp n mpk.desc`, returning
`none` whenever `ids` fails depth or canonical nonzero-component validation. -/
@[expose] noncomputable def bbgWordEncrypt (n : ℕ) (mpk : BBGWordMPK P) (ids : List ℕ)
    (m : List Bool) : ProbComp (Option BBGWordCT) :=
  (fun s => bbgWordEncryptDet P mpk ids s m) <$> P.G₀.sampleExp n mpk.desc

/-- Word-level setup runs in uniform strict PPT whenever `gen` and `depth` do. -/
theorem isPPTOn_bbgWordSetup {depth : ℕ → ℕ} {gen : ℕ → ProbComp P.G₀.Desc}
    (hdepth : ComputableInPolyTime depth encUnary encUnary)
    (hgen : IsPPTOn encUnary P.G₀.encDesc gen) :
    IsPPTOn encUnary (encProd (encBBGWordMPK P) (encBBGWordMSK P))
      (bbgWordSetup P depth gen) := by
  have _ : ComputableInPolyTime
      (fun p : P.G₀.Desc × ℕ × ℕ × ℕ × List ℕ =>
        bbgWordMPKOf P p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (encProd P.G₀.encDesc (encProd encNat (encProd encNat (encProd encNat (encList encNat)))))
      (encBBGWordMPK P) := by
    realize_ppt [bbgWordMPKOf]
  realize_ppt [bbgWordSetup]

/-! #### Algebraic bridge between word-level and typed BBG '05 objects -/

/-- Lift a typed `BBGMPK P d ℓ` to a `BBGWordMPK P`. -/
@[expose] def bbgWordMPKOfTyped {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) : BBGWordMPK P where
  desc := d
  u₁ := P.G₁.encode d mpk.u₁
  g₂ := P.G₀.encode d mpk.g₂
  h₀Zero := P.G₀.encode d mpk.h₀Zero
  hsZero := List.ofFn fun i : Fin ℓ => P.G₀.encode d (mpk.hsZero i)
  h₀One := P.G₁.encode d mpk.h₀One
  hsOne := List.ofFn fun i : Fin ℓ => P.G₁.encode d (mpk.hsOne i)

/-- Lift a typed `BBGSK P d` to a `BBGWordSK`. -/
@[expose] def bbgWordSKOfTyped {d : P.G₀.Desc} (sk : BBGSK P d) : BBGWordSK where
  a₀ := P.G₀.encode d sk.a₀
  a₁ := P.G₀.encode d sk.a₁
  bs := sk.bs.map (P.G₀.encode d)

/-- Lift a typed `BBGCT P d` to a `BBGWordCT`. -/
private def bbgWordCTOfTyped {d : P.G₀.Desc} (ct : BBGCT P d) : BBGWordCT where
  c₀ := P.G₁.encode d ct.c₀
  c₁ := P.G₁.encode d ct.c₁
  c₂ := P.GT.encode d ct.c₂

/-- Cast a `BBGWordMSK` into a typed `BBGMSK P d msk.hNats.length`. -/
@[expose] def bbgTypedMSKOf (msk : BBGWordMSK P) : BBGMSK P msk.desc msk.hNats.length where
  α := (msk.αNat : ZMod (P.G₀.order msk.desc))
  β := (msk.βNat : ZMod (P.G₀.order msk.desc))
  δ := (msk.δNat : ZMod (P.G₀.order msk.desc))
  h i := (msk.hNats[i] : ZMod (P.G₀.order msk.desc))

/-- `bbgWordMPKOf` matches `bbgWordMPKOfTyped (bbgMPKOf (bbgTypedMSKOf …))`. -/
theorem bbgWordMPKOf_eq (d : P.G₀.Desc) (α β δ : ℕ) (hs : List ℕ) :
    bbgWordMPKOf P d α β δ hs =
      bbgWordMPKOfTyped P (bbgMPKOf P (bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩)) := by
  refine BBGWordMPK.ext rfl ?_ ?_ ?_ ?_ ?_ ?_
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordMPKOf, bbgWordMPKOfTyped]) fun i hi₁ _ => ?_
    simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₀.smul_encode]
  · simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordMPKOf, bbgWordMPKOfTyped]) fun i hi₁ _ => ?_
    simp [bbgWordMPKOf, bbgWordMPKOfTyped, bbgMPKOf, bbgTypedMSKOf, P.G₁.smul_encode]

/-- `bbgWordSecretKey` matches `bbgWordSKOfTyped (bbgSecretKey …)`. -/
theorem bbgWordSecretKey_eq (msk : BBGWordMSK P) (ids : List ℕ) (r : ℕ) :
    bbgWordSecretKey P msk ids r =
      bbgWordSKOfTyped P (bbgSecretKey P (bbgTypedMSKOf P msk)
        (ids.map Nat.cast) (r : ZMod (P.G₀.order msk.desc))) := by
  refine BBGWordSK.ext ?_ ?_ ?_
  · simp only [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey, P.G₀.smul_encode,
      ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, bbgTypedMSKOf,
      natCast_add_dotProductNat_eq_bbgIdSum]
  · simp only [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey, P.G₀.smul_encode]
  · refine List.ext_getElem (by simp [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey])
      fun i hi₁ _ => ?_
    simp only [bbgWordSecretKey, List.length_map, List.length_range] at hi₁
    have hk : ids.length + i < msk.hNats.length := by omega
    simp only [bbgWordSecretKey, bbgWordSKOfTyped, bbgSecretKey, bbgTypedMSKOf, List.getElem_map,
      List.getElem_range, List.length_map, hk, ↓reduceDIte, P.G₀.smul_encode, ZMod.natCast_mod,
      Nat.cast_mul, List.getD_eq_getElem?_getD, getElem?_pos, Option.getD_some]
    rfl

private theorem cappedAddFold_hash_ofFamily (F : PrimeOrderGroupFamily) {d : F.Desc} {ℓ : ℕ}
    (h₀ : F.Carrier d) (hs : Fin ℓ → F.Carrier d) (ids : List ℕ) :
    F.cappedAddFold (F.elemLenBound d) d (F.encode d h₀)
        ((List.range ids.length).map fun i =>
          F.smul (d, ids.getD i 0,
            (List.ofFn fun j => F.encode d (hs j)).getD i (F.encode d 0))) =
      F.encode d (h₀ + ∑ i : Fin (ids.map (Nat.cast : ℕ → ZMod (F.order d))).length,
        (ids.map (Nat.cast : ℕ → ZMod (F.order d)))[i.val] •
          if hi : i.val < ℓ then hs ⟨i.val, hi⟩ else 0) := by
  have hmap : ((List.range ids.length).map fun i =>
        F.smul (d, ids.getD i 0,
          (List.ofFn fun j => F.encode d (hs j)).getD i (F.encode d 0))) =
      ((List.range ids.length).map fun i =>
        (ids.getD i 0 : ZMod (F.order d)) •
          if hi : i < ℓ then hs ⟨i, hi⟩ else 0).map (F.encode d) := by
    rw [List.map_map]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD]
    split_ifs with h <;> simp [h, F.smul_encode]
  rw [hmap, F.cappedAddFold_eq_encode _ d (F.length_encode_le_elemLenBound d),
    List.map_range_eq_ofFn, List.sum_ofFn]
  congr 2
  refine Finset.sum_bij (fun (i : Fin ids.length) _ => (⟨i.val, by simp⟩ : Fin (ids.map _).length))
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := (ids.map _).length)) h))
    (fun j _ => ⟨⟨j.val, by simpa using j.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    fun i _ => by simp [List.getD_eq_getElem?_getD, i.isLt]

/-- Word-level `G₀` identity hash matches `P.G₀.encode d (bbgHash₀ …)`. -/
theorem cappedAddFold_hash₀ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ) :
    P.G₀.cappedAddFold (P.G₀.elemLenBound d) d (bbgWordMPKOfTyped P mpk).h₀Zero
        ((List.range ids.length).map fun i =>
          P.G₀.smul (d, ids.getD i 0,
            (bbgWordMPKOfTyped P mpk).hsZero.getD i (P.G₀.encode d 0))) =
      P.G₀.encode d (bbgHash₀ P mpk (ids.map Nat.cast)) :=
  cappedAddFold_hash_ofFamily P.G₀ mpk.h₀Zero mpk.hsZero ids

/-- Word-level `G₁` identity hash matches `P.G₁.encode d (bbgHash₁ …)`. -/
theorem cappedAddFold_hash₁ {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ) :
    P.G₁.toFamily.cappedAddFold (P.G₁.toFamily.elemLenBound d) d (bbgWordMPKOfTyped P mpk).h₀One
        ((List.range ids.length).map fun i =>
          P.G₁.toFamily.smul (d, ids.getD i 0,
            (bbgWordMPKOfTyped P mpk).hsOne.getD i (P.G₁.encode d 0))) =
      P.G₁.encode d (bbgHash₁ P mpk (ids.map Nat.cast)) :=
  cappedAddFold_hash_ofFamily P.G₁.toFamily mpk.h₀One mpk.hsOne ids

private theorem bbgWordEncryptDet_eq {d : P.G₀.Desc} {ℓ : ℕ} (mpk : BBGMPK P d ℓ) (ids : List ℕ)
    (hids : bbgValidIDNat (P.G₀.order d) ℓ ids = true) (s : ℕ) (m : P.GT.Carrier d) :
    bbgWordEncryptDet P (bbgWordMPKOfTyped P mpk) ids s (P.GT.encode d m) =
      some (bbgWordCTOfTyped P
        (bbgCiphertext P mpk (ids.map Nat.cast) (s : ZMod (P.G₀.order d)) m)) := by
  have hlen : (bbgWordMPKOfTyped P mpk).hsOne.length = ℓ := by
    simp [bbgWordMPKOfTyped]
  dsimp only [bbgWordEncryptDet]
  simp only [show (bbgWordMPKOfTyped P mpk).desc = d from rfl, hlen, hids, ↓reduceIte]
  congr 1
  refine BBGWordCT.ext ?_ ?_ ?_
  · simp [bbgWordMPKOfTyped, bbgWordCTOfTyped, bbgCiphertext, P.G₁.smul_encode]
  · dsimp only [bbgWordCTOfTyped, bbgCiphertext]
    rw [show (bbgWordMPKOfTyped P mpk).desc = d from rfl, cappedAddFold_hash₁]
    exact P.G₁.smul_encode d s _
  · simp [bbgWordMPKOfTyped, bbgWordCTOfTyped, bbgCiphertext,
      P.pairEncoded_encode, P.GT.smul_encode, P.GT.add_encode]

/-- **Word-level BBG '05 delegation compatibility**: delegating a word-level key for a canonical
valid identity `ids` (with `ids.length < hs.length`) to `ids ++ [idNext]` (with
`0 < idNext < q`) using rerandomization `t` produces `some` of the exact word-level secret key
with randomness `r + t`. -/
theorem bbgWordDelegateDet_eq (d : P.G₀.Desc) (α β δ : ℕ) (hs ids : List ℕ)
    (hids : ids.length < hs.length)
    (hids_range : ∀ x ∈ ids, 0 < x ∧ x < P.G₀.order d)
    (r idNext t : ℕ) (hnext : 0 < idNext ∧ idNext < P.G₀.order d) :
    bbgWordDelegateDet P (bbgWordMPKOf P d α β δ hs) ids
        (bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ ids r) idNext t =
      some (bbgWordSecretKey P ⟨d, α, β, δ, hs⟩ (ids ++ [idNext]) (r + t)) := by
  let mskZ := bbgTypedMSKOf P ⟨d, α, β, δ, hs⟩
  let mpkZ := bbgMPKOf P mskZ
  let skZ := bbgSecretKey P mskZ (ids.map Nat.cast) (r : ZMod (P.G₀.order d))
  rw [bbgWordMPKOf_eq, bbgWordSecretKey_eq, bbgWordSecretKey_eq]
  have hlen_bs : skZ.bs.length = hs.length - ids.length := by simp [skZ, bbgSecretKey]
  have hcond : (decide (ids.length < (bbgWordMPKOfTyped P mpkZ).hsZero.length) &&
      ((bbgWordSKOfTyped P skZ).bs.length ==
        (bbgWordMPKOfTyped P mpkZ).hsZero.length - ids.length) &&
      ids.all (fun x => decide (0 < x ∧ x < P.G₀.order (bbgWordMPKOfTyped P mpkZ).desc)) &&
      decide (0 < idNext ∧ idNext < P.G₀.order (bbgWordMPKOfTyped P mpkZ).desc)) = true := by
    simp only [bbgWordMPKOfTyped, bbgWordSKOfTyped, List.length_ofFn, List.length_map, hlen_bs,
      beq_self_eq_true, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    exact ⟨⟨hids, fun x hx => decide_eq_true (hids_range x hx)⟩, decide_eq_true hnext⟩
  have hhead : (bbgWordSKOfTyped P skZ).bs.getD 0 (P.G₀.encode d 0) =
      P.G₀.encode d (skZ.bs.headD 0) := by
    cases h : skZ.bs <;> simp [bbgWordSKOfTyped, h]
  have hdel : bbgWordDelegateDet P (bbgWordMPKOfTyped P mpkZ) ids (bbgWordSKOfTyped P skZ)
      idNext t = some (bbgWordSKOfTyped P (bbgDelegateDet P mpkZ (ids.map Nat.cast) skZ
        (idNext : ZMod (P.G₀.order d)) (t : ZMod (P.G₀.order d)))) := by
    dsimp only [bbgWordDelegateDet]
    simp only [hcond, ↓reduceIte]
    congr 1
    refine BBGWordSK.ext ?_ ?_ ?_
    · dsimp only [bbgDelegateDet]
      rw [show (bbgWordMPKOfTyped P mpkZ).desc = d from rfl, cappedAddFold_hash₀, hhead]
      simp only [bbgWordSKOfTyped, bbgWordMPKOfTyped,
        List.getD_eq_getElem?_getD, List.length_ofFn, List.length_map, hids, ↓reduceDIte,
        getElem?_pos, List.getElem_ofFn, Option.getD_some, P.G₀.smul_encode, P.G₀.add_encode]
    · simp only [bbgWordSKOfTyped, bbgWordMPKOfTyped, bbgDelegateDet,
        P.G₀.smul_encode, P.G₀.add_encode]
    · have hlen_tail : skZ.bs.tail.length = hs.length - (ids.length + 1) := by
        rw [List.length_tail, hlen_bs]
        omega
      refine List.ext_getElem (by simp [bbgWordSKOfTyped, bbgDelegateDet,
          bbgWordMPKOfTyped, hlen_tail]) fun j hj₁ _ => ?_
      simp only [bbgWordMPKOfTyped, List.length_map, List.length_range, List.length_ofFn] at hj₁
      have hkj : ids.length + 1 + j < hs.length := by omega
      have hjt : j < skZ.bs.tail.length := by omega
      simp only [bbgWordSKOfTyped, bbgDelegateDet, bbgWordMPKOfTyped,
        List.getElem_map, List.getElem_range, List.getElem_zipWith, ← List.map_tail,
        List.length_map, List.getD_eq_getElem?_getD, List.length_ofFn,
        hkj, ↓reduceDIte, hjt, getElem?_pos, List.getElem_ofFn, Option.getD_some,
        P.G₀.smul_encode, P.G₀.add_encode]
  rw [hdel, bbg_delegateDet_eq_secretKey P mskZ (ids.map Nat.cast) (by simpa using hids)]
  simp only [List.map_append, List.map_cons, List.map_nil, Nat.cast_add]
  rfl

end WordScheme

section WordDecrypt

variable (P : BiDecodablePairingGroupFamily)

/-- Deterministic word-level BBG '05 2-pairing decryption over a `BiDecodablePairingGroupFamily`.
Validates canonical `G₀` subgroup membership (`P.isElem₀`) on `(sk.a₀, sk.a₁)` and canonical `G₁`
subgroup membership (`P.isElem₁`) on `(ct.c₀, ct.c₁)`, returning `none` if any check fails. -/
@[expose] def bbgWordDecrypt (d : P.G₀.Desc) (sk : BBGWordSK) (ct : BBGWordCT) :
    Option (List Bool) :=
  if P.isElem₀ (d, sk.a₀) && P.isElem₀ (d, sk.a₁) &&
      P.isElem₁ (d, ct.c₀) && P.isElem₁ (d, ct.c₁) then
    some (P.GT.toFamily.wordSub d ct.c₂
      (P.GT.toFamily.wordSub d (P.pairEncoded (d, sk.a₀, ct.c₀))
        (P.pairEncoded (d, sk.a₁, ct.c₁))))
  else none

/-- Word-level decryption runs in deterministic polynomial time. -/
theorem computableInPolyTime_bbgWordDecrypt :
    ComputableInPolyTime (fun p : P.G₀.Desc × BBGWordSK × BBGWordCT =>
      bbgWordDecrypt P p.1 p.2.1 p.2.2)
      (encProd P.G₀.encDesc (encProd encBBGWordSK encBBGWordCT)) (encSilentOption encBits) := by
  realize_ppt [bbgWordDecrypt]

/-- `bbgWordDecrypt` returns `none` whenever any key component fails canonical `G₀` subgroup
membership (`P.isElem₀`) or any ciphertext component fails canonical `G₁` subgroup membership
(`P.isElem₁`). -/
theorem bbgWordDecrypt_eq_none_of_invalid (d : P.G₀.Desc) (sk : BBGWordSK) (ct : BBGWordCT)
    (hbad : P.isElem₀ (d, sk.a₀) = false ∨ P.isElem₀ (d, sk.a₁) = false ∨
      P.isElem₁ (d, ct.c₀) = false ∨ P.isElem₁ (d, ct.c₁) = false) :
    bbgWordDecrypt P d sk ct = none := by
  rcases hbad with h | h | h | h <;> simp [bbgWordDecrypt, h]

private theorem bbgWordDecrypt_eq {d : P.G₀.Desc} (sk : BBGSK P.toPairingGroupFamily d)
    (ct : BBGCT P.toPairingGroupFamily d) :
    bbgWordDecrypt P d (bbgWordSKOfTyped P.toPairingGroupFamily sk)
        (bbgWordCTOfTyped P.toPairingGroupFamily ct) =
      some (P.GT.encode d (bbgDecrypt P.toPairingGroupFamily sk ct)) := by
  have ha0 : P.isElem₀ (d, P.G₀.encode d sk.a₀) = true := P.toDecodableG₀.isElem_encode d sk.a₀
  have ha1 : P.isElem₀ (d, P.G₀.encode d sk.a₁) = true := P.toDecodableG₀.isElem_encode d sk.a₁
  have hc0 : P.isElem₁ (d, P.G₁.encode d ct.c₀) = true := P.G₁Dec.isElem_encode d ct.c₀
  have hc1 : P.isElem₁ (d, P.G₁.encode d ct.c₁) = true := P.G₁Dec.isElem_encode d ct.c₁
  simp only [bbgWordDecrypt, bbgWordSKOfTyped, bbgWordCTOfTyped, ha0, ha1, hc0, hc1,
    Bool.and_self, ↓reduceIte, P.pairEncoded_encode, bbgDecrypt]
  congr 1
  change P.GT.toFamily.wordSub d (P.GT.toFamily.encode d ct.c₂)
    (P.GT.toFamily.wordSub d (P.GT.toFamily.encode d (P.pair d sk.a₀ ct.c₀))
      (P.GT.toFamily.encode d (P.pair d sk.a₁ ct.c₁))) = _
  rw [P.GT.toFamily.wordSub_encode, P.GT.toFamily.wordSub_encode]

/-- **Word-level BBG '05 decryption correctness**: for any master key pair derived from
`(d, α, β, δ, hs)` over a `BiDecodablePairingGroupFamily`, any canonical valid identity `ids`
(`bbgValidIDNat (P.G₀.order d) hs.length ids = true`), exponents `r, s`, and target-group message
`m`, encryption produces a ciphertext whose word-level decryption recovers
`some (P.GT.encode d m)`. -/
theorem bbgWordDecrypt_encryptDet (d : P.G₀.Desc) (α β δ : ℕ) (hs ids : List ℕ)
    (hids : bbgValidIDNat (P.G₀.order d) hs.length ids = true) (r s : ℕ) (m : P.GT.Carrier d) :
    (bbgWordEncryptDet P.toPairingGroupFamily
        (bbgWordMPKOf P.toPairingGroupFamily d α β δ hs) ids s (P.GT.encode d m)).bind
      (bbgWordDecrypt P d
        (bbgWordSecretKey P.toPairingGroupFamily ⟨d, α, β, δ, hs⟩ ids r)) =
      some (P.GT.encode d m) := by
  rw [bbgWordSecretKey_eq, bbgWordMPKOf_eq,
    bbgWordEncryptDet_eq P.toPairingGroupFamily _ _ hids, Option.bind_some,
    bbgWordDecrypt_eq, bbgDecrypt_ciphertext]

end WordDecrypt

end Cslib.Crypto.BBGHIBE
