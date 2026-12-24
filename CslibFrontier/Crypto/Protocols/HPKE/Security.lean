/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.ByteString.Bits
public import CslibFrontier.Crypto.Protocols.HPKE.AuthSecurity
public import CslibFrontier.Crypto.Protocols.HPKE.Spec
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunLog
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# RFC 9180 HPKE Word-Level Instantiation and Concrete Single-Shot Non-Vacuity Witnesses

This module re-exports `Spec`, `BaseSecurity` (`hpkeBase_indCca2_adv_le`), and `AuthSecurity`
(`hpkeAuth_indCca2_adv_le`, `hpkeAuth_senderAuth_adv_le`), connecting the byte-level IRTF RFC 9180
(`Spec.lean`, Sections 4, 4.1, 5.1, 5.2, 6.1, and 7.1.4) primitives to the **intermediate concrete
single-shot reduction layer** over bit words:

1. **Prime-order scalar codec and shared byte/bit codecs:** reuses `Cslib.Crypto.bytesToBitsBE`,
   `Cslib.Crypto.bytesToBitsBE_injective`, `Cslib.Crypto.bitsToBytesBE?`, and
   `Cslib.Crypto.bitsToBytesISO` (`CslibFrontier.Crypto.Primitives.ByteString.Bits`), adding the
   fixed-width `(ZMod q)ˣ` scalar codec `encScalarZMod`/`decScalarZMod`.
2. **RFC 9180 `DHKEMParams` and `HPKESuiteParams` word-level instantiation:** bridges byte-level
   `DHKEMParams` and `HPKESuiteParams` from `Spec.lean` to word-level `KEM`, `AuthKEM`,
   key-schedule, and AEAD components, proving exact Base and Auth correctness
   (`dhkemToWordKEM_correct`, `dhkemToWordAuthKEM_correct`), exact decapsulation and key-schedule
   length bounds (`dhkemToWordKEM_decaps_length`, `dhkemToWordAuthKEM_decaps_length`,
   `toWordKeySchedule_length_le`), and the prime-order encapsulation-guessing bound `γ = (q - 1)⁻¹`
   (`dhkemToWordKEM_encGuess_le`, `dhkemToWordAuthKEM_encGuess_le`).
3. **Concrete finite non-vacuity witnesses (`private example`s):** `ZMod 7` instantiations with
   distinct byte-aligned plaintexts discharging every hypothesis of `hpkeBase_indCca2_adv_le` and
   `hpkeAuth_indCca2_adv_le` in the non-trivial regime `2 * q₁ * γ = 1/3 < 1`,
   `hpkeAuth_senderAuth_adv_le`, and `isOraclePPTOn_hpkeBaseKemRed` on a concrete 1-query adversary.

## Scope and open follow-ups

The `HPKESuiteParams.toWordKeySchedule` bridge encodes arbitrary bit-string `infoBits` injectively
into bytes via ISO/IEC 7816-4 (`10*`) padding (`Cslib.Crypto.bitsToBytesISO`), which appends a
`10*` sentinel byte even to byte-aligned inputs; thus `Spec.lean`'s raw-byte `openBase`/`openAuth`
and the word-level games over `toWordKeySchedule` differ on `info` encoding and do not yet have an
end-to-end byte-level equivalence theorem. That byte-level bridge, multi-message/adaptive security,
PSK/AuthPSK modes, asymptotic `Negligible` security theorems from `assumptions.md`, and independent
primary-source verification against RFC 9180 / Alwen et al. (EUROCRYPT 2021) with
`CslibFrontierResults/` registration are tracked in `#18314`.

## Main definitions

* `Cslib.Crypto.Protocols.HPKE.encScalarZMod`, `Cslib.Crypto.Protocols.HPKE.decScalarZMod`:
  fixed-width prime-order scalar codec over `(ZMod q)ˣ`.
* `Cslib.Crypto.Protocols.HPKE.DHKEMParams.toWordKEM`,
  `Cslib.Crypto.Protocols.HPKE.DHKEMParams.toWordAuthKEM`,
  `Cslib.Crypto.Protocols.HPKE.HPKESuiteParams.toWordKeySchedule`,
  `Cslib.Crypto.Protocols.HPKE.HPKESuiteParams.toWordAEAD`: RFC 9180 byte-to-word bridges.

## Main results

* `Cslib.Crypto.Protocols.HPKE.decScalarZMod_encScalarZMod`: scalar codec round trip.
* `Cslib.Crypto.Protocols.HPKE.dhkemToWordKEM_correct`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordAuthKEM_correct`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordKEM_decaps_length`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordAuthKEM_decaps_length`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordKEM_encGuess_le`,
  `Cslib.Crypto.Protocols.HPKE.dhkemToWordAuthKEM_encGuess_le`,
  `Cslib.Crypto.Protocols.HPKE.toWordKeySchedule_length_le`: RFC 9180 instantiation lemmas.

## References

* [R. Barnes, K. Bhargavan, B. Lipp, and C. Wood,
  *Hybrid Public Key Encryption*][BarnesBhargavanLippWood2022], IRTF RFC 9180, February 2022,
  Sections 4, 4.1, 5.1 (5.1.1, 5.1.3), 5.2, 6.1, and 7.1.4.
* J. Alwen, B. Blanchet, E. Hauck, E. Kiltz, B. Lipp, and D. Riepel, *Analysing the HPKE
  Standard*, EUROCRYPT 2021, Sections 3–6 (locator not verified).
-/

public section

namespace Cslib.Crypto.Protocols.HPKE

open Cslib Cslib.BitString Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Prime-order scalar codec -/

/-- Fixed-width big-endian binary encoding of a prime-order scalar `sk : (ZMod q)ˣ` using
`Cslib.BitString.binaryWord`. -/
@[expose] noncomputable def encScalarZMod (q : ℕ) [Fact q.Prime] (sk : (ZMod q)ˣ) : List Bool :=
  binaryWord (Nat.clog 2 (q + 1)) sk.val.val

/-- Strict fixed-width decoder for prime-order scalars `(ZMod q)ˣ`, rejecting inputs whose bit
length differs from `Nat.clog 2 (q + 1)` or whose value is not in `{1, …, q - 1}`. -/
@[expose] noncomputable def decScalarZMod (q : ℕ) [Fact q.Prime] (bits : List Bool) :
    Option (ZMod q)ˣ :=
  if bits.length = Nat.clog 2 (q + 1) ∧ binaryValue bits < q then
    let x : ZMod q := (binaryValue bits : ZMod q)
    if h : x ≠ 0 then some (Units.mk0 x h) else none
  else none

/-- `decScalarZMod` left-inverts `encScalarZMod`. -/
@[simp] theorem decScalarZMod_encScalarZMod (q : ℕ) [Fact q.Prime] (sk : (ZMod q)ˣ) :
    decScalarZMod q (encScalarZMod q sk) = some sk := by
  have hq : 0 < q := (Fact.out : q.Prime).pos
  have : NeZero q := ⟨hq.ne'⟩
  have h1 : sk.val.val < q := ZMod.val_lt sk.val
  have hlt : sk.val.val < 2 ^ Nat.clog 2 (q + 1) := by
    have h2 : q + 1 ≤ 2 ^ Nat.clog 2 (q + 1) := Nat.le_pow_clog (by decide) (q + 1)
    omega
  have hne : (sk.val : ZMod q) ≠ 0 := sk.ne_zero
  simp only [decScalarZMod, encScalarZMod, length_binaryWord hlt, binaryValue_binaryWord, h1,
    and_self, ↓reduceIte, ZMod.natCast_zmod_val, dite_eq_left hne]
  exact congrArg some (Units.ext (α := ZMod q) rfl)

/-! ### 2. RFC 9180 `DHKEMParams` and `HPKESuiteParams` word-level instantiation -/

/-- Lift RFC 9180 `DHKEMParams` (Base mode) to a word-level `KEM`, strictly rejecting any
non-byte-aligned encapsulation or public key via `bitsToBytesBE?`. -/
@[expose] noncomputable def DHKEMParams.toWordKEM {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) : KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := do
    let sk ← ProbComp.uniform (ZMod q)ˣ
    return (bytesToBitsBE (p.pkOfSk sk), encScalarZMod q sk)
  encaps pkBits := do
    let skE ← ProbComp.uniform (ZMod q)ˣ
    match bitsToBytesBE? pkBits with
    | none => return ([], [])
    | some pkBytes =>
      match p.encap pkBytes skE with
      | some out => return (bytesToBitsBE out.enc, bytesToBitsBE out.sharedSecret)
      | none => return ([], [])
  decaps skBits encBits :=
    (decScalarZMod q skBits).bind fun skR =>
      (bitsToBytesBE? encBits).bind fun encBytes =>
        (p.decap encBytes skR).map bytesToBitsBE

/-- Lift RFC 9180 `DHKEMParams` (Auth mode) to a word-level `AuthKEM`, strictly rejecting any
non-byte-aligned encapsulation or public key via `bitsToBytesBE?`. -/
@[expose] noncomputable def DHKEMParams.toWordAuthKEM {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) : AuthKEM where
  keyGen := do
    let sk ← ProbComp.uniform (ZMod q)ˣ
    return (bytesToBitsBE (p.pkOfSk sk), encScalarZMod q sk)
  authEncap pkRBits skSBits := do
    let skE ← ProbComp.uniform (ZMod q)ˣ
    match bitsToBytesBE? pkRBits, decScalarZMod q skSBits with
    | some pkRBytes, some skS =>
      match p.authEncap pkRBytes skS skE with
      | some out => return (bytesToBitsBE out.enc, bytesToBitsBE out.sharedSecret)
      | none => return ([], [])
    | _, _ => return ([], [])
  authDecap encBits skRBits pkSBits :=
    (decScalarZMod q skRBits).bind fun skR =>
      (bitsToBytesBE? encBits).bind fun encBytes =>
        (bitsToBytesBE? pkSBits).bind fun pkSBytes =>
          (p.authDecap encBytes skR pkSBytes).map bytesToBitsBE

/-- Exact Base-mode correctness of `DHKEMParams.toWordKEM`, proved directly from
`dhkem_decap_encap` in `Spec.lean`. -/
theorem dhkemToWordKEM_correct {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) : p.toWordKEM.Correct := by
  intro keys hkeys out hout
  dsimp only [DHKEMParams.toWordKEM] at hkeys hout ⊢
  supp_cases hkeys with ⟨skR, rfl⟩
  supp_cases hout with ⟨skE, houtEq⟩
  obtain ⟨eOut, henc, hdec⟩ := dhkem_decap_encap p hg skR skE
  simp only [bitsToBytesBE?_bytesToBitsBE, henc] at houtEq
  supp_cases houtEq
  simp only [decScalarZMod_encScalarZMod, Option.bind_some, bitsToBytesBE?_bytesToBitsBE, hdec,
    Option.map_some]

/-- Exact Auth-mode correctness of `DHKEMParams.toWordAuthKEM`, proved directly from
`dhkem_authDecap_authEncap` in `Spec.lean`. -/
theorem dhkemToWordAuthKEM_correct {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) : p.toWordAuthKEM.Correct := by
  intro kr hkr ks hks out hout
  dsimp only [DHKEMParams.toWordAuthKEM] at hkr hks hout ⊢
  supp_cases hkr with ⟨skR, rfl⟩
  supp_cases hks with ⟨skS, rfl⟩
  supp_cases hout with ⟨skE, houtEq⟩
  obtain ⟨eOut, henc, hdec⟩ := dhkem_authDecap_authEncap p hg skR skS skE
  simp only [decScalarZMod_encScalarZMod, bitsToBytesBE?_bytesToBitsBE, henc] at houtEq
  supp_cases houtEq
  simp only [decScalarZMod_encScalarZMod, Option.bind_some, bitsToBytesBE?_bytesToBitsBE, hdec,
    Option.map_some]

/-- Exact decapsulation shared-secret bit length for `DHKEMParams.toWordKEM`. -/
theorem dhkemToWordKEM_decaps_length {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (sk c ss : List Bool) (h : p.toWordKEM.decaps sk c = some ss) :
    ss.length = 8 * p.nSecret := by
  simp only [DHKEMParams.toWordKEM, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨skR, _, encBytes, _, bs, hdec, rfl⟩ := h
  simp only [DHKEMParams.decap, Option.map_eq_some_iff] at hdec
  obtain ⟨_, _, hres⟩ := hdec
  rw [← hres, length_bytesToBitsBE, DHKEMParams.extractAndExpand_length]

/-- Exact decapsulation shared-secret bit length for `DHKEMParams.toWordAuthKEM`. -/
theorem dhkemToWordAuthKEM_decaps_length {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (enc skR pkS ss : List Bool)
    (h : p.toWordAuthKEM.authDecap enc skR pkS = some ss) :
    ss.length = 8 * p.nSecret := by
  simp only [DHKEMParams.toWordAuthKEM, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨sk, _, encBytes, _, pkSBytes, _, bs, hdec, rfl⟩ := h
  simp only [DHKEMParams.authDecap, Option.bind_eq_bind, Option.pure_def,
    Option.bind_eq_some_iff, Option.some.injEq] at hdec
  obtain ⟨_, _, _, _, hres⟩ := hdec
  rw [← hres, length_bytesToBitsBE, DHKEMParams.extractAndExpand_length]

private theorem pkOfSk_injective {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) :
    Function.Injective p.pkOfSk := by
  intro u v h
  have hser := congrArg p.decode h
  simp only [DHKEMParams.pkOfSk, p.decode_encode, Option.some.injEq] at hser
  exact Units.ext (smul_left_injective (ZMod q) hg hser)

private theorem uniform_pkOfSk_eq_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) (c : List Bool) :
    Pr[(fun skE : (ZMod q)ˣ => decide (bytesToBitsBE (p.pkOfSk skE) = c)) <$>
      ProbComp.uniform (ZMod q)ˣ] ≤ ((q - 1 : ℝ))⁻¹ := by
  have hinj : Function.Injective (fun skE : (ZMod q)ˣ => bytesToBitsBE (p.pkOfSk skE)) :=
    bytesToBitsBE_injective.comp (pkOfSk_injective p hg)
  have hle : ((PMF.uniformOfFintype (ZMod q)ˣ).bind fun skE =>
      PMF.pure (decide (bytesToBitsBE (p.pkOfSk skE) = c))) true ≤
      (Fintype.card (ZMod q)ˣ : ENNReal)⁻¹ :=
    Probability.PMF.uniformOfFintype_bind_pure_apply_true_le fun _ hx _ hy =>
      hinj ((of_decide_eq_true hx).trans (of_decide_eq_true hy).symm)
  ennreal_to_real at hle
  have hcard : (Fintype.card (ZMod q)ˣ : ℝ) = (q - 1 : ℝ) := by
    have hprime : q.Prime := Fact.out
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hprime, Nat.cast_sub hprime.one_le,
      Nat.cast_one]
  simpa only [ProbComp.eval_map, ProbComp.eval_uniform, PMF.map, Function.comp_def, hcard] using hle

/-- **Prime-order encapsulation-guessing bound for Base-mode `DHKEMParams.toWordKEM`**: when
`p.g ≠ 0` in a `ZMod q`-module with prime `q`, any fixed candidate encapsulation `c` matches a
fresh encapsulation with probability at most `(q - 1)⁻¹`. -/
theorem dhkemToWordKEM_encGuess_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) :
    ∀ keys ∈ (ProbComp.eval p.toWordKEM.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> p.toWordKEM.encaps keys.1] ≤ ((q - 1 : ℝ))⁻¹ := by
  intro keys hkeys c
  dsimp only [DHKEMParams.toWordKEM] at hkeys
  supp_cases hkeys with ⟨skR, rfl⟩
  have heq :
      ProbComp.eval ((fun out => decide (out.1 = c)) <$>
          p.toWordKEM.encaps (bytesToBitsBE (p.pkOfSk skR))) =
        ProbComp.eval ((fun skE : (ZMod q)ˣ => decide (bytesToBitsBE (p.pkOfSk skE) = c)) <$>
          ProbComp.uniform (ZMod q)ˣ) := by
    simp only [DHKEMParams.toWordKEM, bitsToBytesBE?_bytesToBitsBE, ProbComp.eval_map,
      ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun skE => ?_)
    obtain ⟨out, henc, _⟩ := dhkem_decap_encap p hg skR skE
    have hencOut : out.enc = p.pkOfSk skE := by
      simp only [DHKEMParams.encap, Option.map_eq_some_iff] at henc
      obtain ⟨_, _, hmk⟩ := henc
      exact congrArg DHKEMEncapOutput.enc hmk.symm
    simp only [henc, hencOut, ProbComp.eval_pure, PMF.pure_map]
    rfl
  change ((ProbComp.eval _) true).toReal ≤ _
  rw [heq]
  exact uniform_pkOfSk_eq_le p hg c

/-- **Prime-order encapsulation-guessing bound for Auth-mode `DHKEMParams.toWordAuthKEM`**: any
fixed candidate encapsulation `c` matches a fresh authenticated encapsulation with probability at
most `(q - 1)⁻¹`. -/
theorem dhkemToWordAuthKEM_encGuess_le {q : ℕ} [Fact q.Prime]
    {G : Type*} [AddCommGroup G] [Module (ZMod q) G] [DecidableEq G]
    (p : DHKEMParams q G) (hg : p.g ≠ 0) :
    ∀ kr ∈ (ProbComp.eval p.toWordAuthKEM.keyGen).support,
      ∀ ks ∈ (ProbComp.eval p.toWordAuthKEM.keyGen).support, ∀ c,
        Pr[(fun out => decide (out.1 = c)) <$> p.toWordAuthKEM.authEncap kr.1 ks.2] ≤
          ((q - 1 : ℝ))⁻¹ := by
  intro kr hkr ks hks c
  dsimp only [DHKEMParams.toWordAuthKEM] at hkr hks
  supp_cases hkr with ⟨skR, rfl⟩
  supp_cases hks with ⟨skS, rfl⟩
  have heq :
      ProbComp.eval ((fun out => decide (out.1 = c)) <$>
          p.toWordAuthKEM.authEncap (bytesToBitsBE (p.pkOfSk skR)) (encScalarZMod q skS)) =
        ProbComp.eval ((fun skE : (ZMod q)ˣ => decide (bytesToBitsBE (p.pkOfSk skE) = c)) <$>
          ProbComp.uniform (ZMod q)ˣ) := by
    simp only [DHKEMParams.toWordAuthKEM, bitsToBytesBE?_bytesToBitsBE,
      decScalarZMod_encScalarZMod, ProbComp.eval_map, ProbComp.eval_bind, PMF.map_bind]
    refine congrArg (PMF.bind _) (funext fun skE => ?_)
    obtain ⟨out, henc, _⟩ := dhkem_authDecap_authEncap p hg skR skS skE
    have hencOut : out.enc = p.pkOfSk skE := by
      simp only [DHKEMParams.authEncap, Option.bind_eq_bind, Option.pure_def,
        Option.bind_eq_some_iff, Option.some.injEq] at henc
      obtain ⟨_, _, _, _, hmk⟩ := henc
      exact congrArg DHKEMEncapOutput.enc hmk.symm
    simp only [henc, hencOut, ProbComp.eval_pure, PMF.pure_map]
    rfl
  change ((ProbComp.eval _) true).toReal ≤ _
  rw [heq]
  exact uniform_pkOfSk_eq_le p hg c

/-- Word-level key-schedule function induced by `HPKESuiteParams.keySchedule` (with empty PSK for
Base or Auth mode): decodes byte-aligned shared secrets via `bitsToBytesBE?` and encodes arbitrary
bit-string `infoBits` injectively via `Cslib.Crypto.bitsToBytesISO`, returning
`(bytesToBitsBE key, bytesToBitsBE baseNonce)`.

Note that `bitsToBytesISO` appends a `10*` sentinel byte even when `infoBits` is byte-aligned, so
this word-level schedule does not agree verbatim with `Spec.lean`'s raw-byte `openBase`/`openAuth`
on raw `info` bytes; bridging the two encodings is tracked in `#18314`. -/
@[expose] def HPKESuiteParams.toWordKeySchedule (suite : HPKESuiteParams) (mode : HPKEMode)
    (ssBits infoBits : List Bool) : List Bool × List Bool :=
  match bitsToBytesBE? ssBits with
  | none => ([], [])
  | some ssBytes =>
    match keySchedule suite mode ssBytes (bitsToBytesISO infoBits) [] [] with
    | some out => (bytesToBitsBE out.key, bytesToBitsBE out.baseNonce)
    | none => ([], [])

/-- Encoded `(key, baseNonce)` bit-length cap for `HPKESuiteParams.toWordKeySchedule`, proved
directly from `keySchedule_lengths` in `Spec.lean`. -/
theorem toWordKeySchedule_length_le (suite : HPKESuiteParams) (mode : HPKEMode)
    (ssBits infoBits : List Bool) :
    (encProd encBits encBits (suite.toWordKeySchedule mode ssBits infoBits)).length ≤
      16 * suite.nK + 1 + 8 * suite.nN := by
  unfold HPKESuiteParams.toWordKeySchedule
  cases bitsToBytesBE? ssBits with
  | none => enc_len
  | some ssBytes =>
    cases hks : keySchedule suite mode ssBytes (bitsToBytesISO infoBits) [] [] with
    | none =>
      simp only [hks]
      enc_len
    | some out =>
      obtain ⟨hk, hn, _⟩ := keySchedule_lengths hks
      have h1 : (bytesToBitsBE out.key).length = 8 * suite.nK := by simp [hk]
      have h2 : (bytesToBitsBE out.baseNonce).length = 8 * suite.nN := by simp [hn]
      simp only [hks]
      enc_len [h1, h2]

/-- Lift `HPKESuiteParams.aead` from byte strings to bit strings using strict exact-byte decoding
`bitsToBytesBE?`: `decrypt` rejects non-byte-aligned inputs with `none`, while `encrypt` falls back
to the empty bit string `[]` whenever any of `k`, `pt`, `aad`, or `n` is not byte-aligned
(callers of word-level games instantiating `toWordAEAD` must therefore guard plaintext and
associated-data admissibility and ensure `sampleKN` emits byte-aligned `(k, n)`). -/
@[expose] def HPKESuiteParams.toWordAEAD (suite : HPKESuiteParams) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt k pt aad n :=
    match bitsToBytesBE? k, bitsToBytesBE? pt, bitsToBytesBE? aad, bitsToBytesBE? n with
    | some kb, some ptb, some aadb, some nb => bytesToBitsBE (suite.aead.encrypt kb ptb aadb nb)
    | _, _, _, _ => []
  decrypt k ct aad n :=
    (bitsToBytesBE? k).bind fun kb =>
      (bitsToBytesBE? ct).bind fun ctb =>
        (bitsToBytesBE? aad).bind fun aadb =>
          (bitsToBytesBE? n).bind fun nb =>
            (suite.aead.decrypt kb ctb aadb nb).map bytesToBitsBE

/-! ### 3. Concrete finite non-vacuity witnesses (`ZMod 7` and strict oracle-PPT adversary) -/

private def toyKDF : KDF.ByteKDF where
  digestLen := 2
  extract salt ikm :=
    let s := salt.foldl (fun a b => (a + b.val) % 256) 0
    let k := ikm.foldl (fun a b => (a + 3 * b.val) % 256) 1
    [⟨s % 256, Nat.mod_lt _ (by decide)⟩, ⟨k % 256, Nat.mod_lt _ (by decide)⟩]
  extract_length _ _ := rfl
  expand prk info L :=
    if L ≤ 255 * 2 then
      some ((List.range L).map fun i =>
        ⟨(prk.length + info.length + i) % 256, Nat.mod_lt _ (by decide)⟩)
    else none
  expand_length _ _ L := by split_ifs <;> simp

private def toyDHKEM : DHKEMParams 7 (ZMod 7) where
  kemId := 1
  kemId_lt := by decide
  kdf := toyKDF
  nSecret := 2
  nSecret_lt := by decide
  nSecret_le := by decide
  g := 1
  encode x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]
  decode
    | [b] => if b.val < 7 then some (b.val : ZMod 7) else none
    | _ => none
  decode_encode x := by
    have hx : x.val < 7 := ZMod.val_lt x
    simp [hx]
  encodeShared x := [⟨x.val, lt_trans (ZMod.val_lt x) (by decide)⟩]

private def toyAEAD :
    NonceCipher (List Byte) (List Byte) (List Byte) (List Byte) (List Byte) where
  encrypt k pt _ n := xorBytes pt [k.headD 0, n.headD 0]
  decrypt k ct _ n := some (xorBytes ct [k.headD 0, n.headD 0])

private def toySuite : HPKESuiteParams where
  kemId := 1
  kemId_lt := by decide
  kdfId := 1
  kdfId_lt := by decide
  aeadId := 1
  aeadId_lt := by decide
  kdf := toyKDF
  nH_lt := by decide
  nH_le := by decide
  nK := 2
  nK_lt := by decide
  nK_le := by decide
  nN := 2
  nN_lt := by decide
  nN_le := by decide
  aead := toyAEAD

private theorem toySuite_toWordAEAD_ptLen (k ct aad n m : List Bool)
    (hm : toySuite.toWordAEAD.decrypt k ct aad n = some m) :
    m.length ≤ ct.length + 16 := by
  simp only [HPKESuiteParams.toWordAEAD, toySuite, toyAEAD, Option.bind_eq_some_iff,
    Option.map_some, Option.some.injEq] at hm
  obtain ⟨kb, _, ctb, _, aadb, _, nb, _, rfl⟩ := hm
  simp only [length_bytesToBitsBE, xorBytes, List.length_zipWith, List.length_cons,
    List.length_nil]
  omega

section ToyWitness

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- Non-vacuity witness for `hpkeBase_indCca2_adv_le`, `dhkemToWordKEM_encGuess_le`, and
`toWordKeySchedule_length_le` over `ZMod 7` with distinct byte-aligned plaintexts in the
non-trivial regime `2 * q₁ * γ = 1/3 < 1`. -/
private example :
    let E := toyDHKEM.toWordKEM
    let ks := toySuite.toWordKeySchedule .modeBase
    let aead := toySuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let m₀ : List Bool := List.replicate 8 false
    let m₁ : List Bool := true :: List.replicate 7 false
    let A : HPKEBaseCCAAdv :=
      { choose := fun pk => do
          let _ ← ProbOracleComp.query ((), encHPKEBaseQuery ⟨pk, [], [], []⟩)
          return ⟨m₀, m₁, [], [], []⟩
        guess := fun _ _ _ => pure false }
    (2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) < 1) ∧
      Experiment.advantage (hpkeBaseIndCca2Experiment E ks aead (fun _ _ => true) A false)
          (hpkeBaseIndCca2Experiment E ks aead (fun _ _ => true) A true) ≤
        2 * Experiment.advantage
            (kemIndCcaExperiment E sampleSS (hpkeBaseKemRed ks aead (fun _ _ => true) 16 A) false)
            (kemIndCcaExperiment E sampleSS (hpkeBaseKemRed ks aead (fun _ _ => true) 16 A) true) +
          2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) +
          2 * Experiment.advantage
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead (fun _ _ => true) 49 A) false)
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed E ks aead (fun _ _ => true) 49 A) true) +
          Experiment.advantage
            (aeadIndCcaExperiment aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed E ks sampleKN aead 16 A) false)
            (aeadIndCcaExperiment aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed E ks sampleKN aead 16 A) true) := by
  refine ⟨by norm_num, ?_⟩
  have hEnc : ∀ keys ∈ (ProbComp.eval toyDHKEM.toWordKEM.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> toyDHKEM.toWordKEM.encaps keys.1] ≤
        (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
    intro keys hkeys c
    have h := dhkemToWordKEM_encGuess_le toyDHKEM (by decide) keys hkeys c
    simpa [show ((7 : ℝ) - 1)⁻¹ = (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) by norm_num] using h
  simpa only [Nat.cast_one] using
    hpkeBase_indCca2_adv_le toyDHKEM.toWordKEM (dhkemToWordKEM_correct toyDHKEM (by decide))
      (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
      (toySuite.toWordKeySchedule .modeBase) toySuite.toWordAEAD (fun _ _ => true)
      ⟨fun pk => do
          let _ ← ProbOracleComp.query ((), encHPKEBaseQuery ⟨pk, [], [], []⟩)
          return ⟨List.replicate 8 false, true :: List.replicate 7 false, [], [], []⟩,
        fun _ _ _ => pure false⟩
      (q₁ := 1) (ssLen := 16) (knCap := 49) (pad := 16) (γ := (6 : ℝ≥0)⁻¹)
      (fun pk => ProbOracleComp.IsQueryBounded.query_bind_pure _ _)
      hEnc
      (fun sk c ss h => by
        simpa [toyDHKEM] using (dhkemToWordKEM_decaps_length toyDHKEM sk c ss h).le)
      (fun ss info => by
        simpa [toySuite] using toWordKeySchedule_length_le toySuite .modeBase ss info)
      (fun kn hkn => by supp_cases hkn; decide)
      toySuite_toWordAEAD_ptLen

/-- Non-vacuity witness for `hpkeAuth_indCca2_adv_le` and `dhkemToWordAuthKEM_encGuess_le` on
`toyDHKEM.toWordAuthKEM` over `ZMod 7` with distinct byte-aligned plaintexts in the non-trivial
regime `2 * q₁ * γ = 1/3 < 1`. -/
private example :
    let K := toyDHKEM.toWordAuthKEM
    let ks := toySuite.toWordKeySchedule .modeAuth
    let aead := toySuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let m₀ : List Bool := List.replicate 8 false
    let m₁ : List Bool := true :: List.replicate 7 false
    let A : HPKEAuthCCAAdv :=
      { choose := fun pub => do
          let _ ← ProbOracleComp.query ((), encHPKEAuthQuery ⟨pub.pkS, pub.pkR, [], [], []⟩)
          return ⟨m₀, m₁, [], [], []⟩
        guess := fun _ _ _ => pure false }
    (2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) < 1) ∧
      Experiment.advantage (hpkeAuthIndCca2Experiment K ks aead (fun _ _ => true) A false)
          (hpkeAuthIndCca2Experiment K ks aead (fun _ _ => true) A true) ≤
        2 * Experiment.advantage
            (authKemInsiderCcaExperiment K sampleSS
              (hpkeAuthKemRed ks aead (fun _ _ => true) 16 16 A) false)
            (authKemInsiderCcaExperiment K sampleSS
              (hpkeAuthKemRed ks aead (fun _ _ => true) 16 16 A) true) +
          2 * (1 : ℝ≥0) * ((6 : ℝ≥0)⁻¹) +
          2 * Experiment.advantage
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed K.toEffectiveKEM ks aead (fun _ _ => true) 49
                (hpkeAuthToBaseAdv 16 A)) false)
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeBaseKdfRed K.toEffectiveKEM ks aead (fun _ _ => true) 49
                (hpkeAuthToBaseAdv 16 A)) true) +
          Experiment.advantage
            (aeadIndCcaExperiment aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead 16
                (hpkeAuthToBaseAdv 16 A)) false)
            (aeadIndCcaExperiment aead sampleKN (fun _ _ => true)
              (hpkeBaseAeadRed K.toEffectiveKEM ks sampleKN aead 16
                (hpkeAuthToBaseAdv 16 A)) true) := by
  refine ⟨by norm_num, ?_⟩
  have hEnc : ∀ kr ∈ (ProbComp.eval toyDHKEM.toWordAuthKEM.keyGen).support,
      ∀ ksKey ∈ (ProbComp.eval toyDHKEM.toWordAuthKEM.keyGen).support, ∀ c,
      Pr[(fun out => decide (out.1 = c)) <$> toyDHKEM.toWordAuthKEM.authEncap kr.1 ksKey.2] ≤
        (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) := by
    intro kr hkr ksKey hks c
    have h := dhkemToWordAuthKEM_encGuess_le toyDHKEM (by decide) kr hkr ksKey hks c
    simpa [show ((7 : ℝ) - 1)⁻¹ = (((6 : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) by norm_num] using h
  simpa only [Nat.cast_one] using
    hpkeAuth_indCca2_adv_le toyDHKEM.toWordAuthKEM (dhkemToWordAuthKEM_correct toyDHKEM (by decide))
      (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
      (toySuite.toWordKeySchedule .modeAuth) toySuite.toWordAEAD (fun _ _ => true)
      ⟨fun pub => do
          let _ ← ProbOracleComp.query ((), encHPKEAuthQuery ⟨pub.pkS, pub.pkR, [], [], []⟩)
          return ⟨List.replicate 8 false, true :: List.replicate 7 false, [], [], []⟩,
        fun _ _ _ => pure false⟩
      (q₁ := 1) (ssLen := 16) (knCap := 49) (pad := 16) (γ := (6 : ℝ≥0)⁻¹)
      (fun pub => ProbOracleComp.IsQueryBounded.query_bind_pure _ _)
      hEnc
      (fun enc skR pkS ss h => by
        simpa [toyDHKEM] using (dhkemToWordAuthKEM_decaps_length toyDHKEM enc skR pkS ss h).le)
      (fun ss info => by
        simpa [toySuite] using toWordKeySchedule_length_le toySuite .modeAuth ss info)
      (fun kn hkn => by supp_cases hkn; decide)
      toySuite_toWordAEAD_ptLen

/-- Non-vacuity witness for `hpkeAuth_senderAuth_adv_le` on `toyDHKEM.toWordAuthKEM` over `ZMod 7`
with a byte-aligned plaintext. -/
private example :
    let K := toyDHKEM.toWordAuthKEM
    let ks := toySuite.toWordKeySchedule .modeAuth
    let aead := toySuite.toWordAEAD
    let sampleSS : ProbComp (List Bool) := pure (List.replicate 16 false)
    let sampleKN : ProbComp (List Bool × List Bool) :=
      pure (List.replicate 16 false, List.replicate 16 false)
    let A : HPKEAuthSenderAdv :=
      { choose := fun _ _ => pure ⟨List.replicate 8 false, [], [], []⟩
        forge := fun _ enc ct => pure ⟨enc, [], [], ct⟩ }
    K.Correct ∧
      Experiment.succProbability (hpkeAuthSenderAuthExperiment K ks aead A) ≤
        Experiment.advantage
            (authKemOutsiderAuthExperiment K sampleSS (hpkeAuthSenderKemRed ks aead 16 A) false)
            (authKemOutsiderAuthExperiment K sampleSS (hpkeAuthSenderKemRed ks aead 16 A) true) +
          Experiment.advantage
            (kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead 49 A) false)
            (kdfPrfExperiment ks sampleSS sampleKN (hpkeAuthSenderKdfRedSame K aead 49 A) true) +
          Experiment.advantage
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeAuthSenderKdfRedFresh K ks sampleSS aead 49 A) false)
            (kdfPrfExperiment ks sampleSS sampleKN
              (hpkeAuthSenderKdfRedFresh K ks sampleSS aead 49 A) true) +
          Experiment.succProbability
            (aeadIntCtxtExperiment aead sampleKN (hpkeAuthSenderAeadRedSame K A)) +
          Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
            (hpkeAuthSenderAeadRedDiffInfo K sampleKN aead A)) +
          Experiment.succProbability (aeadFreshIntCtxtExperiment aead sampleKN
            (hpkeAuthSenderAeadRedFreshEnc K ks sampleSS aead A)) := by
  refine ⟨dhkemToWordAuthKEM_correct toyDHKEM (by decide), ?_⟩
  refine hpkeAuth_senderAuth_adv_le toyDHKEM.toWordAuthKEM
    (pure (List.replicate 16 false)) (pure (List.replicate 16 false, List.replicate 16 false))
    (toySuite.toWordKeySchedule .modeAuth) toySuite.toWordAEAD _ (ssLen := 16) (knCap := 49)
    (fun enc sk pk ss h => by
      simpa [toyDHKEM] using (dhkemToWordAuthKEM_decaps_length toyDHKEM enc sk pk ss h).le)
    (fun ss hss => by supp_cases hss; decide)
    (fun ss info => by
      simpa [toySuite] using toWordKeySchedule_length_le toySuite .modeAuth ss info)
    (fun kn hkn => by supp_cases hkn; decide)

end ToyWitness

/-- Non-vacuity witness for `isOraclePPTOn_hpkeBaseKemRed` on a concrete 1-query strict
oracle-PPT adversary. -/
private example :
    let ks : List Bool → List Bool → List Bool × List Bool := fun ss info => (ss, info)
    let aead : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
      { encrypt := fun _ pt _ _ => pt
        decrypt := fun _ ct _ _ => some ct }
    let A : HPKEBaseCCAAdv :=
      { choose := fun pk => do
          let _ ← List.take 8 <$> ProbOracleComp.query ((), encHPKEBaseQuery ⟨pk, [], [], []⟩)
          return ⟨List.replicate 8 false, true :: List.replicate 7 false, [], [], []⟩
        guess := fun _ _ _ => pure false }
    IsOraclePPTOn encKEMChallengeBits encBool (hpkeBaseKemRed ks aead (fun _ _ => true) 8 A) := by
  refine isOraclePPTOn_hpkeBaseKemRed (fun ss info => (ss, info))
    ⟨fun _ pt _ _ => pt, fun _ ct _ _ => some ct⟩ (fun _ _ => true) 8 _
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by dsimp only; realize_ppt) (by dsimp only; realize_ppt)

end Cslib.Crypto.Protocols.HPKE
