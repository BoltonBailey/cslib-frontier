/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Words
public import CslibFrontier.Crypto.Computational.Encryption.Bitwise
public import CslibFrontier.Crypto.Computational.Encryption.PublicKeyReplacement
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Crypto.Computational.UnitSampling
public import CslibFrontier.Crypto.Encoding
public import CslibFrontier.Languages.Probabilistic.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Jacobi
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.Traverse
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.Negligible

/-!
# Goldwasser–Micali public-key encryption

The Goldwasser–Micali probabilistic public-key encryption scheme ([KatzLindell2020], Section 15.4.4,
Construction 15.28, Theorem 15.29, and Exercises 15.11–15.12) over distinct odd primes `p ≠ q` with
modulus `N = p * q` and public nonresidue `z ∈ QNR_N^{+1}`:

* **Keys** (`KeyDesc`, `keyGen`, `KeyDesc.ofBlum`, `blumKeyGen`): `pk = ⟨N, z⟩` and
  `sk = ⟨p, q⟩`, with `z = N - 1` (`-1 mod N ∈ QNR_N^{+1}`) for Blum moduli ([KatzLindell2020],
  Exercise 15.12). `keyGen` wraps an abstract generator of valid `KeyDesc`s; `blumKeyGen` draws
  only a modulus and computes `z = N - 1` (`isPPTOn_blumKeyGen`, `decrypt_encrypt_blumKeyGen`).
* **1-bit scheme** (`encrypt`, `decrypt`): encrypt `m : Bool` as `z ^ m * r ^ 2 mod N` via
  `ProbComp.sampleModNat` + `unitOrOne`, and decrypt via Euler's criterion modulo `p` and `q`
  (`decrypt_encrypt`).
* **XOR homomorphism** (`mulCiphertexts`, `xorCiphertexts`; [KatzLindell2020], Definition 15.14 and
  Exercise 15.11): ciphertext multiplication modulo `N` preserves plaintext XOR
  (`decrypt_mulCiphertexts`), its componentwise list lift `xorCiphertexts` preserves bitwise XOR on
  ciphertext lists (`decryptBits_xorCiphertexts`), and for ideal unit-sampling encryption
  (`idealEncrypt`) both independent multiplication (`idealEncrypt_mulCiphertexts_eq`) and
  re-randomization (`rerandomize_idealEncrypt_eq`) match the fresh ciphertext distribution.
* **IND-CPA security from quadratic residuosity** (Blum-modulus variant of the security theorem
  in [KatzLindell2020], Section 15.4.4; locator not verified): `indcpa_blumGoldwasserMicali`
  proves single-bit `Encryption.INDCPA` for `(blumKeyGen gen, encrypt)` assuming only
  `QuadraticResiduosityHard` relative to `gen`, Blum moduli and `n`-bit primes. Its reduction
  `blumQRDistinguisher` encrypts `m₀` and multiplies the ciphertext by the challenge when
  `m₀ ≠ m₁`; it is certified strict PPT (`isPPTOn_blumQRDistinguisher`) and loses only
  `4 / 2 ^ n + 4 * expectedNonUnitFraction (...)` (`advantage_blumGame_le_qr_nonUnits`),
  specializing to a `20 / 2 ^ n` sampling tail (`advantage_blumGame_le_qr`). Without any prime-size
  upper bound,
  `indcpaOn_validBoundedWords_blumGoldwasserMicali` lifts this to length-bounded bitwise
  `Encryption.INDCPAOn (Encryption.validBoundedWords maxLen)` for any unary polynomial-time cap
  `maxLen`. When the prime bit-lengths are also
  polynomially bounded in `n` (as for `sizeBound = (· + c)` or any strict-PPT `gen`),
  `wordINDCPA_blumGoldwasserMicali` provides the Blum-modulus multi-bit step toward #5293 (after
  [KatzLindell2020], Section 15.4.4 and Exercise 15.12, locator not verified; not the textbook
  `QNR_N^{+1}` key-generator endpoint), lifting `indcpa_blumGoldwasserMicali` through
  `Encryption.INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le` to `Encryption.WordINDCPA`
  for `(blumKeyGen gen, encryptWord)` with word decryption `decryptWord`
  (`decryptWord_encryptWord_blumKeyGen`).
* **Ideal-key-law reduction steps** (after [KatzLindell2020], Section 15.4.4, Theorem 15.29,
  locator not verified; toward #5293): for public keys drawn from the exact uniform `QNR_N^{+1}`
  distribution `qrIdealEnsemble` rather than a key-generation algorithm, `qrDistinguisher` bounds
  single-bit chosen-plaintext advantage by twice its QR advantage plus
  `2 / 2 ^ n + 2 * expectedNonUnitFraction (...)` (`advantage_idealPublicKeyGame_le_qr_nonUnits`,
  specializing to `10 / 2 ^ n` in `advantage_idealPublicKeyGame_le_qr`), and `qrWordDistinguisher`
  extends the lossy-public-key
  step to bounded equal-length bit words (`encryptWord`) with factor-`2` QR loss independent of
  message length (`advantage_idealPublicKeyWordGame_le_qr`).
  `CslibFrontier.Crypto.Computational.GoldwasserMicali.TextbookKeyGen` constructs the strict-PPT
  textbook key generator `textbookKeyGen` within `1 / 2 ^ n` statistical distance of
  `qrIdealEnsemble` and proves single-bit and multi-bit IND-CPA steps
  (`indcpa_textbookGoldwasserMicali`, `wordINDCPA_textbookGoldwasserMicali`) toward #5293 for a
  caller-supplied modulus generator `gen : ℕ → ProbComp ModulusDesc`.
* **Necessity of `J_N(z) = +1`**: `jacobiAttackAdversary` is a certified uniform strict-PPT
  adversary achieving exact IND-CPA advantage `1` whenever `z ∈ jacobiNegSet p q`
  (`advantage_jacobiAttackAdversary_eq_one`).

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*][KatzLindell2020], Section 15.4.4
  (Construction 15.28 and Theorem 15.29, pp. 553–556), Definition 15.14 (p. 537), and
  Exercises 15.11–15.12 (p. 568).
-/

@[expose] public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

local instance (p q : ℕ) [hp : Fact p.Prime] [hq : Fact q.Prime] : NeZero (p * q) :=
  ⟨Nat.mul_ne_zero hp.out.ne_zero hq.out.ne_zero⟩

/-! ### Key parameters and Blum specialization -/

/-- Goldwasser–Micali key parameters: distinct odd primes `p` and `q` (`ModulusDesc`) together with
the canonical residue `z < p * q` of an element of `positiveNonresidues p q`. -/
structure KeyDesc extends ModulusDesc where
  /-- Public quadratic nonresidue `z` with `J_N(z) = +1`. -/
  z : ℕ
  /-- `z` represents an element of `positiveNonresidues p q` (`QNR_N^{+1}`). -/
  exists_posNonresidue :
    ∃ u ∈ @positiveNonresidues p q ⟨prime_p⟩ ⟨prime_q⟩, u.val.val = z

namespace KeyDesc

/-- Composite modulus `N = p * q`. -/
abbrev modulus (k : KeyDesc) : ℕ := k.p * k.q

/-- Every valid Goldwasser–Micali modulus exceeds `1`. -/
theorem one_lt_modulus (k : KeyDesc) : 1 < k.modulus :=
  k.toModulusDesc.one_lt_mul

/-- `z` is strictly smaller than `N = p * q`. -/
theorem z_lt_modulus (k : KeyDesc) : k.z < k.modulus := by
  obtain ⟨u, _, huz⟩ := k.exists_posNonresidue
  rw [← huz]; exact u.val.val_lt

/-- `z` is coprime to `N = p * q`. -/
theorem coprime_z (k : KeyDesc) : k.z.Coprime k.modulus := by
  obtain ⟨u, _, huz⟩ := k.exists_posNonresidue
  rw [← huz]; exact ZMod.val_coe_unit_coprime u

/-- `z` viewed as a unit in `(ZMod k.modulus)ˣ`. -/
def zUnit (k : KeyDesc) : (ZMod k.modulus)ˣ := ZMod.unitOfCoprime k.z k.coprime_z

/-- The canonical natural representative of `k.zUnit` is `k.z`. -/
theorem val_zUnit (k : KeyDesc) : k.zUnit.val.val = k.z := by
  rw [zUnit, ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt k.z_lt_modulus]

/-- `k.zUnit` lies in `positiveNonresidues k.p k.q` (`QNR_N^{+1}`). -/
theorem zUnit_mem_positiveNonresidues (k : KeyDesc) :
    k.zUnit ∈ positiveNonresidues k.p k.q :=
  let ⟨u, hu, huz⟩ := k.exists_posNonresidue
  (show k.zUnit = u from
    Units.ext (by rw [zUnit, ZMod.coe_unitOfCoprime, ← huz, ZMod.natCast_zmod_val])) ▸ hu

/-- `k.zUnit` is not a square in `(ZMod k.modulus)ˣ`. -/
theorem not_isSquare_zUnit (k : KeyDesc) : ¬ IsSquare k.zUnit :=
  (Finset.mem_filter.mp k.zUnit_mem_positiveNonresidues).2.1

/-- Deterministic Blum-integer Goldwasser–Micali key description ([KatzLindell2020],
Exercise 15.12): for a Blum modulus `N = p * q` (`p ≡ q ≡ 3 (mod 4)`), `N - 1` represents `-1` in
`positiveNonresidues p q`. -/
def ofBlum (d : ModulusDesc) (h : IsBlumModulus d.p d.q) : KeyDesc where
  toModulusDesc := d
  z := d.p * d.q - 1
  exists_posNonresidue := ⟨-1, neg_one_mem_positiveNonresidues d.p d.q h, d.val_neg_one⟩

end KeyDesc

/-- The parameters `((p, q), z)` of a key; the proof fields are determined by them. -/
def KeyDesc.toTriple : KeyDesc ↪ (ℕ × ℕ) × ℕ :=
  ⟨fun k => ((k.p, k.q), k.z), by rintro ⟨⟨p, q⟩, z⟩ ⟨⟨p', q'⟩, z'⟩ h; cases h; rfl⟩

/-- Encoding of `KeyDesc` as the binary triple `((p, q), z)`. -/
def encKeyDesc : KeyDesc ↪ List Bool :=
  KeyDesc.toTriple.trans (encProd (encProd encNat encNat) encNat)

/-! ### Arithmetic encryption, Euler-criterion decryption, and homomorphic multiplication -/

/-- Goldwasser–Micali ciphertext `(if m then z else 1) * (r ^ 2 mod N) mod N`
([KatzLindell2020], Construction 15.28). -/
def ciphertext (N z : ℕ) (m : Bool) (r : ℕ) : ℕ :=
  (if m then z else 1) * powMod N r 2 % N

/-- Goldwasser–Micali decryption ([KatzLindell2020], Construction 15.28): return `false` on
quadratic residues and `true` otherwise. -/
def decryptNat (p q c : ℕ) : Bool := !isQuadResidueNat p q c

/-- Homomorphic multiplication of two ciphertexts modulo `N` ([KatzLindell2020], Exercise 15.11). -/
def mulCiphertextsNat (N c₁ c₂ : ℕ) : ℕ := c₁ * c₂ % N

/-- Cast of `ciphertext N z m r` to `ZMod N`. -/
theorem natCast_ciphertext {N : ℕ} (hN : N ≠ 0) (z : ℕ) (m : Bool) (r : ℕ) :
    (ciphertext N z m r : ZMod N) = (if m then (z : ZMod N) else 1) * (r : ZMod N) ^ 2 := by
  simp only [ciphertext, powMod_of_ne_zero hN, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow]
  cases m <;> simp

/-- Canonical residue representation of `ciphertext N z m r` for coprime `z` and `r`. -/
theorem ciphertext_eq_unit_val {N z r : ℕ} [NeZero N] (hz : z.Coprime N) (hr : r.Coprime N)
    (m : Bool) :
    ciphertext N z m r =
      ((if m then ZMod.unitOfCoprime z hz else 1) * (ZMod.unitOfCoprime r hr) ^ 2).val.val := by
  rw [← ZMod.val_natCast_of_lt (a := ciphertext N z m r) (Nat.mod_lt _ (NeZero.pos N)),
    natCast_ciphertext (NeZero.ne N), Units.val_mul, Units.val_pow_eq_pow_val]
  cases m <;> simp [ZMod.coe_unitOfCoprime]

/-- `decryptNat d.p d.q` decides non-squareness on `(ZMod (d.p * d.q))ˣ`. -/
theorem decryptNat_unit_eq (d : ModulusDesc) (u : (ZMod (d.p * d.q))ˣ) :
    decryptNat d.p d.q u.val.val = decide (¬ IsSquare u) := by
  rw [decryptNat, isQuadResidueNat_unit_eq, ← decide_not]

/-- **Arithmetic correctness of Goldwasser–Micali decryption** ([KatzLindell2020],
Construction 15.28): for any non-square unit `z` and coprime `r`, `decryptNat` recovers `m`. -/
theorem decryptNat_ciphertext (d : ModulusDesc) {z r : ℕ}
    (hz : z.Coprime (d.p * d.q)) (hnotsq : ¬ IsSquare (ZMod.unitOfCoprime z hz))
    (hr : r.Coprime (d.p * d.q)) (m : Bool) :
    decryptNat d.p d.q (ciphertext (d.p * d.q) z m r) = m := by
  rw [ciphertext_eq_unit_val hz hr m, decryptNat_unit_eq]
  cases m
  · simp [IsSquare.sq]
  · refine decide_eq_true fun h => hnotsq ?_
    simpa only [↓reduceIte, mul_div_cancel_right] using
      h.div (IsSquare.sq (ZMod.unitOfCoprime r hr))

/-- Specialization of `decryptNat_ciphertext` to a valid `KeyDesc`. -/
theorem KeyDesc.decryptNat_ciphertext (k : KeyDesc) {r : ℕ} (hr : r.Coprime k.modulus)
    (m : Bool) :
    decryptNat k.p k.q (ciphertext k.modulus k.z m r) = m :=
  GoldwasserMicali.decryptNat_ciphertext k.toModulusDesc k.coprime_z k.not_isSquare_zUnit hr m

/-- Multiplying two ciphertexts modulo `N` encrypts `b₁ ^^ b₂` with explicit combined randomness. -/
theorem mulCiphertextsNat_ciphertext {N : ℕ} (hN : N ≠ 0) (z : ℕ) (b₁ b₂ : Bool) (r₁ r₂ : ℕ) :
    mulCiphertextsNat N (ciphertext N z b₁ r₁) (ciphertext N z b₂ r₂) =
      ciphertext N z (b₁ ^^ b₂) ((if b₁ && b₂ then z else 1) * r₁ * r₂) := by
  refine (ZMod.natCast_eq_natCast_iff' _ _ N).mp ?_
  simp only [Nat.cast_mul, natCast_ciphertext hN, powMod_of_ne_zero hN, ZMod.natCast_mod,
    Nat.cast_pow]
  cases b₁ <;> cases b₂ <;> simp <;> ring

/-! ### Word-level 1-bit scheme and efficiency certificates -/

/-- **Goldwasser–Micali key generation** ([KatzLindell2020], Construction 15.28): draw `k ← gen n`
and output `pk = ⟨N, z⟩` and `sk = ⟨p, q⟩`. -/
noncomputable def keyGen (gen : ℕ → ProbComp KeyDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let k ← gen n
  return (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))

/-- **Goldwasser–Micali 1-bit encryption** ([KatzLindell2020], Construction 15.28) under
`pk = ⟨N, z⟩`. -/
noncomputable def encrypt (n : ℕ) (pk : List Bool) (m : Bool) : ProbComp (List Bool) := do
  let N := ofBits (undelimit pk)
  let z := ofBits (dropDelimited pk)
  let r ← ProbComp.sampleModNat (n + (encNat N).length) N
  return encNat (ciphertext N z m (unitOrOne N r))

/-- **Goldwasser–Micali decryption** ([KatzLindell2020], Construction 15.28) under `sk = ⟨p, q⟩`. -/
def decrypt (sk ct : List Bool) : Bool :=
  decryptNat (ofBits (undelimit sk)) (ofBits (dropDelimited sk)) (ofBits ct)

/-- **Homomorphic XOR combiner** ([KatzLindell2020], Exercise 15.11): multiply ciphertexts modulo
`N`. -/
def mulCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  encNat (mulCiphertextsNat (ofBits (undelimit pk)) (ofBits ct₁) (ofBits ct₂))

attribute [local fun_prop] computableInPolyTime_powMod
  isPPTOn_sampleModNat computableInPolyTime_unitOrOne
  computableInPolyTime_modulusDesc_p computableInPolyTime_modulusDesc_q

/-- `ciphertext` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_ciphertext {α : Type} {input : α ↪ List Bool}
    {N z : α → ℕ} {m : α → Bool} {r : α → ℕ}
    (hN : ComputableInPolyTime N input encNat) (hz : ComputableInPolyTime z input encNat)
    (hm : ComputableInPolyTime m input encBool) (hr : ComputableInPolyTime r input encNat) :
    ComputableInPolyTime (fun a => ciphertext (N a) (z a) (m a) (r a)) input encNat := by
  realize_ppt [ciphertext]

/-- `decryptNat` is computable in polynomial time. -/
@[local fun_prop]
theorem computableInPolyTime_decryptNat {α : Type} {input : α ↪ List Bool}
    {p q c : α → ℕ} (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat) (hc : ComputableInPolyTime c input encNat) :
    ComputableInPolyTime (fun a => decryptNat (p a) (q a) (c a)) input encBool :=
  ComputableInPolyTime.bool_not.comp (computableInPolyTime_isQuadResidueNat hp hq hc)

/-- `keyGen gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGen {gen : ℕ → ProbComp KeyDesc} (hgen : IsPPTOn encUnary encKeyDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGen gen) := by
  have hk : ComputableInPolyTime KeyDesc.toTriple encKeyDesc
      (encProd (encProd encNat encNat) encNat) := .of_eq fun _ => rfl
  have hp : ComputableInPolyTime (fun k : KeyDesc => k.p) encKeyDesc encNat := hk.fst'.fst'
  have hq : ComputableInPolyTime (fun k : KeyDesc => k.q) encKeyDesc encNat := hk.fst'.snd'
  have hz : ComputableInPolyTime (fun k : KeyDesc => k.z) encKeyDesc encNat := hk.snd'
  realize_ppt [keyGen, KeyDesc.modulus]

/-- `encrypt` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, pk, m⟩ => encrypt n pk m) := by
  realize_ppt [encrypt]

/-- `decrypt` is computable in polynomial time. -/
theorem computableInPolyTime_decrypt :
    ComputableInPolyTime (fun x : List Bool × List Bool => decrypt x.1 x.2)
      (encProd encBits encBits) encBool := by
  realize_ppt [decrypt]

/-- `mulCiphertexts` is computable in polynomial time. -/
theorem computableInPolyTime_mulCiphertexts :
    ComputableInPolyTime (fun ⟨pk, ct₁, ct₂⟩ => mulCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  realize_ppt [mulCiphertexts, mulCiphertextsNat]

attribute [local fun_prop] computableInPolyTime_mulCiphertexts

/-! ### Support-level correctness and XOR homomorphism -/

/-- Decrypting an `encNat`-encoded ciphertext under `sk = ⟨p, q⟩` evaluates `decryptNat p q`. -/
theorem decrypt_encProd (p q c : ℕ) :
    decrypt (encProd encNat encNat (p, q)) (encNat c) = decryptNat p q c := by
  simp only [decrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat]

/-- Key pairs in the support of `keyGen gen n` arise from a valid `KeyDesc`. -/
theorem exists_of_mem_support_keyGen {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) :
    ∃ k : KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q)) := by
  supp_cases hkeys [keyGen] with ⟨k, _, rfl⟩
  exact ⟨k, rfl⟩

/-- Supported ciphertexts under `pk = ⟨N, z⟩` have the form `encNat (ciphertext N z m r)` with
`r.Coprime N`. -/
theorem exists_of_mem_support_encrypt {n N z : ℕ} {pk : List Bool}
    (hpk : pk = encProd encNat encNat (N, z)) {m : Bool} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n pk m)).support) :
    ∃ r : ℕ, r.Coprime N ∧ ct = encNat (ciphertext N z m r) := by
  supp_cases hct [encrypt] with ⟨r, _, hct_eq⟩
  rw [hpk, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat] at hct_eq
  exact ⟨unitOrOne N r, coprime_unitOrOne N r, hct_eq⟩

/-- Perfect correctness for the key pair `(⟨N, z⟩, ⟨p, q⟩)` of a valid `KeyDesc`. -/
theorem KeyDesc.decrypt_encrypt (k : KeyDesc) {n : ℕ} (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (encProd encNat encNat (k.modulus, k.z)) m)).support) :
    decrypt (encProd encNat encNat (k.p, k.q)) ct = m := by
  obtain ⟨r, hr, rfl⟩ := exists_of_mem_support_encrypt rfl hct
  simpa only [decrypt_encProd] using k.decryptNat_ciphertext hr m

/-- **Perfect correctness of Goldwasser–Micali encryption** ([KatzLindell2020],
Construction 15.28). -/
theorem decrypt_encrypt {gen : ℕ → ProbComp KeyDesc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = m := by
  obtain ⟨k, rfl⟩ := exists_of_mem_support_keyGen hkeys
  dsimp only at hct ⊢
  exact k.decrypt_encrypt m hct

/-- **Preservation of plaintext XOR under ciphertext multiplication** ([KatzLindell2020],
Definition 15.14 and Exercise 15.11, first clause). -/
theorem decrypt_mulCiphertexts {gen : ℕ → ProbComp KeyDesc} {n : ℕ} {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {b₁ b₂ : Bool} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 b₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 b₂)).support) :
    decrypt keys.2 (mulCiphertexts keys.1 ct₁ ct₂) = (b₁ ^^ b₂) := by
  obtain ⟨k, hkeq⟩ := exists_of_mem_support_keyGen hkeys
  obtain ⟨hpk, hsk⟩ := Prod.ext_iff.mp hkeq
  obtain ⟨r₁, hr₁, rfl⟩ := exists_of_mem_support_encrypt hpk hct₁
  obtain ⟨r₂, hr₂, rfl⟩ := exists_of_mem_support_encrypt hpk hct₂
  simpa only [hpk, hsk, mulCiphertexts, undelimit_encProd, ofBits_encNat,
    mulCiphertextsNat_ciphertext (NeZero.ne k.modulus), decrypt_encProd] using
    k.decryptNat_ciphertext
      (((by cases b₁ && b₂ <;> first | exact Nat.coprime_one_left _ | exact k.coprime_z :
        Nat.Coprime _ _).mul_left hr₁).mul_left hr₂) (b₁ ^^ b₂)

/-! ### Ideal unit-sampling encryption, re-randomization, and distributional XOR homomorphism -/

/-- Ideal Goldwasser–Micali unit-level encryption law: sample `r` uniformly from `(ZMod N)ˣ` and
output `(if m then z else 1) * r ^ 2`. -/
noncomputable def idealEncryptUnit (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (m : Bool) :
    PMF (ZMod N)ˣ :=
  (PMF.uniformOfFintype (ZMod N)ˣ).map fun r => (if m then z else 1) * r ^ 2

/-- Ideal Goldwasser–Micali word-level encryption law: encode the canonical residue of
`idealEncryptUnit N z m` via `encNat`. -/
noncomputable def idealEncrypt (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (m : Bool) :
    PMF (List Bool) :=
  (idealEncryptUnit N z m).map fun u => encNat u.val.val

/-- **Ciphertext re-randomization** ([KatzLindell2020], Exercise 15.11): multiplying any fixed
ciphertext `(if m then z else 1) * r₀ ^ 2` by `r ^ 2` for a uniform unit `r` yields
`idealEncryptUnit N z m`. -/
theorem rerandomize_idealEncryptUnit_eq (N : ℕ) [NeZero N] (z r₀ : (ZMod N)ˣ) (m : Bool) :
    ((PMF.uniformOfFintype (ZMod N)ˣ).map fun r => ((if m then z else 1) * r₀ ^ 2) * r ^ 2) =
      idealEncryptUnit N z m := by
  unfold idealEncryptUnit
  conv_rhs => rw [← Probability.PMF.uniformOfFintype_map_equiv (Equiv.mulLeft r₀), PMF.map_comp]
  congr 1; funext r; simp [mul_pow, mul_assoc]

private theorem mulCiphertextsNat_unit_val {N : ℕ} (u v : (ZMod N)ˣ) :
    mulCiphertextsNat N u.val.val v.val.val = (u * v).val.val := by
  simp only [mulCiphertextsNat, Units.val_mul, ZMod.val_mul]

/-- Word-level ciphertext re-randomization via `mulCiphertexts` with a fresh draw from
`idealEncrypt N z false`. -/
theorem rerandomize_idealEncrypt_eq (N : ℕ) [NeZero N] (z r₀ : (ZMod N)ˣ) (m : Bool) :
    (do
      let ct ← idealEncrypt N z false
      pure (mulCiphertexts (encProd encNat encNat (N, z.val.val))
        (encNat ((if m then z else 1) * r₀ ^ 2).val.val) ct)) =
      idealEncrypt N z m := by
  conv_rhs => rw [idealEncrypt, ← rerandomize_idealEncryptUnit_eq N z r₀ m]
  simp only [idealEncrypt, idealEncryptUnit, PMF.map, Bool.false_eq_true, ↓reduceIte, one_mul,
    mulCiphertexts, undelimit_encProd, ofBits_encNat, mulCiphertextsNat_unit_val, pmf_norm]

/-- Multiplying an ideal ciphertext by `z ^ b * s ^ 2` adds `b` to its plaintext: re-randomization
absorbs the square `s ^ 2`, and `z ^ 2` when both `m` and `b` are set. -/
theorem idealEncryptUnit_map_mul (N : ℕ) [NeZero N] (z s : (ZMod N)ˣ) (m b : Bool) :
    (idealEncryptUnit N z m).map (· * ((if b then z else 1) * s ^ 2)) =
      idealEncryptUnit N z (m ^^ b) := by
  rw [← rerandomize_idealEncryptUnit_eq N z ((if m && b then z else 1) * s) (m ^^ b),
    idealEncryptUnit, PMF.map_comp]
  congr 1
  funext r
  cases m <;> cases b <;> simp [pow_two, mul_comm, mul_left_comm]

/-- **Distributional XOR homomorphism on `(ZMod N)ˣ`** ([KatzLindell2020], Exercise 15.11). -/
theorem idealEncryptUnit_mul_eq (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (b₁ b₂ : Bool) :
    (do
      let c₁ ← idealEncryptUnit N z b₁
      let c₂ ← idealEncryptUnit N z b₂
      pure (c₁ * c₂)) =
      idealEncryptUnit N z (b₁ ^^ b₂) := by
  have h (r₂ : (ZMod N)ˣ) := idealEncryptUnit_map_mul N z r₂ b₁ b₂
  simp only [idealEncryptUnit, PMF.map, pmf_norm] at h ⊢
  rw [PMF.bind_comm]
  simp only [h, PMF.bind_const]

/-- **Exercise 15.11** ([KatzLindell2020], p. 568, and Definition 15.14, second clause):
multiplying two independent ideal ciphertexts of `b₁` and `b₂` with `mulCiphertexts` produces the
exact fresh ciphertext distribution `idealEncrypt N z (b₁ ^^ b₂)`. -/
theorem idealEncrypt_mulCiphertexts_eq (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (b₁ b₂ : Bool) :
    (do
      let ct₁ ← idealEncrypt N z b₁
      let ct₂ ← idealEncrypt N z b₂
      pure (mulCiphertexts (encProd encNat encNat (N, z.val.val)) ct₁ ct₂)) =
      idealEncrypt N z (b₁ ^^ b₂) := by
  conv_rhs => rw [idealEncrypt, ← idealEncryptUnit_mul_eq N z b₁ b₂]
  simp only [idealEncrypt, mulCiphertexts, undelimit_encProd, ofBits_encNat,
    mulCiphertextsNat_unit_val, pmf_norm]

/-- When `IsSquare y`, `idealEncryptUnit N y m` is independent of `m`. -/
theorem idealEncryptUnit_of_isSquare (N : ℕ) [NeZero N] {y : (ZMod N)ˣ} (hy : IsSquare y)
    (m : Bool) :
    idealEncryptUnit N y m = idealEncryptUnit N y false := by
  cases m
  · rfl
  · obtain ⟨s, rfl⟩ := hy
    simpa only [idealEncryptUnit, ↓reduceIte, Bool.false_eq_true, one_mul, pow_two] using
      rerandomize_idealEncryptUnit_eq N (s * s) s false

/-- Word-level lossiness on quadratic-residue keys: when `IsSquare y`, `idealEncrypt N y m` is
independent of `m`. -/
theorem idealEncrypt_of_isSquare (N : ℕ) [NeZero N] {y : (ZMod N)ˣ} (hy : IsSquare y) (m : Bool) :
    idealEncrypt N y m = idealEncrypt N y false := by
  simp only [idealEncrypt, idealEncryptUnit_of_isSquare N hy m]

/-- Word-level `idealEncryptUnit_map_mul`: multiplying an ideal ciphertext by the residue of
`z ^ b * s ^ 2` with `mulCiphertexts` adds `b` to its plaintext. Only the modulus `N` of the public
key is read. -/
theorem idealEncrypt_map_mulCiphertexts (N : ℕ) [NeZero N] (z s : (ZMod N)ˣ) (m b : Bool)
    (a : ℕ) :
    (idealEncrypt N z m).map (fun ct => mulCiphertexts (encProd encNat encNat (N, a)) ct
      (encNat ((if b then z else 1) * s ^ 2).val.val)) =
      idealEncrypt N z (m ^^ b) := by
  rw [idealEncrypt, idealEncrypt, ← idealEncryptUnit_map_mul N z s m b, PMF.map_comp,
    PMF.map_comp]
  simp only [Function.comp_def, mulCiphertexts, undelimit_encProd, ofBits_encNat,
    mulCiphertextsNat_unit_val]

/-! ### Sampling statistical distance between `encrypt` and `idealEncrypt` -/

/-- For `d : ModulusDesc` with `n`-bit primes (`n ≤ d.p.size ∧ n ≤ d.q.size`), sampling
`r ← ProbComp.sampleModNat (n + |N|) N` and applying `unitOrOne N` is within `5 / 2 ^ n`
statistical distance of a uniform unit `u ← PMF.uniformOfFintype (ZMod N)ˣ`. -/
theorem advantage_sampleModNat_unitOrOne_le (d : ModulusDesc) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (k : ℕ → Game) :
    Game.advantage
      ((ProbComp.eval (ProbComp.sampleModNat (n + (encNat (d.p * d.q)).length) (d.p * d.q))).bind
        fun r => k (unitOrOne (d.p * d.q) r))
      ((PMF.uniformOfFintype (ZMod (d.p * d.q))ˣ).bind fun u => k u.val.val) ≤
      5 / 2 ^ n := by
  simpa only [unitOrOne_val_coe_unit] using Game.advantage_sampleModNat_units_le d.prime_p
    d.prime_q d.ne_pq hsize.1 hsize.2 fun r => k (unitOrOne (d.p * d.q) r)

/-- Replacing `encrypt` by `idealEncrypt` inside any continuation `k` changes game advantage by at
most `1 / 2 ^ n + nonUnitFraction (d.p * d.q)`. -/
private theorem advantage_encrypt_idealEncrypt_le_nonUnits (d : ModulusDesc) (n : ℕ)
    (y : (ZMod (d.p * d.q))ˣ) (m : Bool) (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval
        (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) m)).bind k)
      ((idealEncrypt (d.p * d.q) y m).bind k) ≤
      1 / 2 ^ n + nonUnitFraction (d.p * d.q) := by
  rw [encrypt, undelimit_encProd, dropDelimited_encProd, ofBits_encNat, ofBits_encNat]
  simp only [idealEncrypt, idealEncryptUnit, pmf_norm]
  simpa only [unitOrOne_val_coe_unit, nonUnitFraction,
    ciphertext_eq_unit_val (ZMod.val_coe_unit_coprime y) (ZMod.val_coe_unit_coprime _),
    ZMod.unitOfCoprime_val] using
    Game.advantage_sampleModNat_units_le_nonUnits (d.p * d.q) n
      fun r => k (encNat (ciphertext (d.p * d.q) y.val.val m (unitOrOne (d.p * d.q) r)))

/-- Replacing `encrypt` by `idealEncrypt` inside any continuation `k` changes game advantage by at
most `5 / 2 ^ n` when `n ≤ d.p.size ∧ n ≤ d.q.size`. -/
theorem advantage_encrypt_idealEncrypt_le (d : ModulusDesc) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (y : (ZMod (d.p * d.q))ˣ) (m : Bool)
    (k : List Bool → Game) :
    Game.advantage
      ((ProbComp.eval
        (encrypt n (encProd encNat encNat (d.p * d.q, y.val.val)) m)).bind k)
      ((idealEncrypt (d.p * d.q) y m).bind k) ≤
      5 / 2 ^ n :=
  (advantage_encrypt_idealEncrypt_le_nonUnits d n y m k).trans
    ((add_le_add le_rfl
      (sub_totient_div_lt d.prime_p d.prime_q d.ne_pq hsize.1 hsize.2).le).trans_eq (by ring))

/-- When every supported `ModulusDesc` has `n`-bit primes, the expected non-unit fraction is at
most `4 / 2 ^ n`. -/
theorem expectedNonUnitFraction_modulusDesc_le_of_size {setup : PMF ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ setup.support, n ≤ d.p.size ∧ n ≤ d.q.size) :
    expectedNonUnitFraction (setup.map ModulusDesc.modulus) ≤ 4 / 2 ^ n :=
  expectedNonUnitFraction_le_of_support fun _ hN => by
    supp_cases hN with ⟨d, hd, rfl⟩
    exact (sub_totient_div_lt d.prime_p d.prime_q d.ne_pq (hsize d hd).1 (hsize d hd).2).le

/-! ### Ideal-key-law single-bit QR reduction step -/

/-- **Single-bit QR reduction distinguisher** ([KatzLindell2020], proof of Theorem 15.29). -/
noncomputable def qrDistinguisher (adversary : Encryption.Adversary) (n : ℕ)
    (input : ℕ × ℕ) : ProbComp Bool :=
  Encryption.keyDistinguisher encrypt adversary n (encProd encNat encNat input)

/-- `qrDistinguisher adversary` is uniformly strict PPT whenever `adversary` is. -/
theorem isPPTOn_qrDistinguisher {adversary : Encryption.Adversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool
      (fun input => qrDistinguisher adversary input.1 input.2) := by
  have hD := (Encryption.isPPT_keyDistinguisher isPPTOn_encrypt hA).on
  realize_ppt [qrDistinguisher]

private theorem advantage_publicKeyGameOn_qrRealEnsemble_le {M : Type}
    (valid : ℕ → List Bool → M → M → Bool) (setup : ℕ → PMF ModulusDesc)
    (enc : ℕ → List Bool → M → ProbComp (List Bool))
    (idealEnc : ∀ d : ModulusDesc, (ZMod (d.p * d.q))ˣ → M → PMF (List Bool))
    (adversary : Encryption.AdversaryOf M) (n : ℕ) (B : ℝ≥0)
    (hideal : ∀ d (y : quadResidueSet d.p d.q) pk m₀ m₁,
      valid n pk m₀ m₁ = true → idealEnc d y.val m₀ = idealEnc d y.val m₁)
    (hhop : ∀ bit : Bool,
      Game.advantage
        (Encryption.publicKeyGameOn valid (qrRealEnsemble setup n) enc adversary bit n)
        ((setup n).bind fun d => (PMF.uniformOfFintype (quadResidueSet d.p d.q)).bind fun y =>
          let pk := encProd encNat encNat (d.p * d.q, y.val.val.val)
          (ProbComp.eval (adversary.choose n pk)).bind fun choice =>
            if valid n pk choice.msg₀ choice.msg₁ then
              (idealEnc d y.val (if bit then choice.msg₁ else choice.msg₀)).bind
                (fun ct => ProbComp.eval (adversary.guess n choice.state ct))
            else PMF.pure false) ≤ B) :
    Game.advantage
      (Encryption.publicKeyGameOn valid (qrRealEnsemble setup n) enc adversary false n)
      (Encryption.publicKeyGameOn valid (qrRealEnsemble setup n) enc adversary true n) ≤
      B + B := by
  refine (Game.advantage_triangle _ _ _).trans (add_le_add (hhop false) ?_)
  rw [Game.advantage_comm]
  refine (congrArg (fun g => Game.advantage _ g ≤ B) ?_).mp (hhop true)
  peel_binds d y choice
  exact ite_congr rfl (fun hv => by
    simp only [Bool.false_eq_true, ↓reduceIte, hideal d y _ _ _ hv]) fun _ => rfl

/-- Under `qrRealEnsemble`, the chosen-message advantage is at most
`2 / 2 ^ n + 2 * expectedNonUnitFraction ((setup n).map ModulusDesc.modulus)`. -/
private theorem advantage_publicKeyGame_qrPublicKeyLaw_le_nonUnits {setup : ℕ → PMF ModulusDesc}
    {n : ℕ} (adversary : Encryption.Adversary) :
    Game.advantage
      (Encryption.publicKeyGame (qrRealEnsemble setup n) encrypt adversary false n)
      (Encryption.publicKeyGame (qrRealEnsemble setup n) encrypt adversary true n) ≤
      2 / 2 ^ n + 2 * expectedNonUnitFraction ((setup n).map ModulusDesc.modulus) := by
  refine (advantage_publicKeyGameOn_qrRealEnsemble_le (fun _ _ _ _ => true) setup encrypt
    (fun d y m => idealEncrypt (d.p * d.q) y m) adversary n
    (1 / 2 ^ n + 1 * expectedNonUnitFraction ((setup n).map ModulusDesc.modulus))
    (fun d y _ _ _ _ => by
      simp only [idealEncrypt_of_isSquare (d.p * d.q) (Finset.mem_filter.mp y.property).2])
    fun bit => ?_).trans_eq (by ring)
  simp only [Encryption.publicKeyGameOn, ↓reduceIte, qrRealEnsemble, pmf_norm]
  refine advantage_bind_le_add_mul_expectedNonUnitFraction (setup n) ModulusDesc.modulus _ 1 _ _
    fun d _ => ?_
  peel_binds y _
  simpa only [one_mul] using advantage_encrypt_idealEncrypt_le_nonUnits d n y.val _ _

/-- Under `qrRealEnsemble`, the chosen-message advantage is at most `10 / 2 ^ n`. -/
theorem advantage_publicKeyGame_qrPublicKeyLaw_le {setup : ℕ → PMF ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.Adversary) :
    Game.advantage
      (Encryption.publicKeyGame (qrRealEnsemble setup n) encrypt adversary false n)
      (Encryption.publicKeyGame (qrRealEnsemble setup n) encrypt adversary true n) ≤
      10 / 2 ^ n :=
  (advantage_publicKeyGame_qrPublicKeyLaw_le_nonUnits adversary).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (expectedNonUnitFraction_modulusDesc_le_of_size hsize) zero_le)).trans_eq (by ring))

/-- Ideal-key-law single-bit QR reduction step without a prime bit-length hypothesis: when public
keys are drawn from the exact uniform `QNR_N^{+1}` distribution `qrIdealEnsemble setup n`,
single-bit chosen-plaintext advantage is at most twice `qrDistinguisher adversary`'s QR advantage
plus `2 / 2 ^ n + 2 * expectedNonUnitFraction ((setup n).map ModulusDesc.modulus)`. -/
theorem advantage_idealPublicKeyGame_le_qr_nonUnits {setup : ℕ → PMF ModulusDesc} {n : ℕ}
    (adversary : Encryption.Adversary) :
    Game.advantage
      (Encryption.publicKeyGame (qrIdealEnsemble setup n) encrypt adversary false n)
      (Encryption.publicKeyGame (qrIdealEnsemble setup n) encrypt adversary true n) ≤
      2 * Game.advantage (qrRealGame setup (qrDistinguisher adversary) n)
        (qrIdealGame setup (qrDistinguisher adversary) n) +
      2 / 2 ^ n + 2 * expectedNonUnitFraction ((setup n).map ModulusDesc.modulus) := by
  have hrep := Encryption.advantage_publicKeyGame_le
    (qrIdealEnsemble setup n) (qrRealEnsemble setup n) encrypt adversary n
  rw [distinguishingGame_qrIdealEnsemble, distinguishingGame_qrRealEnsemble,
    Game.advantage_comm (qrIdealGame _ _ n)] at hrep
  exact (hrep.trans (add_le_add le_rfl
    (advantage_publicKeyGame_qrPublicKeyLaw_le_nonUnits adversary))).trans_eq (add_assoc ..).symm

/-- Ideal-key-law step toward `indcpa_textbookGoldwasserMicali` and #5293 (after
[KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not verified; not the cited result):
when public keys are drawn from the exact uniform `QNR_N^{+1}` distribution
`qrIdealEnsemble setup n` rather than a key-generation algorithm, single-bit chosen-plaintext
advantage is at most twice `qrDistinguisher adversary`'s QR advantage plus `10 / 2 ^ n`. -/
theorem advantage_idealPublicKeyGame_le_qr {setup : ℕ → PMF ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.Adversary) :
    Game.advantage
      (Encryption.publicKeyGame (qrIdealEnsemble setup n) encrypt adversary false n)
      (Encryption.publicKeyGame (qrIdealEnsemble setup n) encrypt adversary true n) ≤
      2 * Game.advantage (qrRealGame setup (qrDistinguisher adversary) n)
        (qrIdealGame setup (qrDistinguisher adversary) n) +
      10 / 2 ^ n :=
  (advantage_idealPublicKeyGame_le_qr_nonUnits adversary).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (expectedNonUnitFraction_modulusDesc_le_of_size hsize) zero_le)).trans_eq (by ring))

/-! ### Blum-modulus Goldwasser–Micali: IND-CPA from quadratic residuosity alone -/

/-- Blum-modulus Goldwasser–Micali public key `⟨N, N - 1⟩`. Its public nonresidue `N - 1`
represents `-1`, which lies in `QNR_N^{+1}` for every Blum modulus
(`neg_one_mem_positiveNonresidues`). -/
def blumPublicKey (N : ℕ) : List Bool :=
  encProd encNat encNat (N, N - 1)

/-- `blumPublicKey N` is `⟨N, z⟩` for the unit `z = -1` modulo `N = p * q`. -/
theorem blumPublicKey_eq (d : ModulusDesc) :
    blumPublicKey (d.p * d.q) =
      encProd encNat encNat (d.p * d.q, (-1 : (ZMod (d.p * d.q))ˣ).val.val) := by
  rw [blumPublicKey, d.val_neg_one]

/-- **Blum-modulus Goldwasser–Micali key generation**: draw `d ← gen n` and output
`pk = blumPublicKey N` and `sk = ⟨p, q⟩` for `N = p * q`; encryption and decryption are `encrypt`
and `decrypt`. Unlike `keyGen`, nothing beyond the modulus is sampled: the public nonresidue `-1`
is computed from `N`, which is valid for Blum moduli (`KeyDesc.ofBlum`). -/
noncomputable def blumKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  return (blumPublicKey (d.p * d.q), encProd encNat encNat (d.p, d.q))

/-- `blumPublicKey` is computable in polynomial time. -/
theorem computableInPolyTime_blumPublicKey :
    ComputableInPolyTime blumPublicKey encNat encBits := by
  realize_ppt [blumPublicKey]

attribute [local fun_prop] computableInPolyTime_blumPublicKey

/-- `blumKeyGen gen` is uniformly strict PPT whenever the modulus sampler `gen` is. -/
theorem isPPTOn_blumKeyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (blumKeyGen gen) := by
  realize_ppt [blumKeyGen]

/-- **Perfect correctness of Blum-modulus Goldwasser–Micali encryption** whenever `gen n` draws
Blum moduli. -/
theorem decrypt_encrypt_blumKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (blumKeyGen gen n)).support)
    (m : Bool) {ct : List Bool} (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) :
    decrypt keys.2 ct = m := by
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact (KeyDesc.ofBlum d (hblum d hd)).decrypt_encrypt m
    (by simpa only [blumPublicKey, KeyDesc.ofBlum, KeyDesc.modulus] using hct)

/-- **Blum QR reduction distinguisher.** On a quadratic residuosity challenge `input = (N, y)`, run
message selection on `blumPublicKey N`, encrypt `m₀` honestly, multiply the ciphertext by `y` when
`m₀ ≠ m₁`, and return the adversary's guess. A quadratic residue `y` leaves a fresh encryption of
`m₀`. For a Blum modulus, `y ∈ QNR_N^{+1}` is `-1` times a square, so it turns the ciphertext into
a fresh encryption of `m₁` (`advantage_blumGame_le_qr`). -/
noncomputable def blumQRDistinguisher (adversary : Encryption.Adversary) (n : ℕ)
    (input : ℕ × ℕ) : ProbComp Bool := do
  let choice ← adversary.choose n (blumPublicKey input.1)
  let ct ← encrypt n (blumPublicKey input.1) choice.msg₀
  adversary.guess n choice.state
    (mulCiphertexts (blumPublicKey input.1) ct
      (encNat (if choice.msg₀ ^^ choice.msg₁ then input.2 else 1)))

/-- `blumQRDistinguisher adversary` is uniformly strict PPT whenever `adversary` is. -/
theorem isPPTOn_blumQRDistinguisher {adversary : Encryption.Adversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool
      (fun input => blumQRDistinguisher adversary input.1 input.2) := by
  realize_ppt [blumQRDistinguisher]

private noncomputable def blumIdealBody (adversary : Encryption.Adversary) (n : ℕ)
    (d : ModulusDesc) (bit : Bool) : Game := do
  let choice ← ProbComp.eval (adversary.choose n (blumPublicKey (d.p * d.q)))
  let ct ← idealEncrypt (d.p * d.q) (-1) (if bit then choice.msg₁ else choice.msg₀)
  ProbComp.eval (adversary.guess n choice.state ct)

private theorem advantage_blumQR_ideal_le_nonUnits (gen : ℕ → ProbComp ModulusDesc)
    (adversary : Encryption.Adversary) (n : ℕ)
    (S : ∀ d : ModulusDesc, Finset (ZMod (d.p * d.q))ˣ) [∀ d, Nonempty (S d)] (b : Bool)
    (h : ∀ d ∈ (ProbComp.eval (gen n)).support, ∀ y : S d,
      ∃ s, y.val = (if b then -1 else 1) * s ^ 2) :
    Game.advantage
      ((ProbComp.eval (gen n)).bind fun d => (PMF.uniformOfFintype (S d)).bind fun y =>
        ProbComp.eval (blumQRDistinguisher adversary n (d.p * d.q, y.val.val.val)))
      ((ProbComp.eval (gen n)).bind (blumIdealBody adversary n · b)) ≤
      1 / 2 ^ n +
        1 * expectedNonUnitFraction ((ProbComp.eval (gen n)).map ModulusDesc.modulus) := by
  refine advantage_bind_le_add_mul_expectedNonUnitFraction _ ModulusDesc.modulus _ 1 _ _
    fun d hd => ?_
  rw [← PMF.bind_const (PMF.uniformOfFintype (S d)) (blumIdealBody adversary n d b)]
  simp only [blumQRDistinguisher, blumIdealBody, pmf_norm]
  peel_binds y choice
  obtain ⟨s, hs⟩ := h d hd y
  have : Fact (1 < d.p * d.q) := ⟨d.one_lt_mul⟩
  have hw : (if choice.msg₀ ^^ choice.msg₁ then y.val.val.val else 1) =
      ((if b && (choice.msg₀ ^^ choice.msg₁) then -1 else 1) *
        (if choice.msg₀ ^^ choice.msg₁ then s else 1) ^ 2 : (ZMod (d.p * d.q))ˣ).val.val := by
    cases choice.msg₀ ^^ choice.msg₁ <;> cases b <;> simp [hs, ZMod.val_one]
  have hmsg : (if b then choice.msg₁ else choice.msg₀) =
      (choice.msg₀ ^^ (b && (choice.msg₀ ^^ choice.msg₁))) := by grind
  rw [hmsg, ← idealEncrypt_map_mulCiphertexts _ _ _ _ _ (d.p * d.q - 1), ← hw, PMF.bind_map,
    blumPublicKey_eq d, ← d.val_neg_one]
  simpa only [one_mul, Function.comp_def, ModulusDesc.modulus] using
    advantage_encrypt_idealEncrypt_le_nonUnits d n (-1) _ _

/-- **Quantitative IND-CPA bound for Blum-modulus Goldwasser–Micali without a prime bit-length
hypothesis.** When `gen n` draws Blum moduli, every adversary's IND-CPA advantage against
`(blumKeyGen gen, encrypt)` is at most the QR advantage of `blumQRDistinguisher adversary` relative
to `gen`, plus
`4 / 2 ^ n + 4 * expectedNonUnitFraction ((ProbComp.eval (gen n)).map ModulusDesc.modulus)`. -/
theorem advantage_blumGame_le_qr_nonUnits {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (blumKeyGen gen) encrypt adversary) n ≤
      Game.advantage
        (qrRealGame (fun n => ProbComp.eval (gen n)) (blumQRDistinguisher adversary) n)
        (qrIdealGame (fun n => ProbComp.eval (gen n)) (blumQRDistinguisher adversary) n) +
      4 / 2 ^ n +
      4 * expectedNonUnitFraction ((ProbComp.eval (gen n)).map ModulusDesc.modulus) := by
  have hgame (bit : Bool) :
      Game.advantage (ProbComp.eval (Encryption.game (blumKeyGen gen) encrypt adversary bit n))
        ((ProbComp.eval (gen n)).bind (blumIdealBody adversary n · bit)) ≤
        1 / 2 ^ n +
          1 * expectedNonUnitFraction ((ProbComp.eval (gen n)).map ModulusDesc.modulus) := by
    simp only [Encryption.eval_game_eq_publicKeyGame, Encryption.publicKeyGame,
      Encryption.publicKeyGameOn, ↓reduceIte, blumKeyGen, blumIdealBody, pmf_norm]
    refine advantage_bind_le_add_mul_expectedNonUnitFraction _ ModulusDesc.modulus _ 1 _ _
      fun d _ => ?_
    peel_binds choice
    rw [blumPublicKey_eq d]
    simpa only [one_mul] using advantage_encrypt_idealEncrypt_le_nonUnits d n (-1) _ _
  have hreal := advantage_blumQR_ideal_le_nonUnits gen adversary n
    (fun d => quadResidueSet d.p d.q) false fun _ _ y =>
      (Finset.mem_filter.mp y.property).2.imp fun s hs => by simp [hs, pow_two]
  have hideal := advantage_blumQR_ideal_le_nonUnits gen adversary n
    (fun d => positiveNonresidues d.p d.q) true fun d hd y =>
      (isSquare_mul_of_mem_positiveNonresidues d.p d.q d.ne_pq d.two_lt_p d.two_lt_q
        (neg_one_mem_positiveNonresidues d.p d.q (hblum d hd)) y.property).imp fun s hs => by
          simp [← hs, pow_two]
  simp only [qrRealGame, qrIdealGame, PMF.monad_bind_eq_bind]
  game_trans using [hgame false, hreal, le_rfl, hideal, hgame true]

/-- **Quantitative IND-CPA bound for Blum-modulus Goldwasser–Micali.** When `gen n` draws Blum
moduli with `n`-bit primes, every adversary's IND-CPA advantage against `(blumKeyGen gen, encrypt)`
is at most the QR advantage of `blumQRDistinguisher adversary` relative to `gen`, plus `20 / 2 ^ n`
for approximate unit sampling. -/
theorem advantage_blumGame_le_qr {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (blumKeyGen gen) encrypt adversary) n ≤
      Game.advantage
        (qrRealGame (fun n => ProbComp.eval (gen n)) (blumQRDistinguisher adversary) n)
        (qrIdealGame (fun n => ProbComp.eval (gen n)) (blumQRDistinguisher adversary) n) +
      20 / 2 ^ n :=
  (advantage_blumGame_le_qr_nonUnits hblum adversary).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (expectedNonUnitFraction_modulusDesc_le_of_size hsize) zero_le)).trans_eq (by ring))

/-- **IND-CPA security of Blum-modulus Goldwasser–Micali from quadratic residuosity.** Let `gen`
draw Blum moduli `N = p * q` (`p ≡ q ≡ 3 (mod 4)`) with `n`-bit primes. If quadratic residuosity
is hard relative to `gen`, then Goldwasser–Micali with public nonresidue `-1`
(`blumKeyGen gen`, `encrypt`) is single-bit `Encryption.INDCPA` against uniform strict-PPT
adversaries. These are the only premises; nothing is assumed about the key generator beyond its
modulus law. The reduction `blumQRDistinguisher` is certified strict PPT
(`isPPTOn_blumQRDistinguisher`), and the concrete bound is `advantage_blumGame_le_qr`.

This is the Blum-modulus variant of the Goldwasser–Micali security theorem of [KatzLindell2020],
Section 15.4.4 (locator not verified against the source). The textbook samples the public
nonresidue uniformly from `QNR_N^{+1}`; here it is `-1`, which needs Blum moduli and makes key
generation exactly the modulus draw. The modulus sampler `gen` is an arbitrary probabilistic
program: the theorem does not use its efficiency, which `isPPTOn_blumKeyGen` transfers to key
generation. -/
theorem indcpa_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (blumKeyGen gen) encrypt := by
  intro adversary hA
  have hD := hQR (blumQRDistinguisher adversary) (isPPTOn_blumQRDistinguisher hA)
  negligible using fun n => advantage_blumGame_le_qr (hblum n) (hsize n) adversary

/-! ### Multi-bit bitwise Goldwasser–Micali encryption and IND-CPA -/

/-- Encrypt each bit of `bits` independently with `encrypt n pk`. -/
noncomputable def encryptBits (n : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp (List (List Bool)) :=
  bits.mapM (encrypt n pk)

/-- Word-valued bitwise encryption for `Encryption.gameOn`: frame `encryptBits` via
`encList encBits` (definitionally `Encryption.bitwiseEncrypt encrypt`). -/
noncomputable def encryptWord (n : ℕ) (pk : List Bool) (bits : List Bool) :
    ProbComp (List Bool) :=
  encList encBits <$> encryptBits n pk bits

/-- Decrypt a list of Goldwasser–Micali ciphertexts bit-by-bit. -/
def decryptBits (sk : List Bool) (cts : List (List Bool)) : List Bool :=
  cts.map (decrypt sk)

/-- Word-valued bitwise decryption: split a framed ciphertext word via `frames` and decrypt each
bit (`Encryption.bitwiseDecrypt decrypt`). -/
def decryptWord (sk ct : List Bool) : List Bool :=
  Encryption.bitwiseDecrypt decrypt sk ct

/-- Componentwise homomorphic XOR of two ciphertext lists. -/
def xorCiphertexts (pk : List Bool) (cts₁ cts₂ : List (List Bool)) : List (List Bool) :=
  List.zipWith (mulCiphertexts pk) cts₁ cts₂

/-- `encryptWord` is uniformly strict PPT. -/
@[program_certificate]
theorem isPPTOn_encryptWord :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun ⟨n, pk, bits⟩ => encryptWord n pk bits) :=
  Encryption.isPPTOn_bitwiseEncrypt isPPTOn_encrypt

/-- `encryptBits` is uniformly strict PPT. -/
theorem isPPTOn_encryptBits :
    IsPPTOn (encKeyedInput encBits) (encList encBits)
      (fun ⟨n, pk, bits⟩ => encryptBits n pk bits) :=
  isPPTOn_iff_encoded.mpr isPPTOn_encryptWord

/-- `decryptWord sk` on a framed list of bit ciphertexts evaluates `decryptBits sk`. -/
@[simp] theorem decryptWord_encList (sk : List Bool) (cts : List (List Bool)) :
    decryptWord sk (encList encBits cts) = decryptBits sk cts :=
  Encryption.bitwiseDecrypt_encList decrypt sk cts

/-- `decryptWord` is computable in polynomial time. -/
theorem computableInPolyTime_decryptWord :
    ComputableInPolyTime (fun ⟨sk, ct⟩ => decryptWord sk ct)
      (encProd encBits encBits) encBits :=
  Encryption.computableInPolyTime_bitwiseDecrypt computableInPolyTime_decrypt

private theorem decryptBits_encryptBits_of_correct {n : ℕ} {pk sk : List Bool}
    (hcorrect : ∀ b ct, ct ∈ (ProbComp.eval (encrypt n pk b)).support → decrypt sk ct = b)
    (bits : List Bool) {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval (encryptBits n pk bits)).support) :
    decryptBits sk cts = bits := by
  rw [encryptBits, ProbComp.mem_support_mapM_iff] at hcts
  rw [decryptBits]
  induction hcts with
  | nil => rfl
  | cons hhead _ ih => simp only [List.map_cons, hcorrect _ _ hhead, ih]

/-- Perfect correctness of bitwise Goldwasser–Micali encryption on ciphertext lists. -/
theorem decryptBits_encryptBits {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (bits : List Bool) {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval (encryptBits n keys.1 bits)).support) :
    decryptBits keys.2 cts = bits :=
  decryptBits_encryptBits_of_correct (fun b _ h => decrypt_encrypt hkeys b h) bits hcts

/-- Componentwise XOR homomorphism of `xorCiphertexts` on supported `encryptBits` ciphertext lists:
decrypting `xorCiphertexts keys.1 cts₁ cts₂` recovers `List.zipWith Bool.xor bits₁ bits₂`. -/
theorem decryptBits_xorCiphertexts {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    {bits₁ bits₂ : List Bool} {cts₁ cts₂ : List (List Bool)}
    (hcts₁ : cts₁ ∈ (ProbComp.eval (encryptBits n keys.1 bits₁)).support)
    (hcts₂ : cts₂ ∈ (ProbComp.eval (encryptBits n keys.1 bits₂)).support) :
    decryptBits keys.2 (xorCiphertexts keys.1 cts₁ cts₂) =
      List.zipWith Bool.xor bits₁ bits₂ := by
  rw [encryptBits, ProbComp.mem_support_mapM_iff] at hcts₁ hcts₂
  rw [decryptBits, xorCiphertexts]
  induction hcts₁ generalizing bits₂ cts₂ with
  | nil => simp
  | cons hhead₁ _ ih =>
    cases hcts₂ with
    | nil => simp
    | cons hhead₂ htail₂ => simp [decrypt_mulCiphertexts hkeys hhead₁ hhead₂, ih htail₂]

/-- Perfect correctness of word-valued bitwise Goldwasser–Micali encryption (`encryptWord` /
`decryptWord`). -/
theorem decryptWord_encryptWord {gen : ℕ → ProbComp KeyDesc} {n : ℕ}
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptWord n keys.1 bits)).support) :
    decryptWord keys.2 ct = bits :=
  Encryption.bitwiseDecrypt_bitwiseEncrypt (fun b _ h => decrypt_encrypt hkeys b h) bits hct

/-- Perfect correctness of Blum-modulus bitwise Goldwasser–Micali encryption on ciphertext lists. -/
theorem decryptBits_encryptBits_blumKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (blumKeyGen gen n)).support)
    (bits : List Bool) {cts : List (List Bool)}
    (hcts : cts ∈ (ProbComp.eval (encryptBits n keys.1 bits)).support) :
    decryptBits keys.2 cts = bits :=
  decryptBits_encryptBits_of_correct
    (fun b _ h => decrypt_encrypt_blumKeyGen hblum hkeys b h) bits hcts

/-- Blum-modulus word-level round-trip correctness step (`blumKeyGen gen`, `encryptWord`,
`decryptWord`) whenever `gen n` draws Blum moduli. -/
theorem decryptWord_encryptWord_blumKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hblum : ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    {keys : List Bool × List Bool} (hkeys : keys ∈ (ProbComp.eval (blumKeyGen gen n)).support)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptWord n keys.1 bits)).support) :
    decryptWord keys.2 ct = bits :=
  Encryption.bitwiseDecrypt_bitwiseEncrypt
    (fun b _ h => decrypt_encrypt_blumKeyGen hblum hkeys b h) bits hct

/-- Encoded bit length of `blumPublicKey (p * q)` in terms of an upper bound `B` on `p.size` and
`q.size`. -/
theorem length_blumPublicKey_le {p q B : ℕ} (hp : p.size ≤ B) (hq : q.size ≤ B) :
    (blumPublicKey (p * q)).length ≤ 6 * B + 1 := by
  have hmul : p * q < 2 ^ (2 * B) :=
    (Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)).trans_eq (by rw [two_mul, pow_add])
  have hsizeN : (p * q).bits.length ≤ 2 * B := Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr hmul
  have hsizeSub : (p * q - 1).bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr ((Nat.sub_le _ _).trans_lt hmul)
  simp only [blumPublicKey, encProd_apply, List.length_append, length_delimit, encNat_apply]; omega

/-- Length-bounded bitwise `Encryption.INDCPAOn` for `(blumKeyGen gen, encryptWord)` for any unary
polynomial-time length cap `maxLen`, from `QuadraticResiduosityHard` on Blum moduli without any
prime-size upper bound. -/
theorem indcpaOn_validBoundedWords_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (blumKeyGen gen) encryptWord :=
  (indcpa_blumGoldwasserMicali hblum hsize hQR).indcpaOn_bitwiseEncrypt
    (Encryption.computableInPolyTime_validBoundedWords hmax)
    isPPTOn_encrypt hmax fun _ _ _ _ _ hv => by
      simpa only [Encryption.validBoundedWords, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq] using hv

/-- Blum-modulus multi-bit IND-CPA step toward #5293 (after [KatzLindell2020], Section 15.4.4 and
Exercise 15.12, locator not verified; not the textbook `QNR_N^{+1}` key-generator endpoint). Let
`gen` draw Blum moduli `N = p * q` (`p ≡ q ≡ 3 (mod 4)`) whose prime factors have bit-length at
least `n` and at most `sizeBound n` for a polynomially bounded function `sizeBound` (for example
`fun n => n + c`, `max · 5` for exact `n`-bit Blum primes at `n ≥ 5`, or the length cap of any
uniform strict-PPT modulus sampler `gen`). If quadratic residuosity is hard relative to `gen`, then
bitwise Goldwasser–Micali encryption with public nonresidue `-1` (`blumKeyGen gen`, `encryptWord`)
satisfies `Encryption.WordINDCPA` against all uniform strict-PPT word adversaries.

This combines `indcpa_blumGoldwasserMicali` with the certified single-bit-to-multi-bit hybrid
reduction step `Encryption.INDCPA.wordINDCPA_bitwiseEncrypt_of_publicKey_length_le`
(`Encryption.bitwiseToSingle`, `Encryption.isPPT_bitwiseToSingle`). The upper bound `hupper`
keeps public keys polynomially long in `n` (`length_blumPublicKey_le`), bounding the length of any
strict-PPT adversary's challenge words; `sizeBound` and `gen` need not be computable. -/
theorem wordINDCPA_blumGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hblum : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, IsBlumModulus d.p d.q)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (blumKeyGen gen) encryptWord := by
  refine (indcpa_blumGoldwasserMicali hblum hsize
    hQR).wordINDCPA_bitwiseEncrypt_of_publicKey_length_le
    (by fun_prop : PolynomiallyBounded (fun n => 6 * sizeBound n + 1)) (fun n keys hkeys => ?_)
    isPPTOn_encrypt
  supp_cases hkeys [blumKeyGen] with ⟨d, hd, rfl⟩
  exact length_blumPublicKey_le (hupper n d hd).1 (hupper n d hd).2

/-- Ideal bitwise encryption law on a bit list `bits`. -/
noncomputable def idealEncryptBits (N : ℕ) [NeZero N] (z : (ZMod N)ˣ) (bits : List Bool) :
    PMF (List (List Bool)) :=
  bits.mapM (idealEncrypt N z)

/-- When `IsSquare y`, `idealEncryptBits N y` agrees on any two equal-length bit lists. -/
theorem idealEncryptBits_eq_of_isSquare_of_length_eq (N : ℕ) [NeZero N] {y : (ZMod N)ˣ}
    (hy : IsSquare y) {m₀ m₁ : List Bool} (hlen : m₀.length = m₁.length) :
    idealEncryptBits N y m₀ = idealEncryptBits N y m₁ := by
  induction m₀ generalizing m₁ with
  | nil => cases m₁ <;> simp_all
  | cons b₀ bs₀ ih =>
    cases m₁ with
    | nil => simp at hlen
    | cons b₁ bs₁ =>
      simp only [idealEncryptBits, List.mapM_cons, pmf_norm, idealEncrypt_of_isSquare N hy,
        show bs₀.mapM (idealEncrypt N y) = bs₁.mapM (idealEncrypt N y) from ih (Nat.succ.inj hlen)]

/-- Statistical distance between `encryptBits` and `idealEncryptBits` is at most
`bits.length * (5 / 2 ^ n)` for a modulus with `n`-bit primes. -/
theorem advantage_encryptBits_idealEncryptBits_le (d : ModulusDesc) (n : ℕ)
    (hsize : n ≤ d.p.size ∧ n ≤ d.q.size) (y : (ZMod (d.p * d.q))ˣ) (bits : List Bool)
    (k : List (List Bool) → Game) :
    Game.advantage
      ((ProbComp.eval (encryptBits n
        (encProd encNat encNat (d.p * d.q, y.val.val)) bits)).bind k)
      ((idealEncryptBits (d.p * d.q) y bits).bind k) ≤
      (bits.length : ℝ≥0) * (5 / 2 ^ n) := by
  induction bits generalizing k with
  | nil => simp [encryptBits, idealEncryptBits, pmf_norm]
  | cons b bs ih =>
    simp only [encryptBits, idealEncryptBits, List.mapM_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, pmf_norm]
    refine (Game.advantage_triangle _ _ _).trans
      ((add_le_add (advantage_encrypt_idealEncrypt_le d n hsize y b _) ?_).trans_eq (add_comm ..))
    peel_binds ct
    exact ih fun cts => k (ct :: cts)

/-- Chosen-message experiment for `encryptWord` under a given public-key `PMF` law and
`Encryption.validBoundedWords maxLen`. -/
noncomputable abbrev publicKeyWordGame (maxLen : ℕ → ℕ) (keys : PMF (List Bool))
    (adversary : Encryption.WordAdversary) (bit : Bool) (n : ℕ) : Game :=
  Encryption.publicKeyGameOn (validBoundedWords maxLen) keys encryptWord adversary bit n

/-- **Multi-bit QR reduction distinguisher** via Goldwasser–Micali lossy public keys: the
public-key replacement distinguisher for `encryptWord` and `validBoundedWords maxLen`. -/
noncomputable def qrWordDistinguisher (maxLen : ℕ → ℕ) (adversary : Encryption.WordAdversary)
    (n : ℕ) (input : ℕ × ℕ) : ProbComp Bool :=
  Encryption.keyDistinguisherOn (validBoundedWords maxLen) encryptWord adversary n
    (encProd encNat encNat input)

/-- `qrWordDistinguisher maxLen adversary` is uniformly strict PPT whenever `maxLen` is unary
polynomial-time computable and `adversary` is strict PPT. -/
theorem isPPTOn_qrWordDistinguisher {maxLen : ℕ → ℕ}
    (hmax : ComputableInPolyTime maxLen encUnary encUnary)
    {adversary : Encryption.WordAdversary} (hA : adversary.IsPPT) :
    IsPPTOn encQRInput encBool
      (fun input => qrWordDistinguisher maxLen adversary input.1 input.2) := by
  have hD := (Encryption.isPPT_keyDistinguisherOn (computableInPolyTime_validBoundedWords hmax)
    isPPTOn_encryptWord hA).on
  realize_ppt [qrWordDistinguisher]

/-- Ideal-key-law step toward `wordINDCPA_textbookGoldwasserMicali` and #5293 (after
[KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not verified; not the cited result):
when public keys are drawn from the exact uniform `QNR_N^{+1}` distribution
`qrIdealEnsemble setup n` rather than a key-generation algorithm, chosen-plaintext advantage
against `encryptWord` on equal-length words of length at most `maxLen n` is at most twice
`qrWordDistinguisher maxLen adversary`'s QR advantage (independent of `maxLen n`) plus
`(10 * maxLen n) / 2 ^ n`. -/
theorem advantage_idealPublicKeyWordGame_le_qr (maxLen : ℕ → ℕ) {setup : ℕ → PMF ModulusDesc}
    {n : ℕ}
    (hsize : ∀ d ∈ (setup n).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.WordAdversary) :
    Game.advantage
      (publicKeyWordGame maxLen (qrIdealEnsemble setup n) adversary false n)
      (publicKeyWordGame maxLen (qrIdealEnsemble setup n) adversary true n) ≤
      2 * Game.advantage (qrRealGame setup (qrWordDistinguisher maxLen adversary) n)
        (qrIdealGame setup (qrWordDistinguisher maxLen adversary) n) +
      (10 * maxLen n : ℝ≥0) / 2 ^ n := by
  have hrep := Encryption.advantage_publicKeyGameOn_le (validBoundedWords maxLen)
    (qrIdealEnsemble setup n) (qrRealEnsemble setup n) encryptWord adversary n
  rw [distinguishingGame_qrIdealEnsemble, distinguishingGame_qrRealEnsemble,
    Game.advantage_comm (qrIdealGame _ _ n)] at hrep
  refine hrep.trans (add_le_add le_rfl ((advantage_publicKeyGameOn_qrRealEnsemble_le
    (validBoundedWords maxLen) setup encryptWord
    (fun d y m => (idealEncryptBits (d.p * d.q) y m).map (encList encBits)) adversary n
    ((maxLen n : ℝ≥0) * (5 / 2 ^ n)) (fun d y _ m₀ m₁ hv => by
      simp only [validBoundedWords, Bool.and_eq_true, beq_iff_eq] at hv
      simp only [idealEncryptBits_eq_of_isSquare_of_length_eq (d.p * d.q)
        (Finset.mem_filter.mp y.property).2 hv.1]) fun bit => ?_).trans_eq (by ring)))
  simp only [Encryption.publicKeyGameOn, qrRealEnsemble, encryptWord, pmf_norm]
  peel_binds d y choice
  split
  · rename_i hv
    simp only [validBoundedWords, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
    exact (advantage_encryptBits_idealEncryptBits_le d n (hsize d d_mem) y.val _ _).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by grind)) zero_le)
  · simp

/-! ### Necessity of `J_N(z) = +1`: polynomial-time Jacobi-symbol attack on `jacobiNegSet` -/

/-- Chosen-message adversary exploiting a public parameter `z` with Jacobi symbol `-1`:
challenge on `(false, true)`, save `undelimit pk`, and test `jacobiSym (ofBits ct) N = -1`. -/
def jacobiAttackAdversary : Encryption.Adversary where
  choose _ pk := pure { msg₀ := false, msg₁ := true, state := undelimit pk }
  guess _ state ct := pure (decide (jacobiSym (ofBits ct : ℤ) (ofBits state) = -1))

/-- `jacobiAttackAdversary` is a certified uniform strict-PPT `Encryption.Adversary`. -/
theorem jacobiAttackAdversary_isPPT : jacobiAttackAdversary.IsPPT where
  choose := by realize_ppt [jacobiAttackAdversary]
  guess := by realize_ppt [jacobiAttackAdversary]

/-- **Necessity of `z ∈ QNR_N^{+1}`** ([KatzLindell2020], Section 15.4.4): if `z ∈ jacobiNegSet p q`
(`J_N(z) = -1`), `jacobiAttackAdversary` distinguishes `encrypt` of `false` from `true` with exact
IND-CPA advantage `1` at every `n` without factoring `N`. -/
theorem advantage_jacobiAttackAdversary_eq_one (d : ModulusDesc)
    (z : (ZMod (d.p * d.q))ˣ) (hz : z ∈ jacobiNegSet d.p d.q) (n : ℕ) :
    let pk := encProd encNat encNat (d.p * d.q, z.val.val)
    Game.advantage
      (Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary false n)
      (Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary true n) = 1 := by
  intro pk
  simp only [jacobiNegSet, Finset.mem_filter, Finset.mem_univ, true_and] at hz
  have hgame (bit : Bool) :
      Encryption.publicKeyGame (PMF.pure pk) encrypt jacobiAttackAdversary bit n =
        PMF.pure bit := by
    simp only [Encryption.publicKeyGame, Encryption.publicKeyGameOn, ↓reduceIte,
      jacobiAttackAdversary, pk, encrypt, undelimit_encProd, dropDelimited_encProd,
      ofBits_encNat, pmf_norm]
    refine (congrArg _ (funext fun r => congrArg PMF.pure (a₂ := bit) ?_)).trans
      (PMF.bind_const _ _)
    rw [ciphertext, powMod_of_ne_zero (NeZero.ne _)]
    push_cast
    rw [← Nat.cast_mul d.p d.q, ← jacobiSym.mod_left, jacobiSym.mul_left, ← jacobiSym.mod_left,
      jacobiSym.sq_one' ((Int.gcd_natCast_natCast _ _).trans (coprime_unitOrOne _ r)), mul_one]
    cases bit
    · simp
    · simp only [↓reduceIte, ← jacobiSymbol_eq_jacobiSym, hz, decide_true]
  rw [hgame false, hgame true]
  exact NNReal.coe_injective (by simp [Game.succProbability])

end Cslib.Crypto.GoldwasserMicali
