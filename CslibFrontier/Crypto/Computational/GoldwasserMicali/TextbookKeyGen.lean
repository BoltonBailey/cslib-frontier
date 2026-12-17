/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
public import CslibFrontier.Crypto.Computational.GoldwasserMicali
public import CslibFrontier.Foundations.Data.Nat.ChineseRemainder
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Textbook Goldwasser–Micali `QNR_N^{+1}` key generation and IND-CPA security

Formalizes the strict-PPT textbook Goldwasser–Micali key generator over general distinct odd primes
`p ≠ q` (`ModulusDesc`, without restricting to Blum moduli `p ≡ q ≡ 3 (mod 4)`) and its single-bit
and bitwise multi-bit chosen-plaintext security steps toward #5293 from `QuadraticResiduosityHard`
alone, parameterized by a modulus generator `gen : ℕ → ProbComp ModulusDesc` (native prime-pair
modulus generation remains tracked in #5293 §3; after [KatzLindell2020], Section 15.4.4,
Construction 15.28 and Theorem 15.29, locator not verified, #5578):

* **Per-prime rejection sampling** (`isNonresidueModPrime`, `sampleNonresidueModPrime`): for an odd
  prime `p`, Euler's criterion tests non-squareness in `(ZMod p)ˣ` via
  `a ^ ((p - 1) / 2) mod p == p - 1` (`isNonresidueModPrime_eq_true_iff`). Because `(p - 1) / 2` of
  the `(p - 1)` units are quadratic nonresidues and `2 ^ (p.size - 1) ≤ p - 1`, a single
  `(encNat p).length`-bit fair-coin block accepts with probability at least `1 / 4` and has zero
  conditional modular bias. Running `3 * (n + 1)` blocks (`sampleNonresidueModPrime`) fails with
  probability at most `(27 / 64) ^ (n + 1) ≤ 1 / 2 ^ (n + 1)`
  (`toOuterMeasure_not_isNonresidueModPrime_le`) and is uniformly strict PPT
  (`isPPTOn_sampleNonresidueModPrime`).
* **Polynomial-time Chinese remainder recombination** (`textbookPublicKey`, `textbookKeyGen`):
  recombining `(z_p % p, z_q)` modulo `(p, q)` via `Cslib.crtCombine` and `BinaryGcd.modInv p q`
  produces a residue `< p * q` matching `(ZMod.unitsChineseRemainder _).symm` in
  `positiveNonresidues p q` (`QNR_N^{+1}`; `crtCombine_modInv_eq_unitsChineseRemainder_symm_val`,
  `exists_posNonresidue_crtCombine`, `KeyDesc.ofNonresidues`).
* **Statistical closeness and correctness**: for every modulus sampler `gen : ℕ → ProbComp
  ModulusDesc`, `(ProbComp.eval (textbookKeyGen gen n)).map Prod.fst` is within `1 / 2 ^ n`
  statistical distance (`CloseTo`) of the exact uniform law `qrIdealEnsemble`
  (`closeTo_textbookKeyGen_publicKeyLaw`), decryption succeeds deterministically whenever both
  rejection loops accept (`decrypt_encrypt_of_isNonresidueModPrime`,
  `decryptWord_encryptWord_of_isNonresidueModPrime`), and key generation produces a valid `KeyDesc`
  with probability at least `1 - 1 / 2 ^ n` (`toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le`,
  `closeTo_decrypt_encrypt_textbookKeyGen`, `closeTo_decryptWord_encryptWord_textbookKeyGen`).
* **Single-bit and multi-bit IND-CPA steps from `QuadraticResiduosityHard` alone**: combining
  `closeTo_textbookKeyGen_publicKeyLaw` with `advantage_idealPublicKeyGame_le_qr` and
  `advantage_idealPublicKeyWordGame_le_qr` proves quantitative bounds with factor-`2` QR loss
  independent of message length (`advantage_textbookGame_le_qr`,
  `advantage_textbookWordGame_le_qr`), single-bit `Encryption.INDCPA`
  (`indcpa_textbookGoldwasserMicali`), and multi-bit `Encryption.WordINDCPA`
  (`wordINDCPA_textbookGoldwasserMicali`) without any Blum-modulus or ideal-key hypothesis.

## Main definitions

* `Cslib.Crypto.GoldwasserMicali.isNonresidueModPrime`: Euler-criterion nonresidue test modulo an
  odd prime.
* `Cslib.Crypto.GoldwasserMicali.sampleNonresidueModPrime`: `3 * (n + 1)`-trial fair-bit
  block-rejection strict-PPT nonresidue sampler.
* `Cslib.Crypto.GoldwasserMicali.textbookPublicKey`,
  `Cslib.Crypto.GoldwasserMicali.textbookKeyGen`: CRT public-key encoder (`Cslib.crtCombine` with
  `BinaryGcd.modInv`) and textbook Goldwasser–Micali key generator.
* `Cslib.Crypto.GoldwasserMicali.KeyDesc.ofNonresidues`: valid `KeyDesc` constructed from accepted
  per-prime nonresidues (`@[expose]`, `KeyDesc.ofNonresidues_toModulusDesc`,
  `KeyDesc.ofNonresidues_z`).

## Main results

* `Cslib.Crypto.GoldwasserMicali.isNonresidueModPrime_eq_true_iff`,
  `Cslib.Crypto.GoldwasserMicali.toOuterMeasure_not_isNonresidueModPrime_le`: Euler's criterion
  characterization and `1 / 2 ^ (n + 1)` rejection-failure bound for `sampleNonresidueModPrime`.
* `Cslib.Crypto.GoldwasserMicali.crtCombine_modInv_eq_unitsChineseRemainder_symm_val`,
  `Cslib.Crypto.GoldwasserMicali.exists_posNonresidue_crtCombine`: unit-CRT and
  `positiveNonresidues` characterizations of `Cslib.crtCombine` with `BinaryGcd.modInv`.
* `Cslib.Crypto.GoldwasserMicali.computableInPolyTime_isNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.isPPTOn_sampleNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.isPPTOn_textbookKeyGen`: polynomial-time and uniform strict-PPT
  certificates.
* `Cslib.Crypto.GoldwasserMicali.decrypt_encrypt_of_isNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.decryptWord_encryptWord_of_isNonresidueModPrime`,
  `Cslib.Crypto.GoldwasserMicali.toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le`,
  `Cslib.Crypto.GoldwasserMicali.closeTo_decrypt_encrypt_textbookKeyGen`,
  `Cslib.Crypto.GoldwasserMicali.closeTo_decryptWord_encryptWord_textbookKeyGen`: conditional
  deterministic and statistical round-trip decryption correctness.
* `Cslib.Crypto.GoldwasserMicali.closeTo_textbookKeyGen_publicKeyLaw`: `1 / 2 ^ n` statistical
  closeness between `(ProbComp.eval (textbookKeyGen gen n)).map Prod.fst` and `qrIdealEnsemble`.
* `Cslib.Crypto.GoldwasserMicali.advantage_textbookGame_le_qr_nonUnits`,
  `Cslib.Crypto.GoldwasserMicali.advantage_textbookGame_le_qr`,
  `Cslib.Crypto.GoldwasserMicali.indcpa_textbookGoldwasserMicali`,
  `Cslib.Crypto.GoldwasserMicali.length_textbookPublicKey_le`,
  `Cslib.Crypto.GoldwasserMicali.advantage_textbookWordGame_le_qr`,
  `Cslib.Crypto.GoldwasserMicali.wordINDCPA_textbookGoldwasserMicali`: quantitative bounds and
  asymptotic single-bit and multi-bit IND-CPA security from `QuadraticResiduosityHard` alone.

## References

* [J. Katz, Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed.][KatzLindell2020],
  Section 15.4.4 (Construction 15.28 and Theorem 15.29; locator not verified).
-/

public section

namespace Cslib.Crypto.GoldwasserMicali

open Probability Turing.MultiTapeTM Encryption
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Euler-criterion nonresidue test and capped fair-bit rejection sampler -/

/-- Euler-criterion test for quadratic nonresidues modulo an odd prime `p`: returns `true` when
`0 < a < p` and `a ^ ((p - 1) / 2) mod p = p - 1`. -/
@[expose] def isNonresidueModPrime (p a : ℕ) : Bool :=
  decide (0 < a) && decide (a < p) && (powMod p a ((p - 1) / 2) == p - 1)

/-- Capped strict-PPT sampler for a quadratic nonresidue modulo `p` at security parameter `n`:
run `3 * (n + 1)` independent `(encNat p).length`-bit fair-coin rejection blocks testing
`isNonresidueModPrime p ∘ BitString.binaryValue`, returning `1` if all blocks reject. -/
noncomputable def sampleNonresidueModPrime (n p : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped
    (natPredRejectionSpec (encNat p).length (isNonresidueModPrime p)) 1 (3 * (n + 1))

/-- For an odd prime `p`, `isNonresidueModPrime p a` holds iff `a` is the canonical natural
representative of a non-square unit in `(ZMod p)ˣ`. -/
theorem isNonresidueModPrime_eq_true_iff {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℕ) :
    isNonresidueModPrime p a = true ↔
      ∃ u : (ZMod p)ˣ, ¬ IsSquare u ∧ u.val.val = a := by
  have hp_prime : Nat.Prime p := Fact.out
  have hp0 : p ≠ 0 := hp_prime.ne_zero
  have h1p : Fact (1 < p) := ⟨by omega⟩
  have hhalf : (p - 1) / 2 = p / 2 := by
    have := Nat.odd_iff.mp (hp_prime.odd_of_ne_two (by omega))
    omega
  have hneg1 : (-1 : ZMod p).val = p - 1 := by
    rw [ZMod.val_neg_of_ne_zero, ZMod.val_one]
  simp only [isNonresidueModPrime, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
    powMod_of_ne_zero hp0, hhalf]
  constructor
  · rintro ⟨⟨ha_pos, ha_lt⟩, hpow⟩
    have ha_ne : (a : ZMod p) ≠ 0 := by
      intro h0
      have hval := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt ha_lt, ZMod.val_zero] at hval
      omega
    let u : (ZMod p)ˣ := Units.mk0 (a : ZMod p) ha_ne
    refine ⟨u, ?_, ZMod.val_natCast_of_lt ha_lt⟩
    rintro ⟨r, hu_eq⟩
    have hu1 : u ^ (p / 2) = 1 :=
      (ZMod.euler_criterion_units p u).mp ⟨r, by rw [hu_eq, sq]⟩
    have hcast : ((a ^ (p / 2) % p : ℕ) : ZMod p) = 1 := by
      rw [ZMod.natCast_mod, Nat.cast_pow]
      exact congrArg Units.val hu1
    have hval := congrArg ZMod.val hcast
    rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), ZMod.val_one, hpow] at hval
    omega
  · rintro ⟨u, hnotsq, rfl⟩
    have hu_pos : 0 < u.val.val := Nat.pos_of_ne_zero fun h0 =>
      u.ne_zero ((ZMod.val_eq_zero u.val).mp h0)
    refine ⟨⟨hu_pos, u.val.val_lt⟩, ?_⟩
    have hne1 : u ^ (p / 2) ≠ 1 := by
      intro h1
      obtain ⟨r, hr⟩ := (ZMod.euler_criterion_units p u).mpr h1
      exact hnotsq ⟨r, by rw [← hr, sq]⟩
    have hm1 : (u.val : ZMod p) ^ (p / 2) = -1 :=
      (ZMod.pow_div_two_eq_neg_one_or_one p u.ne_zero).resolve_left fun h1 =>
        hne1 (Units.ext (by rwa [Units.val_pow_eq_pow_val]))
    have hmod : ((u.val.val ^ (p / 2) % p : ℕ) : ZMod p) = -1 := by
      rw [ZMod.natCast_mod, Nat.cast_pow, ZMod.natCast_zmod_val, hm1]
    have hval := congrArg ZMod.val hmod
    rwa [ZMod.val_natCast_of_lt (Nat.mod_lt _ (by omega)), hneg1] at hval

/-! ### Polynomial-time Chinese remainder recombination (`Cslib.crtCombine` + `BinaryGcd.modInv`) -/

/-- Encoded Goldwasser–Micali public key `⟨p * q, crtCombine p q (z_p % p) z_q (modInv p q)⟩` built
from prime factors `(p, q)` and per-prime residues `(z_p, z_q)`. -/
@[expose] def textbookPublicKey (p q z_p z_q : ℕ) : List Bool :=
  encProd encNat encNat (p * q, crtCombine p q (z_p % p) z_q (BinaryGcd.modInv p q))

/-- Textbook Goldwasser–Micali key generation (after [KatzLindell2020], Section 15.4.4,
Construction 15.28, locator not verified, #5578): draw `d ← gen n`, independently sample `z_p` and
`z_q` via capped fair-bit rejection sampling (`sampleNonresidueModPrime`), and output
`pk = textbookPublicKey d.p d.q z_p z_q` and `sk = ⟨d.p, d.q⟩`. -/
noncomputable def textbookKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  let z_p ← sampleNonresidueModPrime n d.p
  let z_q ← sampleNonresidueModPrime n d.q
  return (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q))

/-- Key pairs in the support of `textbookKeyGen gen n` arise from a supported `ModulusDesc` and
per-prime residues `(z_p, z_q)`. -/
theorem exists_of_mem_support_textbookKeyGen {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (textbookKeyGen gen n)).support) :
    ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ z_p z_q : ℕ,
      keys = (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q)) := by
  supp_cases hkeys [textbookKeyGen] with ⟨d, hd, z_p, _, z_q, _, rfl⟩
  exact ⟨d, hd, z_p, z_q, rfl⟩

/-- On canonical natural representatives of `(u_p, u_q) : (ZMod d.p)ˣ × (ZMod d.q)ˣ`,
`crtCombine d.p d.q (u_p.val.val % d.p) u_q.val.val (BinaryGcd.modInv d.p d.q)` computes the
canonical natural representative of `(ZMod.unitsChineseRemainder hcop).symm (u_p, u_q)`. -/
theorem crtCombine_modInv_eq_unitsChineseRemainder_symm_val (d : ModulusDesc)
    (hcop : d.p.Coprime d.q) (u_p : (ZMod d.p)ˣ) (u_q : (ZMod d.q)ˣ) :
    crtCombine d.p d.q (u_p.val.val % d.p) u_q.val.val (BinaryGcd.modInv d.p d.q) =
      ((ZMod.unitsChineseRemainder hcop).symm (u_p, u_q)).val.val := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  let u := (ZMod.unitsChineseRemainder hcop).symm (u_p, u_q)
  have hu : ZMod.unitsChineseRemainder hcop u = (u_p, u_q) :=
    (ZMod.unitsChineseRemainder hcop).apply_symm_apply (u_p, u_q)
  have h1 : u.val.val % d.p = u_p.val.val := by
    have hc : (ZMod.chineseRemainder hcop u.val).1 = u_p.val := by
      rw [← ZMod.coe_unitsChineseRemainder_fst hcop u, hu]
    rw [← ZMod.natCast_zmod_val u.val, map_natCast, Prod.fst_natCast] at hc
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hc
  have h2 : u.val.val % d.q = u_q.val.val := by
    have hc : (ZMod.chineseRemainder hcop u.val).2 = u_q.val := by
      rw [← ZMod.coe_unitsChineseRemainder_snd hcop u, hu]
    rw [← ZMod.natCast_zmod_val u.val, map_natCast, Prod.snd_natCast] at hc
    simpa only [ZMod.val_natCast] using congrArg ZMod.val hc
  have hinv : (BinaryGcd.modInv d.p d.q : ZMod d.q) * d.p = 1 := by
    have hm := BinaryGcd.mul_modInv_modEq_one d.prime_q.pos hcop
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, mul_comm] at hm
  exact crtCombine_eq u.val.val_lt
    ((Nat.mod_eq_of_lt u_p.val.val_lt).trans h1.symm) h2.symm _ hinv

/-- Combining accepted per-prime nonresidues `(z_p, z_q)` via `Cslib.crtCombine` and
`BinaryGcd.modInv` yields the canonical natural representative of an element of
`positiveNonresidues d.p d.q` (`QNR_N^{+1}`). -/
theorem exists_posNonresidue_crtCombine (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    ∃ u ∈ @positiveNonresidues d.p d.q ⟨d.prime_p⟩ ⟨d.prime_q⟩,
      u.val.val = crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q) := by
  have : Fact d.p.Prime := ⟨d.prime_p⟩
  have : Fact d.q.Prime := ⟨d.prime_q⟩
  obtain ⟨u_p, hnsq_p, rfl⟩ := (isNonresidueModPrime_eq_true_iff d.two_lt_p z_p).mp hp
  obtain ⟨u_q, hnsq_q, rfl⟩ := (isNonresidueModPrime_eq_true_iff d.two_lt_q z_q).mp hq
  have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
  let u := (ZMod.unitsChineseRemainder hcop).symm (u_p, u_q)
  refine ⟨u, ?_, (crtCombine_modInv_eq_unitsChineseRemainder_symm_val d hcop u_p u_q).symm⟩
  rw [mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop d.two_lt_p d.two_lt_q u,
    (ZMod.unitsChineseRemainder hcop).apply_symm_apply]
  exact ⟨hnsq_p, hnsq_q⟩

/-- Construct a valid `KeyDesc` (`z ∈ QNR_N^{+1}`) from `d : ModulusDesc` and any pair `(z_p, z_q)`
passing `isNonresidueModPrime`. -/
@[expose]
def KeyDesc.ofNonresidues (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    KeyDesc where
  toModulusDesc := d
  z := crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q)
  exists_posNonresidue := exists_posNonresidue_crtCombine d hp hq

/-- Underlying modulus descriptor of `KeyDesc.ofNonresidues d hp hq`. -/
@[simp]
theorem KeyDesc.ofNonresidues_toModulusDesc (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    (KeyDesc.ofNonresidues d hp hq).toModulusDesc = d :=
  rfl

/-- Public nonresidue `z` of `KeyDesc.ofNonresidues d hp hq`. -/
@[simp]
theorem KeyDesc.ofNonresidues_z (d : ModulusDesc) {z_p z_q : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true) :
    (KeyDesc.ofNonresidues d hp hq).z =
      crtCombine d.p d.q (z_p % d.p) z_q (BinaryGcd.modInv d.p d.q) :=
  rfl

/-! ### Polynomial-time and uniform strict-PPT certificates -/

attribute [local fun_prop] computableInPolyTime_powMod

/-- `isNonresidueModPrime` is computable in polynomial time on binary naturals. -/
theorem computableInPolyTime_isNonresidueModPrime {α : Type} {input : α ↪ List Bool}
    {p a : α → ℕ} (hp : ComputableInPolyTime p input encNat)
    (ha : ComputableInPolyTime a input encNat) :
    ComputableInPolyTime (fun x => isNonresidueModPrime (p x) (a x)) input encBool := by
  realize_ppt [isNonresidueModPrime]

attribute [local fun_prop] computableInPolyTime_isNonresidueModPrime

/-- `sampleNonresidueModPrime` is uniformly strict PPT for a unary security parameter and binary
modulus. -/
theorem isPPTOn_sampleNonresidueModPrime {α : Type} {input : α ↪ List Bool}
    {n p : α → ℕ} (hn : ComputableInPolyTime n input encUnary)
    (hp : ComputableInPolyTime p input encNat) :
    IsPPTOn input encNat (fun x => sampleNonresidueModPrime (n x) (p x)) := by
  refine isPPTOn_sampleBlockCapped (by realize_ppt) (by realize_ppt [natPredRejectionSpec]) ?_
    (.const 1)
  exact ComputableInPolyTime.ite (by realize_ppt)
    ((ComputableInPolyTime.optionSome encNat).comp (by realize_ppt)) (.const none)

attribute [local fun_prop] isPPTOn_sampleNonresidueModPrime

/-- `textbookKeyGen gen` is uniformly strict PPT whenever the modulus sampler `gen` is. -/
theorem isPPTOn_textbookKeyGen {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (textbookKeyGen gen) := by
  have _ := computableInPolyTime_modulusDesc_p
  have _ := computableInPolyTime_modulusDesc_q
  realize_ppt [textbookKeyGen, textbookPublicKey]

/-! ### Rejection-sampling law, `1 / 2 ^ n` closeness to `qrIdealEnsemble`, and correctness -/

open Classical in
private def primeNonresidues (p : ℕ) [NeZero p] : Finset (ZMod p)ˣ :=
  Finset.univ.filter fun u => ¬ IsSquare u

private theorem mem_primeNonresidues {p : ℕ} [NeZero p] {u : (ZMod p)ˣ} :
    u ∈ primeNonresidues p ↔ ¬ IsSquare u := by
  classical
  simp [primeNonresidues]

private theorem two_mul_card_primeNonresidues {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    2 * (primeNonresidues p).card = p - 1 := by
  have hp_prime : Nat.Prime p := Fact.out
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp_prime]
  rw [primeNonresidues, ZMod.card_nonsquares_units p hp, ZMod.two_mul_card_squares_units p hp,
    hcard]

private theorem card_primeNonresidues {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (primeNonresidues p).card = (p - 1) / 2 := by
  have h := two_mul_card_primeNonresidues hp
  omega

private theorem primeNonresidues_nonempty {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (primeNonresidues p).Nonempty := by
  rw [← Finset.card_pos, card_primeNonresidues hp]
  omega

private noncomputable def primeNonresidueLaw (p : ℕ) [Fact p.Prime] (hp : 2 < p) : PMF ℕ :=
  letI : Nonempty (primeNonresidues p) := (primeNonresidues_nonempty hp).to_subtype
  (PMF.uniformOfFintype (primeNonresidues p)).map fun u => u.val.val.val

private theorem primeNonresidues_injOn (p : ℕ) [NeZero p] :
    Set.InjOn (fun u : (ZMod p)ˣ => u.val.val) (primeNonresidues p) := by
  intro u _ v _ huv; dsimp only at huv; ext
  rw [← ZMod.natCast_zmod_val u.val, ← ZMod.natCast_zmod_val v.val, huv]

private theorem primeNonresidues_lt_two_pow {p : ℕ} [NeZero p] :
    ∀ u ∈ primeNonresidues p, u.val.val < 2 ^ (encNat p).length := fun u _ => by
  rw [encNat_apply, Nat.size_eq_bits_len]
  exact lt_trans u.val.val_lt (Nat.lt_size_self p)

private theorem isNonresidueModPrime_iff_mem {p : ℕ} [Fact p.Prime] (hp : 2 < p) (a : ℕ) :
    isNonresidueModPrime p a = true ↔ ∃ u ∈ primeNonresidues p, u.val.val = a := by
  rw [isNonresidueModPrime_eq_true_iff hp]
  simp only [mem_primeNonresidues]

private theorem rejectProb_qnrRejectionSpec_le {p : ℕ} [Fact p.Prime] (hp : 2 < p) :
    (natPredRejectionSpec (encNat p).length (isNonresidueModPrime p)).rejectProb ≤
      ((3 / 4 : ℝ≥0) : ℝ≥0∞) := by
  have hsize_ge : 2 ≤ p.size := Nat.lt_size.mpr (by omega : 2 ^ 1 ≤ p)
  have hpow_le_p : 2 ^ (p.size - 1) ≤ p := Nat.lt_size.mp (by omega : p.size - 1 < p.size)
  have hpow_ne_p : 2 ^ (p.size - 1) ≠ p := by
    intro heq
    have hdvd : 2 ∣ 2 ^ (p.size - 1) := dvd_pow_self 2 (by omega)
    rw [heq] at hdvd
    rcases (Nat.dvd_prime Fact.out).mp hdvd with h2 | h2 <;> omega
  have htwo_card := two_mul_card_primeNonresidues hp
  have hfour : 2 ^ (encNat p).length ≤ 4 * (primeNonresidues p).card := by
    rw [encNat_apply, Nat.size_eq_bits_len]
    have hsplit : 2 ^ p.size = 2 * 2 ^ (p.size - 1) := by
      conv_lhs => rw [show p.size = (p.size - 1) + 1 by omega, pow_succ']
    omega
  simpa using rejectProb_natPredRejectionSpec_le (primeNonresidues_injOn p)
    primeNonresidues_lt_two_pow (isNonresidueModPrime_iff_mem hp) (k := 4) (by norm_num) hfour

private theorem closeTo_sampleNonresidueModPrime {p : ℕ} [Fact p.Prime] (hp : 2 < p) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleNonresidueModPrime n p)) (primeNonresidueLaw p hp)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have : Nonempty (primeNonresidues p) := (primeNonresidues_nonempty hp).to_subtype
  have hcube : ((3 / 4 : ℝ≥0) : ℝ≥0∞) ^ 3 ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) := by
    rw [← ENNReal.coe_pow, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    push_cast
    norm_num
  have hpow :
      (natPredRejectionSpec (encNat p).length (isNonresidueModPrime p)).rejectProb ^
        (3 * (n + 1)) ≤ ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
    calc
      _ ≤ ((3 / 4 : ℝ≥0) : ℝ≥0∞) ^ (3 * (n + 1)) :=
          pow_le_pow_left (rejectProb_qnrRejectionSpec_le hp) _
      _ = (((3 / 4 : ℝ≥0) : ℝ≥0∞) ^ 3) ^ (n + 1) := pow_mul _ 3 (n + 1)
      _ ≤ ((1 / 2 : ℝ≥0) : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left hcube (n + 1)
      _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by rw [← ENNReal.coe_pow, one_div_pow]
  rw [sampleNonresidueModPrime, ProbComp.eval_sampleBlockCapped]
  exact ((natPredRejectionSpec (encNat p).length (isNonresidueModPrime p)).closeTo_runCapped
    (singleLaw_natPredRejectionSpec_eq_mul (primeNonresidues_injOn p)
      primeNonresidues_lt_two_pow (isNonresidueModPrime_iff_mem hp))
    1 (3 * (n + 1))).mono hpow

/-- At security parameter `n`, `sampleNonresidueModPrime n p` fails to output a quadratic
nonresidue modulo `p` (`isNonresidueModPrime p a = false`) with probability at most
`1 / 2 ^ (n + 1)`. -/
theorem toOuterMeasure_not_isNonresidueModPrime_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (n : ℕ) :
    (ProbComp.eval (sampleNonresidueModPrime n p)).toOuterMeasure
      {a | isNonresidueModPrime p a = false} ≤ ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hclose := closeTo_sampleNonresidueModPrime hp n {a | isNonresidueModPrime p a = false}
  have htarget0 : (primeNonresidueLaw p hp).toOuterMeasure
      {a | isNonresidueModPrime p a = false} = 0 :=
    Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _ fun a ha hm => by
      simp only [primeNonresidueLaw, PMF.mem_support_map_iff] at ha
      obtain ⟨u, _, rfl⟩ := ha
      have htrue := (isNonresidueModPrime_iff_mem hp _).mpr ⟨u.val, u.property, rfl⟩
      rw [Set.mem_ofPred_eq.mp hm] at htrue
      exact Bool.false_ne_true htrue
  simpa only [htarget0, zero_add] using hclose

private theorem one_div_two_pow_succ_add (n : ℕ) :
    ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) + ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) =
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  rw [← ENNReal.coe_add]
  congr 1
  rw [pow_succ]; ring

/-- Statistical closeness of `textbookKeyGen gen` to `qrIdealEnsemble` (after [KatzLindell2020],
Section 15.4.4, Construction 15.28, locator not verified): for any modulus sampler
`gen : ℕ → ProbComp ModulusDesc` (without any Blum or bit-length hypothesis), the public-key
marginal of `textbookKeyGen gen n` is within `1 / 2 ^ n` statistical distance (`CloseTo`) of the
exact uniform `QNR_N^{+1}` law `qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n`. -/
theorem closeTo_textbookKeyGen_publicKeyLaw (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    CloseTo ((ProbComp.eval (textbookKeyGen gen n)).map Prod.fst)
      (qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  have hperModulus (d : ModulusDesc) :
      CloseTo
        ((ProbComp.eval (sampleNonresidueModPrime n d.p)).bind fun z_p =>
          (ProbComp.eval (sampleNonresidueModPrime n d.q)).map fun z_q =>
            textbookPublicKey d.p d.q z_p z_q)
        ((PMF.uniformOfFintype (positiveNonresidues d.p d.q)).map fun z =>
          encProd encNat encNat (d.p * d.q, z.val.val.val))
        ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    have : Nonempty (primeNonresidues d.p) := (primeNonresidues_nonempty d.two_lt_p).to_subtype
    have : Nonempty (primeNonresidues d.q) := (primeNonresidues_nonempty d.two_lt_q).to_subtype
    have hcop : d.p.Coprime d.q := (Nat.coprime_primes d.prime_p d.prime_q).mpr d.ne_pq
    let e : primeNonresidues d.p × primeNonresidues d.q ≃ positiveNonresidues d.p d.q :=
      { toFun := fun pq =>
          ⟨(ZMod.unitsChineseRemainder hcop).symm (pq.1.val, pq.2.val), by
            rw [mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
                d.two_lt_p d.two_lt_q,
              (ZMod.unitsChineseRemainder hcop).apply_symm_apply]
            exact ⟨mem_primeNonresidues.mp pq.1.property, mem_primeNonresidues.mp pq.2.property⟩⟩
        invFun := fun u =>
          have hu := (mem_positiveNonresidues_iff_unitsChineseRemainder d.p d.q hcop
            d.two_lt_p d.two_lt_q u.val).mp u.property
          (⟨(ZMod.unitsChineseRemainder hcop u.val).1, mem_primeNonresidues.mpr hu.1⟩,
           ⟨(ZMod.unitsChineseRemainder hcop u.val).2, mem_primeNonresidues.mpr hu.2⟩)
        left_inv := fun ⟨⟨u_p, hp_mem⟩, ⟨u_q, hq_mem⟩⟩ => by
          ext <;> simp [(ZMod.unitsChineseRemainder hcop).apply_symm_apply]
        right_inv := fun ⟨u, hu_mem⟩ => by
          ext
          exact congrArg Units.val ((ZMod.unitsChineseRemainder hcop).symm_apply_apply u) }
    have hideal_eq :
        ((primeNonresidueLaw d.p d.two_lt_p).bind fun z_p =>
          (primeNonresidueLaw d.q d.two_lt_q).map fun z_q =>
            textbookPublicKey d.p d.q z_p z_q) =
        ((PMF.uniformOfFintype (positiveNonresidues d.p d.q)).map fun z =>
          encProd encNat encNat (d.p * d.q, z.val.val.val)) := by
      simp only [primeNonresidueLaw, PMF.bind_map, PMF.map_comp, Function.comp_def,
        textbookPublicKey]
      have hbody :
          (fun u_p : primeNonresidues d.p =>
            (PMF.uniformOfFintype (primeNonresidues d.q)).map fun u_q : primeNonresidues d.q =>
              encProd encNat encNat
                (d.p * d.q, crtCombine d.p d.q (u_p.val.val.val % d.p) u_q.val.val.val
                  (BinaryGcd.modInv d.p d.q))) =
          (fun u_p : primeNonresidues d.p =>
            (PMF.uniformOfFintype (primeNonresidues d.q)).bind fun u_q : primeNonresidues d.q =>
              PMF.pure (encProd encNat encNat (d.p * d.q, (e (u_p, u_q)).val.val.val))) := by
        funext u_p
        rw [PMF.map]
        congr 1; funext u_q
        rw [Function.comp_apply,
          crtCombine_modInv_eq_unitsChineseRemainder_symm_val d hcop u_p.val u_q.val]
        rfl
      rw [hbody, Probability.PMF.uniformOfFintype_bind_bind_equiv e
        (fun z => PMF.pure (encProd encNat encNat (d.p * d.q, z.val.val.val)))]
      rfl
    rw [← hideal_eq, ← one_div_two_pow_succ_add n]
    exact CloseTo.bind (closeTo_sampleNonresidueModPrime d.two_lt_p n) fun z_p _ =>
      (closeTo_sampleNonresidueModPrime d.two_lt_q n).map _
  have hrew : (ProbComp.eval (textbookKeyGen gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (sampleNonresidueModPrime n d.p)).bind fun z_p =>
          (ProbComp.eval (sampleNonresidueModPrime n d.q)).map fun z_q =>
            textbookPublicKey d.p d.q z_p z_q := by
    simp only [textbookKeyGen, pmf_norm, PMF.map, Function.comp_def]
  have hpub : qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n =
      (ProbComp.eval (gen n)).bind fun d =>
        (PMF.uniformOfFintype (positiveNonresidues d.p d.q)).map fun z =>
          encProd encNat encNat (d.p * d.q, z.val.val.val) := rfl
  rw [hrew, hpub]
  exact CloseTo.bind_right (ProbComp.eval (gen n)) fun d _ => hperModulus d

/-! ### Conditional deterministic and statistical decryption correctness -/

/-- Deterministic conditional correctness for 1-bit encryption: whenever `z_p` and `z_q` satisfy
`isNonresidueModPrime` for `d : ModulusDesc`, every supported ciphertext of `encrypt` under
`textbookPublicKey d.p d.q z_p z_q` decrypts to `m`. -/
theorem decrypt_encrypt_of_isNonresidueModPrime (d : ModulusDesc) {z_p z_q n : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true)
    (m : Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n (textbookPublicKey d.p d.q z_p z_q) m)).support) :
    decrypt (encProd encNat encNat (d.p, d.q)) ct = m := by
  let k := KeyDesc.ofNonresidues d hp hq
  have hpk : textbookPublicKey d.p d.q z_p z_q = encProd encNat encNat (k.modulus, k.z) := rfl
  have hsk : encProd encNat encNat (d.p, d.q) = encProd encNat encNat (k.p, k.q) := rfl
  rw [hpk] at hct
  rw [hsk]
  exact k.decrypt_encrypt m hct

/-- Deterministic conditional correctness for bitwise multi-bit encryption: whenever `z_p` and
`z_q` satisfy `isNonresidueModPrime` for `d : ModulusDesc`, every supported ciphertext of
`encryptWord` under `textbookPublicKey d.p d.q z_p z_q` decrypts to `bits`. -/
theorem decryptWord_encryptWord_of_isNonresidueModPrime (d : ModulusDesc) {z_p z_q n : ℕ}
    (hp : isNonresidueModPrime d.p z_p = true) (hq : isNonresidueModPrime d.q z_q = true)
    (bits : List Bool) {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encryptWord n (textbookPublicKey d.p d.q z_p z_q) bits)).support) :
    decryptWord (encProd encNat encNat (d.p, d.q)) ct = bits :=
  Encryption.bitwiseDecrypt_bitwiseEncrypt
    (fun b _ h => decrypt_encrypt_of_isNonresidueModPrime d hp hq b h) bits hct

/-- Over `keys ← textbookKeyGen gen n`, the probability that `keys` fails to arise from a valid
`KeyDesc` (`z ∈ QNR_N^{+1}`) is at most `1 / 2 ^ n`. Outside that `1 / 2 ^ n` rejection tail, every
1-bit and multi-bit encryption under `keys.1` decrypts deterministically with zero error under
`keys.2`. -/
theorem toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le
    (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    (ProbComp.eval (textbookKeyGen gen n)).toOuterMeasure
      {keys | ¬ ∃ k : KeyDesc,
        keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))} ≤
      ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let bad : Set (List Bool × List Bool) :=
    {keys | ¬ ∃ k : KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
  have hper (d : ModulusDesc) :
      (((ProbComp.eval (sampleNonresidueModPrime n d.p)).bind fun z_p =>
        (ProbComp.eval (sampleNonresidueModPrime n d.q)).bind fun z_q =>
          PMF.pure (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q)))
        ).toOuterMeasure bad ≤ ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    rw [← one_div_two_pow_succ_add n]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
      {z_p | isNonresidueModPrime d.p z_p = false} bad
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) ?_).trans
      (add_le_add (toOuterMeasure_not_isNonresidueModPrime_le d.two_lt_p n) le_rfl)
    intro z_p _ hzp_good
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _
      {z_q | isNonresidueModPrime d.q z_q = false} bad 0 ?_).trans ?_
    · intro z_q _ hzq_good
      have hnot_bad :
          (textbookPublicKey d.p d.q z_p z_q, encProd encNat encNat (d.p, d.q)) ∉ bad :=
        fun hbad => hbad ⟨KeyDesc.ofNonresidues d (Bool.eq_true_of_not_eq_false hzp_good)
          (Bool.eq_true_of_not_eq_false hzq_good), rfl⟩
      rw [PMF.toOuterMeasure_pure_apply, ite_eq_right hnot_bad]
    · exact (add_zero _).trans_le (toOuterMeasure_not_isNonresidueModPrime_le d.two_lt_q n)
  simp only [textbookKeyGen, ProbComp.eval_bind, ProbComp.eval_pure]
  rw [PMF.toOuterMeasure_bind_apply]
  refine (tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (hper d) zero_le).trans_eq ?_
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

private theorem closeTo_roundTrip_textbookKeyGen {Msg : Type}
    (encProg : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decFn : List Bool → List Bool → Msg)
    (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) (msg : Msg)
    (hcorrect : ∀ (k : KeyDesc) {ct : List Bool},
      ct ∈ (ProbComp.eval (encProg n (encProd encNat encNat (k.modulus, k.z)) msg)).support →
      decFn (encProd encNat encNat (k.p, k.q)) ct = msg) :
    CloseTo
      (ProbComp.eval (do
        let keys ← textbookKeyGen gen n
        let ct ← encProg n keys.1 msg
        return decFn keys.2 ct))
      (PMF.pure msg) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  let good : Set (List Bool × List Bool) :=
    {keys | ∃ k : KeyDesc,
      keys = (encProd encNat encNat (k.modulus, k.z), encProd encNat encNat (k.p, k.q))}
  rw [ProbComp.eval_bind, closeTo_pure_iff]
  refine (Probability.PMF.toOuterMeasure_bind_failure_le
    (ProbComp.eval (textbookKeyGen gen n))
    (fun keys => ProbComp.eval (do let ct ← encProg n keys.1 msg; return decFn keys.2 ct))
    good {msg}ᶜ 0 ?_).trans ?_
  · rintro keys _ ⟨k, hkeq⟩
    obtain ⟨hpk, hsk⟩ := Prod.ext_iff.mp hkeq
    rw [nonpos_iff_eq_zero]
    refine Cslib.Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
      fun out hout hm => ?_
    rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hout
    obtain ⟨ct, hct, hout_eq⟩ := hout
    rw [ProbComp.eval_pure, PMF.support_pure, Set.mem_singleton_iff] at hout_eq
    rw [hpk] at hct
    exact hm (by rw [hout_eq, hsk, hcorrect k hct]; rfl)
  · rw [add_zero]
    exact toOuterMeasure_not_exists_keyDesc_textbookKeyGen_le gen n

/-- Statistical round-trip decryption correctness for 1-bit Goldwasser–Micali under
`textbookKeyGen gen`: for every message bit `m`, generating keys and encrypting `m` decrypts to
`m` up to at most `1 / 2 ^ n` statistical distance (`CloseTo`). -/
theorem closeTo_decrypt_encrypt_textbookKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    (m : Bool) :
    CloseTo
      (ProbComp.eval (do
        let keys ← textbookKeyGen gen n
        let ct ← encrypt n keys.1 m
        return decrypt keys.2 ct))
      (PMF.pure m) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
  closeTo_roundTrip_textbookKeyGen encrypt decrypt gen n m fun k _ hct => k.decrypt_encrypt m hct

/-- Statistical round-trip decryption correctness for bitwise multi-bit Goldwasser–Micali under
`textbookKeyGen gen`: for every bit word `bits`, generating keys and encrypting `bits` with
`encryptWord` decrypts via `decryptWord` to `bits` up to at most `1 / 2 ^ n` statistical distance
(`CloseTo`). -/
theorem closeTo_decryptWord_encryptWord_textbookKeyGen (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    (bits : List Bool) :
    CloseTo
      (ProbComp.eval (do
        let keys ← textbookKeyGen gen n
        let ct ← encryptWord n keys.1 bits
        return decryptWord keys.2 ct))
      (PMF.pure bits) ((1 / 2 ^ n : ℝ≥0) : ℝ≥0∞) :=
  closeTo_roundTrip_textbookKeyGen encryptWord decryptWord gen n bits fun k _ hct =>
    Encryption.bitwiseDecrypt_bitwiseEncrypt (fun b _ h => k.decrypt_encrypt b h) bits hct

/-! ### Single-bit and multi-bit IND-CPA security from `QuadraticResiduosityHard` alone -/

/-- Quantitative single-bit IND-CPA bound for `(textbookKeyGen gen, encrypt)` without a prime
bit-length hypothesis: every adversary's IND-CPA advantage is at most twice
`qrDistinguisher adversary`'s QR advantage plus
`4 / 2 ^ n + 2 * expectedNonUnitFraction ((ProbComp.eval (gen n)).map ModulusDesc.modulus)`
(`2 / 2 ^ n + 2 * E[nonUnitFraction]` from unit sampling and `2 / 2 ^ n` from capped `QNR_N^{+1}`
key generation). -/
theorem advantage_textbookGame_le_qr_nonUnits {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (textbookKeyGen gen) encrypt adversary) n ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n) +
      4 / 2 ^ n +
      2 * expectedNonUnitFraction ((ProbComp.eval (gen n)).map ModulusDesc.modulus) := by
  let ideal (bit : Bool) :=
    Encryption.publicKeyGame (qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n)
      encrypt adversary bit n
  have hhop (bit : Bool) :
      Game.advantage
        (ProbComp.eval (Encryption.game (textbookKeyGen gen) encrypt adversary bit n))
        (ideal bit) ≤ 1 / 2 ^ n := by
    rw [Encryption.eval_game_eq_publicKeyGame]
    exact Game.advantage_bind_le_of_closeTo (closeTo_textbookKeyGen_publicKeyLaw gen n) _
  game_trans using [hhop false, advantage_idealPublicKeyGame_le_qr_nonUnits adversary, hhop true]

/-- Quantitative single-bit IND-CPA step for `(textbookKeyGen gen, encrypt)` (after
[KatzLindell2020], Section 15.4.4, Theorem 15.29, locator not verified): when `gen n` draws
distinct odd primes of at least `n` bits, every adversary's IND-CPA advantage is at most twice
`qrDistinguisher adversary`'s QR advantage plus `12 / 2 ^ n` (`10 / 2 ^ n` from unit sampling and
`2 / 2 ^ n` from capped `QNR_N^{+1}` key generation). -/
theorem advantage_textbookGame_le_qr {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.Adversary) :
    Encryption.advantage (Encryption.game (textbookKeyGen gen) encrypt adversary) n ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k)) (qrDistinguisher adversary) n) +
      12 / 2 ^ n :=
  (advantage_textbookGame_le_qr_nonUnits adversary).trans
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (expectedNonUnitFraction_modulusDesc_le_of_size hsize) zero_le)).trans_eq (by ring))

/-- Single-bit IND-CPA step toward #5293 for textbook Goldwasser–Micali encryption
(`textbookKeyGen gen`, `encrypt`) from `QuadraticResiduosityHard` alone, parameterized by a modulus
generator `gen : ℕ → ProbComp ModulusDesc` (native modulus generation tracked in #5293 §3; after
[KatzLindell2020], Section 15.4.4, Construction 15.28 and Theorem 15.29, locator not verified,
#5578). Let `gen` draw distinct odd `n`-bit primes (`ModulusDesc`, with no Blum restriction). If
quadratic residuosity is hard relative to `gen`, then `(textbookKeyGen gen, encrypt)` satisfies
`Encryption.INDCPA` against all uniform strict-PPT adversaries. Neither indistinguishability of keys
from an ideal law nor computability of `gen` is assumed. -/
theorem indcpa_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.INDCPA (textbookKeyGen gen) encrypt := by
  intro adversary hA
  have hD := hQR (qrDistinguisher adversary) (isPPTOn_qrDistinguisher hA)
  negligible using fun n => advantage_textbookGame_le_qr (hsize n) adversary

/-- Encoded bit length of `textbookPublicKey p q z_p z_q` in terms of an upper bound `B` on
`p.size` and `q.size`, valid for all `z_p, z_q : ℕ` whenever `0 < p` and `0 < q`. -/
theorem length_textbookPublicKey_le {p q B : ℕ} (hp_pos : 0 < p) (hq_pos : 0 < q)
    (hp : p.size ≤ B) (hq : q.size ≤ B) (z_p z_q : ℕ) :
    (textbookPublicKey p q z_p z_q).length ≤ 6 * B + 1 := by
  have hmul : p * q < 2 ^ (2 * B) := by
    calc p * q < 2 ^ B * 2 ^ B := Nat.mul_lt_mul'' (Nat.size_le.mp hp) (Nat.size_le.mp hq)
      _ = 2 ^ (2 * B) := by rw [two_mul, pow_add]
  have hlt : crtCombine p q (z_p % p) z_q (BinaryGcd.modInv p q) < p * q :=
    crtCombine_lt (Nat.mod_lt _ hp_pos) hq_pos _ _
  have hsizeN : (p * q).bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr hmul
  have hsizeZ : (crtCombine p q (z_p % p) z_q (BinaryGcd.modInv p q)).bits.length ≤ 2 * B :=
    Nat.size_eq_bits_len _ ▸ Nat.size_le.mpr (lt_trans hlt hmul)
  simp only [textbookPublicKey, encProd_apply, List.length_append, length_delimit, encNat_apply]
  omega

/-- Quantitative multi-bit IND-CPA step for `(textbookKeyGen gen, encryptWord)` on bounded-length
words (after [KatzLindell2020], Section 15.4.4, locator not verified, #5578): via lossy
quadratic-residue public keys, bitwise encryption of equal-length words of length at most
`maxLen n` reduces to `QuadraticResiduosityHard` with **factor-`2` loss** (independent of
`maxLen n`) plus `(10 * maxLen n + 2) / 2 ^ n`. -/
theorem advantage_textbookWordGame_le_qr (maxLen : ℕ → ℕ) {gen : ℕ → ProbComp ModulusDesc} {n : ℕ}
    (hsize : ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (adversary : Encryption.WordAdversary) :
    Encryption.advantage
        (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen) encryptWord adversary)
        n ≤
      2 * Game.advantage
        (qrRealGame (fun k => ProbComp.eval (gen k)) (qrWordDistinguisher maxLen adversary) n)
        (qrIdealGame (fun k => ProbComp.eval (gen k)) (qrWordDistinguisher maxLen adversary) n) +
      (10 * maxLen n + 2 : ℝ≥0) / 2 ^ n := by
  let ideal (bit : Bool) :=
    publicKeyWordGame maxLen (qrIdealEnsemble (fun k => ProbComp.eval (gen k)) n) adversary bit n
  have hhop (bit : Bool) :
      Game.advantage
        (ProbComp.eval
          (Encryption.gameOn (validBoundedWords maxLen) (textbookKeyGen gen)
            encryptWord adversary bit n))
        (ideal bit) ≤ 1 / 2 ^ n := by
    rw [Encryption.eval_gameOn_eq_publicKeyGameOn]
    exact Game.advantage_bind_le_of_closeTo (closeTo_textbookKeyGen_publicKeyLaw gen n) _
  game_trans [ideal false, ideal true] using
    [hhop false, advantage_idealPublicKeyWordGame_le_qr maxLen hsize adversary, hhop true]

/-- Length-bounded bitwise `Encryption.INDCPAOn` for `(textbookKeyGen gen, encryptWord)` for any
unary polynomial-time length cap `maxLen`, from `QuadraticResiduosityHard` with no Blum restriction
or prime-size upper bound. -/
theorem indcpaOn_validBoundedWords_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n))
    {maxLen : ℕ → ℕ} (hmax : ComputableInPolyTime maxLen encUnary encUnary) :
    Encryption.INDCPAOn (Encryption.validBoundedWords maxLen) encBits
      (textbookKeyGen gen) encryptWord := by
  intro adversary hadversary
  have hD := hQR (qrWordDistinguisher maxLen adversary)
    (isPPTOn_qrWordDistinguisher hmax hadversary)
  negligible using fun n => advantage_textbookWordGame_le_qr maxLen (hsize n) adversary

/-- Multi-bit IND-CPA step toward #5293 for textbook bitwise Goldwasser–Micali encryption
(`textbookKeyGen gen`, `encryptWord`) from `QuadraticResiduosityHard` alone, parameterized by a
modulus generator `gen : ℕ → ProbComp ModulusDesc` (native modulus generation tracked in #5293 §3;
after [KatzLindell2020], Section 15.4.4, Construction 15.28 and Theorem 15.29, locator not
verified, #5578). Let `gen` draw distinct odd primes (`ModulusDesc`, with no Blum restriction) whose
bit-lengths are at least `n` and at most `sizeBound n` for a polynomially bounded function
`sizeBound` (for example `fun n => n + c`, or the output cap of any uniform strict-PPT `gen`). If
quadratic residuosity is hard relative to `gen`, then `(textbookKeyGen gen, encryptWord)` satisfies
`Encryption.WordINDCPA` against all uniform strict-PPT word adversaries, with factor-`2` QR
reduction loss independent of message length (`advantage_textbookWordGame_le_qr`). -/
theorem wordINDCPA_textbookGoldwasserMicali {gen : ℕ → ProbComp ModulusDesc}
    {sizeBound : ℕ → ℕ} (hbound : PolynomiallyBounded sizeBound)
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hupper : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support,
      d.p.size ≤ sizeBound n ∧ d.q.size ≤ sizeBound n)
    (hQR : QuadraticResiduosityHard fun n => ProbComp.eval (gen n)) :
    Encryption.WordINDCPA (textbookKeyGen gen) encryptWord := by
  have hpkBound : PolynomiallyBounded (fun n => 6 * sizeBound n + 1) := by fun_prop
  exact Encryption.wordINDCPA_of_indcpaOn_validBoundedWords hpkBound
    (fun n keys hkeys => by
      obtain ⟨d, hd, z_p, z_q, rfl⟩ := exists_of_mem_support_textbookKeyGen hkeys
      exact length_textbookPublicKey_le d.prime_p.pos d.prime_q.pos
        (hupper n d hd).1 (hupper n d hd).2 z_p z_q)
    fun _ hmax => indcpaOn_validBoundedWords_textbookGoldwasserMicali hsize hQR hmax

end Cslib.Crypto.GoldwasserMicali
