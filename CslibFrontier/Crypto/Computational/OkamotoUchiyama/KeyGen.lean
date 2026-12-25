/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/
module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.OkamotoUchiyama.Concrete
public import CslibFrontier.Crypto.Computational.QuadraticResiduosity
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.ChineseRemainder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Gcd
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import CslibFrontier.Computability.Probabilistic.RejectionSampling
import CslibFrontier.Crypto.Computational.Factoring.ResiduosityReduction
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.RealizePPT

/-!
# Okamoto–Uchiyama Key Generation and Homomorphic Multiplication

This module builds word-level key generation (`keyGenFromModulus`) and homomorphic ciphertext
multiplication (`mulCiphertexts`) on top of the encryption and decryption algorithms of
`CslibFrontier.Crypto.Computational.OkamotoUchiyama.Concrete`. Given a prime-pair sampler
`gen : ℕ → ProbComp ModulusDesc`, `keyGenFromModulus gen` samples a valid unit generator
`g ∈ validBaseUnits d.p d.q` via capped rejection sampling (`sampleValidBase`), computes
`h = g ^ N mod N`, and outputs keys in the same bitstring format used by `encrypt` and `decrypt`.

## Main definitions

* `Cslib.Crypto.OkamotoUchiyama.pkModulus`, `Cslib.Crypto.OkamotoUchiyama.skPrimeP`,
  `Cslib.Crypto.OkamotoUchiyama.publicKeyOf`, `Cslib.Crypto.OkamotoUchiyama.secretKeyOf`:
  key-format accessors and constructors matching `OkamotoUchiyama.Concrete`.
* `Cslib.Crypto.OkamotoUchiyama.validBaseUnits`,
  `Cslib.Crypto.OkamotoUchiyama.validBaseLeftHom`, `Cslib.Crypto.OkamotoUchiyama.sampleValidBase`:
  unit finset (over `isValidBase` from `OkamotoUchiyama.Concrete`), order-`p` projection, and
  capped rejection sampler.
* `Cslib.Crypto.OkamotoUchiyama.publicKeyLaw`,
  `Cslib.Crypto.OkamotoUchiyama.keyGenFromModulus`,
  `Cslib.Crypto.OkamotoUchiyama.mulCiphertexts`: ideal public-key law, modulus-driven key
  generation, and word-level homomorphic ciphertext multiplication.

## Main results

* `Cslib.Crypto.OkamotoUchiyama.validKey_of_isValidBase`: every base accepted by `isValidBase`
  satisfies `ValidKey`.
* `Cslib.Crypto.OkamotoUchiyama.card_validBaseUnits`:
  `#(validBaseUnits d.p d.q) = (d.p - 1) * (d.p - 1) * (d.q - 1)`.
* `Cslib.Crypto.OkamotoUchiyama.closeTo_sampleValidBase`,
  `Cslib.Crypto.OkamotoUchiyama.closeTo_keyGenFromModulus_publicKeyLaw`: statistical closeness of
  capped rejection sampling and `keyGenFromModulus` to the ideal uniform-base distribution.
* `Cslib.Crypto.OkamotoUchiyama.decrypt_encrypt_keyGenFromModulus`,
  `Cslib.Crypto.OkamotoUchiyama.eval_decrypt_encrypt_keyGenFromModulus`: exact decryption
  correctness for `keyGenFromModulus`, `encrypt`, and `decrypt`.
* `Cslib.Crypto.OkamotoUchiyama.decrypt_mulCiphertexts`: additive homomorphism modulo `p` of
  `mulCiphertexts` on encrypted ciphertexts.
-/

public section

namespace Cslib.Crypto.OkamotoUchiyama

open scoped ENNReal NNReal
open Cslib.Crypto Cslib.ForMathlib.ZMod Cslib.Probability Turing.MultiTapeTM

/-! ### Key format accessors and constructors -/

/-- Extract the modulus `N = p^2 * q` from a serialized Okamoto–Uchiyama public key. -/
@[expose] def pkModulus (pk : List Bool) : ℕ :=
  ofBits (undelimit pk)

/-- Extract the prime `p` from a serialized Okamoto–Uchiyama secret key. -/
@[expose] def skPrimeP (sk : List Bool) : ℕ :=
  ofBits (undelimit sk)

/-- Encode `(N, g, h)` as an Okamoto–Uchiyama public key bitstring. -/
@[expose] def publicKeyOf (N g h : ℕ) : List Bool :=
  encProd encNat (encProd encNat encNat) (N, (g, h))

/-- Encode `(p, q, g)` as an Okamoto-Uchiyama secret key bitstring. -/
@[expose] def secretKeyOf (p q g : ℕ) : List Bool :=
  encProd encNat (encProd encNat encNat) (p, (q, g))

@[simp] theorem pkModulus_publicKeyOf (N g h : ℕ) :
    pkModulus (publicKeyOf N g h) = N := by
  simp [pkModulus, publicKeyOf]

@[simp] theorem skPrimeP_secretKeyOf (p q g : ℕ) :
    skPrimeP (secretKeyOf p q g) = p := by
  simp [skPrimeP, secretKeyOf]

/-! ### Valid bases, cardinality, and capped rejection sampling -/

/-- The finite set of units `u ∈ (ZMod (p^2 * q))ˣ` whose projection modulo `p^2` satisfies
`u^(p - 1) ≠ 1`. -/
@[expose] def validBaseUnits (p q : ℕ) [NeZero (modulus p q)] : Finset (ZMod (modulus p q))ˣ :=
  Finset.univ.filter fun u => (reducePSq p q u.val) ^ (p - 1) ≠ 1

/-- Arithmetic `powMod (p ^ 2) g (p - 1) = 1` agrees with `(g : ZMod (p ^ 2)) ^ (p - 1) = 1`. -/
theorem powMod_psq_eq_one_iff {p : ℕ} (hp : 1 < p) (g : ℕ) :
    powMod (p ^ 2) g (p - 1) = 1 ↔ (g : ZMod (p ^ 2)) ^ (p - 1) = 1 := by
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp⟩
  rw [powMod_of_ne_zero (pow_ne_zero 2 (by omega)), nat_pow_mod_eq_one_iff_zmod]

/-- Unit membership in `validBaseUnits p q` agrees with the decidable check `isValidBase`. -/
theorem mem_validBaseUnits_iff_isValidBase {p q : ℕ} (hp : 1 < p)
    [NeZero (modulus p q)] (u : (ZMod (modulus p q))ˣ) :
    u ∈ validBaseUnits p q ↔ isValidBase p q (u.val : ZMod (modulus p q)).val = true := by
  set g := (u.val : ZMod (modulus p q)).val
  have hq : 0 < q := Nat.pos_of_ne_zero (right_ne_zero_of_mul (NeZero.ne (modulus p q)))
  have hg_lt : g < modulus p q := ZMod.val_lt _
  have hg_cast : (g : ZMod (modulus p q)) = u.val := ZMod.natCast_zmod_val u.val
  have hcop : Nat.gcd g (modulus p q) = 1 :=
    (ZMod.isUnit_iff_coprime g (modulus p q)).mp (hg_cast.symm ▸ u.isUnit)
  have hg_pos : 0 < g := by
    by_contra h0
    have hg0 : g = 0 := Nat.eq_zero_of_not_pos h0
    rw [hg0, Nat.gcd_zero_left] at hcop
    have hN : 1 < modulus p q := by unfold modulus; nlinarith
    omega
  have hred : reducePSq p q u.val = (g : ZMod (p ^ 2)) := by
    rw [← hg_cast, map_natCast]
  simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, isValidBase_iff,
    hg_pos, hg_lt, hcop, true_and, hred, ne_eq, powMod_psq_eq_one_iff hp]

private theorem exists_unit_of_isValidBase {p q g : ℕ} (h : isValidBase p q g = true) :
    ∃ u : (ZMod (modulus p q))ˣ, (u.val : ZMod (modulus p q)) = g := by
  obtain ⟨_, _, hcop, _⟩ := isValidBase_iff.mp h
  exact (ZMod.isUnit_iff_coprime g (modulus p q)).mpr hcop

/-- Every generator accepted by `isValidBase` satisfies `ValidKey`. -/
theorem validKey_of_isValidBase {p q g : ℕ} (hp : p.Prime)
    (h : isValidBase p q g = true) :
    ValidKey p q (g : ZMod (modulus p q)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨_, hgN, hcop, hpow⟩ := isValidBase_iff.mp h
  have hval : ((g : ZMod (modulus p q))).val = g := ZMod.val_natCast_of_lt hgN
  have hndvd : ¬ p ∣ ((g : ZMod (modulus p q))).val := by
    rw [hval]
    intro hdvd
    have hpN : p ∣ modulus p q := ⟨p * q, by unfold modulus; ring⟩
    exact hp.not_dvd_one (hcop ▸ Nat.dvd_gcd hdvd hpN)
  have hcop_psq : Nat.Coprime g (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr (hval ▸ hndvd)).symm.pow_right 2
  obtain ⟨ug, hug⟩ := (ZMod.isUnit_iff_coprime g (p ^ 2)).mpr hcop_psq
  let eqv := Paillier.unitsEquiv p (Paillier.prime_coprime_totient hp)
  obtain ⟨⟨a, b⟩, hab⟩ : ∃ x, eqv x = ug := ⟨eqv.symm ug, eqv.apply_symm_apply ug⟩
  have hred : reducePSq p q (g : ZMod (modulus p q)) ^ (p - 1) =
      (Paillier.oneAddPowHom p (Multiplicative.ofAdd (-Multiplicative.toAdd a))).val := by
    rw [map_natCast, ← hug, ← Units.val_pow_eq_pow_val, ← hab,
      Paillier.unitsEquiv_pow_prime_sub_one hp]
  refine ⟨hndvd, fun hlog => hpow ?_⟩
  rw [hred, Paillier.logOneAdd_oneAddPowHom hp.one_lt, toAdd_ofAdd, neg_eq_zero] at hlog
  have ha1 : a = 1 := Multiplicative.toAdd.injective hlog
  rw [powMod_psq_eq_one_iff hp.one_lt, ← hug, ← Units.val_pow_eq_pow_val, ← hab,
    Paillier.unitsEquiv_pow_prime_sub_one hp, ha1]
  simp

/-- For distinct primes `p ≠ q` in a `ModulusDesc`, `p ^ 2` and `q` are coprime. -/
theorem modulus_coprime_parts (d : ModulusDesc) : Nat.Coprime (d.p ^ 2) d.q := by
  have hpq : Nat.Coprime d.p d.q :=
    d.prime_p.coprime_iff_not_dvd.mpr fun h =>
      d.ne_pq ((Nat.prime_dvd_prime_iff_eq d.prime_p d.prime_q).mp h)
  exact hpq.pow_left 2

/-- CRT and Paillier unit-group equivalence for `(ZMod (modulus d.p d.q))ˣ`. -/
private noncomputable def validBaseEquiv (d : ModulusDesc) :
    (ZMod (modulus d.p d.q))ˣ ≃* (Multiplicative (ZMod d.p) × (ZMod d.p)ˣ) × (ZMod d.q)ˣ :=
  letI : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  let eCrt := unitsChineseRemainder (modulus_coprime_parts d)
  let eP := (Paillier.unitsEquiv d.p (Paillier.prime_coprime_totient d.prime_p)).symm
  eCrt.trans (eP.prodCongr (MulEquiv.refl (ZMod d.q)ˣ))

/-- Group homomorphism projecting `(ZMod (modulus d.p d.q))ˣ` onto its order-`p` component
`Multiplicative (ZMod d.p)`. -/
noncomputable def validBaseLeftHom (d : ModulusDesc) :
    (ZMod (modulus d.p d.q))ˣ →* Multiplicative (ZMod d.p) :=
  (MonoidHom.fst _ _).comp ((MonoidHom.fst _ _).comp (validBaseEquiv d).toMonoidHom)

private theorem chineseRemainder_fst_eq_reducePSq (d : ModulusDesc)
    (x : ZMod (modulus d.p d.q)) :
    (ZMod.chineseRemainder (modulus_coprime_parts d) x).1 = reducePSq d.p d.q x := by
  rw [← ZMod.natCast_zmod_val x, map_natCast, Prod.fst_natCast, map_natCast]

private theorem logOneAdd_one_eq_zero {p : ℕ} (hp : 1 < p) :
    Paillier.logOneAdd p (1 : ZMod (p ^ 2)) = 0 := by
  have : Fact (1 < p ^ 2) := ⟨Nat.one_lt_pow two_ne_zero hp⟩
  simp [Paillier.logOneAdd, ZMod.val_one]

/-- A unit's `(p - 1)`-th power modulo `p ^ 2` is `1` iff its order-`p` projection is trivial. -/
theorem reducePSq_pow_eq_one_iff (d : ModulusDesc) (u : (ZMod (modulus d.p d.q))ˣ) :
    (reducePSq d.p d.q u.val) ^ (d.p - 1) = 1 ↔ validBaseLeftHom d u = 1 := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  let eP := Paillier.unitsEquiv d.p (Paillier.prime_coprime_totient d.prime_p)
  have h1 : (eP (validBaseEquiv d u).fst).val = reducePSq d.p d.q u.val := by
    have he := eP.apply_symm_apply
      (unitsChineseRemainder (modulus_coprime_parts d) u).1
    change (eP (eP.symm (unitsChineseRemainder (modulus_coprime_parts d) u).1)).val = _
    rw [he]
    exact (coe_unitsChineseRemainder_fst (modulus_coprime_parts d) u).trans
      (chineseRemainder_fst_eq_reducePSq d u.val)
  rcases hpair : validBaseEquiv d u with ⟨⟨a, b⟩, c⟩
  have hleft : validBaseLeftHom d u = a := by simp [validBaseLeftHom, hpair]
  rw [hpair] at h1
  rw [← h1, ← Units.val_pow_eq_pow_val, Paillier.unitsEquiv_pow_prime_sub_one d.prime_p, hleft]
  constructor
  · intro h
    have hlog := congrArg (Paillier.logOneAdd d.p) h
    rw [Paillier.logOneAdd_oneAddPowHom d.prime_p.one_lt,
      logOneAdd_one_eq_zero d.prime_p.one_lt, toAdd_ofAdd, neg_eq_zero] at hlog
    exact Multiplicative.toAdd.injective hlog
  · intro ha
    rw [ha]
    simp

/-- The exact number of valid bases modulo `p ^ 2 * q` is `(p - 1) * (p - 1) * (q - 1)`. -/
theorem card_validBaseUnits (d : ModulusDesc) :
    (validBaseUnits d.p d.q).card = (d.p - 1) * (d.p - 1) * (d.q - 1) := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  let S : Finset ((Multiplicative (ZMod d.p) × (ZMod d.p)ˣ) × (ZMod d.q)ˣ) :=
    (Finset.univ.erase (1 : Multiplicative (ZMod d.p)) ×ˢ Finset.univ) ×ˢ Finset.univ
  have hcard : (validBaseUnits d.p d.q).card = S.card := by
    refine Finset.card_bij (fun u _ => validBaseEquiv d u) ?_ ?_ ?_
    · intro u hu
      simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        reducePSq_pow_eq_one_iff, validBaseLeftHom, MonoidHom.comp_apply, MonoidHom.coe_fst,
        MulEquiv.coe_toMonoidHom] at hu
      simp only [S, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, ne_eq, hu,
        not_false_eq_true, and_self]
    · intro u₁ _ u₂ _ h
      exact (validBaseEquiv d).injective h
    · intro y hy
      obtain ⟨⟨a, b⟩, c⟩ := y
      simp only [S, Finset.mem_product, Finset.mem_erase, Finset.mem_univ, and_true] at hy
      refine ⟨(validBaseEquiv d).symm ((a, b), c), ?_,
        (validBaseEquiv d).apply_symm_apply ((a, b), c)⟩
      simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq,
        reducePSq_pow_eq_one_iff, validBaseLeftHom, MonoidHom.comp_apply, MonoidHom.coe_fst,
        MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply]
      exact hy
  rw [hcard]
  simp only [S, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_multiplicative, ZMod.card, ZMod.card_units_eq_totient,
    Nat.totient_prime d.prime_p, Nat.totient_prime d.prime_q]

instance instNonemptyValidBaseUnits (d : ModulusDesc) : Nonempty (validBaseUnits d.p d.q) := by
  have hpos : 0 < (validBaseUnits d.p d.q).card := by
    rw [card_validBaseUnits d]
    have hp := d.two_lt_p
    have hq := d.two_lt_q
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  exact (Finset.card_pos.mp hpos).to_subtype

/-- Deterministic valid base `g ≡ 1 + p (mod p^2)` and `g ≡ 1 (mod q)` used as cap fallback. -/
private def fallbackValidBase (p q : ℕ) : ℕ :=
  crtCombine (p ^ 2) q (1 + p) 1 (BinaryGcd.modInv (p ^ 2) q)

private noncomputable def fallbackUnit (d : ModulusDesc) : (ZMod (modulus d.p d.q))ˣ :=
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  (unitsChineseRemainder (modulus_coprime_parts d)).symm (Paillier.oneAddUnit d.p, 1)

private theorem fallbackValidBase_eq_unit_val (d : ModulusDesc) :
    fallbackValidBase d.p d.q = ((fallbackUnit d).val : ZMod (modulus d.p d.q)).val := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have : Fact (1 < d.q) := ⟨d.prime_q.one_lt⟩
  let hcop := modulus_coprime_parts d
  have h1p : 1 + d.p < d.p ^ 2 := by nlinarith [d.two_lt_p]
  have hu : unitsChineseRemainder hcop (fallbackUnit d) = (Paillier.oneAddUnit d.p, 1) :=
    (unitsChineseRemainder hcop).apply_symm_apply _
  have hp1 : ((fallbackUnit d).val : ZMod (modulus d.p d.q)).val % d.p ^ 2 = 1 + d.p := by
    have h := congrArg ZMod.val
      (natCast_val_eq_unitsChineseRemainder_fst hcop (fallbackUnit d))
    rw [ZMod.val_natCast, hu, Paillier.coe_oneAddUnit, ← Nat.cast_one, ← Nat.cast_add,
      ZMod.val_natCast_of_lt h1p] at h
    exact h
  have hq1 : ((fallbackUnit d).val : ZMod (modulus d.p d.q)).val % d.q = 1 := by
    have h := congrArg ZMod.val
      (natCast_val_eq_unitsChineseRemainder_snd hcop (fallbackUnit d))
    simpa only [ZMod.val_natCast, hu, Units.val_one, ZMod.val_one] using h
  have hinv : (BinaryGcd.modInv (d.p ^ 2) d.q : ZMod d.q) * (d.p ^ 2 : ℕ) = 1 := by
    have hm := BinaryGcd.mul_modInv_modEq_one d.prime_q.pos hcop
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, mul_comm] at hm
  exact crtCombine_eq (ZMod.val_lt _) hp1.symm hq1.symm _ hinv

private theorem isValidBase_fallbackValidBase (d : ModulusDesc) :
    isValidBase d.p d.q (fallbackValidBase d.p d.q) = true := by
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have : Fact (1 < d.p) := ⟨d.prime_p.one_lt⟩
  rw [fallbackValidBase_eq_unit_val d,
    ← mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt (fallbackUnit d)]
  simp only [validBaseUnits, Finset.mem_filter, Finset.mem_univ, true_and, ne_eq]
  have hred : reducePSq d.p d.q (fallbackUnit d).val = 1 + d.p := by
    rw [← chineseRemainder_fst_eq_reducePSq, ← coe_unitsChineseRemainder_fst, fallbackUnit,
      (unitsChineseRemainder _).apply_symm_apply, Paillier.coe_oneAddUnit]
  rw [hred, ZMod.one_add_natCast_pow]
  intro hpow
  have hlog := congrArg (Paillier.logOneAdd d.p) hpow
  rw [Paillier.logOneAdd_one_add_natCast_mul d.prime_p.one_lt,
    logOneAdd_one_eq_zero d.prime_p.one_lt, Nat.cast_sub d.prime_p.pos,
    CharP.cast_eq_zero, Nat.cast_one, zero_sub, neg_eq_zero] at hlog
  exact one_ne_zero hlog

private def validBaseSpec (p q : ℕ) : BlockRejectionSpec ℕ where
  width := (encNat (modulus p q)).length
  attempt w :=
    let g := BitString.binaryValue w
    if isValidBase p q g then some g else none

/-- Capped rejection sampler producing a valid Okamoto–Uchiyama generator `g`. -/
noncomputable def sampleValidBase (n p q : ℕ) : ProbComp ℕ :=
  ProbComp.sampleBlockCapped (validBaseSpec p q) (fallbackValidBase p q) (5 * (n + 1))

private theorem modulus_lt_two_pow_width (d : ModulusDesc) :
    modulus d.p d.q < 2 ^ (validBaseSpec d.p d.q).width := by
  simpa only [validBaseSpec, encNat_apply, Nat.size_eq_bits_len] using
    Nat.lt_size_self (modulus d.p d.q)

private theorem validFin_card_eq (d : ModulusDesc) :
    (Finset.univ.filter fun x : Fin (2 ^ (validBaseSpec d.p d.q).width) =>
      isValidBase d.p d.q x.val = true).card = (validBaseUnits d.p d.q).card := by
  have hN_lt := modulus_lt_two_pow_width d
  refine (Finset.card_bij
    (fun u _ => ⟨(u.val : ZMod (modulus d.p d.q)).val, lt_trans (ZMod.val_lt _) hN_lt⟩)
    ?_ ?_ ?_).symm
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u).mp hu
  · intro u₁ _ u₂ _ h
    exact Units.ext (ZMod.val_injective _ (congrArg Fin.val h))
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    obtain ⟨u, hu⟩ := exists_unit_of_isValidBase hx
    obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hx
    refine ⟨u, (mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u).mpr ?_, ?_⟩
    · rwa [hu, ZMod.val_natCast_of_lt hg_lt]
    · ext
      simp [hu, ZMod.val_natCast_of_lt hg_lt]

private theorem validBaseSpec_singleLaw_some (d : ModulusDesc) (g : ℕ) :
    (validBaseSpec d.p d.q).singleLaw (some g) =
      if isValidBase d.p d.q g = true then
        ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹
      else 0 := by
  have hN_lt := modulus_lt_two_pow_width d
  let f : ℕ → Option ℕ := fun v => if isValidBase d.p d.q v then some v else none
  change ((BitString.uniformList (validBaseSpec d.p d.q).width).map
    (f ∘ BitString.binaryValue)) (some g) = _
  rw [← PMF.map_comp, BitString.uniformList_binaryValue, PMF.map_comp, PMF.map_apply,
    tsum_fintype]
  split_ifs with hg
  · obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hg
    rw [Finset.sum_eq_single ⟨g, lt_trans hg_lt hN_lt⟩]
    · simp [f, hg, PMF.uniformOfFintype_apply]
    · intro j _ hj
      refine ite_eq_right fun heq => hj (Fin.ext ?_)
      simp only [Function.comp_apply, f] at heq
      split_ifs at heq
      exact (Option.some.inj heq).symm
    · simp
  · refine Finset.sum_eq_zero fun j _ => ite_eq_right fun heq => ?_
    simp only [Function.comp_apply, f] at heq
    split_ifs at heq with hmem
    exact hg (Option.some.inj heq ▸ hmem)

private theorem validBaseSpec_acceptProb (d : ModulusDesc) :
    (validBaseSpec d.p d.q).acceptProb =
      (((d.p - 1) * (d.p - 1) * (d.q - 1) : ℕ) : ℝ≥0∞) /
        (2 ^ (validBaseSpec d.p d.q).width : ℕ) := by
  rw [BlockRejectionSpec.acceptProb_eq_tsum_some]
  simp_rw [validBaseSpec_singleLaw_some]
  let validFin : Finset (Fin (2 ^ (validBaseSpec d.p d.q).width)) :=
    Finset.univ.filter fun x => isValidBase d.p d.q x.val = true
  have hN_lt := modulus_lt_two_pow_width d
  have hsupp : ∀ g, (if isValidBase d.p d.q g = true then
      ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ else 0) ≠ 0 →
      g ∈ (validFin.image Fin.val) := by
    intro g hg
    by_cases hv : isValidBase d.p d.q g = true
    · obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hv
      exact Finset.mem_image.mpr ⟨⟨g, lt_trans hg_lt hN_lt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
    · simp [hv] at hg
  rw [tsum_eq_sum (s := validFin.image Fin.val) fun g hg =>
      ite_eq_right fun hv => False.elim (hg (hsupp g (by simp [hv])))]
  rw [Finset.sum_image (fun _ _ _ _ h => Fin.ext h)]
  have hcard : validFin.card = (d.p - 1) * (d.p - 1) * (d.q - 1) :=
    (validFin_card_eq d).trans (card_validBaseUnits d)
  have hite : ∀ x ∈ validFin,
      (if isValidBase d.p d.q x.val = true then
        ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ else 0) =
      ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞)⁻¹ := fun x hx => by
    have hv : isValidBase d.p d.q x.val = true := (Finset.mem_filter.mp hx).2
    simp only [hv, ↓reduceIte]
  rw [Finset.sum_congr rfl hite, Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv]

private theorem validBaseSpec_rejectProb_le (d : ModulusDesc) :
    (validBaseSpec d.p d.q).rejectProb ≤ (23 / 27 : ℝ≥0∞) := by
  have hN_pos : 0 < modulus d.p d.q := modulus_pos d.prime_p.pos d.prime_q.pos
  have hw_le : 2 ^ (validBaseSpec d.p d.q).width ≤ 2 * modulus d.p d.q := by
    have hpos : 1 ≤ (modulus d.p d.q).size := Nat.size_pos.mpr hN_pos
    have hlow : 2 ^ ((modulus d.p d.q).size - 1) ≤ modulus d.p d.q :=
      Nat.lt_size.mp (by omega)
    calc 2 ^ (validBaseSpec d.p d.q).width
        = 2 ^ (modulus d.p d.q).size := by simp [validBaseSpec, encNat_apply, Nat.size_eq_bits_len]
      _ = 2 * 2 ^ ((modulus d.p d.q).size - 1) := by rw [← pow_succ', Nat.sub_add_cancel hpos]
      _ ≤ 2 * modulus d.p d.q := Nat.mul_le_mul_left 2 hlow
  have h1 : 2 * d.p ≤ 3 * (d.p - 1) := by have := d.two_lt_p; omega
  have h2 : 2 * d.q ≤ 3 * (d.q - 1) := by have := d.two_lt_q; omega
  have hnum :
      4 * 2 ^ (validBaseSpec d.p d.q).width ≤ 27 * ((d.p - 1) * (d.p - 1) * (d.q - 1)) := by
    calc 4 * 2 ^ (validBaseSpec d.p d.q).width
        ≤ 4 * (2 * modulus d.p d.q) := Nat.mul_le_mul_left 4 hw_le
      _ = (2 * d.p) * (2 * d.p) * (2 * d.q) := by unfold modulus; ring
      _ ≤ (3 * (d.p - 1)) * (3 * (d.p - 1)) * (3 * (d.q - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h1 h1) h2
      _ = 27 * ((d.p - 1) * (d.p - 1) * (d.q - 1)) := by ring
  have h2w_ne : ((2 ^ (validBaseSpec d.p d.q).width : ℕ) : ℝ≥0∞) ≠ 0 :=
    Nat.cast_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have hacc : (4 / 27 : ℝ≥0∞) ≤ (validBaseSpec d.p d.q).acceptProb := by
    rw [validBaseSpec_acceptProb,
      ENNReal.le_div_iff_mul_le (Or.inl h2w_ne) (Or.inl (ENNReal.natCast_ne_top _)),
      ← ENNReal.mul_le_mul_iff_left (by norm_num : (27 : ℝ≥0∞) ≠ 0) (by norm_num),
      mul_assoc, mul_left_comm (4 / 27 : ℝ≥0∞) _ 27,
      ENNReal.div_mul_cancel (by norm_num) (by norm_num), mul_comm _ 27]
    exact_mod_cast (mul_comm _ 4).trans_le hnum
  have hsum := (validBaseSpec d.p d.q).acceptProb_add_rejectProb
  have htop : (validBaseSpec d.p d.q).acceptProb ≠ ⊤ := by
    rw [BlockRejectionSpec.acceptProb]
    exact ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  have hone : (1 : ℝ≥0∞) = (23 / 27 : ℝ≥0∞) + 4 / 27 := by
    rw [← ENNReal.add_div]
    norm_num
    exact (ENNReal.div_self (by norm_num) (by norm_num)).symm
  rw [← ENNReal.add_le_add_iff_right htop]
  calc (validBaseSpec d.p d.q).rejectProb + (validBaseSpec d.p d.q).acceptProb
      = 1 := (add_comm _ _).trans hsum
    _ = (23 / 27 : ℝ≥0∞) + 4 / 27 := hone
    _ ≤ (23 / 27 : ℝ≥0∞) + (validBaseSpec d.p d.q).acceptProb := by gcongr

private theorem validBaseSpec_singleLaw_eq_mul (d : ModulusDesc) (g : ℕ) :
    (validBaseSpec d.p d.q).singleLaw (some g) =
      (validBaseSpec d.p d.q).acceptProb *
        ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
          fun u => (u.val : ZMod (modulus d.p d.q)).val) g := by
  rw [validBaseSpec_singleLaw_some, validBaseSpec_acceptProb, PMF.map_apply]
  by_cases hg : isValidBase d.p d.q g = true
  · obtain ⟨_, hg_lt, _, _⟩ := isValidBase_iff.mp hg
    obtain ⟨u, hu⟩ := exists_unit_of_isValidBase hg
    have hu_val : (u.val : ZMod (modulus d.p d.q)).val = g :=
      (congrArg ZMod.val hu).trans (ZMod.val_natCast_of_lt hg_lt)
    have hu_mem : u ∈ validBaseUnits d.p d.q := by
      rwa [mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt, hu_val]
    have huniq : ∀ u' : validBaseUnits d.p d.q,
        g = (u'.val.val : ZMod (modulus d.p d.q)).val ↔ u' = ⟨u, hu_mem⟩ := fun u' => by
      constructor
      · intro h'
        exact Subtype.ext (Units.ext (ZMod.val_injective _ (h'.symm.trans hu_val.symm)))
      · rintro rfl
        exact hu_val.symm
    rw [tsum_eq_single ⟨u, hu_mem⟩ fun u' hu' => by simp [(huniq u').not.mpr hu']]
    simp only [hg, ↓reduceIte, huniq ⟨u, hu_mem⟩, PMF.uniformOfFintype_apply,
      Fintype.card_coe, card_validBaseUnits d]
    have hcard0 : (d.p - 1) * (d.p - 1) * (d.q - 1) ≠ 0 := by
      have hp := d.two_lt_p
      have hq := d.two_lt_q
      exact Nat.mul_ne_zero (Nat.mul_ne_zero (by omega) (by omega)) (by omega)
    rw [div_eq_mul_inv, mul_right_comm, ENNReal.mul_inv_cancel
      (Nat.cast_ne_zero.mpr hcard0) (ENNReal.natCast_ne_top _), one_mul]
  · have hno : ∀ u' : validBaseUnits d.p d.q,
        g ≠ (u'.val.val : ZMod (modulus d.p d.q)).val := by
      rintro u' rfl
      exact hg ((mem_validBaseUnits_iff_isValidBase d.prime_p.one_lt u'.val).mp u'.property)
    simp [hg, hno]

/-- `sampleValidBase` is within statistical distance `2 ^ (-(n + 1))` of uniform over
`validBaseUnits d.p d.q`. -/
theorem closeTo_sampleValidBase (d : ModulusDesc) (n : ℕ) :
    CloseTo (ProbComp.eval (sampleValidBase n d.p d.q))
      ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
        fun u => (u.val : ZMod (modulus d.p d.q)).val)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [sampleValidBase, ProbComp.eval_sampleBlockCapped]
  refine ((validBaseSpec d.p d.q).closeTo_runCapped (validBaseSpec_singleLaw_eq_mul d)
    (fallbackValidBase d.p d.q) (5 * (n + 1))).mono ?_
  have h5 : (23 / 27 : ℝ≥0∞) ^ 5 ≤ (1 / 2 : ℝ≥0∞) := by
    rw [show (23 / 27 : ℝ≥0∞) = ((23 / 27 : ℝ≥0) : ℝ≥0∞) by simp,
      show (1 / 2 : ℝ≥0∞) = ((1 / 2 : ℝ≥0) : ℝ≥0∞) by simp, ← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.mpr (by rw [← NNReal.coe_le_coe]; norm_num)
  calc (validBaseSpec d.p d.q).rejectProb ^ (5 * (n + 1))
      ≤ ((23 / 27 : ℝ≥0∞) ^ 5) ^ (n + 1) := by
        rw [← pow_mul]
        exact pow_le_pow_left (validBaseSpec_rejectProb_le d) _
    _ ≤ (1 / 2 : ℝ≥0∞) ^ (n + 1) := pow_le_pow_left h5 _
    _ = ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
        simp [one_div, ENNReal.inv_pow, ENNReal.coe_inv (pow_ne_zero _ two_ne_zero)]

/-- Every base in the support of `sampleValidBase` passes `isValidBase`. -/
theorem isValidBase_of_mem_support_sampleValidBase (d : ModulusDesc) (n : ℕ) {g : ℕ}
    (hg : g ∈ (ProbComp.eval (sampleValidBase n d.p d.q)).support) :
    isValidBase d.p d.q g = true := by
  rw [sampleValidBase, ProbComp.eval_sampleBlockCapped, BlockRejectionSpec.runCapped,
    PMF.mem_support_map_iff] at hg
  obtain ⟨o, ho, hget⟩ := hg
  cases o with
  | none =>
    rw [Option.getD_none] at hget
    rw [← hget]
    exact isValidBase_fallbackValidBase d
  | some a =>
    rw [Option.getD_some] at hget
    subst hget
    rw [PMF.mem_support_iff, BlockRejectionSpec.runTrials_some] at ho
    have hsingle : (validBaseSpec d.p d.q).singleLaw (some a) ≠ 0 :=
      left_ne_zero_of_mul ho
    rw [← PMF.mem_support_iff, BlockRejectionSpec.singleLaw, PMF.mem_support_map_iff] at hsingle
    obtain ⟨w, _, hw⟩ := hsingle
    simp only [validBaseSpec] at hw
    by_cases hv : isValidBase d.p d.q (BitString.binaryValue w) = true
    · simp only [hv, ↓reduceIte, Option.some.injEq] at hw
      rwa [← hw]
    · simp [hv] at hw

/-! ### Modulus-driven key generation and homomorphic multiplication -/

/-- Ideal public key distribution induced by a modulus setup distribution `setup`. -/
@[expose] noncomputable def publicKeyLaw (setup : ℕ → PMF ModulusDesc) (n : ℕ) :
    PMF (List Bool) := do
  let d ← setup n
  let u ← PMF.uniformOfFintype (validBaseUnits d.p d.q)
  let N := modulus d.p d.q
  let g := (u.val : ZMod N).val
  let h := powMod N g N
  return publicKeyOf N g h

/-- Probabilistic Okamoto–Uchiyama key generation from a modulus generator `gen`: draws `(p, q)`
from `gen n`, samples a valid unit base `g ← sampleValidBase n d.p d.q`, and outputs keys in the
bitstring format of `OkamotoUchiyama.Concrete`. -/
noncomputable def keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    ProbComp (List Bool × List Bool) := do
  let d ← gen n
  let g ← sampleValidBase n d.p d.q
  let N := modulus d.p d.q
  let h := powMod N g N
  return (publicKeyOf N g h, secretKeyOf d.p d.q g)

/-- Word-level homomorphic ciphertext multiplication modulo `pkModulus pk`. -/
@[expose] def mulCiphertexts (pk ct₁ ct₂ : List Bool) : List Bool :=
  encNat (ofBits ct₁ * ofBits ct₂ % pkModulus pk)

/-! ### Polynomial-time computability and PPT certificates -/

attribute [local fun_prop] computableInPolyTime_powMod

private theorem computableInPolyTime_fallbackValidBase :
    ComputableInPolyTime (fun ⟨p, q⟩ => fallbackValidBase p q)
      (encProd encNat encNat) encNat := by
  have _ : ComputableInPolyTime (fun p : ℕ × ℕ => BinaryGcd.modInv p.1 p.2)
      (encProd encNat encNat) encNat :=
    ComputableInPolyTime.binary_modInv' (.fst _ _) (.snd _ _)
  have _ : ComputableInPolyTime
      (fun t : ℕ × ℕ × ℕ × ℕ × ℕ => crtCombine t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2)
      (encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat)))) encNat := by
    let h := ComputableInPolyTime.id'
      (encIn := encProd encNat (encProd encNat (encProd encNat (encProd encNat encNat))))
    exact ComputableInPolyTime.crtCombine' h.fst' h.snd'.fst' h.snd'.snd'.fst'
      h.snd'.snd'.snd'.fst' h.snd'.snd'.snd'.snd'
  have hsq : ∀ p : ℕ, p ^ 2 = p * p := sq
  simp only [fallbackValidBase, hsq]
  realize_ppt

/-- `sampleValidBase` is uniformly strict PPT in `(n, p, q)`. -/
theorem isPPTOn_sampleValidBase {α : Type} {input : α ↪ List Bool} {n p q : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hp : ComputableInPolyTime p input encNat)
    (hq : ComputableInPolyTime q input encNat) :
    IsPPTOn input encNat (fun x => sampleValidBase (n x) (p x) (q x)) := by
  have hsq : (fun x => p x ^ 2) = fun x => p x * p x := funext fun x => sq (p x)
  have hpsq : ComputableInPolyTime (fun x => p x ^ 2) input encNat :=
    hsq ▸ ComputableInPolyTime.binary_mul' hp hp
  have hmod : ComputableInPolyTime (fun x => modulus (p x) (q x)) input encNat :=
    ComputableInPolyTime.binary_mul' hpsq hq
  have htrials : ComputableInPolyTime (fun x => 5 * (n x + 1)) input encUnary := by fun_prop
  have hwidth : ComputableInPolyTime (fun x => (validBaseSpec (p x) (q x)).width) input encUnary :=
    (ComputableInPolyTime.encoding_length encNat).comp hmod
  have hatt : ComputableInPolyTime (fun pair : α × List Bool =>
      (validBaseSpec (p pair.1) (q pair.1)).attempt pair.2)
      (encProd input encBits) (encOption encNat) := by
    have _ : ComputableInPolyTime (fun x => p x) input encNat := hp
    have _ : ComputableInPolyTime (fun x => q x) input encNat := hq
    have _ : ComputableInPolyTime (fun ⟨p', q', g'⟩ => isValidBase p' q' g')
        (encProd encNat (encProd encNat encNat)) encBool :=
      computableInPolyTime_isValidBase (by fun_prop) (by fun_prop) (by fun_prop)
    dsimp only [validBaseSpec]
    realize_ppt
  have hfb : ComputableInPolyTime (fun x => fallbackValidBase (p x) (q x)) input encNat :=
    computableInPolyTime_fallbackValidBase.comp (hp.prod hq)
  exact isPPTOn_sampleBlockCapped htrials hwidth hatt hfb

/-- `keyGenFromModulus gen` is uniformly strict PPT whenever `gen` is. -/
theorem isPPTOn_keyGenFromModulus {gen : ℕ → ProbComp ModulusDesc}
    (hgen : IsPPTOn encUnary encModulusDesc gen) :
    IsPPTOn encUnary (encProd encBits encBits) (keyGenFromModulus gen) := by
  have hd : ComputableInPolyTime ModulusDesc.toPair encModulusDesc (encProd encNat encNat) :=
    .of_eq fun _ => rfl
  have _ : ComputableInPolyTime ModulusDesc.p encModulusDesc encNat := hd.fst'
  have _ : ComputableInPolyTime ModulusDesc.q encModulusDesc encNat := hd.snd'
  have _ : IsPPTOn (encProd encUnary encModulusDesc) encNat
      (fun x : ℕ × ModulusDesc => sampleValidBase x.1 x.2.p x.2.q) :=
    isPPTOn_sampleValidBase (.fst _ _) (hd.fst'.comp (.snd _ _)) (hd.snd'.comp (.snd _ _))
  unfold keyGenFromModulus
  simp only [modulus, sq, publicKeyOf, secretKeyOf]
  realize_ppt

/-- `mulCiphertexts` is computable in polynomial time. -/
theorem computableInPolyTime_mulCiphertexts :
    ComputableInPolyTime (fun (pk, ct₁, ct₂) => mulCiphertexts pk ct₁ ct₂)
      (encProd encBits (encProd encBits encBits)) encBits := by
  realize_ppt [mulCiphertexts, pkModulus]

/-! ### Support characterization, closeness, correctness, and homomorphism -/

/-- Every key pair in the support of `keyGenFromModulus gen n` arises from a modulus in `gen n`
and a valid base `g`. -/
theorem exists_of_mem_support_keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    {keys : List Bool × List Bool}
    (h : keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support) :
    ∃ d ∈ (ProbComp.eval (gen n)).support, ∃ g : ℕ,
      isValidBase d.p d.q g = true ∧
      keys = (publicKeyOf (modulus d.p d.q) g
        (powMod (modulus d.p d.q) g (modulus d.p d.q)), secretKeyOf d.p d.q g) := by
  rw [keyGenFromModulus, ProbComp.eval_bind, PMF.mem_support_bind_iff] at h
  obtain ⟨d, hd, hg_bind⟩ := h
  rw [ProbComp.eval_bind, PMF.mem_support_bind_iff] at hg_bind
  obtain ⟨g, hg, hkeys⟩ := hg_bind
  rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hkeys
  exact ⟨d, hd, g, isValidBase_of_mem_support_sampleValidBase d n hg, hkeys⟩

/-- The public-key marginal of `keyGenFromModulus gen n` is within `2 ^ (-(n + 1))` of
`publicKeyLaw`. -/
theorem closeTo_keyGenFromModulus_publicKeyLaw (gen : ℕ → ProbComp ModulusDesc) (n : ℕ) :
    CloseTo ((ProbComp.eval (keyGenFromModulus gen n)).map Prod.fst)
      (publicKeyLaw (fun k => ProbComp.eval (gen k)) n)
      ((1 / 2 ^ (n + 1) : ℝ≥0) : ℝ≥0∞) := by
  have hlhs : (ProbComp.eval (keyGenFromModulus gen n)).map Prod.fst =
      (ProbComp.eval (gen n)).bind fun d =>
        (ProbComp.eval (sampleValidBase n d.p d.q)).map fun g =>
          let N := modulus d.p d.q
          publicKeyOf N g (powMod N g N) := by
    simp only [keyGenFromModulus, ProbComp.eval_bind, ProbComp.eval_pure, PMF.map_bind,
      PMF.pure_map]
    refine congrArg (PMF.bind (ProbComp.eval (gen n))) (funext fun d => ?_)
    exact PMF.bind_pure_comp _ _
  have hrhs : publicKeyLaw (fun k => ProbComp.eval (gen k)) n =
      (ProbComp.eval (gen n)).bind fun d =>
        ((PMF.uniformOfFintype (validBaseUnits d.p d.q)).map
          fun u => (u.val : ZMod (modulus d.p d.q)).val).map fun g =>
          let N := modulus d.p d.q
          publicKeyOf N g (powMod N g N) := by
    simp only [publicKeyLaw, PMF.map_comp, Function.comp_def]
    refine congrArg (PMF.bind (ProbComp.eval (gen n))) (funext fun d => ?_)
    exact (PMF.bind_pure_comp _ _).symm
  rw [hlhs, hrhs]
  exact CloseTo.bind_right (ProbComp.eval (gen n)) fun d _ => (closeTo_sampleValidBase d n).map _

private theorem natCast_encryptNat_eq {p q : ℕ} [NeZero (modulus p q)] (g m r : ℕ) :
    ((powMod (modulus p q) g m *
        powMod (modulus p q) (powMod (modulus p q) g (modulus p q)) r %
        modulus p q : ℕ) : ZMod (modulus p q)) =
    enc p q (g : ZMod (modulus p q))
      (publicH p q (g : ZMod (modulus p q))) m r := by
  have hN : modulus p q ≠ 0 := NeZero.ne _
  rw [ZMod.natCast_mod, Nat.cast_mul, natCast_powMod hN, natCast_powMod hN,
    natCast_powMod hN, enc, publicH]

private theorem decryptNat_validBase (d : ModulusDesc) {g c : ℕ}
    (hg : isValidBase d.p d.q g = true) (hcN : c < modulus d.p d.q)
    (hcop : Nat.Coprime c (modulus d.p d.q)) :
    decryptNat d.p d.q g c = some (dec d.p d.q (g : ZMod (modulus d.p d.q))
      (c : ZMod (modulus d.p d.q))).val :=
  decryptNat_eq d.prime_p d.two_lt_p d.two_lt_q d.ne_pq hg hcN hcop

private theorem coprime_encryptNat_of_isValidBase {p q g : ℕ}
    (hg : isValidBase p q g = true) (m r : ℕ) :
    Nat.Coprime (powMod (modulus p q) g m *
      powMod (modulus p q) (powMod (modulus p q) g (modulus p q)) r % modulus p q)
      (modulus p q) :=
  have hgcop : Nat.Coprime g (modulus p q) := (isValidBase_iff.mp hg).2.2.1
  (ZMod.coprime_mod_iff_coprime _ _).mpr
    ((coprime_powMod hgcop m).mul_left (coprime_powMod (coprime_powMod hgcop _) r))

/-- Every ciphertext in the support of `encrypt` under a `keyGenFromModulus` key decrypts exactly
to `some (encNat m)` whenever `m < skPrimeP keys.2`. -/
theorem decrypt_encrypt_keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n m : ℕ)
    {keys : List Bool × List Bool} {ct : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support)
    (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support)
    (hm : m < skPrimeP keys.2) :
    decrypt keys.2 ct = some (encNat m) := by
  obtain ⟨d, _, g, hg, rfl⟩ := exists_of_mem_support_keyGenFromModulus gen n hkeys
  dsimp only at hm hct ⊢
  rw [publicKeyOf] at hct
  obtain ⟨r, _, _, rfl⟩ := exists_of_mem_support_encrypt hct
  simp only [skPrimeP_secretKeyOf] at hm
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have hNpos : 0 < modulus d.p d.q := modulus_pos d.prime_p.pos d.prime_q.pos
  simp only [decrypt, secretKeyOf, undelimit_encProd, dropDelimited_encProd, ofBits_encNat,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decryptNat_validBase d hg (Nat.mod_lt _ hNpos) (coprime_encryptNat_of_isValidBase hg m r),
    Option.map_some, natCast_encryptNat_eq,
    dec_enc d.prime_q.pos (validKey_of_isValidBase d.prime_p hg) m r, ZMod.val_natCast_of_lt hm]

/-- Exact probabilistic decryption correctness: encrypting and decrypting any message `m` smaller
than every prime `d.p` in the support of `gen n` equals `PMF.pure (some (encNat m))`. -/
theorem eval_decrypt_encrypt_keyGenFromModulus (gen : ℕ → ProbComp ModulusDesc) (n m : ℕ)
    (hm : ∀ d ∈ (ProbComp.eval (gen n)).support, m < d.p) :
    ProbComp.eval (do
      let keys ← keyGenFromModulus gen n
      let ct ← encrypt n keys.1 m
      return decrypt keys.2 ct) = PMF.pure (some (encNat m)) := by
  rw [ProbComp.eval_bind, ← PMF.bind_const (ProbComp.eval (keyGenFromModulus gen n))
    (PMF.pure (some (encNat m)))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  obtain ⟨d, hd, _, _, hkeys_eq⟩ := exists_of_mem_support_keyGenFromModulus gen n hkeys
  have hm_sk : m < skPrimeP keys.2 := hkeys_eq ▸ by simpa using hm d hd
  rw [ProbComp.eval_bind, ← PMF.bind_const (ProbComp.eval (encrypt n keys.1 m))
    (PMF.pure (some (encNat m)))]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
  rw [ProbComp.eval_pure, decrypt_encrypt_keyGenFromModulus gen n m hkeys hct hm_sk]

/-- Additive homomorphism: multiplying two ciphertexts modulo `N` sums their plaintexts modulo
`p`. -/
theorem decrypt_mulCiphertexts (gen : ℕ → ProbComp ModulusDesc) (n : ℕ)
    {keys : List Bool × List Bool} {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGenFromModulus gen n)).support)
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 m₂)).support) :
    decrypt keys.2 (mulCiphertexts keys.1 ct₁ ct₂) =
      some (encNat ((m₁ + m₂) % skPrimeP keys.2)) := by
  obtain ⟨d, _, g, hg, rfl⟩ := exists_of_mem_support_keyGenFromModulus gen n hkeys
  dsimp only at hct₁ hct₂ ⊢
  rw [publicKeyOf] at hct₁ hct₂
  obtain ⟨r₁, _, _, rfl⟩ := exists_of_mem_support_encrypt hct₁
  obtain ⟨r₂, _, _, rfl⟩ := exists_of_mem_support_encrypt hct₂
  have : NeZero d.p := ⟨d.prime_p.ne_zero⟩
  have : NeZero d.q := ⟨d.prime_q.ne_zero⟩
  have hNpos : 0 < modulus d.p d.q := modulus_pos d.prime_p.pos d.prime_q.pos
  have hcop := (ZMod.coprime_mod_iff_coprime _ _).mpr
    ((coprime_encryptNat_of_isValidBase hg m₁ r₁).mul_left
      (coprime_encryptNat_of_isValidBase hg m₂ r₂))
  simp only [decrypt, mulCiphertexts, secretKeyOf, publicKeyOf, pkModulus,
    undelimit_encProd, dropDelimited_encProd, ofBits_encNat, skPrimeP,
    beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [decryptNat_validBase d hg (Nat.mod_lt _ hNpos) hcop, Option.map_some, ZMod.natCast_mod,
    Nat.cast_mul, natCast_encryptNat_eq, natCast_encryptNat_eq,
    dec_mul_enc d.prime_q.pos (validKey_of_isValidBase d.prime_p hg) m₁ m₂ r₁ r₂,
    ← Nat.cast_add, ZMod.val_natCast]

end Cslib.Crypto.OkamotoUchiyama
