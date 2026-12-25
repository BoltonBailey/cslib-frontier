/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BFV.Basic
public import CslibFrontier.Crypto.Computational.RLWE.Tensor
public import CslibFrontier.Foundations.NumberTheory.CRTCircle
public import CslibFrontier.Foundations.NumberTheory.CRTSign

/-!
# BEHZ '16 / HPS '19 RNS Arithmetic & Basis Conversion for FHE

Formalizes Residue Number System (RNS) arithmetic, fast and exact base conversions, BFV
scale-and-round routines, and BGV prime-dropping modulus switching over `ZMod Q` and
`Negacyclic (ZMod Q) d`:

1. **RNS Basis & Ring Isomorphisms** (`RNSBasis`, `RNSBasis.init`, `rnsRingEquiv`, `rnsPolyEquiv`):
   computable Chinese Remainder Theorem ring isomorphisms `ZMod B.Q ≃+* (∀ i, ZMod (B.q i))` and
   `Negacyclic (ZMod B.Q) d ≃+* (∀ i, Negacyclic (ZMod (B.q i)) d)` built directly from
   `Cslib.crtCofactor` and local modular inverses.
2. **BEHZ '16 Fast & Exact Shenoy–Kumaresan Base Conversion** (`fastBconv`,
   `fastBconv_overflow_unsigned`, `fastBconv_overflow_centered`, `behzExactBconvSK`,
   `behz_exactBconvSK_eq`, `behzExactBconvSKCentered`, `behz_exactBconvSK_centered_eq`):
   sharp overflow bounds `0 ≤ α ≤ k - 1` (unsigned, `k ≥ 1`) and `|α| ≤ k / 2` (centered), plus
   exact redundant-modulus recovery `behzExactBconvSK x p = x` for every target modulus `p` under
   `k ≤ m_sk` (unsigned) or `2 * (k / 2) < m_sk` (centered).
3. **HPS '19 Exact & Dyadic BFV Scale-and-Round** (`hps_simpleScaling_exact`,
   `hps_simpleScaling_dyadic`, `hpsRNSBFVDecryptExact_eq_decrypt`,
   `hpsRNSBFVDecryptDyadic_correct`, `hps_complexScaling_mod_eq`, `hps_complexScaling_error`):
   exact and `prec`-bit dyadic RNS BFV decryption matching `BFV.decrypt` directly via
   `Cslib.crt_circle_identity` and `Cslib.crt_dyadicCircleApprox_close`, plus RNS BFV
   multiplication complex scaling `Q → P` with error `≤ 1/2 + k * t / 2 ^ prec`.
4. **BGV RNS `ModDown`** (`bgvRNSModDown`, `bgvRNSModDown_dvd`,
   `bgvRNSModDown_eq_cast`, `bgvRNSModDown_modEq`, `bgvRNSModDown_modEq_of_one`,
   `bgvRNSModDown_zmod_eq`, `bgvRNSModDown_error_le`, `bgvRNSModDownPoly_phase_error_le`,
   `bgvRNSModDownCt`, `bgvRNSModDownCt_phase_and_error_le`):
   prime-dropping congruence-preserving modulus switch `Q' * q_last → Q'` with exact divisibility,
   plaintext-modulus congruence, `|c' - c / q_last| ≤ t / 2`, and polynomial and ciphertext-level
   phase error bounds.
5. **Pure-RNS Relinearization** (`IsRNSRelinKey`, `rnsRelinKeyOfErr`,
   `isRNSRelinKey_rnsRelinKeyOfErr`, `rnsRelin`, `rnsMulRelin`,
   `rnsRelin_phase_and_noise_le`):
   limbwise relinearization of a quadratic ciphertext (and direct ciphertext tensor-and-relin
   multiplication) using centered CRT digits `[c₂ · Q_i⁻¹]_{q_i}` without a special modulus,
   adding integer phase noise bounded by `d * (∑ i, q_i / 2) * B_ksk`.

## Scope

This module provides computable RNS representations, exact/dyadic BFV scaling, Shenoy–Kumaresan
base conversion, and BGV prime-dropping `ModDown` operations and algebraic error bounds; primary
paper PDFs were not locally inspected for internal theorem or section locators.

## Main definitions

* `Cslib.Crypto.RLWE.RNSBasis`, `Cslib.Crypto.RLWE.RNSBasis.init`,
  `Cslib.Crypto.RLWE.rnsRingEquiv`, `Cslib.Crypto.RLWE.rnsPolyEquiv`: pairwise coprime RNS basis,
  prefix-drop sub-basis, and computable scalar and negacyclic CRT equivalences.
* `Cslib.Crypto.RLWE.fastBconv`, `Cslib.Crypto.RLWE.fastBconvCentered`,
  `Cslib.Crypto.RLWE.behzExactBconvSK`, `Cslib.Crypto.RLWE.behzExactBconvSKCentered`,
  `Cslib.Crypto.RLWE.behzExactBconvSKPoly`: BEHZ '16 / Shenoy–Kumaresan fast and exact base
  conversions.
* `Cslib.Crypto.RLWE.hpsSimpleScalingDyadic`, `Cslib.Crypto.RLWE.hpsRNSBFVDecryptExact`,
  `Cslib.Crypto.RLWE.hpsRNSBFVDecryptDyadic`, `Cslib.Crypto.RLWE.hpsComplexScalingMod`,
  `Cslib.Crypto.RLWE.hpsComplexScalingPolyRNS`: HPS '19 BFV RNS simple decryption scaling and
  complex multiplication scaling.
* `Cslib.Crypto.RLWE.bgvRNSModDown`, `Cslib.Crypto.RLWE.bgvRNSModDownInt`,
  `Cslib.Crypto.RLWE.bgvRNSModDownPoly`, `Cslib.Crypto.RLWE.bgvRNSModDownPolyInt`,
  `Cslib.Crypto.RLWE.bgvRNSModDownCt`: BGV prime-dropping `ModDown` routines.
* `Cslib.Crypto.RLWE.IsRNSRelinKey`, `Cslib.Crypto.RLWE.rnsRelinKeyOfErr`,
  `Cslib.Crypto.RLWE.rnsRelin`, `Cslib.Crypto.RLWE.rnsMulRelin`,
  `Cslib.Crypto.RLWE.rnsRelinNoise`: pure-RNS relinearization key predicate and constructor,
  CRT-digit relinearization, tensor-and-relinearize multiplication, and its integer noise
  polynomial.

## Main results

* `Cslib.Crypto.RLWE.RNSBasis.Q_eq_init_mul_last`, `Cslib.Crypto.RLWE.RNSBasis.coprime_init_Q_last`,
  `Cslib.Crypto.RLWE.rnsPolyEquiv_castPoly`, `Cslib.Crypto.RLWE.rnsPolyEquiv_symm_eq_castPoly`,
  `Cslib.Crypto.RLWE.castPoly_Q_smul`, `Cslib.Crypto.RLWE.rnsCoeffCentered_sum_cast`: prefix-basis
  product/coprimality, CRT cast, and centered-digit reconstruction identities.
* `Cslib.Crypto.RLWE.fastBconv_overflow_unsigned`,
  `Cslib.Crypto.RLWE.fastBconv_overflow_centered`: unsigned and centered CRT reconstruction
  overflow bounds.
* `Cslib.Crypto.RLWE.behz_exactBconvSK_eq`, `Cslib.Crypto.RLWE.behz_exactBconvSK_centered_eq`,
  `Cslib.Crypto.RLWE.behz_exactBconvSKPoly_eq`: zero-error Shenoy–Kumaresan base conversion.
* `Cslib.Crypto.RLWE.hps_simpleScaling_exact`, `Cslib.Crypto.RLWE.hps_simpleScaling_dyadic`,
  `Cslib.Crypto.RLWE.hpsRNSBFVDecryptExact_eq_decrypt`,
  `Cslib.Crypto.RLWE.hpsRNSBFVDecryptDyadic_correct`: exact equivalence with `BFV.decrypt` and
  dyadic decryption correctness.
* `Cslib.Crypto.RLWE.hps_complexScaling_mod_eq`, `Cslib.Crypto.RLWE.hps_complexScaling_error`,
  `Cslib.Crypto.RLWE.hps_complexScalingPoly_rns_eq_and_error`: RNS consistency and error bound
  for HPS '19 complex scaling.
* `Cslib.Crypto.RLWE.bgvRNSModDown_dvd`, `Cslib.Crypto.RLWE.bgvRNSModDown_eq_cast`,
  `Cslib.Crypto.RLWE.bgvRNSModDown_modEq_of_one`, `Cslib.Crypto.RLWE.bgvRNSModDown_zmod_eq`,
  `Cslib.Crypto.RLWE.bgvRNSModDown_error_le`, `Cslib.Crypto.RLWE.bgvRNSModDownPoly_phase_error_le`,
  `Cslib.Crypto.RLWE.bgvRNSModDownCt_phase_and_error_le`: BGV `ModDown` divisibility,
  plaintext-modulus congruence, and phase scaling error bounds.
* `Cslib.Crypto.RLWE.isRNSRelinKey_rnsRelinKeyOfErr`,
  `Cslib.Crypto.RLWE.rnsRelin_phase_eq`, `Cslib.Crypto.RLWE.abs_rnsRelinNoise_le`,
  `Cslib.Crypto.RLWE.rnsRelin_phase_and_noise_le`: key-construction certificate, phase identity,
  and `ℓ_∞` noise bound for pure-RNS relinearization.

## References

Background references (primary paper PDFs were not locally inspected for internal theorem or
section locators):

* [J.-C. Bajard, J. Eynard, M. A. Hasan, and V. Zucca, *A Full RNS Variant of FV Like Somewhat
  Homomorphic Encryption Schemes*][BajardEynardHasanZucca2017], SAC 2016 / LNCS, 2017.
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019 / LNCS, 2019.
* [A. P. Shenoy and R. Kumaresan, *Fast base extension using a redundant modulus in
  RNS*][ShenoyKumaresan1989], IEEE Trans. Computers 38(2), 1989.
* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014.
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Finset

/-! ## Section 1: RNS Basis and CRT Ring Isomorphisms -/

/-- An RNS (Residue Number System) basis of `k` pairwise coprime moduli `q_i > 1`. -/
structure RNSBasis (k : ℕ) where
  /-- The `k` pairwise coprime RNS moduli. -/
  q : Fin k → ℕ
  /-- Every RNS modulus is strictly greater than `1`. -/
  hq : ∀ i, 1 < q i
  /-- The RNS moduli are pairwise coprime. -/
  hcop : Pairwise fun i j => Nat.Coprime (q i) (q j)

namespace RNSBasis

variable {k : ℕ} (B : RNSBasis k)

/-- The composite RNS modulus `Q = ∏ i, q_i`. -/
@[expose] def Q : ℕ := ∏ i : Fin k, B.q i

/-- The `i`-th RNS modulus viewed in `ℤ`. -/
@[expose] def qInt (i : Fin k) : ℤ := (B.q i : ℤ)

/-- Natural-number CRT cofactor `Q_i = ∏_{j ≠ i} q_j`. -/
@[expose] def cofactorNat (i : Fin k) : ℕ := ∏ j ∈ univ.erase i, B.q j

/-- Integer CRT cofactor `Q_i = crtCofactor B.qInt i`. -/
@[expose] def cofactor (i : Fin k) : ℤ := crtCofactor B.qInt i

/-- Local modular inverse `Q_i⁻¹ mod q_i` in `ZMod (B.q i)`. -/
@[expose] def invZMod (i : Fin k) : ZMod (B.q i) := (B.cofactorNat i : ZMod (B.q i))⁻¹

/-- Canonical integer representative `inv_i ∈ [0, q_i)` of `Q_i⁻¹ mod q_i`. -/
@[expose] def inv (i : Fin k) : ℤ := ((B.invZMod i).val : ℤ)

theorem q_pos (i : Fin k) : 0 < B.q i := lt_trans zero_lt_one (B.hq i)

theorem q_ne_zero (i : Fin k) : B.q i ≠ 0 := (B.q_pos i).ne'

theorem qInt_pos (i : Fin k) : 0 < B.qInt i := Int.natCast_pos.mpr (B.q_pos i)

theorem Q_pos : 0 < B.Q := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => B.q_ne_zero i)

theorem Q_ne_zero : B.Q ≠ 0 := B.Q_pos.ne'

theorem prod_qInt_eq_Q : (∏ i : Fin k, B.qInt i) = (B.Q : ℤ) := by
  simp [Q, qInt]

theorem q_dvd_Q (i : Fin k) : B.q i ∣ B.Q := dvd_prod_of_mem B.q (mem_univ i)

theorem cofactor_eq_natCast (i : Fin k) : B.cofactor i = (B.cofactorNat i : ℤ) := by
  simp [cofactor, crtCofactor, cofactorNat, qInt]

theorem q_mul_cofactorNat (i : Fin k) : B.q i * B.cofactorNat i = B.Q :=
  mul_prod_erase univ B.q (mem_univ i)

theorem qInt_mul_cofactor (i : Fin k) : B.qInt i * B.cofactor i = (B.Q : ℤ) := by
  rw [cofactor, mul_crtCofactor, prod_qInt_eq_Q]

theorem cofactorNat_pos (i : Fin k) : 0 < B.cofactorNat i :=
  Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun j _ => B.q_ne_zero j)

theorem cofactor_pos (i : Fin k) : 0 < B.cofactor i :=
  B.cofactor_eq_natCast i ▸ Int.natCast_pos.mpr (B.cofactorNat_pos i)

theorem q_dvd_cofactorNat {i j : Fin k} (hij : i ≠ j) : B.q i ∣ B.cofactorNat j :=
  dvd_prod_of_mem B.q (mem_erase.mpr ⟨hij, mem_univ i⟩)

theorem hcop_int : Pairwise fun i j => IsCoprime (B.qInt i) (B.qInt j) :=
  fun _ _ h => Nat.isCoprime_iff_coprime.mpr (B.hcop h)

theorem coprime_cofactorNat (i : Fin k) : Nat.Coprime (B.cofactorNat i) (B.q i) :=
  Nat.Coprime.prod_left fun _ hj => B.hcop (mem_erase.mp hj).1

theorem cofactorNat_mul_invZMod (i : Fin k) :
    (B.cofactorNat i : ZMod (B.q i)) * B.invZMod i = 1 :=
  ZMod.coe_mul_inv_eq_one (B.cofactorNat i) (B.coprime_cofactorNat i)

theorem cofactor_mul_inv_modEq (i : Fin k) :
    B.cofactor i * B.inv i ≡ 1 [ZMOD B.qInt i] := by
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  rw [qInt, ← ZMod.intCast_eq_intCast_iff]
  simpa [cofactor_eq_natCast, inv] using B.cofactorNat_mul_invZMod i

/-- Prefix sub-basis obtained by dropping the last modulus `B.q (Fin.last k)`. -/
@[expose] def init {k : ℕ} (B : RNSBasis (k + 1)) : RNSBasis k where
  q i := B.q i.castSucc
  hq i := B.hq i.castSucc
  hcop _ _ h := B.hcop ((Fin.castSucc_injective k).ne h)

/-- Composite modulus splits as `B.Q = B.init.Q * B.q (Fin.last k)`. -/
theorem Q_eq_init_mul_last {k : ℕ} (B : RNSBasis (k + 1)) :
    B.Q = B.init.Q * B.q (Fin.last k) :=
  Fin.prod_univ_castSucc B.q

/-- The prefix composite modulus `B.init.Q` is coprime to the dropped last modulus
`B.q (Fin.last k)`. -/
theorem coprime_init_Q_last {k : ℕ} (B : RNSBasis (k + 1)) :
    Nat.Coprime B.init.Q (B.q (Fin.last k)) :=
  Nat.Coprime.prod_left fun i _ => B.hcop (Fin.castSucc_lt_last i).ne

end RNSBasis

/-- Computable RNS CRT ring isomorphism `ZMod B.Q ≃+* (∀ i, ZMod (B.q i))`. -/
@[expose] def rnsRingEquiv {k : ℕ} (B : RNSBasis k) :
    ZMod B.Q ≃+* (∀ i : Fin k, ZMod (B.q i)) :=
  let toF : ZMod B.Q →+* (∀ i : Fin k, ZMod (B.q i)) :=
    RingHom.pi fun i => ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))
  let invF : (∀ i : Fin k, ZMod (B.q i)) → ZMod B.Q := fun v =>
    ∑ i : Fin k, (((v i * B.invZMod i).val : ℕ) : ZMod B.Q) * (B.cofactorNat i : ZMod B.Q)
  have hright : Function.RightInverse invF toF := fun v => by
    funext j
    have : NeZero (B.q j) := ⟨B.q_ne_zero j⟩
    simp only [toF, invF, RingHom.pi_apply, map_sum, map_mul, map_natCast]
    rw [sum_eq_single j]
    · rw [ZMod.natCast_zmod_val, mul_assoc, mul_comm (B.invZMod j), B.cofactorNat_mul_invZMod j,
        mul_one]
    · intro i _ hij
      have h0 : (B.cofactorNat i : ZMod (B.q j)) = 0 :=
        (ZMod.natCast_eq_zero_iff _ _).mpr (B.q_dvd_cofactorNat hij.symm)
      rw [h0, mul_zero]
    · intro hj; exact absurd (mem_univ j) hj
  have hleft : Function.LeftInverse invF toF := by
    have : NeZero B.Q := ⟨B.Q_ne_zero⟩
    have : ∀ i, NeZero (B.q i) := fun i => ⟨B.q_ne_zero i⟩
    have hcard : Fintype.card (ZMod B.Q) = Fintype.card (∀ i : Fin k, ZMod (B.q i)) := by
      rw [ZMod.card, Fintype.card_pi]; simp [RNSBasis.Q]
    have hbij := (Fintype.bijective_iff_surjective_and_card toF).mpr ⟨hright.surjective, hcard⟩
    exact fun x => hbij.1 (hright (toF x))
  { toFun := toF
    invFun := invF
    left_inv := hleft
    right_inv := hright
    map_mul' := toF.map_mul
    map_add' := toF.map_add }

@[simp] theorem rnsRingEquiv_apply {k : ℕ} (B : RNSBasis k) (x : ZMod B.Q) (i : Fin k) :
    rnsRingEquiv B x i = ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i)) x := rfl

theorem rnsRingEquiv_symm_apply {k : ℕ} (B : RNSBasis k) (v : ∀ i : Fin k, ZMod (B.q i)) :
    (rnsRingEquiv B).symm v =
      ∑ i : Fin k, (((v i * B.invZMod i).val : ℕ) : ZMod B.Q) *
        (B.cofactorNat i : ZMod B.Q) := rfl

theorem rnsRingEquiv_intCast {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsRingEquiv B (x : ZMod B.Q) i = (x : ZMod (B.q i)) := by
  simp [rnsRingEquiv_apply]

/-- Computable RNS CRT isomorphism on negacyclic polynomial rings
`Negacyclic (ZMod B.Q) d ≃+* (∀ i, Negacyclic (ZMod (B.q i)) d)`. -/
@[expose] def rnsPolyEquiv {k : ℕ} (B : RNSBasis k) (d : ℕ) :
    Negacyclic (ZMod B.Q) d ≃+* (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :=
  let toF : Negacyclic (ZMod B.Q) d →+* (∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) :=
    RingHom.pi fun i => mapPoly (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i)))
  { toFun := toF
    invFun := fun f => Negacyclic.ofCoeffs fun j =>
      (rnsRingEquiv B).symm fun i => (f i).coeffs j
    left_inv := fun p => by
      ext j
      simp only [toF, RingHom.pi_apply, coeffs_mapPoly]
      exact (rnsRingEquiv B).left_inv (p.coeffs j)
    right_inv := fun f => by
      funext i; ext j
      have h := congrFun ((rnsRingEquiv B).apply_symm_apply fun l => (f l).coeffs j) i
      simpa only [toF, RingHom.pi_apply, Negacyclic.coeffs_ofCoeffs, coeffs_mapPoly,
        rnsRingEquiv_apply] using h
    map_mul' := toF.map_mul
    map_add' := toF.map_add }

@[simp] theorem rnsPolyEquiv_apply {k : ℕ} (B : RNSBasis k) (d : ℕ)
    (p : Negacyclic (ZMod B.Q) d) (i : Fin k) :
    rnsPolyEquiv B d p i = mapPoly (ZMod.castHom (B.q_dvd_Q i) (ZMod (B.q i))) p := rfl

@[simp] theorem rnsPolyEquiv_coeffs {k : ℕ} (B : RNSBasis k) (d : ℕ)
    (p : Negacyclic (ZMod B.Q) d) (i : Fin k) (j : Fin d) :
    (rnsPolyEquiv B d p i).coeffs j = rnsRingEquiv B (p.coeffs j) i := rfl

/-- RLWE decryption phase `b - a * s` commutes componentwise with `rnsPolyEquiv`. -/
theorem rnsPolyEquiv_phase {k d : ℕ} (B : RNSBasis k)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q) (i : Fin k) :
    rnsPolyEquiv B d (ct.phase s) i =
      Ciphertext.phase (rnsPolyEquiv B d s i)
        ⟨rnsPolyEquiv B d ct.mask i, rnsPolyEquiv B d ct.body i⟩ := by
  simp [Ciphertext.phase]

/-- Reducing a cast integer polynomial via `rnsPolyEquiv` returns `castPoly` in each limb. -/
theorem rnsPolyEquiv_castPoly {k d : ℕ} (B : RNSBasis k) (x : Negacyclic ℤ d) (i : Fin k) :
    rnsPolyEquiv B d (castPoly x) i = castPoly x := by
  ext j
  simp

/-- Lifting an RNS polynomial vector matching `castPoly (q := B.q i) x` in every limb via
`(rnsPolyEquiv B d).symm` equals `castPoly (q := B.Q) x`. -/
theorem rnsPolyEquiv_symm_eq_castPoly {k d : ℕ} (B : RNSBasis k)
    (f : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) (x : Negacyclic ℤ d)
    (hf : ∀ i, f i = castPoly x) :
    (rnsPolyEquiv B d).symm f = castPoly (q := B.Q) x :=
  (rnsPolyEquiv B d).injective <| funext fun i => by
    rw [RingEquiv.apply_symm_apply, rnsPolyEquiv_castPoly, hf i]

/-- Any multiple of the composite modulus `B.Q` vanishes modulo every limb `B.q i`. -/
theorem castPoly_Q_smul {k d : ℕ} (B : RNSBasis k) (W : Negacyclic ℤ d) (i : Fin k) :
    castPoly (q := B.q i) ((B.Q : ℤ) • W) = 0 := by
  rw [← B.q_mul_cofactorNat i, Nat.cast_mul, mul_smul, castPoly_smul_self]

/-! ## Section 2: BEHZ '16 Fast & Exact Shenoy–Kumaresan Base Conversion -/

/-- Unsigned CRT coefficient `c_i = (x * Q_i⁻¹) mod q_i ∈ [0, q_i)` via `Cslib.crtCoefficient`. -/
@[expose] def rnsCoeffUnsigned {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) : ℤ :=
  crtCoefficient (B.qInt i) (B.inv i) x

/-- Unsigned CRT coefficient computed purely from RNS residues `r : ∀ i, ZMod (B.q i)`. -/
@[expose] def rnsCoeffUnsignedOfRes {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (i : Fin k) : ℤ :=
  ((r i * B.invZMod i).val : ℤ)

/-- Centered CRT coefficient `c_i = ((r_i * Q_i⁻¹ : ZMod q_i).valMinAbs) ∈ (-q_i/2, q_i/2]`. -/
@[expose] def rnsCoeffCentered {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (i : Fin k) : ℤ :=
  (r i * B.invZMod i).valMinAbs

theorem rnsCoeffUnsignedOfRes_intCast {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsCoeffUnsignedOfRes B (fun j => (x : ZMod (B.q j))) i = rnsCoeffUnsigned B x i := by
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  rw [rnsCoeffUnsignedOfRes, rnsCoeffUnsigned, crtCoefficient, RNSBasis.qInt, ← ZMod.val_intCast]
  simp [RNSBasis.inv]

theorem rnsCoeffUnsigned_modEq {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsCoeffUnsigned B x i * B.cofactor i ≡ x [ZMOD B.qInt i] :=
  crtCoefficient_modEq (B.qInt i) (B.inv i) x (B.cofactor i) (B.cofactor_mul_inv_modEq i)

theorem rnsCoeffCentered_modEq {k : ℕ} (B : RNSBasis k) (x : ℤ) (i : Fin k) :
    rnsCoeffCentered B (fun j => (x : ZMod (B.q j))) i * B.cofactor i ≡ x [ZMOD B.qInt i] := by
  rw [RNSBasis.qInt, ← ZMod.intCast_eq_intCast_iff, Int.cast_mul, rnsCoeffCentered,
    ZMod.coe_valMinAbs, RNSBasis.cofactor_eq_natCast, Int.cast_natCast, mul_assoc,
    mul_comm (B.invZMod i), B.cofactorNat_mul_invZMod i, mul_one]

/-- The centered CRT sum `∑ i, rnsCoeffCentered B r i * B.cofactor i` reduces to `r j` modulo
`B.q j`. -/
theorem rnsCoeffCentered_sum_cast {k : ℕ} (B : RNSBasis k) (r : ∀ i : Fin k, ZMod (B.q i))
    (j : Fin k) :
    ((∑ i, rnsCoeffCentered B r i * B.cofactor i : ℤ) : ZMod (B.q j)) = r j := by
  push_cast
  rw [sum_eq_single j (fun i _ hij => by
      rw [RNSBasis.cofactor_eq_natCast, Int.cast_natCast,
        (ZMod.natCast_eq_zero_iff _ _).mpr (B.q_dvd_cofactorNat hij.symm), mul_zero])
    (fun h => absurd (mem_univ j) h)]
  rw [rnsCoeffCentered, ZMod.coe_valMinAbs, RNSBasis.cofactor_eq_natCast, Int.cast_natCast,
    mul_assoc, mul_comm (B.invZMod j), B.cofactorNat_mul_invZMod j, mul_one]

private theorem rns_sum_div_qInt {k : ℕ} (B : RNSBasis k) (c : Fin k → ℤ) :
    (∑ i : Fin k, (c i : ℚ) / (B.qInt i : ℚ)) =
      ((∑ i : Fin k, c i * B.cofactor i : ℤ) : ℚ) / (B.Q : ℕ) := by
  simp only [Int.cast_sum, Int.cast_mul, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [← div_eq_mul_inv, ← div_eq_mul_inv,
    show ((B.Q : ℕ) : ℚ) = (B.qInt i : ℚ) * (B.cofactor i : ℚ) by
      exact_mod_cast (B.qInt_mul_cofactor i).symm,
    mul_div_mul_right _ _ (by exact_mod_cast (B.cofactor_pos i).ne')]

/-- Integer CRT sum identity derived directly from `Cslib.crt_circle_identity`:
any valid CRT coefficient vector satisfies `∑ i, c_i * Q_i = x + z * Q` for some `z : ℤ`. -/
theorem rns_crt_sum_eq_add_mul {k : ℕ} (B : RNSBasis k) (c : Fin k → ℤ) (x : ℤ)
    (hc : ∀ i, c i * B.cofactor i ≡ x [ZMOD B.qInt i]) :
    ∃ z : ℤ, (∑ i : Fin k, c i * B.cofactor i) = x + z * (B.Q : ℤ) := by
  obtain ⟨z, hz⟩ := crt_circle_identity B.qInt c x B.qInt_pos B.hcop_int hc
  rw [B.prod_qInt_eq_Q, rns_sum_div_qInt, Int.cast_natCast, ← sub_div,
    div_eq_iff (by exact_mod_cast B.Q_ne_zero), sub_eq_iff_eq_add'] at hz
  exact ⟨z, by exact_mod_cast hz⟩

/-- BEHZ '16 unsigned fast base conversion `FastBconv(r, p) = ∑ i, c_i * Q_i mod p`,
computed purely from the RNS residues `r` in basis `B`. -/
@[expose] def fastBconv {k : ℕ} (B : RNSBasis k) (r : ∀ i : Fin k, ZMod (B.q i)) (p : ℕ) :
    ZMod p :=
  ∑ i : Fin k, (rnsCoeffUnsignedOfRes B r i : ZMod p) * (B.cofactorNat i : ZMod p)

/-- BEHZ '16 centered fast base conversion `FastBconvCentered(r, p) = ∑ i, c_i^± * Q_i mod p`,
computed purely from the RNS residues `r` in basis `B`. -/
@[expose] def fastBconvCentered {k : ℕ} (B : RNSBasis k)
    (r : ∀ i : Fin k, ZMod (B.q i)) (p : ℕ) : ZMod p :=
  ∑ i : Fin k, (rnsCoeffCentered B r i : ZMod p) * (B.cofactorNat i : ZMod p)

/-- **Unsigned Fast Base Conversion Overflow** (after Bajard–Eynard–Hasan–Zucca): for `k ≥ 1` and
any integer `x`, the unsigned CRT lift `∑ i, rnsCoeffUnsigned B x i * Q_i` equals
`(x % Q) + α * Q` with `0 ≤ α ≤ k - 1`. -/
theorem fastBconv_overflow_unsigned {k : ℕ} (B : RNSBasis k) (hk : 1 ≤ k) (x : ℤ) :
    ∃ α : ℤ,
      (∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i) =
        (x % (B.Q : ℤ)) + α * (B.Q : ℤ) ∧
      0 ≤ α ∧ α ≤ (k : ℤ) - 1 := by
  obtain ⟨z, hz⟩ := rns_crt_sum_eq_add_mul B (rnsCoeffUnsigned B x) x (rnsCoeffUnsigned_modEq B x)
  have hQ : (0 : ℤ) < (B.Q : ℤ) := Int.natCast_pos.mpr B.Q_pos
  have hsum_nonneg : 0 ≤ ∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i :=
    sum_nonneg fun i _ =>
      mul_nonneg (crtCoefficient_mem (B.qInt_pos i) (B.inv i) x).1 (B.cofactor_pos i).le
  have hsum_lt : (∑ i : Fin k, rnsCoeffUnsigned B x i * B.cofactor i) < ∑ _i : Fin k, (B.Q : ℤ) :=
    sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, mem_univ _⟩ fun i _ => B.qInt_mul_cofactor i ▸
      mul_lt_mul_of_pos_right (crtCoefficient_mem (B.qInt_pos i) (B.inv i) x).2 (B.cofactor_pos i)
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_lt
  refine ⟨z + x / (B.Q : ℤ), by linarith [Int.mul_ediv_add_emod x (B.Q : ℤ)],
    by nlinarith [Int.emod_lt_of_pos x hQ, Int.mul_ediv_add_emod x (B.Q : ℤ)],
    by nlinarith [Int.emod_nonneg x hQ.ne', Int.mul_ediv_add_emod x (B.Q : ℤ)]⟩

/-- **Centered Fast Base Conversion Overflow**: for any `x : ZMod B.Q`, using centered CRT
coefficients `c_i = ((rnsRingEquiv B x i * B.invZMod i).valMinAbs)`, the lift satisfies
`∑ i, c_i * Q_i = x.valMinAbs + α * Q` with `2 * |α| ≤ k` (equivalently `|α| ≤ k / 2`). -/
theorem fastBconv_overflow_centered {k : ℕ} (B : RNSBasis k) (x : ZMod B.Q) :
    let c : Fin k → ℤ := rnsCoeffCentered B (rnsRingEquiv B x)
    ∃ α : ℤ,
      (∑ i : Fin k, c i * B.cofactor i) = x.valMinAbs + α * (B.Q : ℤ) ∧
      2 * |α| ≤ (k : ℤ) ∧ |α| ≤ (k / 2 : ℕ) := by
  intro c
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  rcases ZMod.valMinAbs_mem_Ioc x with ⟨hx1, hx2⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hQ1 : (B.Q : ℤ) = 1 := by simp [RNSBasis.Q]
    exact ⟨0, by simp [show x.valMinAbs = 0 by omega], by simp, by simp⟩
  obtain ⟨α, hα⟩ := rns_crt_sum_eq_add_mul B c x.valMinAbs fun i => by
    simpa only [c, show rnsRingEquiv B x = fun j => (x.valMinAbs : ZMod (B.q j)) from
      funext fun j => by rw [← rnsRingEquiv_intCast, ZMod.coe_valMinAbs]] using
      rnsCoeffCentered_modEq B x.valMinAbs i
  have hterm (i : Fin k) :
      -(B.Q : ℤ) < 2 * (c i * B.cofactor i) ∧ 2 * (c i * B.cofactor i) ≤ (B.Q : ℤ) := by
    have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
    have : -(B.q i : ℤ) < c i * 2 ∧ c i * 2 ≤ B.q i := ZMod.valMinAbs_mem_Ioc _
    have : (B.q i : ℤ) * B.cofactor i = B.Q := B.qInt_mul_cofactor i
    constructor <;> nlinarith [B.cofactor_pos i]
  have hlo : -(k : ℤ) * (B.Q : ℤ) < 2 * ∑ i : Fin k, c i * B.cofactor i := by
    simpa [mul_sum] using sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, mem_univ _⟩ fun i _ => (hterm i).1
  have hhi : 2 * ∑ i : Fin k, c i * B.cofactor i ≤ (k : ℤ) * (B.Q : ℤ) := by
    simpa [mul_sum] using sum_le_sum fun i (_ : i ∈ univ) => (hterm i).2
  have hQ : (0 : ℤ) < B.Q := Int.natCast_pos.mpr B.Q_pos
  have : -(k : ℤ) ≤ 2 * α ∧ 2 * α ≤ k := ⟨by nlinarith, by nlinarith⟩
  have h2abs : 2 * |α| ≤ (k : ℤ) := by rcases abs_cases α with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  exact ⟨α, hα, h2abs, by omega⟩

private theorem fastBconv_cast_eq {k : ℕ} (B : RNSBasis k) (c : Fin k → ℤ) (m : ℕ) :
    (∑ i : Fin k, (c i : ZMod m) * (B.cofactorNat i : ZMod m)) =
      ((∑ i : Fin k, c i * B.cofactor i : ℤ) : ZMod m) := by
  simp [RNSBasis.cofactor_eq_natCast]

private theorem sk_exact_step {Q m_sk p : ℕ} (hcop : Nat.Coprime Q m_sk) {x α : ℤ}
    {f : ∀ m : ℕ, ZMod m} (hf : ∀ m, f m = ((x + α * (Q : ℤ) : ℤ) : ZMod m))
    (g : ZMod m_sk → ZMod p) (hg : g (α : ZMod m_sk) = (α : ZMod p)) :
    f p - g ((f m_sk - (x : ZMod m_sk)) * (Q : ZMod m_sk)⁻¹) * (Q : ZMod p) = (x : ZMod p) := by
  have hrec : (f m_sk - (x : ZMod m_sk)) * (Q : ZMod m_sk)⁻¹ = (α : ZMod m_sk) := by
    rw [hf m_sk]
    push_cast
    rw [add_sub_cancel_left, mul_assoc, ZMod.coe_mul_inv_eq_one Q hcop, mul_one]
  rw [hrec, hg, hf p]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_sub_cancel_right]

/-- **BEHZ '16 / Shenoy–Kumaresan Exact Base Conversion (Unsigned)**: given RNS residues `r` in
basis `B` and redundant residue `r_sk` mod `m_sk`, recovers the exact overflow `α ∈ [0, k - 1]`
mod `m_sk` and outputs `(x : ZMod p)` for any target modulus `p`. -/
@[expose] def behzExactBconvSK {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (r : ∀ i : Fin k, ZMod (B.q i)) (r_sk : ZMod m_sk) (p : ℕ) : ZMod p :=
  let α_sk : ZMod m_sk := (fastBconv B r m_sk - r_sk) * (B.Q : ZMod m_sk)⁻¹
  fastBconv B r p - (α_sk.val : ZMod p) * (B.Q : ZMod p)

/-- **Exactness of unsigned Shenoy–Kumaresan base conversion** (BEHZ '16): when `k ≤ m_sk`,
`Nat.Coprime B.Q m_sk`, and `0 ≤ x < B.Q`, `behzExactBconvSK` computes `(x : ZMod p)` with
**zero approximation error** for every target modulus `p : ℕ`. -/
theorem behz_exactBconvSK_eq {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (hcop : Nat.Coprime B.Q m_sk) (hms : k ≤ m_sk)
    {x : ℤ} (hx0 : 0 ≤ x) (hxQ : x < (B.Q : ℤ)) (p : ℕ) :
    behzExactBconvSK B m_sk (fun i => (x : ZMod (B.q i))) (x : ZMod m_sk) p = (x : ZMod p) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [RNSBasis.Q, Fin.prod_univ_zero, Nat.cast_one] at hxQ
    simp [show x = 0 by omega, behzExactBconvSK, fastBconv]
  obtain ⟨α, hα, hα0, hαhi⟩ := fastBconv_overflow_unsigned B hk x
  rw [Int.emod_eq_of_lt hx0 hxQ] at hα
  have : NeZero m_sk := ⟨by omega⟩
  exact sk_exact_step (α := α) hcop
    (fun m => by simp only [fastBconv, rnsCoeffUnsignedOfRes_intCast, fastBconv_cast_eq, hα])
    (fun z => (z.val : ZMod p))
    (by rw [← Int.cast_natCast, ZMod.val_intCast, Int.emod_eq_of_lt hα0 (by omega)])

/-- **BEHZ '16 / Shenoy–Kumaresan Exact Base Conversion (Centered)**: uses centered CRT
coefficients `c_i^± ∈ (-q_i/2, q_i/2]` and centered overflow recovery `α ∈ (-m_sk/2, m_sk/2]`
to convert signed integers `2 * |x| < Q` exactly to any target modulus `p`. -/
@[expose] def behzExactBconvSKCentered {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (r : ∀ i : Fin k, ZMod (B.q i)) (r_sk : ZMod m_sk) (p : ℕ) : ZMod p :=
  let α_hat : ℤ := ((fastBconvCentered B r m_sk - r_sk) * (B.Q : ZMod m_sk)⁻¹).valMinAbs
  fastBconvCentered B r p - (α_hat : ZMod p) * (B.Q : ZMod p)

/-- **Exactness of centered Shenoy–Kumaresan base conversion**: when `Nat.Coprime B.Q m_sk`,
`2 * (k / 2) < m_sk`, and `2 * |x| < B.Q`, `behzExactBconvSKCentered` computes `(x : ZMod p)` with
**zero approximation error** for every target modulus `p : ℕ`. -/
theorem behz_exactBconvSK_centered_eq {k : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (hcop : Nat.Coprime B.Q m_sk) (hms : 2 * (k / 2) < m_sk)
    {x : ℤ} (hx : 2 * |x| < (B.Q : ℤ)) (p : ℕ) :
    behzExactBconvSKCentered B m_sk (fun i => (x : ZMod (B.q i))) (x : ZMod m_sk) p =
      (x : ZMod p) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have : NeZero m_sk := ⟨by omega⟩
  have hvma {M : ℕ} [NeZero M] {z : ℤ} (hz : 2 * |z| < (M : ℤ)) : (z : ZMod M).valMinAbs = z :=
    (ZMod.valMinAbs_spec _ z).mpr
      ⟨rfl, by rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> constructor <;> omega⟩
  obtain ⟨α, hα, -, hα_div⟩ := fastBconv_overflow_centered B (x : ZMod B.Q)
  rw [show rnsRingEquiv B (x : ZMod B.Q) = fun i => (x : ZMod (B.q i)) from
    funext (rnsRingEquiv_intCast B x), hvma hx] at hα
  exact sk_exact_step (α := α) hcop
    (fun m => by rw [fastBconvCentered, fastBconv_cast_eq, hα])
    (fun z => (z.valMinAbs : ZMod p)) (by rw [hvma (by omega)])

/-- Coefficientwise lift of unsigned Shenoy–Kumaresan exact base conversion to `Negacyclic`. -/
@[expose] def behzExactBconvSKPoly {k d : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (r : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (r_sk : Negacyclic (ZMod m_sk) d) (p : ℕ) : Negacyclic (ZMod p) d :=
  Negacyclic.ofCoeffs fun j =>
    behzExactBconvSK B m_sk (fun i => (r i).coeffs j) (r_sk.coeffs j) p

/-- Polynomial exactness of `behzExactBconvSKPoly` for `0 ≤ f_j < B.Q`. -/
theorem behz_exactBconvSKPoly_eq {k d : ℕ} (B : RNSBasis k) (m_sk : ℕ)
    (hcop : Nat.Coprime B.Q m_sk) (hms : k ≤ m_sk)
    (f : Negacyclic ℤ d) (hf0 : ∀ j, 0 ≤ f.coeffs j) (hfQ : ∀ j, f.coeffs j < (B.Q : ℤ))
    (p : ℕ) :
    behzExactBconvSKPoly B m_sk (fun i => castPoly (q := B.q i) f) (castPoly (q := m_sk) f) p =
      castPoly (q := p) f :=
  Negacyclic.ext (funext fun j => behz_exactBconvSK_eq B m_sk hcop hms (hf0 j) (hfQ j) p)

/-! ## Section 3: HPS '19 Exact & Dyadic BFV Scale-and-Round -/

/-- **HPS '19 Exact Simple Scaling**: multiplying `crt_circle_identity` by `t` shows
`round (∑ i, (t * c_i) / q_i)` matches `round ((t * x) / B.Q)` modulo `t`. -/
theorem hps_simpleScaling_exact {k : ℕ} (B : RNSBasis k) (t : ℕ) (x : ℤ) (c : Fin k → ℤ)
    (hc : ∀ i, c i * B.cofactor i ≡ x [ZMOD B.qInt i]) :
    round (∑ i : Fin k, (((t : ℤ) * c i : ℤ) : ℚ) / (B.qInt i : ℚ)) ≡
      round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ)) [ZMOD (t : ℤ)] := by
  obtain ⟨z, hz⟩ := crt_circle_identity B.qInt c x B.qInt_pos B.hcop_int hc
  rw [B.prod_qInt_eq_Q, sub_eq_iff_eq_add] at hz
  rw [show (∑ i : Fin k, (((t : ℤ) * c i : ℤ) : ℚ) / (B.qInt i : ℚ)) =
      (((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ) + (((t : ℤ) * z : ℤ) : ℚ) by
      simp only [Int.cast_mul, Int.cast_natCast, mul_div_assoc, ← mul_sum, hz]
      ring,
    round_add_intCast]
  exact Int.modEq_iff_dvd.mpr ⟨-z, by ring⟩

/-- HPS '19 `prec`-bit dyadic RNS simple scaling via `Cslib.crtCircleApprox`. -/
@[expose] def hpsSimpleScalingDyadic {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (c : Fin k → ℤ) : ℤ :=
  round ((t : ℚ) * crtCircleApprox B.qInt prec c)

/-- **HPS '19 Dyadic Simple Scaling** (via `Cslib.crt_dyadicCircleApprox_close`): with `prec`-bit
dyadic precision `k * t / 2 ^ prec < ε`, `hpsSimpleScalingDyadic` matches
`round ((t * x) / B.Q)` modulo `t` whenever the BFV scaled phase stays `ε` away from half-integers:
`|(t * x / Q) - round (t * x / Q)| < 1 / 2 - ε`. -/
theorem hps_simpleScaling_dyadic {k : ℕ} (B : RNSBasis k) (t prec : ℕ)
    {ε : ℚ} (x : ℤ) (c : Fin k → ℤ)
    (hc : ∀ i, c i * B.cofactor i ≡ x [ZMOD B.qInt i])
    (hprec : (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec < ε)
    (hnoise : |(((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ) -
      round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ))| < 1 / 2 - ε) :
    hpsSimpleScalingDyadic B t prec c ≡
      round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ)) [ZMOD (t : ℤ)] := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [hpsSimpleScalingDyadic]
  have htQ : (0 : ℚ) < (t : ℚ) := Nat.cast_pos.mpr ht
  obtain ⟨z, hz⟩ := crt_dyadicCircleApprox_close B.qInt c x prec B.qInt_pos B.hcop_int hc (by
    rw [Fintype.card_fin, lt_div_iff₀ htQ]
    simpa [mul_div_right_comm] using hprec)
  rw [show hpsSimpleScalingDyadic B t prec c =
      round ((((t : ℤ) * x : ℤ) : ℚ) / (B.Q : ℕ)) + (t : ℤ) * z by
    rw [hpsSimpleScalingDyadic, round_eq_iff, Set.mem_Ico]
    have hmul := abs_lt.mp (B.prod_qInt_eq_Q ▸ hz)
    have hne := abs_lt.mp hnoise
    push_cast [crtCircleApprox] at hmul hne ⊢
    constructor <;> nlinarith [mul_div_cancel₀ ε htQ.ne', mul_div_assoc (t : ℚ) (x : ℚ) (B.Q : ℚ)]]
  exact Int.modEq_iff_dvd.mpr ⟨-z, by ring⟩

/-- Exact HPS '19 RNS BFV decryption from the RNS representation of `ct.phase s`. -/
@[expose] def hpsRNSBFVDecryptExact {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (phase_rns : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) : Negacyclic (ZMod t) d :=
  Negacyclic.ofCoeffs fun j =>
    let c : Fin k → ℤ := rnsCoeffUnsignedOfRes B fun i => (phase_rns i).coeffs j
    (round (∑ i : Fin k, (((t : ℤ) * c i : ℤ) : ℚ) / (B.qInt i : ℚ)) : ZMod t)

private theorem rnsPhase_coeff_crt_modEq {k d : ℕ} (B : RNSBasis k)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q) (j : Fin d) (i : Fin k) :
    rnsCoeffUnsignedOfRes B (fun l => (rnsPolyEquiv B d (ct.phase s) l).coeffs j) i *
        B.cofactor i ≡ ((ct.phase s).coeffs j).valMinAbs [ZMOD B.qInt i] := by
  simpa only [show (fun l => (rnsPolyEquiv B d (ct.phase s) l).coeffs j) =
      (fun l => (((ct.phase s).coeffs j).valMinAbs : ZMod (B.q l))) from
    funext fun l => by rw [rnsPolyEquiv_coeffs, ← rnsRingEquiv_intCast, ZMod.coe_valMinAbs],
    rnsCoeffUnsignedOfRes_intCast] using rnsCoeffUnsigned_modEq B _ i

private theorem modulusSwitch_eq_round_valMinAbs {Q : ℕ} (t : ℕ) (a : ZMod Q) :
    ZMod.modulusSwitch t a = (round ((((t : ℤ) * a.valMinAbs : ℤ) : ℚ) / (Q : ℕ)) : ZMod t) := by
  simp only [ZMod.modulusSwitch, Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]

/-- **Exact bridge to `BFV.decrypt`**: HPS '19 exact RNS simple scaling on the RNS phase
`rnsPolyEquiv B d (ct.phase s)` equals `BFV.decrypt t s ct` identically on every ciphertext. -/
theorem hpsRNSBFVDecryptExact_eq_decrypt {k d : ℕ} (B : RNSBasis k) (t : ℕ)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q) :
    hpsRNSBFVDecryptExact B t (rnsPolyEquiv B d (ct.phase s)) = BFV.decrypt t s ct := by
  ext j
  simpa [hpsRNSBFVDecryptExact, BFV.decrypt, modulusSwitch_eq_round_valMinAbs] using
    (ZMod.intCast_eq_intCast_iff _ _ t).mpr
      (hps_simpleScaling_exact B t _ _ (rnsPhase_coeff_crt_modEq B s ct j))

/-- Dyadic `prec`-bit HPS '19 RNS BFV decryption from the RNS phase representation. -/
@[expose] def hpsRNSBFVDecryptDyadic {k d : ℕ} (B : RNSBasis k) (t prec : ℕ)
    (phase_rns : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d) : Negacyclic (ZMod t) d :=
  Negacyclic.ofCoeffs fun j =>
    let c : Fin k → ℤ := rnsCoeffUnsignedOfRes B fun i => (phase_rns i).coeffs j
    (hpsSimpleScalingDyadic B t prec c : ZMod t)

private theorem bfv_phase_round_margin {q t : ℕ} (hq : 0 < q)
    {ε : ℚ} (x m_j v_j : ℤ)
    (hdvd : (q : ℤ) ∣ x - ((BFV.delta q t : ℤ) * m_j + v_j))
    (hm : |m_j| ≤ (t - 1 : ℕ))
    (hnoise : 2 * ((t : ℚ) * |(v_j : ℚ)| + ((q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
      (1 - 2 * ε) * (q : ℚ)) :
    |(((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ) -
      round ((((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ))| < 1 / 2 - ε := by
  have hqQ : (0 : ℚ) < (q : ℕ) := Nat.cast_pos.mpr hq
  obtain ⟨K, hK⟩ := hdvd
  have hsub : (((t : ℤ) * x : ℤ) : ℚ) / (q : ℕ) - ((m_j + (t : ℤ) * K : ℤ) : ℚ) =
      ((t : ℚ) * v_j - ((q % t : ℕ) : ℚ) * m_j) / (q : ℕ) := by
    have hdiv : (t : ℚ) * (BFV.delta q t : ℚ) + ((q % t : ℕ) : ℚ) = q := by
      exact_mod_cast Nat.div_add_mod q t
    have hKQ := congrArg (Int.cast : ℤ → ℚ) hK
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast] at hKQ
    field_simp
    push_cast
    linear_combination (m_j : ℚ) * hdiv + (t : ℚ) * hKQ
  have hmQ : |(m_j : ℚ)| ≤ ((t - 1 : ℕ) : ℚ) := by exact_mod_cast hm
  have htri := abs_sub ((t : ℚ) * v_j) (((q % t : ℕ) : ℚ) * m_j)
  simp only [abs_mul, Nat.abs_cast] at htri
  refine (round_le _ (m_j + (t : ℤ) * K)).trans_lt ?_
  rw [hsub, abs_div, abs_of_pos hqQ, div_lt_iff₀ hqQ]
  nlinarith [Nat.cast_nonneg (α := ℚ) (q % t)]

/-- **Dyadic bridge to `BFV.decrypt` and `BFV.decrypt_correct`**: with `prec`-bit precision
`k * t / 2 ^ prec < ε` and `ε`-margin BFV noise
`2 * (t * |v_j| + (B.Q % t) * (t - 1)) < (1 - 2 * ε) * B.Q`, dyadic RNS decryption recovers
`m` exactly. -/
theorem hpsRNSBFVDecryptDyadic_correct {k d : ℕ} (B : RNSBasis k) (t prec : ℕ) [NeZero t]
    {ε : ℚ} (hprec : (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec < ε)
    (s : Negacyclic (ZMod B.Q) d) (ct : Ciphertext d B.Q)
    (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta B.Q t : ℤ) • BFV.plainLift m + v))
    (hnoise : ∀ j : Fin d,
      2 * ((t : ℚ) * |(v.coeffs j : ℚ)| + ((B.Q % t : ℕ) : ℚ) * (t - 1 : ℕ)) <
        (1 - 2 * ε) * (B.Q : ℚ)) :
    hpsRNSBFVDecryptDyadic B t prec (rnsPolyEquiv B d (ct.phase s)) = m := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  have hε0 : 0 ≤ ε := (show (0 : ℚ) ≤ _ by positivity).trans hprec.le
  rw [← BFV.decrypt_correct s ct m v hphase fun j => Int.cast_lt (R := ℚ).mp <| by
    simp only [Int.cast_mul, Int.cast_ofNat, Int.cast_add, Int.cast_abs, Int.cast_natCast]
    nlinarith [hnoise j]]
  ext j
  simp only [hpsRNSBFVDecryptDyadic, Negacyclic.coeffs_ofCoeffs, BFV.decrypt,
    modulusSwitch_eq_round_valMinAbs]
  refine (ZMod.intCast_eq_intCast_iff _ _ t).mpr
    (hps_simpleScaling_dyadic B t prec _ _ (rnsPhase_coeff_crt_modEq B s ct j) hprec
      (bfv_phase_round_margin B.Q_pos _ _ _ ?_ (BFV.abs_plainLift_le m j) (hnoise j)))
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, ZMod.coe_valMinAbs, sub_eq_zero]
  simpa only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
    Negacyclic.coeffs_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul,
    Int.cast_natCast] using congrArg (fun p : Negacyclic (ZMod B.Q) d => p.coeffs j) hphase

/-- Dyadic rounded quotient correction `w` in HPS '19 complex scaling `Q → P`. -/
@[expose] def hpsComplexScalingW {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (c : Fin k → ℤ) : ℤ :=
  round ((t : ℚ) *
    ((dyadicSumNumerator prec fun i => (c i : ℚ) / (B.qInt i : ℚ) : ℚ) / (2 : ℚ) ^ prec))

/-- Exact integer output of HPS '19 complex scaling `⌊(t / Q) · y⌉` at `prec`-bit dyadic
precision: `(t * y - (∑ i, (t * c_i) * Q_i - w * Q)) / Q`. -/
@[expose] def hpsComplexScalingInt {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (y : ℤ) : ℤ :=
  let c := rnsCoeffUnsigned B y
  let w := hpsComplexScalingW B t prec c
  ((t : ℤ) * y - ((∑ i : Fin k, ((t : ℤ) * c i) * B.cofactor i) - w * (B.Q : ℤ))) / (B.Q : ℤ)

/-- Pure RNS HPS '19 complex scaling `Q → P`: computes
`hpsComplexScalingInt B t prec y mod P` using only the RNS residues `r_Q` in basis `B`,
the residue `y_P` mod `P`, and `prec`-bit dyadic rounding. -/
@[expose] def hpsComplexScalingMod {k : ℕ} (B : RNSBasis k) (t prec P : ℕ)
    (r_Q : ∀ i : Fin k, ZMod (B.q i)) (y_P : ZMod P) : ZMod P :=
  let c := rnsCoeffUnsignedOfRes B r_Q
  let w := hpsComplexScalingW B t prec c
  (w : ZMod P) + (t : ZMod P) *
    (y_P * (B.Q : ZMod P)⁻¹ - ∑ i : Fin k, (c i : ZMod P) * (B.q i : ZMod P)⁻¹)

private theorem hpsComplexScaling_exact_div {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (y : ℤ) :
    ∃ α : ℤ,
      (∑ i : Fin k, rnsCoeffUnsigned B y i * B.cofactor i) = y + α * (B.Q : ℤ) ∧
      hpsComplexScalingInt B t prec y =
        hpsComplexScalingW B t prec (rnsCoeffUnsigned B y) - (t : ℤ) * α := by
  obtain ⟨α, hα⟩ := rns_crt_sum_eq_add_mul B (rnsCoeffUnsigned B y) y (rnsCoeffUnsigned_modEq B y)
  refine ⟨α, hα, ?_⟩
  dsimp only [hpsComplexScalingInt]
  rw [show (∑ i : Fin k, (t : ℤ) * rnsCoeffUnsigned B y i * B.cofactor i) =
      (t : ℤ) * (y + α * (B.Q : ℤ)) by simp only [← hα, mul_sum, mul_assoc]]
  rw [show (t : ℤ) * y - _ = (hpsComplexScalingW B t prec (rnsCoeffUnsigned B y) - (t : ℤ) * α) *
      (B.Q : ℤ) by ring, Int.mul_ediv_cancel _ (Int.natCast_ne_zero.mpr B.Q_ne_zero)]

/-- **Exact RNS consistency of HPS '19 complex scaling `Q → P`**: for any target modulus `P`
coprime to `B.Q`, the pure RNS routine `hpsComplexScalingMod` equals
`(hpsComplexScalingInt B t prec y : ZMod P)`. -/
theorem hps_complexScaling_mod_eq {k : ℕ} (B : RNSBasis k) (t prec P : ℕ)
    (hcop : Nat.Coprime B.Q P) (y : ℤ) :
    hpsComplexScalingMod B t prec P (fun i => (y : ZMod (B.q i))) (y : ZMod P) =
      (hpsComplexScalingInt B t prec y : ZMod P) := by
  obtain ⟨α, hα, hquot⟩ := hpsComplexScaling_exact_div B t prec y
  have hq_inv (i : Fin k) :
      (B.cofactorNat i : ZMod P) * (B.Q : ZMod P)⁻¹ = (B.q i : ZMod P)⁻¹ := by
    rw [← one_mul ((B.cofactorNat i : ZMod P) * _),
      ← ZMod.coe_mul_inv_eq_one (B.q i) (hcop.coprime_dvd_left (B.q_dvd_Q i)),
      mul_comm (B.q i : ZMod P), mul_assoc, ← mul_assoc (B.q i : ZMod P), ← Nat.cast_mul,
      B.q_mul_cofactorNat i, ZMod.coe_mul_inv_eq_one B.Q hcop, mul_one]
  dsimp only [hpsComplexScalingMod]
  rw [show rnsCoeffUnsignedOfRes B (fun i => (y : ZMod (B.q i))) = rnsCoeffUnsigned B y from
    funext (rnsCoeffUnsignedOfRes_intCast B y), hquot]
  simp_rw [← hq_inv, ← mul_assoc, ← sum_mul, fastBconv_cast_eq, hα]
  push_cast
  rw [add_mul, mul_assoc, ZMod.coe_mul_inv_eq_one B.Q hcop, mul_one]
  ring

/-- **HPS '19 Complex Scaling Error Bound**: RNS BFV multiplication scaling `Q → P` at `prec`-bit
dyadic precision approximates `(t / Q) · y` within `|err| ≤ 1/2 + k * t / 2 ^ prec` for arbitrary
integers `y : ℤ`. -/
theorem hps_complexScaling_error {k : ℕ} (B : RNSBasis k) (t prec : ℕ) (y : ℤ) :
    |(hpsComplexScalingInt B t prec y : ℚ) - (((t : ℤ) * y : ℤ) : ℚ) / (B.Q : ℕ)| ≤
      1 / 2 + (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec := by
  obtain ⟨α, hα, hquot⟩ := hpsComplexScaling_exact_div B t prec y
  set f : Fin k → ℚ := fun i => (rnsCoeffUnsigned B y i : ℚ) / (B.qInt i : ℚ)
  have hsum_eq : (∑ i : Fin k, f i) = (y : ℚ) / (B.Q : ℕ) + (α : ℚ) := by
    rw [rns_sum_div_qInt, hα, Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div,
      mul_div_cancel_right₀ _ (by exact_mod_cast B.Q_ne_zero)]
  have hdyad := Fintype.card_fin k ▸ dyadicSumNumerator_error prec f
  have hround := abs_le.mp (abs_sub_round
    ((t : ℚ) * ((dyadicSumNumerator prec f : ℚ) / (2 : ℚ) ^ prec)))
  rw [hquot, hpsComplexScalingW, abs_le]
  push_cast
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℚ) t, hdyad.1, hdyad.2,
    mul_div_assoc (t : ℚ) (y : ℚ) (B.Q : ℚ),
    show (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec = (t : ℚ) * ((k : ℚ) / (2 : ℚ) ^ prec) by ring]

/-- Coefficientwise lift of HPS '19 complex scaling `Q → P` to integer negacyclic polynomials. -/
@[expose] def hpsComplexScalingPolyInt {k d : ℕ} (B : RNSBasis k) (t prec : ℕ)
    (y : Negacyclic ℤ d) : Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun j => hpsComplexScalingInt B t prec (y.coeffs j)

/-- Coefficientwise pure-RNS lift of HPS '19 complex scaling from basis `B` to target basis `B'`. -/
@[expose] def hpsComplexScalingPolyRNS {k k' d : ℕ} (B : RNSBasis k) (B' : RNSBasis k')
    (t prec : ℕ) (r_Q : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (r_P : ∀ l : Fin k', Negacyclic (ZMod (B'.q l)) d) :
    ∀ l : Fin k', Negacyclic (ZMod (B'.q l)) d :=
  fun l => Negacyclic.ofCoeffs fun j =>
    hpsComplexScalingMod B t prec (B'.q l) (fun i => (r_Q i).coeffs j) ((r_P l).coeffs j)

/-- Polynomial RNS-to-RNS complex scaling matches `hpsComplexScalingPolyInt` in every limb of `B'`
and satisfies the coefficientwise error bound `≤ 1 / 2 + k * t / 2 ^ prec`. -/
theorem hps_complexScalingPoly_rns_eq_and_error {k k' d : ℕ} (B : RNSBasis k) (B' : RNSBasis k')
    (t prec : ℕ) (hcop : Nat.Coprime B.Q B'.Q) (y : Negacyclic ℤ d) :
    (hpsComplexScalingPolyRNS B B' t prec
        (fun i => castPoly (q := B.q i) y) (fun l => castPoly (q := B'.q l) y) =
      rnsPolyEquiv B' d (castPoly (q := B'.Q) (hpsComplexScalingPolyInt B t prec y))) ∧
    ∀ j : Fin d,
      |((hpsComplexScalingPolyInt B t prec y).coeffs j : ℚ) -
          (((t : ℤ) * y.coeffs j : ℤ) : ℚ) / (B.Q : ℕ)| ≤
        1 / 2 + (k : ℚ) * (t : ℚ) / (2 : ℚ) ^ prec :=
  ⟨funext fun l => Negacyclic.ext (funext fun j => by
      simpa [hpsComplexScalingPolyRNS, castPoly, hpsComplexScalingPolyInt, rnsRingEquiv_intCast]
        using hps_complexScaling_mod_eq B t prec (B'.q l) (hcop.coprime_dvd_right (B'.q_dvd_Q l))
          (y.coeffs j)),
    fun j => hps_complexScaling_error B t prec (y.coeffs j)⟩

/-! ## Section 4: BGV RNS `ModDown` (Prime-Dropping Modulus Switch) -/

/-- BGV RNS `ModDown` centered correction `δ = (-c_last * t⁻¹ : ZMod q_last).valMinAbs`. -/
@[expose] def bgvRNSModDownDelta (t q_last : ℕ) (c_last : ZMod q_last) : ℤ :=
  (-c_last * (t : ZMod q_last)⁻¹).valMinAbs

/-- Pure RNS BGV `ModDown` dropping `q_last` from `Q = B'.Q * q_last`:
`c'_i = (c_i + t * δ) * q_last⁻¹ mod q_i`. -/
@[expose] def bgvRNSModDown {k : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (r : ∀ i : Fin k, ZMod (B'.q i)) (c_last : ZMod q_last) : ∀ i : Fin k, ZMod (B'.q i) :=
  let δ : ℤ := bgvRNSModDownDelta t q_last c_last
  fun i => (r i + (t : ZMod (B'.q i)) * (δ : ZMod (B'.q i))) * (q_last : ZMod (B'.q i))⁻¹

/-- Exact integer quotient `c' = (c + t * δ) / q_last` of BGV RNS `ModDown`. -/
@[expose] def bgvRNSModDownInt (t q_last : ℕ) (c : ℤ) : ℤ :=
  (c + (t : ℤ) * bgvRNSModDownDelta t q_last (c : ZMod q_last)) / (q_last : ℤ)

/-- **Exact divisibility of BGV RNS `ModDown`**: when `Nat.Coprime t q_last`, `q_last` divides
`c + t * δ`, so `q_last * c' = c + t * δ`. -/
theorem bgvRNSModDown_dvd (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (q_last : ℤ) ∣ c + (t : ℤ) * bgvRNSModDownDelta t q_last (c : ZMod q_last) := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, bgvRNSModDownDelta]
  push_cast
  linear_combination -(c : ZMod q_last) * ZMod.coe_mul_inv_eq_one t hcop

/-- Exact integer multiplication identity `q_last * bgvRNSModDownInt t q_last c = c + t * δ`. -/
theorem bgvRNSModDown_mul_eq (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (q_last : ℤ) * bgvRNSModDownInt t q_last c =
      c + (t : ℤ) * bgvRNSModDownDelta t q_last (c : ZMod q_last) :=
  Int.mul_ediv_cancel' (bgvRNSModDown_dvd t q_last hcop c)

/-- **Exact RNS consistency of BGV `ModDown`**: for every remaining limb `q_i` of `B'`,
`bgvRNSModDown` computes `(bgvRNSModDownInt t q_last c : ZMod (B'.q i))`. -/
theorem bgvRNSModDown_eq_cast {k : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (hcop_Q : Nat.Coprime B'.Q q_last) (hcop_t : Nat.Coprime t q_last) (c : ℤ) (i : Fin k) :
    bgvRNSModDown B' t q_last (fun j => (c : ZMod (B'.q j))) (c : ZMod q_last) i =
      (bgvRNSModDownInt t q_last c : ZMod (B'.q i)) := by
  have hcast := congrArg (Int.cast : ℤ → ZMod (B'.q i)) (bgvRNSModDown_mul_eq t q_last hcop_t c)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hcast
  dsimp only [bgvRNSModDown]
  rw [← hcast, mul_comm (q_last : ZMod (B'.q i)), mul_assoc,
    ZMod.coe_mul_inv_eq_one q_last (hcop_Q.coprime_dvd_left (B'.q_dvd_Q i)).symm, mul_one]

/-- **General plaintext-modulus congruence of BGV `ModDown`**: `q_last * c' ≡ c [ZMOD t]`. -/
theorem bgvRNSModDown_modEq (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (q_last : ℤ) * bgvRNSModDownInt t q_last c ≡ c [ZMOD (t : ℤ)] := by
  rw [bgvRNSModDown_mul_eq t q_last hcop c]
  simpa only [add_zero] using (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right (t : ℤ) _)).add_left c

/-- **Exact congruence `c' ≡ c [ZMOD t]`** when `q_last ≡ 1 [MOD t]` (standard BGV prime choice). -/
theorem bgvRNSModDown_modEq_of_one (t q_last : ℕ) (h1 : q_last ≡ 1 [MOD t]) (c : ℤ) :
    bgvRNSModDownInt t q_last c ≡ c [ZMOD (t : ℤ)] := by
  have hcop : Nat.Coprime t q_last := (Nat.coprime_of_mul_modEq_one 1 (by simpa using h1)).symm
  simpa only [Nat.cast_one, one_mul] using
    ((Int.natCast_modEq_iff.mpr h1).symm.mul_right _).trans (bgvRNSModDown_modEq t q_last hcop c)

/-- **General explicit `ZMod t` relation of BGV `ModDown`**:
`(c' : ZMod t) = (q_last : ZMod t)⁻¹ * (c : ZMod t)` for any coprime `t, q_last`. -/
theorem bgvRNSModDown_zmod_eq (t q_last : ℕ) (hcop : Nat.Coprime t q_last) (c : ℤ) :
    (bgvRNSModDownInt t q_last c : ZMod t) = (q_last : ZMod t)⁻¹ * (c : ZMod t) := by
  have hcast : (q_last : ZMod t) * (bgvRNSModDownInt t q_last c : ZMod t) = (c : ZMod t) := by
    simpa [Int.cast_mul, Int.cast_natCast] using
      (ZMod.intCast_eq_intCast_iff _ _ t).mpr (bgvRNSModDown_modEq t q_last hcop c)
  linear_combination (bgvRNSModDownInt t q_last c : ZMod t) *
    (-ZMod.coe_mul_inv_eq_one q_last hcop.symm) + (q_last : ZMod t)⁻¹ * hcast

private theorem abs_bgvRNSModDownDelta_le {t q_last : ℕ} (hq : 0 < q_last) (c : ℤ) :
    |bgvRNSModDownDelta t q_last (c : ZMod q_last)| ≤ (q_last / 2 : ℕ) := by
  have : NeZero q_last := ⟨hq.ne'⟩
  rw [bgvRNSModDownDelta, ← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)

private theorem modDown_rat_error_le {t q_last : ℕ} (hq : 0 < q_last) {c' c e M : ℤ}
    (hM : 0 ≤ M) (hmul : (q_last : ℤ) * c' = c + (t : ℤ) * e) (he : |e| ≤ M * (q_last / 2 : ℕ)) :
    |(c' : ℚ) - (c : ℚ) / (q_last : ℕ)| ≤ ((t : ℚ) / 2) * (M : ℚ) := by
  have hqQ : (0 : ℚ) < (q_last : ℕ) := Nat.cast_pos.mpr hq
  have hdiff : (c' : ℚ) - (c : ℚ) / (q_last : ℕ) = (t : ℚ) * (e : ℚ) / (q_last : ℕ) := by
    field_simp
    exact_mod_cast (show c' * (q_last : ℤ) - c = (t : ℤ) * e by linarith)
  have h2Q : (2 : ℚ) * |(e : ℚ)| ≤ (M : ℚ) * (q_last : ℕ) := by
    exact_mod_cast (show 2 * |e| ≤ M * (q_last : ℤ) by
      nlinarith [show (2 : ℤ) * ((q_last / 2 : ℕ) : ℤ) ≤ q_last by omega])
  rw [hdiff, abs_div, abs_mul, abs_of_pos hqQ, abs_of_nonneg (Nat.cast_nonneg t), div_le_iff₀ hqQ]
  nlinarith [Nat.cast_nonneg (α := ℚ) t]

/-- **Rounding / noise-scaling bound of BGV RNS `ModDown`**:
`|c' - c / q_last| ≤ t / 2` for every `q_last > 0` coprime to `t`. -/
theorem bgvRNSModDown_error_le (t q_last : ℕ) (hq : 0 < q_last) (hcop : Nat.Coprime t q_last)
    (c : ℤ) :
    |(bgvRNSModDownInt t q_last c : ℚ) - (c : ℚ) / (q_last : ℕ)| ≤ (t : ℚ) / 2 := by
  simpa only [Int.cast_one, mul_one] using modDown_rat_error_le hq zero_le_one
    (bgvRNSModDown_mul_eq t q_last hcop c)
    (by simpa only [one_mul] using abs_bgvRNSModDownDelta_le hq c)

/-- Coefficientwise lift of pure-RNS BGV `ModDown` to `Negacyclic` polynomials. -/
@[expose] def bgvRNSModDownPoly {k d : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (r : ∀ i : Fin k, Negacyclic (ZMod (B'.q i)) d)
    (c_last : Negacyclic (ZMod q_last) d) :
    ∀ i : Fin k, Negacyclic (ZMod (B'.q i)) d :=
  fun i => Negacyclic.ofCoeffs fun j =>
    bgvRNSModDown B' t q_last (fun l => (r l).coeffs j) (c_last.coeffs j) i

/-- Coefficientwise integer lift of BGV `ModDown` to `Negacyclic ℤ d`. -/
@[expose] def bgvRNSModDownPolyInt {d : ℕ} (t q_last : ℕ) (p : Negacyclic ℤ d) :
    Negacyclic ℤ d :=
  Negacyclic.ofCoeffs fun j => bgvRNSModDownInt t q_last (p.coeffs j)

/-- Exact integer phase identity for coefficientwise BGV `ModDown` under `Nat.Coprime t q_last`. -/
theorem bgvRNSModDownPoly_phase_eq {d : ℕ} (t q_last : ℕ)
    (hcop_t : Nat.Coprime t q_last) (a b s : Negacyclic ℤ d) :
    let a' := bgvRNSModDownPolyInt t q_last a
    let b' := bgvRNSModDownPolyInt t q_last b
    let δa : Negacyclic ℤ d := Negacyclic.ofCoeffs fun j =>
      bgvRNSModDownDelta t q_last (a.coeffs j : ZMod q_last)
    let δb : Negacyclic ℤ d := Negacyclic.ofCoeffs fun j =>
      bgvRNSModDownDelta t q_last (b.coeffs j : ZMod q_last)
    (q_last : ℤ) • (b' - a' * s) = (b - a * s) + (t : ℤ) • (δb - δa * s) := by
  intro a' b' δa δb
  have hmul (p : Negacyclic ℤ d) : (q_last : ℤ) • bgvRNSModDownPolyInt t q_last p =
      p + (t : ℤ) • Negacyclic.ofCoeffs fun l =>
        bgvRNSModDownDelta t q_last (p.coeffs l : ZMod q_last) :=
    Negacyclic.ext (funext fun j => bgvRNSModDown_mul_eq t q_last hcop_t (p.coeffs j))
  dsimp only [a', b', δa, δb]
  rw [smul_sub, ← smul_mul_assoc, hmul b, hmul a, add_mul, smul_mul_assoc, smul_sub]
  abel

/-- Coefficientwise magnitude bound on the BGV `ModDown` phase-error polynomial `δb - δa * s`
for `0 < q_last`. -/
theorem abs_bgvRNSModDownPoly_delta_sub_mul_le {d : ℕ} (t q_last : ℕ)
    (hq : 0 < q_last) (a b s : Negacyclic ℤ d) (j : Fin d) :
    let δa : Negacyclic ℤ d := Negacyclic.ofCoeffs fun l =>
      bgvRNSModDownDelta t q_last (a.coeffs l : ZMod q_last)
    let δb : Negacyclic ℤ d := Negacyclic.ofCoeffs fun l =>
      bgvRNSModDownDelta t q_last (b.coeffs l : ZMod q_last)
    |(δb - δa * s).coeffs j| ≤ (1 + ∑ l : Fin d, |s.coeffs l|) * (q_last / 2 : ℕ) := by
  intro δa δb
  have hmul_bd : |(δa * s).coeffs j| ≤ (∑ l : Fin d, |s.coeffs l|) * (q_last / 2 : ℕ) := by
    rw [Negacyclic.coeffs_mul, negacyclicMul_comm]
    exact abs_negacyclicMul_le_sum_abs_mul (fun l => abs_bgvRNSModDownDelta_le hq (a.coeffs l)) j
  rw [Negacyclic.coeffs_sub, Pi.sub_apply]
  linarith [abs_sub (δb.coeffs j) ((δa * s).coeffs j),
    show |δb.coeffs j| ≤ (q_last / 2 : ℕ) from abs_bgvRNSModDownDelta_le hq (b.coeffs j)]

/-- **Polynomial BGV RNS `ModDown` consistency and ciphertext phase scaling bound**:
dropping `q_last` componentwise on `(a, b)` matches `bgvRNSModDownPolyInt` in every RNS limb of
`B'`, scales the decryption phase `p = b - a * s` to `p' = b' - a' * s` satisfying
`q_last • p' ≡ p [ZMOD t]` and `|p'_j - p_j / q_last| ≤ (t / 2) * (1 + ‖s‖₁)`. -/
theorem bgvRNSModDownPoly_phase_error_le {k d : ℕ} (B' : RNSBasis k) (t q_last : ℕ)
    (hq : 0 < q_last) (hcop_Q : Nat.Coprime B'.Q q_last) (hcop_t : Nat.Coprime t q_last)
    (a b s : Negacyclic ℤ d) :
    let a' := bgvRNSModDownPolyInt t q_last a
    let b' := bgvRNSModDownPolyInt t q_last b
    (bgvRNSModDownPoly B' t q_last (fun i => castPoly (q := B'.q i) a) (castPoly a) =
        rnsPolyEquiv B' d (castPoly (q := B'.Q) a')) ∧
    (bgvRNSModDownPoly B' t q_last (fun i => castPoly (q := B'.q i) b) (castPoly b) =
        rnsPolyEquiv B' d (castPoly (q := B'.Q) b')) ∧
    (∀ j : Fin d, (q_last : ℤ) * (b' - a' * s).coeffs j ≡ (b - a * s).coeffs j [ZMOD (t : ℤ)]) ∧
    (∀ j : Fin d,
      |((b' - a' * s).coeffs j : ℚ) - ((b - a * s).coeffs j : ℚ) / (q_last : ℕ)| ≤
        ((t : ℚ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|)) := by
  intro a' b'
  let δ (p : Negacyclic ℤ d) : Negacyclic ℤ d :=
    Negacyclic.ofCoeffs fun l => bgvRNSModDownDelta t q_last (p.coeffs l : ZMod q_last)
  have hph : (q_last : ℤ) • (b' - a' * s) = (b - a * s) + (t : ℤ) • (δ b - δ a * s) :=
    bgvRNSModDownPoly_phase_eq t q_last hcop_t a b s
  have hj (j : Fin d) : (q_last : ℤ) * (b' - a' * s).coeffs j =
      (b - a * s).coeffs j + (t : ℤ) * (δ b - δ a * s).coeffs j := by
    simpa only [Negacyclic.coeffs_smul, Negacyclic.coeffs_add, Pi.smul_apply, Pi.add_apply,
      smul_eq_mul] using congrArg (fun p : Negacyclic ℤ d => p.coeffs j) hph
  have hcast (p : Negacyclic ℤ d) :
      bgvRNSModDownPoly B' t q_last (fun i => castPoly (q := B'.q i) p) (castPoly p) =
        rnsPolyEquiv B' d (castPoly (q := B'.Q) (bgvRNSModDownPolyInt t q_last p)) :=
    funext fun i => Negacyclic.ext (funext fun j => by
      simpa [bgvRNSModDownPoly, bgvRNSModDownPolyInt] using
        bgvRNSModDown_eq_cast B' t q_last hcop_Q hcop_t (p.coeffs j) i)
  refine ⟨hcast a, hcast b,
    fun j => Int.modEq_iff_dvd.mpr ⟨-(δ b - δ a * s).coeffs j, by linarith [hj j]⟩,
    fun j => ?_⟩
  simpa only [Int.cast_add, Int.cast_one, Int.cast_sum, Int.cast_abs] using
    modDown_rat_error_le (M := 1 + ∑ l : Fin d, |s.coeffs l|) hq (by positivity) (hj j)
      (abs_bgvRNSModDownPoly_delta_sub_mul_le t q_last hq a b s j)

/-- Ciphertext-level pure-RNS BGV `ModDown` from `B : RNSBasis (k + 1)` to `B.init`,
applying `bgvRNSModDownPoly B.init t (B.q (Fin.last k))` componentwise to `.mask` and `.body`. -/
@[expose] def bgvRNSModDownCt {k d : ℕ} (B : RNSBasis (k + 1)) (t : ℕ)
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) :
    ∀ i : Fin k, Ciphertext d (B.init.q i) :=
  let a' := bgvRNSModDownPoly B.init t (B.q (Fin.last k))
    (fun i => (rct i.castSucc).mask) (rct (Fin.last k)).mask
  let b' := bgvRNSModDownPoly B.init t (B.q (Fin.last k))
    (fun i => (rct i.castSucc).body) (rct (Fin.last k)).body
  fun i => ⟨a' i, b' i⟩

/-- **Ciphertext-level BGV RNS `ModDown` phase identity, congruence, and `ℚ` scaling error**:
given `Nat.Coprime t (B.q (Fin.last k))` and an RNS ciphertext `rct` whose limbwise phase equals
`castPoly v`, `bgvRNSModDownCt B t rct` yields an integer phase `v'` matching every limb of
`B.init`, satisfying `q_last * v'_r ≡ v_r [ZMOD t]` and
`|v'_r - v_r / q_last| ≤ (t / 2) * (1 + ∑ l, |s_l|)`. -/
theorem bgvRNSModDownCt_phase_and_error_le {k d : ℕ} (B : RNSBasis (k + 1)) (t : ℕ)
    (s : Negacyclic ℤ d) (hcop_t : Nat.Coprime t (B.q (Fin.last k)))
    (rct : ∀ i : Fin (k + 1), Ciphertext d (B.q i)) (v : Negacyclic ℤ d)
    (hph : ∀ i : Fin (k + 1), (rct i).phase (castPoly s) = castPoly v) :
    ∃ v' : Negacyclic ℤ d,
      (∀ i : Fin k, (bgvRNSModDownCt B t rct i).phase (castPoly s) = castPoly v') ∧
      (∀ r : Fin d, (B.q (Fin.last k) : ℤ) * v'.coeffs r ≡ v.coeffs r [ZMOD (t : ℤ)]) ∧
      (∀ r : Fin d,
        |(v'.coeffs r : ℚ) - (v.coeffs r : ℚ) / (B.q (Fin.last k) : ℕ)| ≤
          ((t : ℚ) / 2) * (1 + ∑ l : Fin d, |(s.coeffs l : ℚ)|)) := by
  have : NeZero B.Q := ⟨B.Q_ne_zero⟩
  set q_last := B.q (Fin.last k)
  let lift (f : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) : Negacyclic ℤ d :=
    centerLiftPoly ((rnsPolyEquiv B d).symm f)
  have hlift (f : ∀ i : Fin (k + 1), Negacyclic (ZMod (B.q i)) d) (i : Fin (k + 1)) :
      castPoly (q := B.q i) (lift f) = f i := by
    rw [← rnsPolyEquiv_castPoly B, castPoly_centerLiftPoly, RingEquiv.apply_symm_apply]
  let a_int := lift fun i => (rct i).mask
  let b_int := lift fun i => (rct i).body
  obtain ⟨u, hu⟩ := exists_quot_of_castPoly_eq B.Q (b_int - a_int * s) v <|
    (rnsPolyEquiv B d).injective <| funext fun i => by
      rw [rnsPolyEquiv_castPoly, rnsPolyEquiv_castPoly, map_sub, map_mul, hlift _ i, hlift _ i]
      exact hph i
  obtain ⟨ha_eq, hb_eq, hmod, herr_q⟩ := bgvRNSModDownPoly_phase_error_le B.init t q_last
    (B.q_pos (Fin.last k)) B.coprime_init_Q_last hcop_t a_int b_int s
  let a' := bgvRNSModDownPolyInt t q_last a_int
  let b' := bgvRNSModDownPolyInt t q_last b_int
  let v' := b' - a' * s - (B.init.Q : ℤ) • u
  have hsplit (r : Fin d) : (b_int - a_int * s).coeffs r =
      v.coeffs r + (B.init.Q : ℤ) * (q_last : ℤ) * u.coeffs r := by
    have hZ := congrArg (fun g : Negacyclic ℤ d => g.coeffs r) hu
    rwa [Negacyclic.coeffs_add, Pi.add_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
      smul_eq_mul, B.Q_eq_init_mul_last, Nat.cast_mul] at hZ
  have hmodPoly (f : ∀ l : Fin (k + 1), Negacyclic (ZMod (B.q l)) d)
      (heq : bgvRNSModDownPoly B.init t q_last (fun _ => castPoly (lift f))
          (castPoly (lift f)) =
        rnsPolyEquiv B.init d (castPoly (bgvRNSModDownPolyInt t q_last (lift f)))) (i : Fin k) :
      bgvRNSModDownPoly B.init t q_last (fun l => f l.castSucc) (f (Fin.last k)) i =
        castPoly (bgvRNSModDownPolyInt t q_last (lift f)) :=
    (congrArg₂ (fun g h => bgvRNSModDownPoly B.init t q_last g h i)
      (funext fun l => (hlift f l.castSucc).symm :
        ((fun l : Fin k => f l.castSucc) : ∀ l, Negacyclic (ZMod (B.init.q l)) d) = _)
      (hlift f (Fin.last k)).symm).trans
      ((congrFun heq i).trans (rnsPolyEquiv_castPoly B.init _ i))
  refine ⟨v', fun i => ?_, fun r => ?_, fun r => ?_⟩
  · change bgvRNSModDownPoly B.init t q_last (fun l => (rct l.castSucc).body)
        (rct (Fin.last k)).body i -
      bgvRNSModDownPoly B.init t q_last (fun l => (rct l.castSucc).mask)
        (rct (Fin.last k)).mask i * castPoly s = _
    rw [hmodPoly _ hb_eq, hmodPoly _ ha_eq, map_sub, map_sub, map_mul, castPoly_Q_smul B.init u i,
      sub_zero]
  · have hsub : (q_last : ℤ) * v'.coeffs r = (q_last : ℤ) * (b' - a' * s).coeffs r -
        (B.init.Q : ℤ) * (q_last : ℤ) * u.coeffs r := by
      simp only [v', Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
        smul_eq_mul]
      ring
    rw [hsub, show v.coeffs r = (b_int - a_int * s).coeffs r -
        (B.init.Q : ℤ) * (q_last : ℤ) * u.coeffs r by linarith [hsplit r]]
    exact (hmod r).sub_right _
  · have hq_ne : (q_last : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (B.q_ne_zero (Fin.last k))
    have heq_r : (v'.coeffs r : ℚ) - (v.coeffs r : ℚ) / q_last =
        ((b' - a' * s).coeffs r : ℚ) - ((b_int - a_int * s).coeffs r : ℚ) / q_last := by
      rw [show ((b_int - a_int * s).coeffs r : ℚ) =
        (v.coeffs r : ℚ) + (B.init.Q : ℚ) * (q_last : ℚ) * (u.coeffs r : ℚ) by
          exact_mod_cast hsplit r]
      simp only [v', Negacyclic.coeffs_sub, Pi.sub_apply, Int.cast_sub, Negacyclic.coeffs_smul,
        Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
      field_simp
      ring
    simpa only [heq_r] using herr_q r

/-! ## Section 5: Pure-RNS Relinearization -/

/-- An RNS relinearization key: in every limb `j`, the `i`-th key ciphertext has phase
`Q_i • s_j² + e_i`, where `Q_i = B.cofactor i`. -/
@[expose] def IsRNSRelinKey {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e : Fin k → Negacyclic ℤ d) : Prop :=
  ∀ i j, (rlk i j).phase (s j) = B.cofactor i • s j ^ 2 + castPoly (e i)

/-- Construct a pure-RNS relinearization key for `s` over `B : RNSBasis k` from limb masks `a`
and integer errors `e : Fin k → Negacyclic ℤ d`: entry `(i, j)` has mask `a i j` and body
`a i j * s j + B.cofactor i • s j ^ 2 + castPoly (e i)`. Setting
`e = fun i => (t : ℤ) • e_k i` yields a `t`-scaled BGV key; setting `e = e_k` supports BFV
and CKKS. -/
@[expose] def rnsRelinKeyOfErr {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (a : Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)
    (e : Fin k → Negacyclic ℤ d) :
    Fin k → ∀ j : Fin k, Ciphertext d (B.q j) :=
  fun i j => ⟨a i j, a i j * s j + B.cofactor i • s j ^ 2 + castPoly (e i)⟩

/-- `rnsRelinKeyOfErr B s a e` satisfies `IsRNSRelinKey B s _ e` for every mask table `a`. -/
theorem isRNSRelinKey_rnsRelinKeyOfErr {k d : ℕ} (B : RNSBasis k)
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (a : Fin k → ∀ j : Fin k, Negacyclic (ZMod (B.q j)) d)
    (e : Fin k → Negacyclic ℤ d) :
    IsRNSRelinKey B s (rnsRelinKeyOfErr B s a e) e := fun i j => by
  simp only [rnsRelinKeyOfErr, Ciphertext.phase, add_assoc, add_sub_cancel_left]

/-- Pure-RNS relinearization: the centered CRT digits `u_i = [c₂ · Q_i⁻¹]_{q_i}` of the quadratic
component, computed from its residues, multiply the key ciphertexts in every limb. -/
@[expose] def rnsRelin {k d : ℕ} (B : RNSBasis k)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d) : ∀ j : Fin k, Ciphertext d (B.q j) :=
  let u : Fin k → Negacyclic ℤ d := fun i => Negacyclic.ofCoeffs fun r =>
    rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i
  fun j => ⟨-(qct j).c1 + ∑ i, castPoly (u i) * (rlk i j).mask,
    (qct j).c0 + ∑ i, castPoly (u i) * (rlk i j).body⟩

/-- Pure-RNS ciphertext multiplication: limbwise `tensorMul` followed by `rnsRelin`. -/
@[expose] def rnsMulRelin {k d : ℕ} (B : RNSBasis k)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j))
    (rct₁ rct₂ : ∀ i : Fin k, Ciphertext d (B.q i)) : ∀ j : Fin k, Ciphertext d (B.q j) :=
  rnsRelin B rlk fun i => tensorMul (rct₁ i) (rct₂ i)

/-- Integer noise polynomial `∑ i, u_i * e_i` added by `rnsRelin`, where
`u_i = [c₂ · Q_i⁻¹]_{q_i}` are the centered CRT digits of the quadratic component. -/
@[expose] def rnsRelinNoise {k d : ℕ} (B : RNSBasis k)
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d)
    (e : Fin k → Negacyclic ℤ d) : Negacyclic ℤ d :=
  ∑ i, (Negacyclic.ofCoeffs fun r =>
    rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i) * e i

/-- Exact limbwise phase identity for `rnsRelin` in terms of `rnsRelinNoise`. -/
theorem rnsRelin_phase_eq {k d : ℕ} {B : RNSBasis k}
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e : Fin k → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B s rlk e)
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d) (j : Fin k) :
    (rnsRelin B rlk qct j).phase (s j) =
      (qct j).phase (s j) + castPoly (rnsRelinNoise B qct e) := by
  set u : Fin k → Negacyclic ℤ d := fun i => Negacyclic.ofCoeffs fun r =>
    rnsCoeffCentered B (fun l => (qct l).c2.coeffs r) i
  have hc2 : castPoly (q := B.q j) (∑ i, B.cofactor i • u i) = (qct j).c2 := by
    ext r
    rw [← rnsCoeffCentered_sum_cast B (fun l => (qct l).c2.coeffs r) j]
    simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sum,
      Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, u, mul_comm]
  have hterm (i : Fin k) : castPoly (u i) * (rlk i j).body =
      castPoly (u i) * (rlk i j).mask * s j +
        (castPoly (B.cofactor i • u i) * s j ^ 2 + castPoly (u i * e i)) := by
    have hb : (rlk i j).body = (rlk i j).mask * s j +
        (B.cofactor i • s j ^ 2 + castPoly (e i)) := by
      rw [← hrlk i j, Ciphertext.phase]
      ring
    rw [hb]
    simp only [map_mul, zsmul_eq_mul, map_intCast]
    ring
  simp only [rnsRelin, rnsRelinNoise, Ciphertext.phase, QuadCiphertext.phase]
  rw [sum_congr rfl fun i _ => hterm i, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul,
    ← map_sum, ← map_sum, hc2]
  ring

/-- `ℓ_∞` bound on `rnsRelinNoise` when `‖e_i‖_∞ ≤ B_ksk`. -/
theorem abs_rnsRelinNoise_le {k d : ℕ} {B : RNSBasis k} {B_ksk : ℕ}
    {e : Fin k → Negacyclic ℤ d} (he : ∀ i r, |(e i).coeffs r| ≤ B_ksk)
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d) (r : Fin d) :
    |(rnsRelinNoise B qct e).coeffs r| ≤ (d * (∑ i, B.q i / 2) * B_ksk : ℕ) := by
  set u : Fin k → Negacyclic ℤ d := fun i => Negacyclic.ofCoeffs fun l =>
    rnsCoeffCentered B (fun j => (qct j).c2.coeffs l) i
  rw [rnsRelinNoise, Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  have : NeZero (B.q i) := ⟨B.q_ne_zero i⟩
  have hui (l : Fin d) : |(u i).coeffs l| ≤ (B.q i / 2 : ℕ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)
  have h := abs_negacyclicMul_le hui (he i) r
  rw [← Negacyclic.coeffs_mul] at h
  linarith

/-- **Pure-RNS relinearization.** With an RNS relinearization key whose errors have
`‖e_i‖_∞ ≤ B_ksk`, every limb of `rnsRelin` has phase `c₀ + c₁ s + c₂ s² + e_ks` modulo its `q_j`,
for one integer `e_ks` with `‖e_ks‖_∞` at most `d * (∑ i, q_i / 2) * B_ksk`. -/
theorem rnsRelin_phase_and_noise_le {k d : ℕ} {B : RNSBasis k} {B_ksk : ℕ}
    (s : ∀ i : Fin k, Negacyclic (ZMod (B.q i)) d)
    (rlk : Fin k → ∀ j : Fin k, Ciphertext d (B.q j)) (e : Fin k → Negacyclic ℤ d)
    (hrlk : IsRNSRelinKey B s rlk e) (he : ∀ i r, |(e i).coeffs r| ≤ B_ksk)
    (qct : ∀ j : Fin k, QuadCiphertext (ZMod (B.q j)) d) :
    ∃ e_ks : Negacyclic ℤ d,
      (∀ j, (rnsRelin B rlk qct j).phase (s j) = (qct j).phase (s j) + castPoly e_ks) ∧
      ∀ r, |e_ks.coeffs r| ≤ (d * (∑ i, B.q i / 2) * B_ksk : ℕ) :=
  ⟨rnsRelinNoise B qct e, rnsRelin_phase_eq s rlk e hrlk qct, abs_rnsRelinNoise_le he qct⟩

end Cslib.Crypto.RLWE
