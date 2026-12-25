/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CenterLift
public import CslibFrontier.Crypto.Computational.RLWE.KeySwitch
public import CslibFrontier.Crypto.Computational.RLWE.RNSArithmetic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Special-Modulus Hybrid Key Switching over Negacyclic Rings

Defines and analyzes special-modulus (`Q * P`) hybrid key switching with modulus extension
`Q → Q * P` and `ModDown` `Q * P → Q` over `Negacyclic (ZMod Q) d`, motivated by
[GentryHaleviSmart2012, GentryHaleviSmart2012b]. A single parameter `t : ℕ` with `Nat.Coprime t P`
covers both BGV-style `t`-preserving switching (background: [BrakerskiGentryVaikuntanathan2014])
and unscaled `t = 1` switching (background: [FanVercauteren2012], via `Nat.coprime_one_left P`):

1. **Special-modulus `ModDown`** (`modDownPoly`, `rnsPolyEquiv_modDownPoly`,
   `modDownPoly_eq_mul_inv`): lowers `Negacyclic (ZMod (Q * P)) d` to `Negacyclic (ZMod Q) d` via
   `centerLiftPoly` and `bgvRNSModDownPolyInt`, agreeing with the pure-RNS routine
   `bgvRNSModDownPoly` (background: [HaleviPolyakovShoup2019]) and with the lift-independent modular
   formula `(p_j + t * δ_j) * P⁻¹ (mod Q)` whenever `Nat.Coprime Q P` and `Nat.Coprime t P`.
2. **General `ℓ`-digit hybrid key switching** (`hybridKeySwitchWith`, `phase_hybridKeySwitchWith`):
   key-switches the zero ciphertext over `ZMod (Q * P)` with `keySwitchWith` and lowers both
   components with `modDownPoly`. For `0 < P`, `Nat.Coprime t P`, and any integer decomposition `u`
   reconstructing `ct.mask` under weights `g` against a key-switching key over `ZMod (Q * P)`
   encrypting `P * g j • s₁`, the switched phase equals
   `ct.phase (castPoly s₁) - (t : ZMod Q) • castPoly q_err` with the integer inequality
   `P * |q_err_i| ≤ ℓ * d * B_u * B_ksk + (P / 2) * (1 + ‖s₂‖₁)`.
   Dividing by `P` yields the `1 / P` suppression of the key-switching noise term
   `ℓ * d * B_u * B_ksk`; the bound is stated over `ℤ`.
3. **Canonical specializations** (`hybridKeySwitch`, `phase_hybridKeySwitch`,
   `hybridKeySwitchSingle`, `phase_hybridKeySwitchSingle`): instantiates `hybridKeySwitchWith` with
   base-`2 ^ b` `polyDecomp` (reusing `IsKSK`) and with single-digit `centerLiftPoly` (`ℓ = 1`, no
   gadget decomposition).

## Scope

All results are deterministic algebraic phase identities, `t`-congruence preservation, exact
integer noise bounds, and `ModDown` RNS consistency over `Negacyclic (ZMod Q) d` (`t = 1`
specializes to the unscaled case without duplicate lemmas; general `Nat.Coprime t P` covers the
`t`-scaled case, including `t = 0` where `P = 1`).

`modDownPoly` sits beside two other modulus-lowering maps in `RLWE`:
`Cslib.Crypto.RLWE.BGV.modSwitch` (via `Cslib.Crypto.RLWE.BGV.roundCongruentPoly`), which rounds
`(q' / q) * x` to the nearest integer congruent to `x` modulo `t` and requires `q' ≡ q [MOD t]` in
its phase theorem, and `Cslib.Crypto.RLWE.CKKS.rescale` (via `ZMod.modulusSwitch`), which performs
nearest-integer scaling without `t`-congruence. Here `modDownPoly` (via `bgvRNSModDownPolyInt`)
performs exact division by `P` after adding a centered multiple `t * δ` so that
`P * c' ≡ c [ZMOD t]`, requiring only `Nat.Coprime t P` (and giving `t`-unconstrained division at
`t = 1`).

The extended key-switching key over `ZMod (Q * P)` is supplied by the caller; full RNS-decomposed
`ModUp`, key-generation sampling, circular/RLWE security assumptions, and native runtime
certificates are out of scope. The citations below are background references only, and no
`register_result` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.modDownPoly`: computable special-modulus `ModDown` map
  `Negacyclic (ZMod (Q * P)) d → Negacyclic (ZMod Q) d`.
* `Cslib.Crypto.RLWE.hybridKeySwitchWith`: general `ℓ`-digit hybrid key switching over
  `ZMod (Q * P)`.
* `Cslib.Crypto.RLWE.hybridKeySwitch`: base-`2 ^ b` gadget-decomposed hybrid key switching.
* `Cslib.Crypto.RLWE.hybridKeySwitchSingle`: single-digit (`ℓ = 1`) hybrid key switching via
  `centerLiftPoly`.

## Main results

* `Cslib.Crypto.RLWE.rnsPolyEquiv_modDownPoly`, `Cslib.Crypto.RLWE.modDownPoly_eq_mul_inv`:
  pure-RNS `ModDown` agreement and lift-independent modular-inverse formula for `modDownPoly`.
* `Cslib.Crypto.RLWE.phase_hybridKeySwitchWith_of_dot_le`,
  `Cslib.Crypto.RLWE.phase_hybridKeySwitchWith`: exact switched phase identity, `t`-scaled error
  factorization, and integer noise bounds given any dot-product bound `B_dot` or uniform digit
  bound `B_u`.
* `Cslib.Crypto.RLWE.phase_hybridKeySwitch`, `Cslib.Crypto.RLWE.phase_hybridKeySwitchSingle`:
  phase and integer noise bounds for base-`2 ^ b` and single-digit hybrid key switching.

## References

Background references only:

* [Z. Brakerski, C. Gentry, and V. Vaikuntanathan, *(Leveled) Fully Homomorphic Encryption without
  Bootstrapping*][BrakerskiGentryVaikuntanathan2014], ITCS 2012 / ACM TOCT 2014 (background on
  BGV `t`-scaled key switching).
* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], IACR ePrint 2012/144 (background on BFV `t = 1` key switching).
* [C. Gentry, S. Halevi, and N. P. Smart, *Homomorphic Evaluation of the AES
  Circuit*][GentryHaleviSmart2012b], CRYPTO 2012 (background on special-modulus key switching).
* [C. Gentry, S. Halevi, and N. P. Smart, *Fully Homomorphic Encryption with Polylog
  Overhead*][GentryHaleviSmart2012], EUROCRYPT 2012 (background on modulus-extended key switching).
* [S. Halevi, Y. Polyakov, and V. Shoup, *An Improved RNS Variant of the BFV Homomorphic Encryption
  Scheme*][HaleviPolyakovShoup2019], CT-RSA 2019 / LNCS, 2019 (background on RNS `ModDown`).
-/

public section

namespace Cslib.Crypto.RLWE

open Cslib Finset
open scoped Matrix

/-! ### Special-Modulus `ModDown` -/

/-- Computable `ModDown` from `Negacyclic (ZMod (Q * P)) d` to `Negacyclic (ZMod Q) d`, applying
`centerLiftPoly` followed by `bgvRNSModDownPolyInt t P` and reduction modulo `Q`. -/
@[expose] def modDownPoly {d : ℕ} (t P Q : ℕ) (p : Negacyclic (ZMod (Q * P)) d) :
    Negacyclic (ZMod Q) d :=
  castPoly (bgvRNSModDownPolyInt t P (centerLiftPoly p))

@[simp] theorem coeffs_modDownPoly {d : ℕ} (t P Q : ℕ) (p : Negacyclic (ZMod (Q * P)) d)
    (j : Fin d) :
    (modDownPoly t P Q p).coeffs j =
      (bgvRNSModDownInt t P ((centerLiftPoly p).coeffs j) : ZMod Q) := rfl

/-- Agreement between `modDownPoly` and the pure-RNS routine `bgvRNSModDownPoly` when `Q = B'.Q` is
coprime to `P` and `t` is coprime to `P`. -/
theorem rnsPolyEquiv_modDownPoly {k d : ℕ} (B' : RNSBasis k) (t P : ℕ)
    (hcop_Q : Nat.Coprime B'.Q P) (hcop_t : Nat.Coprime t P)
    (p : Negacyclic (ZMod (B'.Q * P)) d) :
    rnsPolyEquiv B' d (modDownPoly t P B'.Q p) =
      bgvRNSModDownPoly B' t P (fun i => castPoly (q := B'.q i) (centerLiftPoly p))
        (castPoly (q := P) (centerLiftPoly p)) := by
  funext i
  ext j
  unfold modDownPoly
  simp only [rnsPolyEquiv_coeffs, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
    bgvRNSModDownPolyInt, Negacyclic.coeffs_ofCoeffs, rnsRingEquiv_intCast, bgvRNSModDownPoly]
  exact (bgvRNSModDown_eq_cast B' t P hcop_Q hcop_t ((centerLiftPoly p).coeffs j) i).symm

/-- Lift-independent modular-inverse formula for `modDownPoly` when `Nat.Coprime Q P` and
`Nat.Coprime t P`. -/
theorem modDownPoly_eq_mul_inv {d : ℕ} (t P Q : ℕ)
    (hcop_Q : Nat.Coprime Q P) (hcop_t : Nat.Coprime t P)
    (p : Negacyclic (ZMod (Q * P)) d) (j : Fin d) :
    (modDownPoly t P Q p).coeffs j =
      (ZMod.castHom (dvd_mul_right Q P) (ZMod Q) (p.coeffs j) +
        (t : ZMod Q) * (bgvRNSModDownDelta t P
          (ZMod.castHom (dvd_mul_left P Q) (ZMod P) (p.coeffs j)) : ZMod Q)) *
        (P : ZMod Q)⁻¹ := by
  let c : ℤ := (centerLiftPoly p).coeffs j
  have hQ : ZMod.castHom (dvd_mul_right Q P) (ZMod Q) (p.coeffs j) = (c : ZMod Q) := by
    have hp : (c : ZMod (Q * P)) = p.coeffs j := ZMod.coe_valMinAbs (p.coeffs j)
    rw [← hp, map_intCast]
  have hP : ZMod.castHom (dvd_mul_left P Q) (ZMod P) (p.coeffs j) = (c : ZMod P) := by
    have hp : (c : ZMod (Q * P)) = p.coeffs j := ZMod.coe_valMinAbs (p.coeffs j)
    rw [← hp, map_intCast]
  have hmul := congrArg (Int.cast : ℤ → ZMod Q) (bgvRNSModDown_mul_eq t P hcop_t c)
  simp only [Int.cast_mul, Int.cast_add, Int.cast_natCast] at hmul
  rw [coeffs_modDownPoly, hQ, hP, ← hmul, mul_comm (P : ZMod Q), mul_assoc,
    ZMod.coe_mul_inv_eq_one P hcop_Q.symm, mul_one]

/-! ### General `ℓ`-Digit Hybrid Key Switching -/

/-- General `ℓ`-digit hybrid key switching with a caller-supplied integer digit vector
`u : Fin ℓ → Negacyclic ℤ d`: key-switch the zero ciphertext over `ZMod (Q * P)`
(`keySwitchWith ksk u 0`), lower its mask and body to `ZMod Q` with `modDownPoly t P Q`, and add
the result to `(0, ct.body)`. -/
@[expose] def hybridKeySwitchWith {d Q ℓ : ℕ} (t P : ℕ) (u : Fin ℓ → Negacyclic ℤ d)
    (ksk : KeySwitchKey d (Q * P) ℓ) (ct : Ciphertext d Q) : Ciphertext d Q where
  mask := modDownPoly t P Q (keySwitchWith ksk u 0).mask
  body := ct.body + modDownPoly t P Q (keySwitchWith ksk u 0).body

private theorem factor_coprime_smul {d : ℕ} {t P : ℕ} (hcop : Nat.Coprime t P)
    {err R : Negacyclic ℤ d} (heq : (P : ℤ) • err = (t : ℤ) • R)
    {B : ℤ} (hB : 0 ≤ B) (hR : ∀ i : Fin d, |R.coeffs i| ≤ B) :
    ∃ q_err : Negacyclic ℤ d,
      err = (t : ℤ) • q_err ∧ ∀ i : Fin d, (P : ℤ) * |q_err.coeffs i| ≤ B := by
  by_cases ht : t = 0
  · subst ht
    have hP1 : P = 1 := Nat.coprime_zero_left P |>.mp hcop
    subst hP1
    refine ⟨0, ?_, fun i => by simpa using hB⟩
    simpa only [Nat.cast_one, one_smul, Nat.cast_zero, zero_smul] using heq
  · have htZ : (t : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr ht
    have hdvd : ∀ i : Fin d, (t : ℤ) ∣ err.coeffs i := fun i => by
      have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) heq
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul] at hi
      exact (Nat.isCoprime_iff_coprime.mpr hcop).dvd_of_dvd_mul_left ⟨R.coeffs i, hi⟩
    refine ⟨Negacyclic.ofCoeffs fun i => err.coeffs i / (t : ℤ), ?_, fun i => ?_⟩
    · ext i
      simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, Negacyclic.coeffs_ofCoeffs]
        using (Int.mul_ediv_cancel' (hdvd i)).symm
    · have hi := congrArg (fun p : Negacyclic ℤ d => p.coeffs i) heq
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul] at hi
      have hmul : (P : ℤ) * (err.coeffs i / (t : ℤ)) = R.coeffs i := by
        apply mul_left_cancel₀ htZ
        rw [← mul_assoc, mul_comm (t : ℤ) (P : ℤ), mul_assoc, Int.mul_ediv_cancel' (hdvd i), hi]
      rw [Negacyclic.coeffs_ofCoeffs, ← abs_of_nonneg (Int.natCast_nonneg P), ← abs_mul, hmul]
      exact hR i

/-- Exact phase identity and integer noise bound for `hybridKeySwitchWith`, given any
coefficientwise `ℓ_∞` bound `B_dot` on the key-switching error dot product `u ⬝ᵥ e_ksk`. Supports
both uniform digit bounds (`phase_hybridKeySwitchWith`) and heterogeneous per-limb bounds (such as
RNS-CRT digits). -/
theorem phase_hybridKeySwitchWith_of_dot_le {d Q ℓ B_dot : ℕ} (t P : ℕ) (hP : 0 < P)
    (hcop : Nat.Coprime t P) (u : Fin ℓ → Negacyclic ℤ d) (ksk : KeySwitchKey d (Q * P) ℓ)
    (ct : Ciphertext d Q) (s₁ s₂ : Negacyclic ℤ d) (g : Fin ℓ → ℕ)
    (e_ksk : Fin ℓ → Negacyclic ℤ d)
    (hu_rec : (∑ j : Fin ℓ, (g j : ZMod Q) • castPoly (u j)) = ct.mask)
    (hksk : ∀ j : Fin ℓ, (ksk.entries j).phase (castPoly s₂) =
      ((P * g j : ℕ) : ZMod (Q * P)) • castPoly s₁ + (t : ZMod (Q * P)) • castPoly (e_ksk j))
    (hdot : ∀ i : Fin d, |(u ⬝ᵥ e_ksk).coeffs i| ≤ (B_dot : ℤ)) :
    ∃ q_err : Negacyclic ℤ d,
      (hybridKeySwitchWith t P u ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - (t : ZMod Q) • castPoly q_err ∧
      ∀ i : Fin d, (P : ℤ) * |q_err.coeffs i| ≤
        (B_dot : ℤ) + ((P / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s₂.coeffs l|) := by
  let acc : Ciphertext d (Q * P) := keySwitchWith ksk u 0
  let a := centerLiftPoly acc.mask
  let b := centerLiftPoly acc.body
  let U : Negacyclic ℤ d := ∑ j : Fin ℓ, (g j : ℤ) • u j
  obtain ⟨K, hK⟩ := exists_quot_of_castPoly_eq (Q * P) (b - a * s₂)
    (-((P : ℤ) • (U * s₁) + (t : ℤ) • (u ⬝ᵥ e_ksk))) (by
      have h := phase_keySwitchWith (fun j => ((P * g j : ℕ) : ZMod (Q * P))) (castPoly s₂)
        (castPoly s₁) ksk u (fun j => (t : ZMod (Q * P)) • castPoly (e_ksk j)) hksk 0
      rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
      change (keySwitchWith ksk u 0).phase (castPoly s₂) = _
      simpa only [U, dotProduct, map_neg, map_sub, map_zsmul, map_mul, map_sum,
        ← Int.cast_smul_eq_zsmul (ZMod (Q * P)), Int.cast_natCast, neg_add',
        Ciphertext.phase_zero, Ciphertext.mask_zero, zero_add, zero_sub, Nat.cast_mul, mul_smul,
        ← Finset.smul_sum, neg_mul, smul_mul_assoc, mul_smul_comm] using h)
  let a' := bgvRNSModDownPolyInt t P a
  let b' := bgvRNSModDownPolyInt t P b
  let δa : Negacyclic ℤ d := Negacyclic.ofCoeffs fun j =>
    bgvRNSModDownDelta t P (a.coeffs j : ZMod P)
  let δb : Negacyclic ℤ d := Negacyclic.ofCoeffs fun j =>
    bgvRNSModDownDelta t P (b.coeffs j : ZMod P)
  let err_ks : Negacyclic ℤ d := (Q : ℤ) • K - U * s₁ - (b' - a' * s₂)
  have hPerr : (P : ℤ) • err_ks = (t : ℤ) • (u ⬝ᵥ e_ksk - (δb - δa * s₂)) := by
    have hmd := bgvRNSModDownPoly_phase_eq t P hcop a b s₂
    change (P : ℤ) • (b' - a' * s₂) = (b - a * s₂) + (t : ℤ) • (δb - δa * s₂) at hmd
    have hQP : ((Q * P : ℕ) : ℤ) • K = (P : ℤ) • ((Q : ℤ) • K) := by
      rw [Nat.cast_mul, mul_comm, smul_smul]
    change (P : ℤ) • ((Q : ℤ) • K - U * s₁ - (b' - a' * s₂)) = _
    rw [smul_sub, smul_sub, hmd, hK, hQP]
    simp only [smul_sub]
    abel
  have hR_bd : ∀ i : Fin d, |(u ⬝ᵥ e_ksk - (δb - δa * s₂)).coeffs i| ≤
      (B_dot : ℤ) + ((P / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s₂.coeffs l|) := fun i => by
    have h1 := hdot i
    have h2 : |(δb - δa * s₂).coeffs i| ≤ (1 + ∑ l : Fin d, |s₂.coeffs l|) * (P / 2 : ℕ) :=
      abs_bgvRNSModDownPoly_delta_sub_mul_le t P hP a b s₂ i
    rw [Negacyclic.coeffs_sub, Pi.sub_apply]
    linarith [abs_sub ((u ⬝ᵥ e_ksk).coeffs i) ((δb - δa * s₂).coeffs i)]
  obtain ⟨q_err, hq_eq, hq_bd⟩ := factor_coprime_smul hcop hPerr (by positivity) hR_bd
  refine ⟨q_err, ?_, hq_bd⟩
  have hU : castPoly (q := Q) U = ct.mask := by
    simp only [U, map_sum, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod Q), Int.cast_natCast]
    exact hu_rec
  have hcast : castPoly (q := Q) (b' - a' * s₂) =
      -(ct.mask * castPoly s₁) - (t : ZMod Q) • castPoly q_err := by
    have hdecomp : b' - a' * s₂ = -(U * s₁) - (t : ℤ) • q_err + (Q : ℤ) • K := by
      rw [← hq_eq]
      dsimp only [err_ks]
      abel
    rw [hdecomp, map_add, map_sub, map_neg, map_mul, hU, map_zsmul,
      ← Int.cast_smul_eq_zsmul (ZMod Q), Int.cast_natCast, castPoly_smul_self, add_zero]
  change ct.body + castPoly b' - castPoly a' * castPoly s₂ =
    ct.body - ct.mask * castPoly s₁ - (t : ZMod Q) • castPoly q_err
  rw [map_sub, map_mul] at hcast
  linear_combination hcast

/-- Exact phase identity and integer noise bound for `hybridKeySwitchWith`, for `0 < P`,
`Nat.Coprime t P`, digits `u` bounded by `B_u` that recompose `ct.mask` under the weights `g`, and
a key `ksk` over `ZMod (Q * P)` whose entry `j` has phase `(P * g j) • s₁ + t • e_ksk j` under `s₂`
with `e_ksk` bounded by `B_ksk`. Dividing the bound by `P` suppresses the key-switching noise term
`ℓ * d * B_u * B_ksk` by `1 / P`. -/
theorem phase_hybridKeySwitchWith {d Q ℓ B_u B_ksk : ℕ} (t P : ℕ) (hP : 0 < P)
    (hcop : Nat.Coprime t P) (u : Fin ℓ → Negacyclic ℤ d) (ksk : KeySwitchKey d (Q * P) ℓ)
    (ct : Ciphertext d Q) (s₁ s₂ : Negacyclic ℤ d) (g : Fin ℓ → ℕ)
    (e_ksk : Fin ℓ → Negacyclic ℤ d)
    (hu_rec : (∑ j : Fin ℓ, (g j : ZMod Q) • castPoly (u j)) = ct.mask)
    (hu_bd : ∀ j i, |(u j).coeffs i| ≤ B_u)
    (hksk : ∀ j : Fin ℓ, (ksk.entries j).phase (castPoly s₂) =
      ((P * g j : ℕ) : ZMod (Q * P)) • castPoly s₁ + (t : ZMod (Q * P)) • castPoly (e_ksk j))
    (he_bd : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk) :
    ∃ q_err : Negacyclic ℤ d,
      (hybridKeySwitchWith t P u ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - (t : ZMod Q) • castPoly q_err ∧
      ∀ i : Fin d, (P : ℤ) * |q_err.coeffs i| ≤
        ((ℓ * d * B_u * B_ksk : ℕ) : ℤ) +
          ((P / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s₂.coeffs l|) :=
  phase_hybridKeySwitchWith_of_dot_le (B_dot := ℓ * d * B_u * B_ksk) t P hP hcop u ksk ct s₁ s₂
    g e_ksk hu_rec hksk fun i => by simpa only [Nat.cast_mul] using abs_dotProduct_le hu_bd he_bd i

/-! ### Canonical Specializations -/

/-- Base-`2 ^ b` `ℓ`-digit hybrid key switching over `ZMod (Q * P)`. -/
@[expose] def hybridKeySwitch {d Q : ℕ} (t b ℓ P : ℕ) (ksk : KeySwitchKey d (Q * P) ℓ)
    (ct : Ciphertext d Q) : Ciphertext d Q :=
  hybridKeySwitchWith t P (polyDecomp b ℓ ct.mask) ksk ct

/-- Phase and integer noise bound for base-`2 ^ b` hybrid key switching (`B_u = 2 ^ b - 1`), for
`0 < P`, `Nat.Coprime t P`, `Q ≤ 2 ^ (ℓ * b)`, and a base-`2 ^ b` key `ksk` over `ZMod (Q * P)`
from `P • s₁` to `s₂` with errors `t • e_ksk j`, `e_ksk` bounded by `B_ksk`. -/
theorem phase_hybridKeySwitch {d Q B_ksk : ℕ} [NeZero Q] (t b ℓ P : ℕ) (hP : 0 < P)
    (hcop : Nat.Coprime t P) (hQ : Q ≤ 2 ^ (ℓ * b)) (ksk : KeySwitchKey d (Q * P) ℓ)
    (ct : Ciphertext d Q) (s₁ s₂ : Negacyclic ℤ d) (e_ksk : Fin ℓ → Negacyclic ℤ d)
    (hksk : IsKSK b (castPoly s₂) ((P : ZMod (Q * P)) • castPoly s₁) ksk
      fun j => (t : ℤ) • e_ksk j)
    (he_bd : ∀ j i, |(e_ksk j).coeffs i| ≤ B_ksk) :
    ∃ q_err : Negacyclic ℤ d,
      (hybridKeySwitch t b ℓ P ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - (t : ZMod Q) • castPoly q_err ∧
      ∀ i : Fin d, (P : ℤ) * |q_err.coeffs i| ≤
        ((ℓ * d * (2 ^ b - 1) * B_ksk : ℕ) : ℤ) +
          ((P / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s₂.coeffs l|) := by
  refine phase_hybridKeySwitchWith t P hP hcop _ ksk ct s₁ s₂ (fun j => 2 ^ (j.val * b)) e_ksk
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using polyDecomp_recompose b ℓ hQ ct.mask)
    (abs_polyDecomp_le b ℓ ct.mask) (fun j => ?_) he_bd
  rw [hksk j, smul_smul, map_zsmul, ← Int.cast_smul_eq_zsmul (ZMod (Q * P)), Int.cast_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (P : ZMod (Q * P))]

/-- Single-digit (`ℓ = 1`) hybrid key switching using `centerLiftPoly ct.mask` with no gadget
decomposition. -/
@[expose] def hybridKeySwitchSingle {d Q : ℕ} (t P : ℕ) (ksk : Ciphertext d (Q * P))
    (ct : Ciphertext d Q) : Ciphertext d Q :=
  hybridKeySwitchWith t P (fun _ : Fin 1 => centerLiftPoly ct.mask) ⟨fun _ => ksk⟩ ct

/-- Phase and integer noise bound for single-digit hybrid key switching (`B_u = Q / 2`), for
`0 < P`, `Nat.Coprime t P`, and a key `ksk` over `ZMod (Q * P)` with phase `P • s₁ + t • e_ksk`
under `s₂`, `e_ksk` bounded by `B_ksk`. -/
theorem phase_hybridKeySwitchSingle {d Q B_ksk : ℕ} [NeZero Q] (t P : ℕ) (hP : 0 < P)
    (hcop : Nat.Coprime t P) (ksk : Ciphertext d (Q * P)) (ct : Ciphertext d Q)
    (s₁ s₂ e_ksk : Negacyclic ℤ d)
    (hksk : ksk.phase (castPoly s₂) =
      (P : ZMod (Q * P)) • castPoly s₁ + (t : ZMod (Q * P)) • castPoly e_ksk)
    (he_bd : ∀ i, |e_ksk.coeffs i| ≤ B_ksk) :
    ∃ q_err : Negacyclic ℤ d,
      (hybridKeySwitchSingle t P ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - (t : ZMod Q) • castPoly q_err ∧
      ∀ i : Fin d, (P : ℤ) * |q_err.coeffs i| ≤
        ((d * (Q / 2) * B_ksk : ℕ) : ℤ) +
          ((P / 2 : ℕ) : ℤ) * (1 + ∑ l : Fin d, |s₂.coeffs l|) := by
  simpa only [hybridKeySwitchSingle, one_mul] using
    phase_hybridKeySwitchWith (B_u := Q / 2) (B_ksk := B_ksk) t P hP hcop
    (fun _ : Fin 1 => centerLiftPoly ct.mask) ⟨fun _ => ksk⟩ ct s₁ s₂ (fun _ => 1) (fun _ => e_ksk)
    (by simp only [Fin.sum_univ_one, Nat.cast_one, one_smul, castPoly_centerLiftPoly])
    (fun _ => abs_centerLiftPoly_le ct.mask)
    (fun _ => by simpa only [mul_one] using hksk) (fun _ => he_bd)

/-! ### Independent Boundary Witnesses -/

-- Concrete BGV (`t = 3, Q = 17, P = 11, d = 2`) single-digit hybrid key switching with nonzero
-- KSK error and lift-independent `modDownPoly` check, evaluated directly by `decide`.
private example :
    let s₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
    let s₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ak : Negacyclic (ZMod (17 * 11)) 2 := Negacyclic.ofCoeffs ![2, 3]
    let ek : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ksk : Ciphertext 2 (17 * 11) :=
      ⟨ak, ak * castPoly s₂ + (11 : ZMod (17 * 11)) • castPoly s₁ +
        (3 : ZMod (17 * 11)) • castPoly ek⟩
    let ct : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![5, 7], Negacyclic.ofCoeffs ![1, 4]⟩
    let q_err : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 0]
    (hybridKeySwitchSingle 3 11 ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - (3 : ZMod 17) • castPoly q_err ∧
      (∀ i : Fin 2, (11 : ℤ) * |q_err.coeffs i| ≤ 2 * 8 * 1 + 5 * 3) ∧
      (∀ j : Fin 2, (modDownPoly 3 11 17 ksk.body).coeffs j =
        (ZMod.castHom (dvd_mul_right 17 11) (ZMod 17) (ksk.body.coeffs j) +
          (3 : ZMod 17) * (bgvRNSModDownDelta 3 11
            (ZMod.castHom (dvd_mul_left 11 17) (ZMod 11) (ksk.body.coeffs j)) : ZMod 17)) *
          (11 : ZMod 17)⁻¹) := by
  have h3inv : (3 : ZMod 11)⁻¹ = 4 := by
    have h : (3 : ZMod 11) * 4 = 1 := by rfl
    rw [← mul_one (3 : ZMod 11)⁻¹, ← h, ← mul_assoc, ZMod.inv_mul_of_unit 3 (by
      exact (ZMod.isUnit_iff_coprime 3 11).mpr (by decide)), one_mul]
  have h11inv : (11 : ZMod 17)⁻¹ = 14 := by
    have h : (11 : ZMod 17) * 14 = 1 := by rfl
    rw [← mul_one (11 : ZMod 17)⁻¹, ← h, ← mul_assoc,
      ZMod.inv_mul_of_unit 11 ((ZMod.isUnit_iff_coprime 11 17).mpr (by decide)), one_mul]
  simp only [hybridKeySwitchSingle, hybridKeySwitchWith, keySwitchWith, modDownPoly,
    bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta, Nat.cast_ofNat, h3inv, h11inv]
  decide

-- Concrete BFV/CKKS (`t = 1, Q = 17, P = 11, d = 2, b = 3, ℓ = 2`) base-`2^b` hybrid key switching
-- evaluated directly by `decide`.
private example :
    let s₁ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
    let s₂ : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ak0 : Negacyclic (ZMod (17 * 11)) 2 := Negacyclic.ofCoeffs ![1, 2]
    let ak1 : Negacyclic (ZMod (17 * 11)) 2 := Negacyclic.ofCoeffs ![3, 1]
    let ek0 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, 1]
    let ek1 : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ksk : KeySwitchKey 2 (17 * 11) 2 := ⟨fun j =>
      if j.val = 0 then
        ⟨ak0, ak0 * castPoly s₂ + (11 : ZMod (17 * 11)) • castPoly s₁ + castPoly ek0⟩
      else
        ⟨ak1, ak1 * castPoly s₂ + (88 : ZMod (17 * 11)) • castPoly s₁ + castPoly ek1⟩⟩
    let ct : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![6, 13], Negacyclic.ofCoeffs ![1, 4]⟩
    let q_err : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![0, 1]
    (hybridKeySwitch 1 3 2 11 ksk ct).phase (castPoly s₂) =
        ct.phase (castPoly s₁) - castPoly q_err ∧
      (∀ i : Fin 2, (11 : ℤ) * |q_err.coeffs i| ≤ 2 * 2 * 7 * 1 + 5 * 3) := by
  simp only [hybridKeySwitch, hybridKeySwitchWith, keySwitchWith, modDownPoly,
    bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta, Nat.cast_one, ZMod.inv_one, mul_one]
  decide

-- Non-coprime failure witness (`t = 2, P = 2, Q = 17, d = 1`): all other hypotheses of
-- `phase_hybridKeySwitchSingle` hold (`B_ksk = 1`, `B_u = 8`, `‖s₂‖₁ = 1`, RHS `= 10`), yet no
-- integer `q_err` satisfies both the phase identity and `2 * |q_err_0| ≤ 10`.
private example :
    let s₁ : Negacyclic ℤ 1 := 0
    let s₂ : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let ek : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
    let ksk : Ciphertext 1 (17 * 2) :=
      ⟨Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![3]⟩
    let ct : Ciphertext 1 17 := ⟨Negacyclic.ofCoeffs ![1], 0⟩
    ksk.phase (castPoly s₂) =
        (2 : ZMod (17 * 2)) • castPoly s₁ + (2 : ZMod (17 * 2)) • castPoly ek ∧
      ¬ ∃ q_err : Negacyclic ℤ 1,
        (hybridKeySwitchSingle 2 2 ksk ct).phase (castPoly s₂) =
          ct.phase (castPoly s₁) - (2 : ZMod 17) • castPoly q_err ∧
        (2 : ℤ) * |q_err.coeffs 0| ≤ 10 := by
  intro s₁ s₂ ek ksk ct
  refine ⟨by decide, fun ⟨q_err, hph, hbd⟩ => ?_⟩
  have hval : (hybridKeySwitchSingle 2 2 ksk ct).phase (castPoly s₂) =
      Negacyclic.ofCoeffs ![-1] := by
    have h2inv : ((2 : ℕ) : ZMod 2)⁻¹ = 0 := by
      rw [ZMod.natCast_self]
      exact ZMod.inv_zero 2
    simp only [hybridKeySwitchSingle, hybridKeySwitchWith, keySwitchWith, modDownPoly,
      bgvRNSModDownPolyInt, bgvRNSModDownInt, bgvRNSModDownDelta, h2inv, ksk, ct, s₂]
    decide
  have h0 := congrArg (fun p : Negacyclic (ZMod 17) 1 => p.coeffs 0) (hval.symm.trans hph)
  have hmod : ((2 * q_err.coeffs 0 - 1 : ℤ) : ZMod 17) = 0 := by
    simp only [Ciphertext.phase, map_zero, mul_zero, sub_zero, zero_sub, Negacyclic.coeffs_neg,
      Negacyclic.coeffs_smul, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, castPoly, coeffs_mapPoly,
      Int.coe_castRingHom, Matrix.cons_val_zero, ct, s₁] at h0
    push_cast
    linear_combination h0
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mp hmod
  obtain ⟨_, _⟩ := abs_le.mp (by linarith : |q_err.coeffs 0| ≤ 5)
  omega

end Cslib.Crypto.RLWE
