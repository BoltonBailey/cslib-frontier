/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Key TFHE: Uni-Encryption, External Product, CMux, and Blind Rotation

Defines and analyzes completely computable `k`-party multi-key TFHE bootstrapping primitives over
`Negacyclic (ZMod q) d` for parties holding independent secrets
`s : Fin k → Negacyclic (ZMod q) d` (`s i = castPoly (s_int i)`), using shared CRS vectors
`a a' : Fin ℓ → Negacyclic (ZMod q) d` and per-party public keys validated directly via `IsKSK`
(background: [ChillottiGamaGeorgievaIzabachene2016],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012], [GentrySahaiWaters2013]):

1. **Uni-encryption (`MKUniEnc`, `IsMKUniEnc`):** pairs a gadget-shifted encryption `dVec` of `μ`
   under auxiliary randomness `r` (relative to CRS `a`) with a gadget-shifted encryption `fVec` of
   `r` under party `i`'s secret `s_i` (relative to CRS `a'`), stated via two `IsKSK` constraints.
2. **Hybrid external product (`mkExtProd`, `mkExtProdNoiseBound`, `phase_mkExtProd`):** multiplies
   an `MKCiphertext k d q` by party `i`'s uni-encryption of `μ`, combining
   `w := (∑ j, w_j) - u_b` into a single `u.fVec` gadget product so `B_f` enters with coefficient
   `1` and `mkExtProdNoiseBound` scales linearly in `k` and independently of the input ciphertext.
3. **Multi-key CMux (`mkCMux`, `phase_mkCMux_bool`):** selects `ct₁` when `bit = true` (`μ = 1`)
   and `ct₀` when `bit = false` (`μ = 0`) via one `mkExtProd` on `ct₁ - ct₀`.
4. **Multi-key blind rotation and PBS (`mkLWEPhase`, `mkBlindRotate`, `mkPBS`):** folds `mkCMux`
   over `(i, j) : Fin k × Fin n` for binary LWE secrets `s_in i : Fin n → Bool`, proves additive
   noise `≤ k * n * mkExtProdNoiseBound ...` (`phase_mkBlindRotate`), evaluates negacyclic lookup
   tables at coefficient `0` (`phase_mkBlindRotate_testPoly_coeff0`), lifts
   `TFHE.phase_lweModSwitch_error_le` via flattening to prove modulo-`2 * d` modulus-switching
   correctness (`mkPBS_correct`), and recovers `outMsg : ZMod p` via 1-round smudged
   `mkPartial 1` + `mkCombine` followed by `ZMod.modulusSwitch p` (`mkPBS_decode_correct`).

## Scope

All results are deterministic worst-case `ℓ_∞` noise bounds for CRS-based `k`-party uni-encryption,
hybrid external product (`mkExtProd`, combining `∑ j, w_j - u_b` into a single `fVec` gadget
product), multi-key CMux, `k * n`-step multi-key blind rotation, modulo-`2 * d` modulus-switching
correctness, and 1-round smudged partial-decryption recovery of `f m` at coefficient `0` (reusing
`mkPartial` and `mkCombine_eq`). Under direct call-by-value evaluation, unmemoized function bindings
such as `let v_t (j : Fin k) := ...` inside `mkExtProd` may recompute per reference unless
tabulated externally; we make no runtime operation-count claims. When `d = 0`, `phase_mkBlindRotate`
holds vacuously on empty coefficient vectors, while lookup and PBS theorems require `[NeZero d]`.
Multi-key LWE key switching back to dimension-`n` keys, RNS/NTT execution, probabilistic or
sub-Gaussian noise bounds, CRS generation, and computational or circular security are out of scope.
Contrast with `CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean` (multi-key BGV
relinearization and partial decryption) and `CslibFrontier/Crypto/Computational/RLWE/TFHE.lean`
(single-key RGSW blind rotation and PBS).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.MKUniEnc`: gadget-length `ℓ` uni-encryption ciphertext `(dVec, fVec)`.
* `Cslib.Crypto.RLWE.MultiKey.IsMKUniEnc`: `IsKSK`-based validity predicate for `MKUniEnc`.
* `Cslib.Crypto.RLWE.MultiKey.mkExtProd`: hybrid external product of an `MKCiphertext` with party
  `i`'s `MKUniEnc`.
* `Cslib.Crypto.RLWE.MultiKey.mkExtProdNoiseBound`: worst-case `ℓ_∞` noise bound for `mkExtProd`,
  linear in `k` and independent of input ciphertext coefficients.
* `Cslib.Crypto.RLWE.MultiKey.mkCMux`: multi-key homomorphic multiplexer selecting `ct₁` or `ct₀`.
* `Cslib.Crypto.RLWE.MultiKey.mkLWEPhase`: `k`-party scalar LWE phase `b - ∑ i, a i ⬝ᵥ s i`.
* `Cslib.Crypto.RLWE.MultiKey.mkBlindRotate`: `k * n`-step nested-fold multi-key blind rotation.
* `Cslib.Crypto.RLWE.MultiKey.mkPBS`: coefficientwise modulus switch `q → 2 * d` composed with
  `mkBlindRotate` on `TFHE.testPoly f`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.phase_mkExtProd`: exact phase identity and `mkExtProdNoiseBound`
  `ℓ_∞` bound for `mkExtProd`.
* `Cslib.Crypto.RLWE.MultiKey.phase_mkCMux_bool`: exact phase identity and `mkExtProdNoiseBound`
  `ℓ_∞` bound for `mkCMux` on a Boolean selector.
* `Cslib.Crypto.RLWE.MultiKey.phase_mkBlindRotate`: exact phase identity and additive
  `k * n * mkExtProdNoiseBound` bound for `mkBlindRotate`.
* `Cslib.Crypto.RLWE.MultiKey.phase_mkBlindRotate_testPoly_coeff0`: coefficient-`0` lookup of a
  negacyclic LUT `f` after `mkBlindRotate`.
* `Cslib.Crypto.RLWE.MultiKey.mkPBS_correct`: modulus-switching and blind-rotation correctness
  for `mkPBS` under a modulo-`2 * d` phase tolerance.
* `Cslib.Crypto.RLWE.MultiKey.mkPBS_decode_correct`: end-to-end 1-round smudged `mkPartial` /
  `mkCombine` and `ZMod.modulusSwitch p` recovery of `outMsg` from `mkPBS`.

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016,
  LNCS 10031, pp. 3–33.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013],
  CRYPTO 2013, LNCS 8042, pp. 75–92.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped Matrix

/-! ### 1. Multi-Key Uni-Encryption -/

/-- A single-party multi-key uni-encryption of gadget length `ℓ` over `Negacyclic (ZMod q) d`,
pairing a gadget-shifted encryption `dVec` of a message `μ` under auxiliary randomness `r` with a
gadget-shifted encryption `fVec` of `r` under the party's secret key. -/
@[ext]
structure MKUniEnc (d q ℓ : ℕ) where
  /-- Gadget-shifted message encryption `dVec t = a t * r + 2^(t * b) • μ + ed t`. -/
  dVec : Fin ℓ → Negacyclic (ZMod q) d
  /-- Gadget-shifted randomness encryption `fVec t = a' t * s_i + 2^(t * b) • r + ef t`. -/
  fVec : Fin ℓ → Negacyclic (ZMod q) d

/-- Validity predicate for `MKUniEnc` under shared CRS vectors `(a, a')`, party secret `s_i`,
auxiliary randomness `r`, plaintext polynomial `μ`, gadget base `b`, and integer errors `(ed, ef)`,
expressed directly via `IsKSK`. -/
@[expose] def IsMKUniEnc {d q ℓ : ℕ} (b : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (s_i r μ : Negacyclic (ZMod q) d) (u : MKUniEnc d q ℓ)
    (ed ef : Fin ℓ → Negacyclic ℤ d) : Prop :=
  IsKSK b r μ ⟨fun t => ⟨a t, u.dVec t⟩⟩ ed ∧ IsKSK b s_i r ⟨fun t => ⟨a' t, u.fVec t⟩⟩ ef

/-! ### 2. Hybrid External Product and CMux -/

/-- Hybrid external product of a `k`-party `MKCiphertext` with party `i`'s uni-encryption `u`.
Combines `w := (∑ j, w_j) - u_b` into a single `u.fVec` gadget product. -/
@[expose] def mkExtProd {k d q ℓ : ℕ} (b : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (i : Fin k) (u : MKUniEnc d q ℓ)
    (ct : MKCiphertext k d q) : MKCiphertext k d q :=
  let v_t (j : Fin k) := polyDecomp b ℓ (ct.masks j)
  let v_b := polyDecomp b ℓ ct.body
  let w := (∑ j : Fin k, ∑ t : Fin ℓ, castPoly (v_t j t) * pk j t) -
    ∑ t : Fin ℓ, castPoly (v_b t) * a t
  let v_w := polyDecomp b ℓ w
  { masks := fun j => (∑ t : Fin ℓ, castPoly (v_t j t) * u.dVec t) +
      if j = i then ∑ t : Fin ℓ, castPoly (v_w t) * a' t else 0
    body := (∑ t : Fin ℓ, castPoly (v_b t) * u.dVec t) +
      ∑ t : Fin ℓ, castPoly (v_w t) * u.fVec t }

/-- Worst-case `ℓ_∞` noise bound for `mkExtProd`, linear in `k` and independent of `ct`. -/
@[expose] def mkExtProdNoiseBound (k d b ℓ B_s B_r B_b B_d B_f : ℕ) : ℕ :=
  ℓ * d * (2 ^ b - 1) * (B_d + k * d * B_s * B_d + k * d * B_r * B_b + B_f)

/-- Phase identity and `ℓ_∞` noise bound for `mkExtProd`: under `[NeZero q]` and `q ≤ 2 ^ (ℓ * b)`,
multiplying `ct` by party `i`'s uni-encryption of `μ` gives phase `ct.phase (castPoly ∘ s) * μ`
plus `castPoly e_ext` with `‖e_ext‖_∞ ≤ mkExtProdNoiseBound`. -/
theorem phase_mkExtProd {k d q ℓ b B_s B_r B_b B_d B_f : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (s : Fin k → Negacyclic ℤ d) (r_i : Negacyclic ℤ d) (μ : Negacyclic (ZMod q) d)
    (i : Fin k) (u : MKUniEnc d q ℓ)
    (eb : Fin k → Fin ℓ → Negacyclic ℤ d) (ed ef : Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hu : IsMKUniEnc b a a' (castPoly (s i)) (castPoly r_i) μ u ed ef)
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (hr : ∀ p, |r_i.coeffs p| ≤ B_r)
    (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b) (hed : ∀ t p, |(ed t).coeffs p| ≤ B_d)
    (hef : ∀ t p, |(ef t).coeffs p| ≤ B_f) (ct : MKCiphertext k d q) :
    ∃ e_ext : Negacyclic ℤ d,
      (mkExtProd b a a' pk i u ct).phase (fun j => castPoly (s j)) =
        ct.phase (fun j => castPoly (s j)) * μ + castPoly e_ext ∧
      ∀ p, |e_ext.coeffs p| ≤ mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f := by
  let v_t (j : Fin k) := polyDecomp b ℓ (ct.masks j)
  let v_b := polyDecomp b ℓ ct.body
  let w := (∑ j, ∑ t, castPoly (v_t j t) * pk j t) - ∑ t, castPoly (v_b t) * a t
  let v_w := polyDecomp b ℓ w
  refine ⟨(v_b ⬝ᵥ ed) - (∑ j, s j * (v_t j ⬝ᵥ ed)) + r_i * (∑ j, v_t j ⬝ᵥ eb j) + (v_w ⬝ᵥ ef),
    ?_, fun p => ?_⟩
  · have hw : w = (∑ j, (∑ t, castPoly (v_t j t) * a t) * castPoly (s j)) +
        (∑ j, castPoly (v_t j ⬝ᵥ eb j)) - ∑ t, castPoly (v_b t) * a t := by
      simp only [w, v_t, IsKSK.sum_decomp_body hq (hpk _), mul_zero, add_zero,
        Finset.sum_add_distrib]
    have hwr := congrArg (· * castPoly r_i) hw
    change (∑ t, castPoly (v_b t) * u.dVec t) + (∑ t, castPoly (v_w t) * u.fVec t) -
        ∑ j, ((∑ t, castPoly (v_t j t) * u.dVec t) +
          if j = i then ∑ t, castPoly (v_w t) * a' t else 0) * castPoly (s j) = _
    dsimp only [v_t, v_b] at hwr ⊢
    rw [IsKSK.sum_decomp_body hq hu.1 ct.body, IsKSK.sum_decomp_body hq hu.2 w, hwr]
    simp only [IsKSK.sum_decomp_body hq hu.1 (ct.masks _), add_mul, ite_mul, zero_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, MKCiphertext.phase,
      sub_mul, Finset.sum_mul, Finset.mul_sum, map_add, map_sub, map_sum, map_mul]
    have h2 : ∑ j, ∑ t, castPoly (q := q) (v_t j t) * a t * castPoly r_i * castPoly (s j) =
        ∑ j, ∑ t, castPoly (q := q) (v_t j t) * a t * castPoly (s j) * castPoly r_i :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have h3 : ∑ j, ct.masks j * μ * castPoly (s j) =
        ∑ j, ct.masks j * castPoly (s j) * μ := Finset.sum_congr rfl fun _ _ => by ring
    have h4 : ∑ j, castPoly (q := q) (s j) * castPoly (v_t j ⬝ᵥ ed) =
        ∑ j, castPoly (v_t j ⬝ᵥ ed) * castPoly (s j) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have h5 : ∑ j, castPoly (q := q) (v_t j ⬝ᵥ eb j) * castPoly r_i =
        ∑ j, castPoly r_i * castPoly (v_t j ⬝ᵥ eb j) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    dsimp only [v_t, v_b] at h2 h4 h5 ⊢
    rw [h2, h3, h4, h5]
    abel
  · have hb1 := abs_dotProduct_le (abs_polyDecomp_le b ℓ ct.body) hed p
    have hb2 : |((∑ j, s j * (v_t j ⬝ᵥ ed)).coeffs p)| ≤
        (k : ℤ) * ((d : ℤ) * B_s * (ℓ * d * (2 ^ b - 1 : ℕ) * B_d)) := by
      simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ (fun j => s j * (v_t j ⬝ᵥ ed)) p
          (B := fun _ => (d : ℤ) * B_s * (ℓ * d * (2 ^ b - 1 : ℕ) * B_d)) fun j _ => by
            simpa only [← Negacyclic.coeffs_mul, Nat.cast_mul] using abs_negacyclicMul_le (hs j)
              (abs_dotProduct_le (abs_polyDecomp_le b ℓ (ct.masks j)) hed) p
    have hb3 := abs_negacyclicMul_le hr (fun p' => by
      simpa only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← Nat.cast_mul] using
        Negacyclic.abs_sum_coeffs_le Finset.univ (fun j => v_t j ⬝ᵥ eb j) p' fun j _ =>
          abs_dotProduct_le (abs_polyDecomp_le b ℓ (ct.masks j)) (heb j) p') p
    rw [← Negacyclic.coeffs_mul] at hb3
    have hb4 := abs_dotProduct_le (abs_polyDecomp_le b ℓ w) hef p
    have h12 := abs_sub ((v_b ⬝ᵥ ed).coeffs p) ((∑ j, s j * (v_t j ⬝ᵥ ed)).coeffs p)
    have h123 := abs_add_le ((v_b ⬝ᵥ ed).coeffs p - (∑ j, s j * (v_t j ⬝ᵥ ed)).coeffs p)
      ((r_i * ∑ j, v_t j ⬝ᵥ eb j).coeffs p)
    have h1234 := abs_add_le
      ((v_b ⬝ᵥ ed).coeffs p - (∑ j, s j * (v_t j ⬝ᵥ ed)).coeffs p +
        (r_i * ∑ j, v_t j ⬝ᵥ eb j).coeffs p)
      ((v_w ⬝ᵥ ef).coeffs p)
    simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.add_apply, Pi.sub_apply,
      mkExtProdNoiseBound, v_b, v_w]
    push_cast at hb1 hb2 hb3 hb4 ⊢
    nlinarith

/-- Multi-key homomorphic CMux: returns `ct₀ + (ct₁ - ct₀) ⊡ u`, selecting `ct₁` when `u`
uni-encrypts `1` and `ct₀` when `u` uni-encrypts `0`. -/
@[expose] def mkCMux {k d q ℓ : ℕ} (b : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (i : Fin k) (u : MKUniEnc d q ℓ)
    (ct₀ ct₁ : MKCiphertext k d q) : MKCiphertext k d q :=
  ct₀.add (mkExtProd b a a' pk i u
    { masks := fun j => ct₁.masks j - ct₀.masks j, body := ct₁.body - ct₀.body })

/-- Phase identity and `ℓ_∞` noise bound for `mkCMux` on a Boolean selector `bit`. -/
theorem phase_mkCMux_bool {k d q ℓ b B_s B_r B_b B_d B_f : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d)
    (s : Fin k → Negacyclic ℤ d) (r_i : Negacyclic ℤ d) (bit : Bool)
    (i : Fin k) (u : MKUniEnc d q ℓ)
    (eb : Fin k → Fin ℓ → Negacyclic ℤ d) (ed ef : Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hu : IsMKUniEnc b a a' (castPoly (s i)) (castPoly r_i) (if bit then 1 else 0) u ed ef)
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (hr : ∀ p, |r_i.coeffs p| ≤ B_r)
    (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b) (hed : ∀ t p, |(ed t).coeffs p| ≤ B_d)
    (hef : ∀ t p, |(ef t).coeffs p| ≤ B_f) (ct₀ ct₁ : MKCiphertext k d q) :
    ∃ e : Negacyclic ℤ d,
      (mkCMux b a a' pk i u ct₀ ct₁).phase (fun j => castPoly (s j)) =
        (if bit then ct₁ else ct₀).phase (fun j => castPoly (s j)) + castPoly e ∧
      ∀ p, |e.coeffs p| ≤ mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f := by
  obtain ⟨e, he_eq, he_bd⟩ := phase_mkExtProd hq a a' pk s r_i (if bit then 1 else 0) i u eb ed ef
    hpk hu hs hr heb hed hef
    { masks := fun j => ct₁.masks j - ct₀.masks j, body := ct₁.body - ct₀.body }
  refine ⟨e, ?_, he_bd⟩
  rw [mkCMux, MKCiphertext.phase_add, he_eq]
  cases bit
  · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add]
  · simp only [↓reduceIte, mul_one, MKCiphertext.phase, sub_mul, Finset.sum_sub_distrib]
    abel

/-! ### 3. Multi-Key Blind Rotation and Programmable Bootstrapping -/

/-- Decryption phase `b - ∑ i, a i ⬝ᵥ s i` of a `k`-party scalar LWE ciphertext over `ZMod q`. -/
@[expose] def mkLWEPhase {k n q : ℕ} (s a : Fin k → Fin n → ZMod q) (b : ZMod q) : ZMod q :=
  b - ∑ i, a i ⬝ᵥ s i

/-- Multi-key blind rotation: initializes the accumulator to `⟨0, X^{-b_lwe} * tv⟩` and folds
`mkCMux` over all `(i, j) : Fin k × Fin n` using each party's uni-encrypted binary LWE secret. -/
@[expose] def mkBlindRotate {k d q ℓ n : ℕ} (b : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (bk : Fin k → Fin n → MKUniEnc d q ℓ)
    (a_lwe : Fin k → Fin n → ZMod (2 * d)) (b_lwe : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : MKCiphertext k d q :=
  Fin.foldl k (fun acc i =>
    Fin.foldl n (fun acc' j =>
      mkCMux b a a' pk i (bk i j) acc' (acc'.mulConst (negacyclicMonomial (a_lwe i j).val))) acc)
    ⟨0, negacyclicMonomial (2 * d - b_lwe.val) * tv⟩

/-- Multi-key PBS accumulator: switches each LWE mask entry and body from `q` to `2 * d` via
`ZMod.modulusSwitch` and blind-rotates `TFHE.testPoly f`. -/
@[expose] def mkPBS {k d q ℓ n : ℕ} (b : ℕ) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (bk : Fin k → Fin n → MKUniEnc d q ℓ)
    (f : ZMod (2 * d) → ZMod q) (a_lwe : Fin k → Fin n → ZMod q) (b_lwe : ZMod q) :
    MKCiphertext k d q :=
  mkBlindRotate b a a' pk bk (fun i j => ZMod.modulusSwitch (2 * d) (a_lwe i j))
    (ZMod.modulusSwitch (2 * d) b_lwe) (TFHE.testPoly f)

private theorem abs_rot_add_le {d : ℕ} (r : ℕ) {e₁ e₂ : Negacyclic ℤ d} {B₁ B₂ : ℤ}
    (h₁ : ∀ p, |e₁.coeffs p| ≤ B₁) (h₂ : ∀ p, |e₂.coeffs p| ≤ B₂) (p : Fin d) :
    |(negacyclicMonomial r * e₁ + e₂).coeffs p| ≤ B₁ + B₂ := by
  rw [Negacyclic.coeffs_add, Pi.add_apply]
  linarith [abs_add_le ((negacyclicMonomial r * e₁).coeffs p) (e₂.coeffs p),
    abs_negacyclicMonomial_mul_le r h₁ p, h₂ p]

private theorem phase_mkBlindRotate_party {k d q ℓ b B_s B_r B_b B_d B_f : ℕ}
    [NeZero d] [NeZero q] (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (s : Fin k → Negacyclic ℤ d)
    (eb : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b)
    (i : Fin k) {n : ℕ} (s_in : Fin n → Bool) (r : Fin n → Negacyclic ℤ d)
    (bk : Fin n → MKUniEnc d q ℓ) (ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r j))
      (if s_in j then 1 else 0) (bk j) (ed j) (ef j))
    (hr : ∀ j p, |(r j).coeffs p| ≤ B_r) (hed : ∀ j t p, |(ed j t).coeffs p| ≤ B_d)
    (hef : ∀ j t p, |(ef j t).coeffs p| ≤ B_f)
    (a_i : Fin n → ZMod (2 * d)) (tv : Negacyclic (ZMod q) d)
    (x : ZMod (2 * d)) (acc₀ : MKCiphertext k d q) :
    ∃ e_p : Negacyclic ℤ d,
      (∀ e₀ : Negacyclic ℤ d, acc₀.phase (fun j => castPoly (s j)) =
          negacyclicMonomial (2 * d - x.val) * tv + castPoly e₀ →
        (Fin.foldl n (fun acc j =>
          mkCMux b a a' pk i (bk j) acc (acc.mulConst (negacyclicMonomial (a_i j).val)))
          acc₀).phase (fun j => castPoly (s j)) =
          negacyclicMonomial (2 * d - (x - a_i ⬝ᵥ TFHE.binarySecret (2 * d) s_in).val) * tv +
            castPoly (negacyclicMonomial (a_i ⬝ᵥ TFHE.binarySecret (2 * d) s_in).val * e₀ +
              e_p)) ∧
      ∀ p, |e_p.coeffs p| ≤ n * (mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ) := by
  induction n with
  | zero =>
    exact ⟨0, fun e₀ h₀ => by simp [h₀], fun _ => by simp⟩
  | succ m ih =>
    obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih (Fin.init s_in) (Fin.init r) (Fin.init bk)
      (Fin.init ed) (Fin.init ef) (fun j => hbk j.castSucc) (fun j => hr j.castSucc)
      (fun j => hed j.castSucc) (fun j => hef j.castSucc) (Fin.init a_i)
    let c : ZMod (2 * d) := if s_in (Fin.last m) then a_i (Fin.last m) else 0
    obtain ⟨e_ext, he_eq, he_bd⟩ := phase_mkCMux_bool hq a a' pk s (r (Fin.last m))
      (s_in (Fin.last m)) i (bk (Fin.last m)) eb (ed (Fin.last m)) (ef (Fin.last m)) hpk
      (hbk (Fin.last m)) hs (hr (Fin.last m)) heb (hed (Fin.last m)) (hef (Fin.last m)) _ _
    have hdot : a_i ⬝ᵥ TFHE.binarySecret (2 * d) s_in =
        Fin.init a_i ⬝ᵥ TFHE.binarySecret (2 * d) (Fin.init s_in) + c := by
      cases h : s_in (Fin.last m) <;>
        simp [dotProduct, Fin.sum_univ_castSucc, Fin.init, TFHE.binarySecret, c, h]
    refine ⟨negacyclicMonomial c.val * e_prev + e_ext, fun e₀ h₀ => ?_, fun p => ?_⟩
    · rw [Fin.foldl_succ_last, he_eq, hdot, ← sub_sub]
      have hp : _ = _ := hprev_ph e₀ h₀
      dsimp only [Fin.init] at hp
      cases hbit : s_in (Fin.last m) <;>
        simp only [c, hbit, Bool.false_eq_true, ↓reduceIte, add_zero, sub_zero, ZMod.val_zero,
          negacyclicMonomial_zero, one_mul, MKCiphertext.phase_mulConst, hp, mul_add, ← mul_assoc,
          TFHE.negacyclicMonomial_step_exp, TFHE.negacyclicMonomial_val_add, add_assoc, map_add,
          map_mul, mapPoly_negacyclicMonomial]
      · rw [add_comm (a_i (Fin.last m))]
    · exact (abs_rot_add_le c.val hprev_bd he_bd p).trans_eq (by push_cast; ring)

/-- Phase identity and additive `ℓ_∞` noise bound for `mkBlindRotate`: shifts `tv` by
`-(b_lwe - ∑ i, a_lwe i ⬝ᵥ TFHE.binarySecret (2 * d) (s_in i))` with noise at most
`k * n * mkExtProdNoiseBound`. (Holds vacuously when `d = 0`.) -/
theorem phase_mkBlindRotate {k d q ℓ n b B_s B_r B_b B_d B_f : ℕ} [NeZero q]
    (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (s : Fin k → Negacyclic ℤ d)
    (eb : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b)
    (s_in : Fin k → Fin n → Bool) (r : Fin k → Fin n → Negacyclic ℤ d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ i j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r i j))
      (if s_in i j then 1 else 0) (bk i j) (ed i j) (ef i j))
    (hr : ∀ i j p, |(r i j).coeffs p| ≤ B_r) (hed : ∀ i j t p, |(ed i j t).coeffs p| ≤ B_d)
    (hef : ∀ i j t p, |(ef i j t).coeffs p| ≤ B_f)
    (a_lwe : Fin k → Fin n → ZMod (2 * d)) (b_lwe : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      (mkBlindRotate b a a' pk bk a_lwe b_lwe tv).phase (fun j => castPoly (s j)) =
        negacyclicMonomial
          (2 * d - (mkLWEPhase (fun i => TFHE.binarySecret (2 * d) (s_in i)) a_lwe b_lwe).val) *
          tv + castPoly e_br ∧
      ∀ p, |e_br.coeffs p| ≤ (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨0, Negacyclic.ext (funext fun i => i.elim0), fun i => i.elim0⟩
  have : NeZero d := ⟨hd.ne'⟩
  have hgen : ∀ (m : ℕ) (hm : m ≤ k), ∃ e_m : Negacyclic ℤ d,
      (Fin.foldl m (fun acc (i : Fin m) =>
        Fin.foldl n (fun acc' j =>
          mkCMux b a a' pk (i.castLE hm) (bk (i.castLE hm) j) acc'
            (acc'.mulConst (negacyclicMonomial (a_lwe (i.castLE hm) j).val))) acc)
        ⟨0, negacyclicMonomial (2 * d - b_lwe.val) * tv⟩).phase (fun j => castPoly (s j)) =
        negacyclicMonomial (2 * d - (b_lwe - ∑ i : Fin m,
          a_lwe (i.castLE hm) ⬝ᵥ TFHE.binarySecret (2 * d) (s_in (i.castLE hm))).val) * tv +
          castPoly e_m ∧
      ∀ p, |e_m.coeffs p| ≤ (m * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ) := by
    intro m hm
    induction m with
    | zero => exact ⟨0, by simp [MKCiphertext.phase], fun _ => by simp⟩
    | succ m ih =>
      obtain ⟨e_prev, hprev_ph, hprev_bd⟩ := ih (Nat.le_of_succ_le hm)
      let i_last : Fin k := ⟨m, hm⟩
      obtain ⟨e_p, hp_ph, hp_bd⟩ := phase_mkBlindRotate_party hq a a' pk s eb hpk hs heb i_last
        (s_in i_last) (r i_last) (bk i_last) (ed i_last) (ef i_last) (hbk i_last) (hr i_last)
        (hed i_last) (hef i_last) (a_lwe i_last) tv _ _
      refine ⟨negacyclicMonomial (a_lwe i_last ⬝ᵥ TFHE.binarySecret (2 * d) (s_in i_last)).val *
        e_prev + e_p, ?_, fun p => ?_⟩
      · rw [Fin.foldl_succ_last, Fin.sum_univ_castSucc, ← sub_sub]
        exact hp_ph e_prev hprev_ph
      · exact (abs_rot_add_le _ hprev_bd hp_bd p).trans_eq (by push_cast; ring)
  simpa only [mkBlindRotate, mkLWEPhase, Fin.castLE_rfl, id_eq] using hgen k le_rfl

/-- Blind rotation of `TFHE.testPoly f` for a negacyclic LUT `f` places
`f (mkLWEPhase ... a_lwe b_lwe)` at coefficient `0` with additive noise
`≤ k * n * mkExtProdNoiseBound`. -/
theorem phase_mkBlindRotate_testPoly_coeff0 {k d q ℓ n b B_s B_r B_b B_d B_f : ℕ}
    [NeZero d] [NeZero q] (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (s : Fin k → Negacyclic ℤ d)
    (eb : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b)
    (s_in : Fin k → Fin n → Bool) (r : Fin k → Fin n → Negacyclic ℤ d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ i j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r i j))
      (if s_in i j then 1 else 0) (bk i j) (ed i j) (ef i j))
    (hr : ∀ i j p, |(r i j).coeffs p| ≤ B_r) (hed : ∀ i j t p, |(ed i j t).coeffs p| ≤ B_d)
    (hef : ∀ i j t p, |(ef i j t).coeffs p| ≤ B_f)
    (a_lwe : Fin k → Fin n → ZMod (2 * d)) (b_lwe : ZMod (2 * d))
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f) :
    ∃ e_br : Negacyclic ℤ d,
      ((mkBlindRotate b a a' pk bk a_lwe b_lwe (TFHE.testPoly f)).phase
          (fun j => castPoly (s j))).coeffs 0 =
        f (mkLWEPhase (fun i => TFHE.binarySecret (2 * d) (s_in i)) a_lwe b_lwe) +
          (e_br.coeffs 0 : ZMod q) ∧
      ∀ p, |e_br.coeffs p| ≤ (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ) := by
  obtain ⟨e_br, hph, hbd⟩ := phase_mkBlindRotate hq a a' pk s eb hpk hs heb s_in r bk ed ef hbk hr
    hed hef a_lwe b_lwe (TFHE.testPoly f)
  exact ⟨e_br, by
    rw [hph, Negacyclic.coeffs_add, Pi.add_apply,
      TFHE.coeffs_zero_negacyclicMonomial_mul_testPoly f hf, coeffs_mapPoly, Int.coe_castRingHom],
    hbd⟩

/-- End-to-end modulus-switching and blind-rotation correctness for `mkPBS`: if the input
`k`-party LWE phase `μ_q` satisfies a modulo-`2 * d` tolerance
`∃ k_wrap : ℤ, |(2 * d / q) * μ_q - (m.val + k_wrap * (2 * d))| ≤ tol` and `f` is constant within
`tol + (1 + ∑ i, BitString.weight (s_in i)) / 2` of `m`, then coefficient `0` of the rotated phase
equals `f m + e_br.coeffs 0` with `‖e_br‖_∞ ≤ k * n * mkExtProdNoiseBound`. -/
theorem mkPBS_correct {k d q ℓ n b B_s B_r B_b B_d B_f : ℕ}
    [NeZero d] [NeZero q] (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (s : Fin k → Negacyclic ℤ d)
    (eb : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hs : ∀ j p, |(s j).coeffs p| ≤ B_s) (heb : ∀ j t p, |(eb j t).coeffs p| ≤ B_b)
    (s_in : Fin k → Fin n → Bool) (r : Fin k → Fin n → Negacyclic ℤ d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ i j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r i j))
      (if s_in i j then 1 else 0) (bk i j) (ed i j) (ef i j))
    (hr : ∀ i j p, |(r i j).coeffs p| ≤ B_r) (hed : ∀ i j t p, |(ed i j t).coeffs p| ≤ B_d)
    (hef : ∀ i j t p, |(ef i j t).coeffs p| ≤ B_f)
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (a_lwe : Fin k → Fin n → ZMod q) (b_lwe : ZMod q)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : mkLWEPhase (fun i => TFHE.binarySecret q (s_in i)) a_lwe b_lwe = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + k_wrap * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_br : Negacyclic ℤ d,
      ((mkPBS b a a' pk bk f a_lwe b_lwe).phase (fun j => castPoly (s j))).coeffs 0 =
        f m + (e_br.coeffs 0 : ZMod q) ∧
      ∀ p, |e_br.coeffs p| ≤ (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f : ℕ) := by
  let s_flat : Fin (k * n) → Bool :=
    fun t => s_in (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  have hflat_dot {q' : ℕ} (g : Fin k → Fin n → ZMod q') :
      (fun t => g (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2) ⬝ᵥ
          TFHE.binarySecret q' s_flat =
        ∑ i, g i ⬝ᵥ TFHE.binarySecret q' (s_in i) := by
    simp only [dotProduct, TFHE.binarySecret, s_flat]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  let ct_flat : TFHE.LWECiphertext (k * n) q :=
    ⟨fun t => a_lwe (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2, b_lwe⟩
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := TFHE.phase_lweModSwitch_error_le (NeZero.pos q)
    (Nat.mul_pos two_pos (NeZero.pos d)) s_flat ct_flat μ_q (by
      simpa only [TFHE.LWECiphertext.phase, ct_flat, hflat_dot, mkLWEPhase] using hct)
  have hwt : BitString.weight s_flat = ∑ i, BitString.weight (s_in i) := by
    simp only [BitString.weight_eq_sum_toNat, s_flat]
    rw [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl
  have : NeZero (2 * d) := ⟨(Nat.mul_pos two_pos (NeZero.pos d)).ne'⟩
  obtain ⟨δ, hδ, hμ_eq⟩ := TFHE.exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q)
    tol ((1 + ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ)) / 2)
    (by
      rw [← hwt]
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htol)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_mkBlindRotate_testPoly_coeff0 hq a a' pk s eb hpk hs heb
    s_in r bk ed ef hbk hr hed hef (fun i j => ZMod.modulusSwitch (2 * d) (a_lwe i j))
    (ZMod.modulusSwitch (2 * d) b_lwe) f hf
  refine ⟨e_br, ?_, hbr_bd⟩
  have hms' : mkLWEPhase (fun i => TFHE.binarySecret (2 * d) (s_in i))
      (fun i j => ZMod.modulusSwitch (2 * d) (a_lwe i j))
      (ZMod.modulusSwitch (2 * d) b_lwe) = (μ_ms : ZMod (2 * d)) := by
    have hmask : (TFHE.lweModSwitch (2 * d) ct_flat).mask =
        fun t => ZMod.modulusSwitch (2 * d) (ct_flat.mask t) :=
      funext fun t => TFHE.lweModSwitch_mask (2 * d) ct_flat t
    rw [TFHE.LWECiphertext.phase, hmask, TFHE.lweModSwitch_body] at hms_ph
    rw [mkLWEPhase, ← hflat_dot (fun i j => ZMod.modulusSwitch (2 * d) (a_lwe i j))]
    exact hms_ph
  rw [mkPBS, hbr_ph, hms', hμ_eq, hflat δ hδ]

/-- End-to-end multi-key PBS decoding with 1-round smudged partial decryption (`mkPartial 1` /
`mkCombine`): when `f m` encodes `outMsg : ZMod p` at scale `⌊q / p⌋` and
`2 * p * (k * n * mkExtProdNoiseBound + k * B_sm) + 2 * (p - 1) * (q % p) < q`, applying
`ZMod.modulusSwitch p` to coefficient `0` of the combined decryption polynomial recovers `outMsg`.
-/
theorem mkPBS_decode_correct {k d q ℓ n p b B_s B_r B_b B_d B_f B_sm : ℕ}
    [NeZero d] [NeZero p] (hq : q ≤ 2 ^ (ℓ * b)) (a a' : Fin ℓ → Negacyclic (ZMod q) d)
    (pk : Fin k → Fin ℓ → Negacyclic (ZMod q) d) (s : Fin k → Negacyclic ℤ d)
    (eb : Fin k → Fin ℓ → Negacyclic ℤ d)
    (hpk : ∀ j, IsKSK b (castPoly (s j)) 0 ⟨fun t => ⟨a t, pk j t⟩⟩ (eb j))
    (hs : ∀ j i, |(s j).coeffs i| ≤ B_s) (heb : ∀ j t i, |(eb j t).coeffs i| ≤ B_b)
    (s_in : Fin k → Fin n → Bool) (r : Fin k → Fin n → Negacyclic ℤ d)
    (bk : Fin k → Fin n → MKUniEnc d q ℓ) (ed ef : Fin k → Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : ∀ i j, IsMKUniEnc b a a' (castPoly (s i)) (castPoly (r i j))
      (if s_in i j then 1 else 0) (bk i j) (ed i j) (ef i j))
    (hr : ∀ i j l, |(r i j).coeffs l| ≤ B_r) (hed : ∀ i j t l, |(ed i j t).coeffs l| ≤ B_d)
    (hef : ∀ i j t l, |(ef i j t).coeffs l| ≤ B_f)
    (f : ZMod (2 * d) → ZMod q) (hf : TFHE.IsNegacyclicLUT d q f)
    (a_lwe : Fin k → Fin n → ZMod q) (b_lwe : ZMod q)
    (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (e_sm : Fin k → Negacyclic ℤ d) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hct : mkLWEPhase (fun i => TFHE.binarySecret q (s_in i)) a_lwe b_lwe = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + k_wrap * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget : 2 * p * (k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f + k * B_sm) +
      2 * (p - 1) * (q % p) < q) :
    let ct := mkPBS b a a' pk bk f a_lwe b_lwe
    ZMod.modulusSwitch p
      ((mkCombine ct fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)).coeffs 0) = outMsg := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := mkPBS_correct hq a a' pk s eb hpk hs heb s_in r bk ed ef hbk hr
    hed hef f hf a_lwe b_lwe m μ_q tol hct htol hflat
  have hM : |((outMsg.val : ℕ) : ℤ)| ≤ ((p - 1 : ℕ) : ℤ) :=
    (abs_of_nonneg (Int.natCast_nonneg _)).symm ▸
      Int.ofNat_le.mpr (Nat.le_sub_one_of_lt (ZMod.val_lt outMsg))
  have hsm_sum : |∑ i : Fin k, (e_sm i).coeffs 0| ≤ (k : ℤ) * B_sm := by
    simpa only [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul] using Negacyclic.abs_sum_coeffs_le Finset.univ e_sm 0 fun i _ => hsm i 0
  have he_tot : |e_br.coeffs 0 - ∑ i : Fin k, (e_sm i).coeffs 0| ≤
      ((k * n * mkExtProdNoiseBound k d b ℓ B_s B_r B_b B_d B_f + k * B_sm : ℕ) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_mul] using
      (abs_sub (e_br.coeffs 0) (∑ i : Fin k, (e_sm i).coeffs 0)).trans
        (add_le_add (hbr_bd 0) hsm_sum)
  dsimp only
  rw [mkCombine_eq, Nat.cast_one, one_smul, Negacyclic.coeffs_sub, Pi.sub_apply, hbr_ph, hfm,
    coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sum, Finset.sum_apply,
    show (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q) + (e_br.coeffs 0 : ZMod q) -
        ((∑ i, (e_sm i).coeffs 0 : ℤ) : ZMod q) =
      (((q / p : ℕ) : ℤ) * ((outMsg.val : ℕ) : ℤ) +
        (e_br.coeffs 0 - ∑ i, (e_sm i).coeffs 0) : ℤ) by push_cast; ring,
    ZMod.modulusSwitch_scale_add_eq hM he_tot (by linarith [mul_comm (q % p) (p - 1)]),
    Int.cast_natCast, ZMod.natCast_zmod_val]

/-! ### 4. Boundary and Non-Vacuity Witnesses -/

-- Witness 1: non-collapsed 2-party (`k = 2`), `n = 2`, `d = 4`, `p = 3` (`b = 8, ℓ = 3`,
-- `q = 1321944 ≤ 2 ^ 24`, `B_s = B_r = B_b = B_d = B_f = B_sm = 1`) instantiation of
-- `mkPBS_decode_correct` with distinct nonzero ternary secrets `s 0 ≠ s 1`,
-- `s_in 0 = ![true, false]`, `s_in 1 = ![false, true]`, and negative centered `μ_q = -330486`
-- (`k_wrap = -1`, `m = 6`, `outMsg = 2`).
private example :
    let q := 1321944
    let b := 8
    let ℓ := 3
    let s : Fin 2 → Negacyclic ℤ 4 :=
      ![Negacyclic.ofCoeffs ![1, 0, -1, 1], Negacyclic.ofCoeffs ![0, 1, 1, -1]]
    let r : Fin 2 → Fin 2 → Negacyclic ℤ 4 := fun _ _ => Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, 0, -1, 0]
    let a : Fin ℓ → Negacyclic (ZMod q) 4 :=
      fun t => Negacyclic.ofCoeffs ![(t.val + 1 : ℕ), 0, 2, 0]
    let a' : Fin ℓ → Negacyclic (ZMod q) 4 :=
      fun t => Negacyclic.ofCoeffs ![3, (t.val + 1 : ℕ), 0, 1]
    let pk : Fin 2 → Fin ℓ → Negacyclic (ZMod q) 4 :=
      fun j t => a t * castPoly (s j) + castPoly e
    let s_in : Fin 2 → Fin 2 → Bool := ![![true, false], ![false, true]]
    let bk : Fin 2 → Fin 2 → MKUniEnc 4 q ℓ := fun i j =>
      { dVec := fun t => a t * castPoly (r i j) +
          (2 ^ (t.val * b) : ZMod q) • (if s_in i j then 1 else 0) + castPoly e
        fVec := fun t => a' t * castPoly (s i) +
          (2 ^ (t.val * b) : ZMod q) • castPoly (r i j) + castPoly e }
    let f : ZMod 8 → ZMod q := fun x => if x.val < 4 then 440648 else -(440648 : ZMod q)
    let a_lwe : Fin 2 → Fin 2 → ZMod q := ![![5, 11], ![7, 13]]
    let b_lwe : ZMod q := ((-330486 : ℤ) : ZMod q) + 18
    let ct := mkPBS b a a' pk bk f a_lwe b_lwe
    s 0 ≠ s 1 ∧
      ZMod.modulusSwitch 3
        ((mkCombine ct fun i => mkPartial 1 ct i (castPoly (s i)) e).coeffs 0) = (2 : ZMod 3) := by
  intro q b ℓ s r e a a' pk s_in bk f a_lwe b_lwe ct
  have hs : ∀ j i, |(s j).coeffs i| ≤ (1 : ℕ) :=
    fun j i => by fin_cases j <;> fin_cases i <;> decide
  have hr : ∀ i j l, |(r i j).coeffs l| ≤ (1 : ℕ) := fun _ _ l => by fin_cases l <;> decide
  have he : ∀ l, |e.coeffs l| ≤ (1 : ℕ) := fun l => by fin_cases l <;> decide
  have hflat : ∀ δ : ℤ,
      |(δ : ℚ)| ≤ 0 + (1 + ((∑ i, BitString.weight (s_in i) : ℕ) : ℚ)) / 2 →
      f (6 + (δ : ZMod 8)) = f 6 := by
    intro δ hδ
    have hwt : ∑ i : Fin 2, BitString.weight (s_in i) = 2 := by decide +kernel
    rw [hwt] at hδ
    have hδ' := abs_le.mp hδ
    have h1 : (-2 : ℤ) < δ := by exact_mod_cast (by linarith : (-2 : ℚ) < δ)
    have h2 : δ < 2 := by exact_mod_cast (by linarith : (δ : ℚ) < 2)
    have : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide +kernel
  refine ⟨by decide, mkPBS_decode_correct (k := 2) (d := 4) (q := q) (ℓ := ℓ) (n := 2) (p := 3)
    (b := b) (B_s := 1) (B_r := 1) (B_b := 1) (B_d := 1) (B_f := 1) (B_sm := 1)
    (by decide) a a' pk s (fun _ _ => e)
    (fun _ _ => by simp only [pk, Ciphertext.phase, smul_zero, zero_add]; ring)
    hs (fun _ _ => he) s_in r bk (fun _ _ _ => e) (fun _ _ _ => e)
    (fun _ _ => ⟨fun _ => by simp only [bk, Ciphertext.phase]; ring,
      fun _ => by simp only [bk, Ciphertext.phase]; ring⟩)
    hr (fun _ _ _ => he) (fun _ _ _ => he) f (by dsimp only [TFHE.IsNegacyclicLUT, f]; decide)
    a_lwe b_lwe 6 (-330486) 0 2 (fun _ => e) (fun _ => he)
    (by decide +kernel) ⟨-1, by decide +kernel⟩ hflat (by decide) (by decide)⟩

-- Witness 2: concrete `mkExtProdNoiseBound` and zero-noise `mkCMux` evaluation (`k = 2, d = 1`,
-- `q = 7`, selecting `ct₁` vs `ct₀`), plus a smaller modulus `q_bad = 60` that violates the
-- `mkPBS_decode_correct` budget and breaks `ZMod.modulusSwitch 3` on `mkCombine` at error `12`.
private example :
    let q := 7
    let b := 1
    let ℓ := 3
    let s : Fin 2 → Negacyclic (ZMod q) 1 := ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let r : Negacyclic (ZMod q) 1 := Negacyclic.ofCoeffs ![2]
    let a : Fin ℓ → Negacyclic (ZMod q) 1 := fun t => Negacyclic.ofCoeffs ![(t.val + 1 : ℕ)]
    let a' : Fin ℓ → Negacyclic (ZMod q) 1 := fun t => Negacyclic.ofCoeffs ![(t.val + 2 : ℕ)]
    let pk : Fin 2 → Fin ℓ → Negacyclic (ZMod q) 1 := fun j t => a t * s j
    let mkU (bit : Bool) : MKUniEnc 1 q ℓ :=
      { dVec := fun t => a t * r + (2 ^ t.val : ZMod q) • (if bit then 1 else 0)
        fVec := fun t => a' t * s 1 + (2 ^ t.val : ZMod q) • r }
    let ct₀ : MKCiphertext 2 1 q := ⟨![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![0]],
      Negacyclic.ofCoeffs ![2]⟩
    let ct₁ : MKCiphertext 2 1 q := ⟨![Negacyclic.ofCoeffs ![0], Negacyclic.ofCoeffs ![1]],
      Negacyclic.ofCoeffs ![6]⟩
    let ctBad : MKCiphertext 2 1 60 := ⟨![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]],
      Negacyclic.ofCoeffs ![57]⟩
    let sBad : Fin 2 → Negacyclic (ZMod 60) 1 :=
      ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    mkExtProdNoiseBound 2 4 8 3 1 1 1 1 1 = 55080 ∧
      ct₀.phase s ≠ ct₁.phase s ∧
      (mkCMux b a a' pk 1 (mkU false) ct₀ ct₁).phase s = ct₀.phase s ∧
      (mkCMux b a a' pk 1 (mkU true) ct₀ ct₁).phase s = ct₁.phase s ∧
      ¬ (2 * 3 * (2 * 2 * mkExtProdNoiseBound 2 4 8 3 1 1 1 1 1 + 2 * 1) +
        2 * (3 - 1) * (60 % 3) < 60) ∧
      ZMod.modulusSwitch 3
        ((mkCombine ctBad fun i => mkPartial 1 ctBad i (sBad i) 0).coeffs 0) ≠ (2 : ZMod 3) := by
  decide +kernel

end Cslib.Crypto.RLWE.MultiKey
