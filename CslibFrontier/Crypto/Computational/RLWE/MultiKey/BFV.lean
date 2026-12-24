/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.BFV
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Multi-Key BFV: Rescaled Tensor Multiplication, Relinearization, and Decryption

Defines and analyzes completely computable `n`-party multi-key BFV homomorphic multiplication and
addition over `Negacyclic (ZMod q) d` for parties holding independent integer secret keys
`s : Fin n → Negacyclic ℤ d` (`castPoly ∘ s`), pairing directly with the CRS-based relinearization
and 1-round smudged partial decryption in
`CslibFrontier.Crypto.Computational.RLWE.MultiKey.Basic` (background: [FanVercauteren2012],
[AsharovJainLopezAltTromerVaikuntanathanWichs2012],
[BonehGennaroGoldfederJainKimRasmussenSahai2018]):

1. **Rescaled integer tensor multiplication (`mkBFVTensorMul`, `mkBFVTensorNoiseBound`,
   `mkBFVTensorMul_phase_and_noise_le`):** center-lifts both `MKCiphertext n d q` inputs to
   `Negacyclic ℤ d`, computes the integer quadratic tensor terms
   `(b₁ * b₂, -(a₁ i * b₂ + a₂ i * b₁), a₁ i * a₂ j)` inline over `Negacyclic ℤ d` (rather than
   calling `Cslib.Crypto.RLWE.MultiKey.tensorMul`, which operates over `ZMod q`), rounds each
   component scaled by `t / q` using `Cslib.Crypto.RLWE.roundScalePoly`, and reduces modulo `q`.
   The carry quotient bound scales linearly in `n` (`B_K = (n * d * B_s + 3) / 2`) and the
   quadratic rounding error is bounded by `(1 + n * d * B_s) ^ 2 / 2`.
2. **Relinearized multiplication (`mkBFVMul`, `mkBFVMulNoiseBound`,
   `mkBFVMul_phase_and_noise_le`):** composes `mkBFVTensorMul` with unscaled `mkRelin` (`η = 1`),
   adding `mkRelinNoiseBound` to the `ℓ_∞` noise budget.
3. **Homomorphic addition and 1-round smudged decryption (`mkBFVAdd_phase_and_noise_le`,
   `mkBFVDecrypt_mul`):** proves BFV wrap-around noise `B₁ + B₂ + q % t` directly on `ct₁.add ct₂`
   (reusing `BFV.phase_add_noise_le`), and proves end-to-end recovery of `m₁ * m₂` via `mkPartial 1`
   and `bfvDecrypt` (reusing `bfvDecrypt_correct`).

## Scope

All results are deterministic worst-case `ℓ_∞` noise bounds for `n`-party multi-key BFV over
`Negacyclic (ZMod q) d`. Unconditional single-honest-party smudging simulation follows directly
from `mkPartial_closeTo_singleHonest 1` in
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean`. RNS/HPS multi-key BFV scaling,
NTT execution, multi-key bootstrapping, CRS generation, probabilistic/sub-Gaussian noise bounds,
and computational RLWE or circular security are out of scope. Under direct call-by-value
evaluation, unmemoized function bindings inside `mkBFVTensorMul` (such as `c1 i`, `c2 i j`) and
`mkRelin` may recompute per reference unless tabulated externally; we make no runtime
operation-count claims. Contrast with
`CslibFrontier/Crypto/Computational/RLWE/MultiKey/Basic.lean` (multi-key BGV `bgvMul` and shared
`mkRelin`/`bfvDecrypt`/`mkPartial_closeTo_singleHonest`),
`CslibFrontier/Crypto/Computational/RLWE/BFV.lean` (single-key BFV `tensorMul`, whose shared
`two_mul_abs_mul_le`, `phaseCarry_exists_and_bound_of_maskSecret`, `scaledProdNoiseBound`, and
`scaledProd_phase_and_noise_le` helpers this module reuses, alongside `roundScalePoly` and
`two_mul_abs_centerLiftPoly_le` from `CslibFrontier/Crypto/Computational/RLWE/CenterLift.lean`),
and `CslibFrontier/Crypto/Computational/RLWE/BFV/RNS.lean` (single-key pure-RNS BFV).

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.MultiKey.mkBFVTensorMul`: `n`-party center-lifted, `t / q`-rounded integer
  tensor product cast modulo `q`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVTensorNoiseBound`: computable natural-number worst-case `ℓ_∞`
  noise bound for `mkBFVTensorMul`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVMul`: full multi-key BFV multiplication (`mkBFVTensorMul`
  followed by `mkRelin`).
* `Cslib.Crypto.RLWE.MultiKey.mkBFVMulNoiseBound`: computable natural-number worst-case `ℓ_∞` noise
  bound `mkBFVTensorNoiseBound + mkRelinNoiseBound` for `mkBFVMul`.

## Main results

* `Cslib.Crypto.RLWE.MultiKey.mkBFVTensorMul_phase_and_noise_le`: phase identity and `ℓ_∞` noise
  bound (`mkBFVTensorNoiseBound`) for `mkBFVTensorMul`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVMul_phase_and_noise_le`: phase identity and `ℓ_∞` noise bound
  (`mkBFVMulNoiseBound`) for `mkBFVMul` under `q ≤ 2 ^ (ℓ * b)` and `η = 1` relinearization keys.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVAdd_phase_and_noise_le`: phase identity and wrap-around `ℓ_∞`
  noise bound `B₁ + B₂ + q % t` directly on `ct₁.add ct₂`.
* `Cslib.Crypto.RLWE.MultiKey.mkBFVDecrypt_mul`: end-to-end 1-round smudged decryption of
  `mkBFVMul` via `mkPartial 1` and `bfvDecrypt` recovering `m₁ * m₂`.

## References

Background references only.

* [J. Fan and F. Vercauteren, *Somewhat Practical Fully Homomorphic
  Encryption*][FanVercauteren2012], Cryptology ePrint Archive, Paper 2012/144, 2012.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], Advances in Cryptology --
  EUROCRYPT 2012, Lecture Notes in Computer Science 7237, pp. 483–501, Springer, 2012.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], Advances in Cryptology --
  CRYPTO 2018, Lecture Notes in Computer Science 10991, pp. 565–596, Springer, 2018.
-/

public section

namespace Cslib.Crypto.RLWE.MultiKey

open Cslib Cslib.Crypto.RLWE

/-! ### 1. Multi-Key BFV Rescaled Tensor Multiplication -/

/-- `n`-party multi-key BFV rescaled tensor multiplication: lifts both ciphertexts via
`centerLiftPoly` (mapping into `(-q / 2, q / 2]` for `q > 0`), forms the integer tensor product
`c0 = b₁ b₂`, `c1 i = -(a₁ i b₂ + a₂ i b₁)`, `c2 i j = a₁ i a₂ j` inline over `Negacyclic ℤ d`
(rather than calling `Cslib.Crypto.RLWE.MultiKey.tensorMul`, which operates over `ZMod q`), rounds
each coefficient scaled by `t / q` via `roundScalePoly t q`, and reduces modulo `q`. -/
@[expose] def mkBFVTensorMul (t : ℕ) {n d q : ℕ}
    (ct₁ ct₂ : MKCiphertext n d q) : MKQuadCiphertext n d q :=
  let a₁ := fun i => centerLiftPoly (ct₁.masks i)
  let b₁ := centerLiftPoly ct₁.body
  let a₂ := fun i => centerLiftPoly (ct₂.masks i)
  let b₂ := centerLiftPoly ct₂.body
  { c0 := castPoly (roundScalePoly t q (b₁ * b₂))
    c1 := fun i => castPoly (roundScalePoly t q (-(a₁ i * b₂ + a₂ i * b₁)))
    c2 := fun i j => castPoly (roundScalePoly t q (a₁ i * a₂ j)) }

/-- Computable worst-case `ℓ_∞` noise bound for `mkBFVTensorMul`, with carry bound
`B_K = (n * d * B_s + 3) / 2` and quadratic rounding term `(1 + n * d * B_s) ^ 2 / 2`. -/
@[expose] def mkBFVTensorNoiseBound (n d t q B_s B₁ B₂ : ℕ) : ℕ :=
  let B_K := (n * d * B_s + 3) / 2
  d * (t * B_K + (t - 1)) * (B₁ + B₂) + (t * d * B₁ * B₂) / q + 1 +
    2 * (q % t) * d * (t - 1) * (1 + B_K) + (1 + n * d * B_s) ^ 2 / 2

private theorem two_mul_abs_sum_mul_le {ι : Type*} [Fintype ι] {d q B : ℕ}
    {δ p : ι → Negacyclic ℤ d} (hδ : ∀ i r, 2 * |(δ i).coeffs r| ≤ q)
    (hp : ∀ i r, |(p i).coeffs r| ≤ B) (r : Fin d) :
    2 * |(∑ i, δ i * p i).coeffs r| ≤ (q : ℤ) * (Fintype.card ι * d * B) := by
  have h := Negacyclic.abs_sum_coeffs_le Finset.univ (fun i => (2 : ℤ) • (δ i * p i)) r
    (fun i _ => by
      simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (by decide : (0 : ℤ) < 2)] using BFV.two_mul_abs_mul_le (hδ i) (hp i) r)
  rw [← Finset.smul_sum, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
    abs_of_pos (by decide : (0 : ℤ) < 2), Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h.trans_eq (by ring)

private theorem mkPhaseCarry_exists_and_bound {n d t q B_s B_v : ℕ} [NeZero t]
    (s : Fin n → Negacyclic ℤ d) (hs : ∀ i r, |(s i).coeffs r| ≤ B_s)
    (ct : MKCiphertext n d q) (m : Negacyclic (ZMod t) d) (v : Negacyclic ℤ d)
    (hph : ct.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + v))
    (hv : ∀ r, |v.coeffs r| ≤ B_v) (hB : 2 * B_v < q) :
    ∃ K : Negacyclic ℤ d,
      centerLiftPoly ct.body - ∑ i, centerLiftPoly (ct.masks i) * s i =
        (BFV.delta q t : ℤ) • BFV.plainLift m + v + (q : ℤ) • K ∧
      ∀ r, |K.coeffs r| ≤ ((n * d * B_s + 3) / 2 : ℕ) := by
  have : NeZero q := ⟨by omega⟩
  exact BFV.phaseCarry_exists_and_bound_of_maskSecret ct.body _
    (fun r => (two_mul_abs_sum_mul_le (fun i => two_mul_abs_centerLiftPoly_le (ct.masks i)) hs
      r).trans_eq (by
      simp only [Fintype.card_fin, Nat.cast_mul])) m v
    (by simpa only [MKCiphertext.phase, map_sub, map_sum, map_mul, castPoly_centerLiftPoly]
      using hph) hv hB

private theorem mkRoundError_quad_bound {n d q B_s : ℕ} (s : Fin n → Negacyclic ℤ d)
    (hs : ∀ i r, |(s i).coeffs r| ≤ B_s) (δ₀ : Negacyclic ℤ d)
    (δ₁ : Fin n → Negacyclic ℤ d) (δ₂ : Fin n → Fin n → Negacyclic ℤ d)
    (h₀ : ∀ r, 2 * |δ₀.coeffs r| ≤ q) (h₁ : ∀ i r, 2 * |(δ₁ i).coeffs r| ≤ q)
    (h₂ : ∀ i j r, 2 * |(δ₂ i j).coeffs r| ≤ q) (r : Fin d) :
    2 * |(δ₀ + ∑ i, δ₁ i * s i + ∑ i, ∑ j, δ₂ i j * (s i * s j)).coeffs r| ≤
      (q : ℤ) * ((1 + n * d * B_s) ^ 2 : ℕ) := by
  have hb2 := two_mul_abs_sum_mul_le (ι := Fin n × Fin n) (B := d * B_s ^ 2)
    (δ := fun p => δ₂ p.1 p.2) (p := fun p => s p.1 * s p.2) (fun p => h₂ p.1 p.2)
    (fun p l => by simpa only [Negacyclic.coeffs_mul, sq, Nat.cast_mul, mul_assoc] using
      abs_negacyclicMul_le (hs p.1) (hs p.2) l) r
  rw [Fintype.sum_prod_type] at hb2
  have hb1 := two_mul_abs_sum_mul_le h₁ hs r
  simp only [Negacyclic.coeffs_add, Pi.add_apply, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow] at hb1 hb2 ⊢
  rw [show (n : ℤ) * n * d * (d * B_s ^ 2) = (n * d * B_s) ^ 2 by ring] at hb2
  push_cast
  rw [add_sq, mul_add, mul_add, one_pow, mul_one, mul_one, mul_left_comm (q : ℤ)]
  linarith [h₀ r, show (0 : ℤ) ≤ (q : ℤ) * (n * d * B_s) by positivity,
    (abs_add_le (δ₀.coeffs r + (∑ i, δ₁ i * s i).coeffs r)
      ((∑ i, ∑ j, δ₂ i j * (s i * s j)).coeffs r)).trans (add_le_add (abs_add_le _ _) le_rfl)]

/-- Phase identity and `ℓ_∞` noise bound for `mkBFVTensorMul`. -/
theorem mkBFVTensorMul_phase_and_noise_le {n d t q B_s B₁ B₂ : ℕ} [NeZero t]
    (s : Fin n → Negacyclic ℤ d) (hs : ∀ i r, |(s i).coeffs r| ≤ B_s)
    (ct₁ ct₂ : MKCiphertext n d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₂ + v₂))
    (hv₁ : ∀ r, |v₁.coeffs r| ≤ B₁) (hv₂ : ∀ r, |v₂.coeffs r| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    ∃ v_out : Negacyclic ℤ d,
      (mkBFVTensorMul t ct₁ ct₂).phase (fun i => castPoly (s i)) =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ * m₂) + v_out) ∧
      ∀ r, |v_out.coeffs r| ≤ mkBFVTensorNoiseBound n d t q B_s B₁ B₂ := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨K₁, hK₁_eq, hK₁_bd⟩ := mkPhaseCarry_exists_and_bound s hs ct₁ m₁ v₁ hph₁ hv₁ hB₁
  obtain ⟨K₂, hK₂_eq, hK₂_bd⟩ := mkPhaseCarry_exists_and_bound s hs ct₂ m₂ v₂ hph₂ hv₂ hB₂
  let a₁ := fun i => centerLiftPoly (ct₁.masks i)
  let a₂ := fun i => centerLiftPoly (ct₂.masks i)
  let b₁ := centerLiftPoly ct₁.body
  let b₂ := centerLiftPoly ct₂.body
  let cPhase := roundScalePoly t q (b₁ * b₂) +
    ∑ i, roundScalePoly t q (-(a₁ i * b₂ + a₂ i * b₁)) * s i +
    ∑ i, ∑ j, roundScalePoly t q (a₁ i * a₂ j) * (s i * s j)
  have htensor : b₁ * b₂ + ∑ i, -(a₁ i * b₂ + a₂ i * b₁) * s i +
      ∑ i, ∑ j, a₁ i * a₂ j * (s i * s j) = (b₁ - ∑ i, a₁ i * s i) * (b₂ - ∑ i, a₂ i * s i) := by
    simp only [sub_mul, mul_sub, Finset.sum_mul, Finset.mul_sum, neg_mul, add_mul,
      Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      show ∀ i, a₂ i * b₁ * s i = b₁ * (a₂ i * s i) from fun _ => by ring,
      show ∀ i, a₁ i * b₂ * s i = a₁ i * s i * b₂ from fun _ => by ring,
      show ∀ i j, a₁ i * a₂ j * (s i * s j) = a₁ i * s i * (a₂ j * s j) from fun _ _ => by ring]
    rw [Finset.sum_comm (f := fun x i => a₁ i * s i * (a₂ x * s x))]
    abel
  have hsr_err (p : Negacyclic ℤ d) (r : Fin d) :
      2 * |((q : ℤ) • roundScalePoly t q p - (t : ℤ) • p).coeffs r| ≤ (q : ℤ) :=
    two_mul_abs_roundScalePoly_error_le (NeZero.pos q) t p r
  have hrnd (r : Fin d) : 2 * |((q : ℤ) • cPhase -
      (t : ℤ) • ((b₁ - ∑ i, a₁ i * s i) * (b₂ - ∑ i, a₂ i * s i))).coeffs r| ≤
      (q : ℤ) * ((1 + n * d * B_s) ^ 2 : ℕ) := by
    rw [← htensor, show (q : ℤ) • cPhase - (t : ℤ) • (b₁ * b₂ + ∑ i, -(a₁ i * b₂ + a₂ i * b₁) * s i
        + ∑ i, ∑ j, a₁ i * a₂ j * (s i * s j)) =
        ((q : ℤ) • roundScalePoly t q (b₁ * b₂) - (t : ℤ) • (b₁ * b₂)) +
        ∑ i, ((q : ℤ) • roundScalePoly t q (-(a₁ i * b₂ + a₂ i * b₁)) -
          (t : ℤ) • -(a₁ i * b₂ + a₂ i * b₁)) * s i +
        ∑ i, ∑ j, ((q : ℤ) • roundScalePoly t q (a₁ i * a₂ j) - (t : ℤ) • (a₁ i * a₂ j)) *
          (s i * s j) by
      simp only [cPhase, smul_add, Finset.smul_sum, smul_mul_assoc, sub_mul, Finset.sum_sub_distrib]
      abel]
    exact mkRoundError_quad_bound s hs _ _ _ (hsr_err _) (fun _ => hsr_err _) (fun _ _ => hsr_err _)
      r
  obtain ⟨v_out, _, hint_eq, hbd⟩ := BFV.scaledProd_phase_and_noise_le (NeZero.pos q) m₁ m₂
    _ _ v₁ v₂ K₁ K₂ cPhase hK₁_eq hK₂_eq hv₁ hv₂ hK₁_bd hK₂_bd hrnd
  refine ⟨v_out, ?_, fun r => ?_⟩
  · simpa only [MKQuadCiphertext.phase, mkBFVTensorMul, cPhase, a₁, b₁, a₂, b₂, map_add,
      map_sum, map_mul, castPoly_smul_self, add_zero] using congrArg (castPoly (q := q)) hint_eq
  · have hdiv : ((t : ℚ) / (q : ℚ)) * ((d : ℚ) * (B₁ : ℚ) * (B₂ : ℚ)) ≤
        (((t * d * B₁ * B₂) / q : ℕ) : ℚ) + 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos q))]
      have := Nat.lt_div_mul_add (a := t * d * B₁ * B₂) (NeZero.pos q)
      exact_mod_cast (show t * (d * B₁ * B₂) ≤ ((t * d * B₁ * B₂) / q + 1) * q by nlinarith)
    have h2n : 2 * (v_out.coeffs r).natAbs ≤
        2 * (d * (t * ((n * d * B_s + 3) / 2) + (t - 1)) * (B₁ + B₂) + (t * d * B₁ * B₂) / q + 1 +
          2 * (q % t) * d * (t - 1) * (1 + (n * d * B_s + 3) / 2)) + (1 + n * d * B_s) ^ 2 := by
      have hbr := hbd r
      rw [BFV.scaledProdNoiseBound, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast] at hbr
      refine Nat.cast_le (α := ℚ).mp ?_
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_pow] at hbr ⊢
      linarith
    rw [← Int.natCast_natAbs]
    refine Int.ofNat_le.mpr ?_
    dsimp only [mkBFVTensorNoiseBound]
    omega

/-! ### 2. Multi-Key BFV Multiplication, Addition, and Decryption -/

/-- Full multi-key BFV multiplication: rescaled tensor product followed by `mkRelin`. -/
@[expose] def mkBFVMul {n d q ℓ : ℕ} (t b : ℕ) (a' : Fin ℓ → Negacyclic (ZMod q) d)
    (rks : Fin n → MKRelinKey d q ℓ) (ct₁ ct₂ : MKCiphertext n d q) : MKCiphertext n d q :=
  mkRelin b a' rks (mkBFVTensorMul t ct₁ ct₂)

/-- Worst-case `ℓ_∞` noise bound for `mkBFVMul`: tensor noise plus unscaled relinearization noise.
-/
@[expose] def mkBFVMulNoiseBound (n d t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ : ℕ) : ℕ :=
  mkBFVTensorNoiseBound n d t q B_s B₁ B₂ + mkRelinNoiseBound n d b ℓ B_s B_r B_b B_d B_f

/-- Phase identity and `ℓ_∞` noise bound for `mkBFVMul` under `q ≤ 2 ^ (ℓ * b)` and `η = 1`
multi-key relinearization keys. -/
theorem mkBFVMul_phase_and_noise_le {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ : ℕ}
    [NeZero t] (hq : q ≤ 2 ^ (ℓ * b))
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Fin n → Negacyclic ℤ d)
    (rks : Fin n → MKRelinKey d q ℓ) (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i l, |(s i).coeffs l| ≤ B_s) (hr : ∀ i l, |(r i).coeffs l| ≤ B_r)
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ B_b) (hed : ∀ i k l, |(ed i k).coeffs l| ≤ B_d)
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ B_f)
    (ct₁ ct₂ : MKCiphertext n d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₂ + v₂))
    (hv₁ : ∀ l, |v₁.coeffs l| ≤ B₁) (hv₂ : ∀ l, |v₂.coeffs l| ≤ B₂)
    (hB₁ : 2 * B₁ < q) (hB₂ : 2 * B₂ < q) :
    ∃ v_out : Negacyclic ℤ d,
      (mkBFVMul t b a' rks ct₁ ct₂).phase (fun i => castPoly (s i)) =
        castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ * m₂) + v_out) ∧
      ∀ l, |v_out.coeffs l| ≤ mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨v_t, hph_t, hbd_t⟩ := mkBFVTensorMul_phase_and_noise_le s hs ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂
    hv₁ hv₂ hB₁ hB₂
  obtain ⟨e_ks, hph_ks, hbd_ks⟩ := mkRelin_phase_and_noise_le hq a a' s r rks eb ed ef hrk hs hr
    heb hed hef (mkBFVTensorMul t ct₁ ct₂)
  refine ⟨v_t + e_ks, ?_, fun l => ?_⟩
  · rw [mkBFVMul, hph_ks, hph_t, Nat.cast_one, one_smul, ← map_add, add_assoc]
  · simpa only [Negacyclic.coeffs_add, Pi.add_apply, mkBFVMulNoiseBound, Nat.cast_add] using
      (abs_add_le (v_t.coeffs l) (e_ks.coeffs l)).trans (add_le_add (hbd_t l) (hbd_ks l))

/-- Multi-key BFV homomorphic addition phase identity and wrap-around noise bound
`B₁ + B₂ + q % t`, stated directly on `ct₁.add ct₂` by delegating to `BFV.phase_add_noise_le`. -/
theorem mkBFVAdd_phase_and_noise_le {n d t q B₁ B₂ : ℕ} [NeZero t]
    (s : Fin n → Negacyclic (ZMod q) d) (ct₁ ct₂ : MKCiphertext n d q)
    (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁ + v₁))
    (hph₂ : ct₂.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₂ + v₂))
    (hv₁ : ∀ l, |v₁.coeffs l| ≤ B₁) (hv₂ : ∀ l, |v₂.coeffs l| ≤ B₂) :
    let v_add := v₁ + v₂ - ((q % t : ℕ) : ℤ) • BFV.addWrap m₁ m₂
    (ct₁.add ct₂).phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift (m₁ + m₂) + v_add) ∧
      ∀ l, |v_add.coeffs l| ≤ (B₁ + B₂ + q % t : ℕ) := by
  have h := BFV.phase_add_noise_le (0 : Negacyclic (ZMod q) d)
    ⟨0, ct₁.phase s⟩ ⟨0, ct₂.phase s⟩ m₁ m₂ v₁ v₂
    (by simpa only [Ciphertext.phase, mul_zero, sub_zero] using hph₁)
    (by simpa only [Ciphertext.phase, mul_zero, sub_zero] using hph₂) hv₁ hv₂
  have h1 := h.1
  rw [Ciphertext.phase_add] at h1
  exact ⟨by simpa only [MKCiphertext.phase_add, Ciphertext.phase, mul_zero, sub_zero] using h1, h.2⟩

/-- End-to-end 1-round smudged decryption of `mkBFVMul` via `mkPartial 1` and `bfvDecrypt`:
recovers `m₁ * m₂` whenever `2 * (t * (mkBFVMulNoiseBound + n * B_sm) + (q % t) * (t - 1)) < q`.
-/
theorem mkBFVDecrypt_mul {n d t q ℓ b B_s B_r B_b B_d B_f B₁ B₂ B_sm : ℕ}
    [NeZero t] (hq : q ≤ 2 ^ (ℓ * b))
    (a a' : Fin ℓ → Negacyclic (ZMod q) d) (s r : Fin n → Negacyclic ℤ d)
    (rks : Fin n → MKRelinKey d q ℓ) (eb ed ef : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hrk : ∀ i, IsMKRelinKey 1 b a a' (castPoly (s i)) (castPoly (r i)) (rks i)
      (eb i) (ed i) (ef i))
    (hs : ∀ i l, |(s i).coeffs l| ≤ B_s) (hr : ∀ i l, |(r i).coeffs l| ≤ B_r)
    (heb : ∀ i k l, |(eb i k).coeffs l| ≤ B_b) (hed : ∀ i k l, |(ed i k).coeffs l| ≤ B_d)
    (hef : ∀ i k l, |(ef i k).coeffs l| ≤ B_f)
    (ct₁ ct₂ : MKCiphertext n d q) (m₁ m₂ : Negacyclic (ZMod t) d) (v₁ v₂ : Negacyclic ℤ d)
    (hph₁ : ct₁.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁ + v₁))
    (hph₂ : ct₂.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₂ + v₂))
    (hv₁ : ∀ l, |v₁.coeffs l| ≤ B₁) (hv₂ : ∀ l, |v₂.coeffs l| ≤ B₂)
    (e_sm : Fin n → Negacyclic ℤ d) (hsm : ∀ i l, |(e_sm i).coeffs l| ≤ B_sm)
    (hbudget : 2 * (t * (mkBFVMulNoiseBound n d t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ + n * B_sm) +
      (q % t) * (t - 1)) < q) :
    let ct := mkBFVMul t b a' rks ct₁ ct₂
    bfvDecrypt t ct (fun i => mkPartial 1 ct i (castPoly (s i)) (e_sm i)) = m₁ * m₂ := by
  cases d with
  | zero =>
    ext r
    exact r.elim0
  | succ d =>
    have ht : 1 ≤ t := NeZero.pos t
    have hK : 1 ≤ (n * (d + 1) * B_s + 3) / 2 := by omega
    have hfac : 1 ≤ (d + 1) * (t * ((n * (d + 1) * B_s + 3) / 2) + (t - 1)) :=
      Nat.mul_pos (Nat.succ_pos d) (Nat.add_pos_left (Nat.mul_pos ht hK) _)
    have hsum_le : B₁ + B₂ ≤
        mkBFVMulNoiseBound n (d + 1) t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ := by
      have hmul : B₁ + B₂ ≤
          (d + 1) * (t * ((n * (d + 1) * B_s + 3) / 2) + (t - 1)) * (B₁ + B₂) := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (B₁ + B₂) hfac
      refine hmul.trans ?_
      simp only [mkBFVMulNoiseBound, mkBFVTensorNoiseBound, add_assoc]
      exact Nat.le_add_right _ _
    have hmul_le : mkBFVMulNoiseBound n (d + 1) t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ ≤
        t * (mkBFVMulNoiseBound n (d + 1) t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ + n * B_sm) +
          (q % t) * (t - 1) := by
      calc mkBFVMulNoiseBound n (d + 1) t q b ℓ B_s B_r B_b B_d B_f B₁ B₂
          ≤ mkBFVMulNoiseBound n (d + 1) t q b ℓ B_s B_r B_b B_d B_f B₁ B₂ + n * B_sm :=
            Nat.le_add_right _ _
        _ = 1 * _ := (Nat.one_mul _).symm
        _ ≤ t * _ := Nat.mul_le_mul_right _ ht
        _ ≤ _ := Nat.le_add_right _ _
    have h2 : 2 * (B₁ + B₂) < q :=
      lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hsum_le.trans hmul_le)) hbudget
    have hB₁ : 2 * B₁ < q := by omega
    have hB₂ : 2 * B₂ < q := by omega
    obtain ⟨v_out, hph_out, hbd_out⟩ := mkBFVMul_phase_and_noise_le hq a a' s r rks eb ed ef hrk
      hs hr heb hed hef ct₁ ct₂ m₁ m₂ v₁ v₂ hph₁ hph₂ hv₁ hv₂ hB₁ hB₂
    exact bfvDecrypt_correct (fun i => castPoly (s i)) _ (m₁ * m₂) v_out e_sm hph_out hbd_out hsm
      hbudget

/-! ### 3. Boundary and Joint-Satisfiability Witnesses -/

-- Witness 1: non-collapsed joint-satisfiability instantiation at `n = 2, d = 2, t = 3, b = 4`,
-- `ℓ = 4, q = 65536 = 2 ^ 16` (`q % t = 1`), `B_s = B_r = B_b = B_d = B_f = B₁ = B₂ = B_sm = 1`,
-- distinct nonzero ternary secrets `s 0 ≠ s 1`, and nonzero plaintexts `m₁ = 1 + 2X`,
-- `m₂ = 2 + X` (`m₁ * m₂ = 2X ≠ 0`), instantiating `mkBFVDecrypt_mul`.
private example :
    let q := 65536
    let t := 3
    let b := 4
    let ℓ := 4
    let s : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![1, -1], Negacyclic.ofCoeffs ![1, 0]]
    let r : Fin 2 → Negacyclic ℤ 2 := ![Negacyclic.ofCoeffs ![-1, 1], Negacyclic.ofCoeffs ![0, 1]]
    let e : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let a : Fin ℓ → Negacyclic (ZMod q) 2 := fun k => Negacyclic.ofCoeffs ![(k.val + 1 : ℕ), 2]
    let a' : Fin ℓ → Negacyclic (ZMod q) 2 := fun k => Negacyclic.ofCoeffs ![3, (k.val + 1 : ℕ)]
    let rks : Fin 2 → MKRelinKey 2 q ℓ := fun i =>
      { bVec := fun k => a k * castPoly (s i) + castPoly ((1 : ℤ) • e)
        dVec := fun k => a k * castPoly (r i) + (2 ^ (k.val * b) : ZMod q) • castPoly (s i) +
          castPoly ((1 : ℤ) • e)
        fVec := fun k => a' k * castPoly (s i) + (2 ^ (k.val * b) : ZMod q) • castPoly (r i) +
          castPoly ((1 : ℤ) • e) }
    let m₁ : Negacyclic (ZMod t) 2 := Negacyclic.ofCoeffs ![1, 2]
    let m₂ : Negacyclic (ZMod t) 2 := Negacyclic.ofCoeffs ![2, 1]
    let ct₁ : MKCiphertext 2 2 q :=
      MKCiphertext.ofSingle 0 (BFV.encrypt t (castPoly (s 0)) (a 0) e m₁)
    let ct₂ : MKCiphertext 2 2 q :=
      MKCiphertext.ofSingle 1 (BFV.encrypt t (castPoly (s 1)) (a 1) e m₂)
    let prod := mkBFVMul t b a' rks ct₁ ct₂
    s 0 ≠ s 1 ∧ m₁ * m₂ ≠ 0 ∧
      bfvDecrypt t prod (fun i => mkPartial 1 prod i (castPoly (s i)) e) = m₁ * m₂ := by
  intro q t b ℓ s r e a a' rks m₁ m₂ ct₁ ct₂ prod
  have hs : ∀ i l, |(s i).coeffs l| ≤ (1 : ℕ) :=
    fun i l => by fin_cases i <;> fin_cases l <;> decide
  have hr : ∀ i l, |(r i).coeffs l| ≤ (1 : ℕ) :=
    fun i l => by fin_cases i <;> fin_cases l <;> decide
  have he : ∀ l, |e.coeffs l| ≤ (1 : ℕ) := fun l => by fin_cases l <;> decide
  have hph₁ : ct₁.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₁ + e) := by
    simp only [ct₁, MKCiphertext.phase_ofSingle, BFV.phase_encrypt]
  have hph₂ : ct₂.phase (fun i => castPoly (s i)) =
      castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m₂ + e) := by
    simp only [ct₂, MKCiphertext.phase_ofSingle, BFV.phase_encrypt]
  exact ⟨by decide, by decide +kernel, mkBFVDecrypt_mul (by decide) a a' s r rks
    (fun _ _ => e) (fun _ _ => e) (fun _ _ => e)
    (fun _ => ⟨fun _ => by
        simp only [rks, Ciphertext.phase, Nat.cast_one, smul_zero, zero_add]
        ring,
      fun _ => by simp only [rks, Ciphertext.phase, Nat.cast_one]; ring,
      fun _ => by simp only [rks, Ciphertext.phase, Nat.cast_one]; ring⟩)
    hs hr (fun _ _ => he) (fun _ _ => he) (fun _ _ => he) ct₁ ct₂ m₁ m₂ e e hph₁ hph₂ he he
    (fun _ => e) (fun _ => he) (by decide)⟩

-- Witness 2: concrete `mkBFVMulNoiseBound` evaluation at `d = 2, q = 65536`, plus smaller modulus
-- `q_bad = 100` violating the `d = 1` `mkBFVDecrypt_mul` budget and breaking `bfvDecrypt 3` on a
-- multi-key ciphertext of `![1]` with additive error `![20]`.
private example :
    let q_bad := 100
    let s : Fin 2 → Negacyclic (ZMod q_bad) 1 :=
      ![Negacyclic.ofCoeffs ![1], Negacyclic.ofCoeffs ![2]]
    let ct : MKCiphertext 2 1 q_bad :=
      MKCiphertext.ofSingle 0
        (BFV.encrypt 3 (s 0) (Negacyclic.ofCoeffs ![7]) (Negacyclic.ofCoeffs ![20])
          (Negacyclic.ofCoeffs ![1]))
    mkBFVMulNoiseBound 2 2 3 65536 4 4 1 1 1 1 1 1 1 = 2489 ∧
      ¬ (2 * (3 * (mkBFVMulNoiseBound 2 1 3 q_bad 4 4 1 1 1 1 1 1 1 + 2 * 1) +
        (q_bad % 3) * (3 - 1)) < q_bad) ∧
      bfvDecrypt 3 ct (fun i => mkPartial 1 ct i (s i) 0) ≠ Negacyclic.ofCoeffs ![1] := by
  decide +kernel

end Cslib.Crypto.RLWE.MultiKey
