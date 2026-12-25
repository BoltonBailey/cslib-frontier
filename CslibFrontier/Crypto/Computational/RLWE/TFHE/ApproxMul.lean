/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.CKKS.Embedding
public import CslibFrontier.Crypto.Computational.RLWE.CenterLift
public import CslibFrontier.Crypto.Computational.RLWE.TFHE
public import CslibFrontier.Init

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Approximate Negacyclic Multiplication Rounding-Error Bounds for TFHE

Models rounded approximate negacyclic polynomial multiplication over `Negacyclic ℤ d` (such as
floating-point or fixed-point negacyclic FFT followed by rounding to `ℤ`) and propagates the
worst-case coefficientwise rounding error `B_err` through TFHE key-switching, RGSW external
product, CMux, `n`-step blind rotation, and programmable bootstrapping (background:
[ChillottiGamaGeorgievaIzabachene2016], [GentrySahaiWaters2013]):

1. **Approximate multiplication contract and real/spectral bridges (`IsApproxNegacyclicMul`,
   `isApproxNegacyclicMul_of_real_round`, `abs_round_ifft_perturbation_le`):** bounds
   `‖mul x y - x * y‖_∞ ≤ B_err` on inputs with `‖x‖_∞ ≤ B_x` and `‖y‖_∞ ≤ B_y`. Any real-valued
   evaluator within additive error `η` (`η + 1 / 2 < B_err + 1`) yields `IsApproxNegacyclicMul`
   after coefficientwise `round`; for `d = 2 ^ m` (`1 ≤ m`), any complex spectrum `g` within
   relative error `γ` of `CKKS.embedInt x * CKKS.embedInt y` inverts via
   `(CKKS.canonicalEmbedRealEquiv hm).symm` and rounds to within `γ * d ^ 2 * B_x * B_y + 1 / 2`
   (reusing `CKKS.norm_embedInt_le` and `CKKS.abs_coeffs_le_of_canonicalEmbed`).
2. **Approximate key-switching, RGSW external product, and CMux (`approxKeySwitch`,
   `approxRgswExtProd`, `approxRgswCMux`, `phase_approxKeySwitch_sub`, `phase_approxRgswExtProd`,
   `phase_approxRgswCMux_bool`):** center-lifts key entries via `centerLiftPoly` (bound `q / 2`)
   against base-`2 ^ b` gadget digits (bound `2 ^ b - 1`), incurring rounding overhead
   `ℓ * (1 + d * B_S) * B_err` per key-switch and `2 * ℓ * (1 + d * B_S) * B_err` per RGSW external
   product and CMux.
3. **Approximate blind rotation and PBS (`approxBlindRotate`, `approxPBS`, `approxPBSNoiseBound`,
   `phase_approxBlindRotate`, `approxPBS_correct`, `approxPBS_decode_correct`):** adds
   `n * (2 * ℓ * (1 + d * B_S) * B_err)` to `pbsNoiseBound`, handles torus approximation modulo
   `2 * d` (`∃ k_wrap : ℤ, ...`), proves `ZMod.modulusSwitch p` recovery, and coincides with exact
   `pbs` when `mul = (· * ·)` (`approxPBS_mul_eq_pbs`).

## Scope

All seven core definitions are `@[expose]` and `100%` computable (`0` `noncomputable` definitions);
only the `ℝ`/`ℂ` bridge theorems reference `round`, `CKKS.embedInt`, and
`CKKS.canonicalEmbedRealEquiv`. `approxPBS` shares `let ct' := lweModSwitch (2 * d) ct` once, and
`approxBlindRotate` is total at `d = 0` (`approxPBS` requires `[NeZero d]`). Under direct
call-by-value evaluation, separate `.mask`/`.body` sums in `approxKeySwitch` and `let` bindings
may recompute `u` or `centerLiftPoly` terms unless memoized; no runtime operation-count claims are
made.

Formalizing a concrete IEEE-754 radix-2 Cooley–Tukey butterfly loop and subnormal/overflow machine
semantics (producing a specific `γ` for a fixed implementation), probabilistic/sub-Gaussian noise
bounds, and computational/circular security are out of scope; `isApproxNegacyclicMul_of_real_round`
and `abs_round_ifft_perturbation_le` accept any externally verified `η` or `γ`. Contrast with
`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean` (exact `ZMod q` multiplication, `B_err = 0`)
and `CslibFrontier/Crypto/Computational/RLWE/RGSW.lean` (exact `rgswExternalProduct`).
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.TFHE.IsApproxNegacyclicMul`: worst-case `ℓ_∞` rounding-error contract for an
  approximate integer negacyclic multiplier on bounded inputs.
* `Cslib.Crypto.RLWE.TFHE.approxKeySwitch`: RLWE key-switching via `centerLiftPoly` and a supplied
  approximate multiplier `mul`.
* `Cslib.Crypto.RLWE.TFHE.approxRgswExtProd`: RGSW external product built from two
  `approxKeySwitch` calls, matching `rgswExternalProduct`.
* `Cslib.Crypto.RLWE.TFHE.approxRgswCMux`: homomorphic CMux gate using `approxRgswExtProd`.
* `Cslib.Crypto.RLWE.TFHE.approxBlindRotate`: `n`-step `approxRgswCMux` blind rotation.
* `Cslib.Crypto.RLWE.TFHE.approxPBS`: programmable bootstrapping using `approxBlindRotate`
  (interface lemma: `Cslib.Crypto.RLWE.TFHE.approxPBS_mul_eq_pbs` at `mul = (· * ·)`).
* `Cslib.Crypto.RLWE.TFHE.approxPBSNoiseBound`: `pbsNoiseBound` plus the additive FFT rounding
  overhead `n * (2 * ℓ * (1 + d * B_S) * B_err)`.

## Main results

* `Cslib.Crypto.RLWE.TFHE.isApproxNegacyclicMul_of_real_round`: turns a real-valued `η`-accurate
  multiplier into `IsApproxNegacyclicMul` via coefficientwise `round` when
  `η + 1 / 2 < B_err + 1`.
* `Cslib.Crypto.RLWE.TFHE.abs_round_ifft_perturbation_le`: for `d = 2 ^ m` (`1 ≤ m`), bounds
  rounded inverse canonical-embedding error by `γ * d ^ 2 * B_x * B_y + 1 / 2` under relative
  spectral perturbation `γ`.
* `Cslib.Crypto.RLWE.TFHE.phase_approxKeySwitch_sub`: `approxKeySwitch` differs from `keySwitch` in
  phase by additive integer error at most `ℓ * (1 + d * B_S) * B_err`.
* `Cslib.Crypto.RLWE.TFHE.phase_approxRgswExtProd`: `approxRgswExtProd` differs from
  `rgswExternalProduct` in phase by additive integer error at most `2 * ℓ * (1 + d * B_S) * B_err`.
* `Cslib.Crypto.RLWE.TFHE.phase_approxRgswCMux_bool`: Boolean CMux phase and noise bound
  `2 * ℓ * d * (2 ^ b - 1) * B_rgsw + 2 * ℓ * (1 + d * B_S) * B_err`.
* `Cslib.Crypto.RLWE.TFHE.phase_approxBlindRotate`: `n`-step approximate blind-rotation phase and
  purely additive noise bound (including `d = 0`).
* `Cslib.Crypto.RLWE.TFHE.approxPBS_correct`: end-to-end `approxPBS` phase and
  `approxPBSNoiseBound` correctness with modulo-`2 * d` wrap tolerance `∃ k_wrap : ℤ, ...`.
* `Cslib.Crypto.RLWE.TFHE.approxPBS_decode_correct`: `ZMod.modulusSwitch p` recovery of `outMsg`
  from `approxPBS` under the `approxPBSNoiseBound` budget (deriving `NeZero q` from the budget).

## References

Background references only.

* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], Advances in
  Cryptology -- ASIACRYPT 2016, Lecture Notes in Computer Science, vol. 10031, pp. 3--33, Springer,
  2016.
* [C. Gentry, A. Sahai, and B. Waters, *Homomorphic Encryption from Learning with Errors:
  Conceptually-Simpler, Asymptotically-Faster, Attribute-Based*][GentrySahaiWaters2013], Advances
  in Cryptology -- CRYPTO 2013, Lecture Notes in Computer Science, vol. 8042, pp. 75--92, Springer,
  2013.
-/

public section

namespace Cslib.Crypto.RLWE.TFHE

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE
open scoped BigOperators _root_.Matrix

/-! ### 1. Approximate Multiplication Contract and Real/Spectral Rounding Bridges -/

/-- Worst-case `ℓ_∞` rounding-error contract: `mul` agrees with exact multiplication in
`Negacyclic ℤ d` within `B_err` on every coefficient whenever `‖x‖_∞ ≤ B_x` and `‖y‖_∞ ≤ B_y`. -/
@[expose] def IsApproxNegacyclicMul (d B_x B_y B_err : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d) : Prop :=
  ∀ x y : Negacyclic ℤ d,
    (∀ i, |x.coeffs i| ≤ (B_x : ℤ)) →
    (∀ i, |y.coeffs i| ≤ (B_y : ℤ)) →
    ∀ i, |(mul x y - x * y).coeffs i| ≤ (B_err : ℤ)

/-- Real-arithmetic rounding bridge: rounding each coefficient of a real-valued evaluator
`approxReal` that is within additive error `η` of `x * y` yields `IsApproxNegacyclicMul` with
integer error bound `B_err` whenever `η + 1 / 2 < B_err + 1`. -/
theorem isApproxNegacyclicMul_of_real_round {d B_x B_y B_err : ℕ}
    (approxReal : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℝ d) {η : ℝ}
    (happrox : ∀ x y : Negacyclic ℤ d,
      (∀ i, |x.coeffs i| ≤ (B_x : ℤ)) → (∀ i, |y.coeffs i| ≤ (B_y : ℤ)) →
      ∀ i, |(approxReal x y).coeffs i - ((x * y).coeffs i : ℝ)| ≤ η)
    (hη : η + 1 / 2 < (B_err : ℝ) + 1) :
    IsApproxNegacyclicMul d B_x B_y B_err
      (fun x y => Negacyclic.ofCoeffs fun i => round ((approxReal x y).coeffs i)) := by
  intro x y hx hy i
  have hr : |(round ((approxReal x y).coeffs i) : ℝ) - ((x * y).coeffs i : ℝ)| <
      (B_err : ℝ) + 1 := by
    have h1 := abs_sub_round ((approxReal x y).coeffs i)
    have h2 := happrox x y hx hy i
    rw [abs_sub_comm] at h1
    linarith [abs_sub_le (round ((approxReal x y).coeffs i) : ℝ) ((approxReal x y).coeffs i)
      ((x * y).coeffs i : ℝ)]
  have hlt : |round ((approxReal x y).coeffs i) - (x * y).coeffs i| < (B_err : ℤ) + 1 := by
    exact_mod_cast hr
  simpa only [Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_ofCoeffs] using
    Int.lt_add_one_iff.mp hlt

/-- Spectral-perturbation rounding bound: for power-of-two degree `d = 2 ^ m` (`1 ≤ m`), if a
complex spectrum `g` satisfies the relative-error bound
`‖g j - σ(x)_j * σ(y)_j‖ ≤ γ * ‖σ(x)_j‖ * ‖σ(y)_j‖` for all `j`, then inverting via
`CKKS.canonicalEmbedRealEquiv` and rounding each coefficient to `ℤ` incurs error at most
`γ * d ^ 2 * B_x * B_y + 1 / 2`. -/
theorem abs_round_ifft_perturbation_le {m B_x B_y : ℕ} (hm : 1 ≤ m)
    {γ : ℝ} (hγ : 0 ≤ γ) (x y : Negacyclic ℤ (2 ^ m))
    (hx : ∀ i, |x.coeffs i| ≤ (B_x : ℤ)) (hy : ∀ i, |y.coeffs i| ≤ (B_y : ℤ))
    (g : Fin (2 ^ m / 2) → ℂ)
    (hg : ∀ j, ‖g j - CKKS.embedInt (pow_ne_zero m two_ne_zero) x j *
        CKKS.embedInt (pow_ne_zero m two_ne_zero) y j‖ ≤
      γ * ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) x j‖ *
        ‖CKKS.embedInt (pow_ne_zero m two_ne_zero) y j‖)
    (i : Fin (2 ^ m)) :
    |(round (((CKKS.canonicalEmbedRealEquiv hm).symm g).coeffs i) : ℝ) -
        ((x * y).coeffs i : ℝ)| ≤
      γ * ((2 ^ m : ℕ) : ℝ) ^ 2 * (B_x : ℝ) * (B_y : ℝ) + 1 / 2 := by
  have hd := pow_ne_zero m two_ne_zero
  let diff : Negacyclic ℝ (2 ^ m) :=
    (CKKS.canonicalEmbedRealEquiv hm).symm g - mapPoly (Int.castRingHom ℝ) (x * y)
  have hspec : ∀ j : Fin (2 ^ m / 2),
      ‖CKKS.canonicalEmbedReal (2 ^ m) hd diff j‖ ≤
        γ * ((2 ^ m : ℕ) : ℝ) ^ 2 * (B_x : ℝ) * (B_y : ℝ) := by
    intro j
    have heq : CKKS.canonicalEmbedReal (2 ^ m) hd diff j =
        g j - CKKS.embedInt hd x j * CKKS.embedInt hd y j := by
      have h1 := congrFun ((CKKS.canonicalEmbedRealEquiv hm).apply_symm_apply g) j
      have h2 := congrFun (CKKS.embedInt_eq_canonicalEmbedReal hd (x * y)) j
      simp only [diff, map_sub, Pi.sub_apply, CKKS.canonicalEmbedRealEquiv_apply] at h1 ⊢
      rw [CKKS.canonicalEmbedReal_apply, h1, ← h2, map_mul, Pi.mul_apply]
    have hnx := CKKS.norm_embedInt_le hd x (B := (B_x : ℝ)) (fun k => by exact_mod_cast hx k) j
    have hny := CKKS.norm_embedInt_le hd y (B := (B_y : ℝ)) (fun k => by exact_mod_cast hy k) j
    have hprod : ‖CKKS.embedInt hd x j‖ * ‖CKKS.embedInt hd y j‖ ≤
        (((2 ^ m : ℕ) : ℝ) * B_x) * (((2 ^ m : ℕ) : ℝ) * B_y) :=
      mul_le_mul hnx hny (norm_nonneg _) (by positivity)
    rw [heq]
    calc _ ≤ γ * (‖CKKS.embedInt hd x j‖ * ‖CKKS.embedInt hd y j‖) := by
            simpa only [mul_assoc] using hg j
      _ ≤ γ * ((((2 ^ m : ℕ) : ℝ) * B_x) * (((2 ^ m : ℕ) : ℝ) * B_y)) :=
            mul_le_mul_of_nonneg_left hprod hγ
      _ = _ := by ring
  have hcoeff : |((CKKS.canonicalEmbedRealEquiv hm).symm g).coeffs i - ((x * y).coeffs i : ℝ)| ≤
      γ * ((2 ^ m : ℕ) : ℝ) ^ 2 * (B_x : ℝ) * (B_y : ℝ) := by
    simpa only [diff, Negacyclic.coeffs_sub, Pi.sub_apply, coeffs_mapPoly,
      Int.coe_castRingHom] using CKKS.abs_coeffs_le_of_canonicalEmbed hm diff hspec i
  have hround := abs_sub_round (((CKKS.canonicalEmbedRealEquiv hm).symm g).coeffs i)
  rw [abs_sub_comm] at hround
  linarith [abs_sub_le (round (((CKKS.canonicalEmbedRealEquiv hm).symm g).coeffs i) : ℝ)
    (((CKKS.canonicalEmbedRealEquiv hm).symm g).coeffs i) ((x * y).coeffs i : ℝ)]

/-! ### 2. Approximate Key-Switching, RGSW External Product, and CMux -/

/-- Base-`2 ^ b` RLWE key-switching using `centerLiftPoly` on key entries and a supplied approximate
integer multiplier `mul`. Matches `RLWE.keySwitch` when `mul = (· * ·)`. -/
@[expose] def approxKeySwitch {d q : ℕ} (b ℓ : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) : Ciphertext d q :=
  let u := polyDecomp b ℓ ct.mask
  { mask := -∑ j : Fin ℓ, castPoly (mul (u j) (centerLiftPoly (ksk.entries j).mask))
    body := ct.body - ∑ j : Fin ℓ, castPoly (mul (u j) (centerLiftPoly (ksk.entries j).body)) }

/-- Approximate RGSW external product built from two `approxKeySwitch` calls, matching
`RLWE.rgswExternalProduct` when `mul = (· * ·)`. -/
@[expose] def approxRgswExtProd {d q : ℕ} (b ℓ : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) : Ciphertext d q :=
  -approxKeySwitch b ℓ mul ⟨C.maskPart⟩ ⟨ct.mask, 0⟩ +
    -approxKeySwitch b ℓ mul ⟨C.bodyPart⟩ ⟨ct.body, 0⟩

/-- Approximate homomorphic CMux gate: `ct₀ + approxRgswExtProd b ℓ mul C (ct₁ - ct₀)`. -/
@[expose] def approxRgswCMux {d q : ℕ} (b ℓ : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (C : RGSWCiphertext d q ℓ) (ct₀ ct₁ : Ciphertext d q) : Ciphertext d q :=
  ct₀ + approxRgswExtProd b ℓ mul C (ct₁ - ct₀)

/-- `approxKeySwitch` differs in phase from exact `keySwitch` by an additive integer error of
magnitude at most `ℓ * (1 + d * B_S) * B_err`. -/
theorem phase_approxKeySwitch_sub {d q ℓ B_S B_err : ℕ} [NeZero q] (b : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b - 1) (q / 2) B_err mul)
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (ksk : KeySwitchKey d q ℓ) (ct : Ciphertext d q) :
    ∃ e_round : Negacyclic ℤ d,
      (approxKeySwitch b ℓ mul ksk ct).phase (castPoly S) =
        (keySwitch b ℓ ksk ct).phase (castPoly S) + castPoly e_round ∧
      ∀ i : Fin d, |e_round.coeffs i| ≤ (ℓ * (1 + d * B_S) * B_err : ℕ) := by
  let u := polyDecomp b ℓ ct.mask
  let em (j : Fin ℓ) :=
    mul (u j) (centerLiftPoly (ksk.entries j).mask) - u j * centerLiftPoly (ksk.entries j).mask
  let eb (j : Fin ℓ) :=
    mul (u j) (centerLiftPoly (ksk.entries j).body) - u j * centerLiftPoly (ksk.entries j).body
  refine ⟨∑ j : Fin ℓ, (em j * S - eb j), ?_, fun i => ?_⟩
  · have hterm (j : Fin ℓ) :
        castPoly (mul (u j) (centerLiftPoly (ksk.entries j).mask)) * castPoly S -
          castPoly (mul (u j) (centerLiftPoly (ksk.entries j).body)) =
        (castPoly (u j) * (ksk.entries j).mask * castPoly S -
          castPoly (u j) * (ksk.entries j).body) + castPoly (em j * S - eb j) := by
      simp only [em, eb, map_sub, map_mul, castPoly_centerLiftPoly]
      ring
    simp only [approxKeySwitch, keySwitch, keySwitchWith, Ciphertext.phase, neg_mul,
      Finset.sum_mul, map_sum, sub_neg_eq_add]
    have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin ℓ)) = Finset.univ)
      fun j _ => hterm j
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
    linear_combination hsum
  · have hterm_bd (j : Fin ℓ) : |(em j * S - eb j).coeffs i| ≤
        ((1 + d * B_S) * B_err : ℕ) := by
      have hem := hmul _ _ (abs_polyDecomp_le b ℓ ct.mask j)
        (abs_centerLiftPoly_le (ksk.entries j).mask)
      have heb := hmul _ _ (abs_polyDecomp_le b ℓ ct.mask j)
        (abs_centerLiftPoly_le (ksk.entries j).body) i
      have hmul_bd : |(em j * S).coeffs i| ≤ (d : ℤ) * B_err * B_S := by
        simpa only [Negacyclic.coeffs_mul] using abs_negacyclicMul_le hem hS i
      rw [Negacyclic.coeffs_sub, Pi.sub_apply]
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      linarith [abs_sub ((em j * S).coeffs i) ((eb j).coeffs i)]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, mul_assoc] using
      Negacyclic.abs_sum_coeffs_le Finset.univ (fun j : Fin ℓ => em j * S - eb j) i
        fun j _ => hterm_bd j

/-- `approxRgswExtProd` differs in phase from exact `rgswExternalProduct` by an additive integer
error of magnitude at most `2 * ℓ * (1 + d * B_S) * B_err`. -/
theorem phase_approxRgswExtProd {d q ℓ B_S B_err : ℕ} [NeZero q] (b : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b - 1) (q / 2) B_err mul)
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (C : RGSWCiphertext d q ℓ) (ct : Ciphertext d q) :
    ∃ e_round : Negacyclic ℤ d,
      (approxRgswExtProd b ℓ mul C ct).phase (castPoly S) =
        (rgswExternalProduct b ℓ C ct).phase (castPoly S) + castPoly e_round ∧
      ∀ i : Fin d, |e_round.coeffs i| ≤ (2 * ℓ * (1 + d * B_S) * B_err : ℕ) := by
  obtain ⟨e₁, hph₁, hbd₁⟩ :=
    phase_approxKeySwitch_sub b mul hmul S hS ⟨C.maskPart⟩ ⟨ct.mask, 0⟩
  obtain ⟨e₂, hph₂, hbd₂⟩ :=
    phase_approxKeySwitch_sub b mul hmul S hS ⟨C.bodyPart⟩ ⟨ct.body, 0⟩
  have hsplit : rgswExternalProduct b ℓ C ct =
      -keySwitch b ℓ ⟨C.maskPart⟩ ⟨ct.mask, 0⟩ + -keySwitch b ℓ ⟨C.bodyPart⟩ ⟨ct.body, 0⟩ := by
    ext <;> simp [rgswExternalProduct_eq, keySwitch, keySwitchWith]
  refine ⟨-(e₁ + e₂), ?_, fun i => ?_⟩
  · rw [approxRgswExtProd, hsplit, Ciphertext.phase_add, Ciphertext.phase_add,
      Ciphertext.phase_neg, Ciphertext.phase_neg, Ciphertext.phase_neg, Ciphertext.phase_neg,
      hph₁, hph₂, map_neg, map_add]
    ring
  · have h1 := hbd₁ i
    have h2 := hbd₂ i
    rw [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg, Negacyclic.coeffs_add, Pi.add_apply]
    simp only [Nat.cast_mul, Nat.cast_ofNat] at h1 h2 ⊢
    linarith [abs_add_le (e₁.coeffs i) (e₂.coeffs i)]

/-- Boolean `approxRgswCMux` phase and noise bound: selects `ct₁` (if `bit`) or `ct₀` (if `!bit`)
with additive integer noise at most
`2 * ℓ * d * (2 ^ b - 1) * B_rgsw + 2 * ℓ * (1 + d * B_S) * B_err`. -/
theorem phase_approxRgswCMux_bool {d q ℓ B_rgsw B_S B_err : ℕ} [NeZero q] (b : ℕ)
    (hq : q ≤ 2 ^ (ℓ * b))
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b - 1) (q / 2) B_err mul)
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (bit : Bool) (C : RGSWCiphertext d q ℓ) (e₀ e₁ : Fin ℓ → Negacyclic ℤ d)
    (hC : IsRGSW b (castPoly S) (if bit then 1 else 0) C e₀ e₁)
    (he₀ : ∀ j i, |(e₀ j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ j i, |(e₁ j).coeffs i| ≤ (B_rgsw : ℤ))
    (ct₀ ct₁ : Ciphertext d q) :
    ∃ e_tot : Negacyclic ℤ d,
      (approxRgswCMux b ℓ mul C ct₀ ct₁).phase (castPoly S) =
        (if bit then ct₁ else ct₀).phase (castPoly S) + castPoly e_tot ∧
      ∀ i : Fin d, |e_tot.coeffs i| ≤
        (2 * ℓ * d * (2 ^ b - 1) * B_rgsw + 2 * ℓ * (1 + d * B_S) * B_err : ℕ) := by
  have hcmux :=
    phase_rgswCMux_bool b ℓ B_rgsw hq (castPoly S) bit C e₀ e₁ hC he₀ he₁ ct₀ ct₁
  obtain ⟨e_round, hph_r, hbd_r⟩ := phase_approxRgswExtProd b mul hmul S hS C (ct₁ - ct₀)
  refine ⟨rgswExtNoise b ℓ (ct₁ - ct₀) e₀ e₁ + e_round, ?_, fun i => ?_⟩
  · have h1 := hcmux.1
    rw [rgswCMux_eq, Ciphertext.phase_add] at h1
    rw [approxRgswCMux, Ciphertext.phase_add, hph_r, map_add]
    linear_combination h1
  · rw [Negacyclic.coeffs_add, Pi.add_apply]
    simp only [Nat.cast_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ (hbd_r i))
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcmux.2 i

/-! ### 3. Approximate `n`-Step Blind Rotation and Programmable Bootstrapping -/

/-- Approximate `n`-step CMux blind rotation using `approxRgswCMux`. Total at `d = 0`. -/
@[expose] def approxBlindRotate {d q ℓ n : ℕ} (b_g : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d))
    (tv : Negacyclic (ZMod q) d) : Ciphertext d q :=
  blindRotateAccWith (fun i => approxRgswCMux b_g ℓ mul (bk i)) a b ⟨0, tv⟩

/-- Approximate TFHE programmable bootstrapping (`approxPBS`): shares
`let ct' := lweModSwitch (2 * d) ct`, runs `approxBlindRotate`, sample-extracts coefficient `0`,
and applies exact `lweKeySwitch`. -/
@[expose] def approxPBS {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) : LWECiphertext n q :=
  let ct' := lweModSwitch (2 * d) ct
  lweKeySwitch b_ks ksk
    (sampleExtract (approxBlindRotate b_g mul bk ct'.mask ct'.body (testPoly f)))

/-- With exact integer polynomial multiplication `(· * ·)`, `approxPBS` agrees identically with
`pbs`. -/
theorem approxPBS_mul_eq_pbs {d q ℓ ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext n q) :
    approxPBS b_g b_ks (· * ·) bk ksk f ct = pbs b_g b_ks bk ksk f ct := by
  have hcmux : ∀ (C : RGSWCiphertext d q ℓ) (c₀ c₁ : Ciphertext d q),
      approxRgswCMux b_g ℓ (· * ·) C c₀ c₁ = rgswCMux b_g ℓ C c₀ c₁ := by
    intro C c₀ c₁
    ext <;> simp [approxRgswCMux, approxRgswExtProd, approxKeySwitch, rgswCMux_eq,
      rgswExternalProduct_eq, map_mul, castPoly_centerLiftPoly]
  simp only [approxPBS, pbs_eq, approxBlindRotate, blindRotateAccWith_eq, blindRotate_eq, hcmux,
    Ciphertext.mulConst, mul_zero]

/-- Input-independent worst-case output noise bound of `approxPBS`: exact `pbsNoiseBound` plus the
additive FFT rounding overhead `n * (2 * ℓ * (1 + d * B_S) * B_err)`. -/
@[expose] def approxPBSNoiseBound
    (n d b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks : ℕ) : ℕ :=
  pbsNoiseBound n d b_g ℓ B_rgsw b_ks ℓ_ks B_lweks + n * (2 * ℓ * (1 + d * B_S) * B_err)

/-- Approximate `n`-step blind-rotation phase and noise bound: blind-rotating `tv` with an
approximate multiplier incurs purely additive noise
`n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw + 2 * ℓ * (1 + d * B_S) * B_err)`. Holds for all `d`,
including `d = 0`. -/
theorem phase_approxBlindRotate {d q ℓ n : ℕ} [NeZero q]
    (b_g B_rgsw B_S B_err : ℕ) (hq : q ≤ 2 ^ (ℓ * b_g))
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b_g - 1) (q / 2) B_err mul)
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (a : Fin n → ZMod (2 * d)) (b : ZMod (2 * d)) (tv : Negacyclic (ZMod q) d) :
    ∃ e_br : Negacyclic ℤ d,
      (approxBlindRotate b_g mul bk a b tv).phase (castPoly S) =
        negacyclicMonomial (2 * d - (b - a ⬝ᵥ binarySecret (2 * d) s_in).val) * tv +
          castPoly e_br ∧
      ∀ i : Fin d, |e_br.coeffs i| ≤
        (n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw + 2 * ℓ * (1 + d * B_S) * B_err) : ℕ) := by
  obtain ⟨e_br, hph, hbd⟩ := phase_blindRotateAccWith
    (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw + 2 * ℓ * (1 + d * B_S) * B_err) 0
    (castPoly S) s_in (fun i => approxRgswCMux b_g ℓ mul (bk i))
    (fun k ct₀ ct₁ => phase_approxRgswCMux_bool b_g hq mul hmul S hS (s_in k) (bk k)
      (e₀ k) (e₁ k) (hbk k) (he₀ k) (he₁ k) ct₀ ct₁)
    a b ⟨0, tv⟩ tv 0 (by simp [Ciphertext.phase]) (fun _ => by simp)
  exact ⟨e_br, hph, fun i => by simpa only [Nat.cast_zero, zero_add, Nat.cast_mul] using hbd i⟩

/-- End-to-end approximate PBS correctness (`approxPBS_correct`): under a modulo-`2 * d` input
tolerance `∃ k_wrap : ℤ, |(2 * d / q) * μ_q - (m.val + k_wrap * (2 * d))| ≤ tol` and a negacyclic
LUT `f` constant on `{m + δ | |δ| ≤ tol + (1 + BitString.weight s_in) / 2}`, `approxPBS` outputs a
fresh LWE ciphertext of `f m` with noise magnitude at most `approxPBSNoiseBound`. -/
theorem approxPBS_correct {d q ℓ ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_S B_err B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b_g - 1) (q / 2) B_err mul)
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (approxPBS b_g b_ks mul bk ksk f ct).phase (binarySecret q s_in) = f m + (e_out : ZMod q) ∧
      |e_out| ≤ (approxPBSNoiseBound n d b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks : ℕ) := by
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (q' := 2 * d) (NeZero.pos q)
    s_in ct μ_q hct
  set ct' := lweModSwitch (2 * d) ct
  set acc := approxBlindRotate b_g mul bk ct'.mask ct'.body (testPoly f)
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_approxBlindRotate b_g B_rgsw B_S B_err hq_g mul hmul S hS
    s_in bk e₀ e₁ hbk he₀ he₁ ct'.mask ct'.body (testPoly f)
  have : NeZero (2 * d) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne d)⟩
  obtain ⟨δ, hδ, hμ⟩ := exists_offset_mod_eq (M := 2 * d) μ_ms m ((2 * d : ℚ) / q * μ_q) tol
    ((1 + (BitString.weight s_in : ℚ)) / 2)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hms_bd)
    (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using htol)
  refine ⟨e_br.coeffs 0 - lweKSNoise b_ks (sampleExtract acc).mask e_ksk, ?_, ?_⟩
  · change (lweKeySwitch b_ks ksk (sampleExtract acc)).phase (binarySecret q s_in) = _
    rw [phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk hksk,
      phase_sampleExtract, hbr_ph, Negacyclic.coeffs_add, Pi.add_apply,
      coeffs_zero_negacyclicMonomial_mul_testPoly f hf, ← LWECiphertext.phase, hms_ph, hμ,
      hflat δ hδ, coeffs_mapPoly, Int.coe_castRingHom, Int.cast_sub]
    ring
  · have hks_bd := abs_lweKSNoise_le b_ks B_lweks (sampleExtract acc).mask e_ksk he_ksk
    have hnat : n * (2 * ℓ * d * (2 ^ b_g - 1) * B_rgsw + 2 * ℓ * (1 + d * B_S) * B_err) +
        d * ℓ_ks * (2 ^ b_ks - 1) * B_lweks =
        approxPBSNoiseBound n d b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks := by
      simp only [approxPBSNoiseBound, pbsNoiseBound]
      ring
    rw [← hnat, Nat.cast_add]
    exact (abs_sub _ _).trans (add_le_add (hbr_bd 0) hks_bd)

/-- End-to-end approximate PBS decoding correctness (`approxPBS_decode_correct`): when `f m`
encodes `outMsg : ZMod p` at scale `⌊q / p⌋` and
`2 * p * approxPBSNoiseBound ... + 2 * (p - 1) * (q % p) < q`, `ZMod.modulusSwitch p` recovers
`outMsg`. Derives `NeZero q` directly from `hbudget`. -/
theorem approxPBS_decode_correct {d q ℓ ℓ_ks n p : ℕ} [NeZero d] [NeZero p]
    (b_g b_ks B_rgsw B_S B_err B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (mul : Negacyclic ℤ d → Negacyclic ℤ d → Negacyclic ℤ d)
    (hmul : IsApproxNegacyclicMul d (2 ^ b_g - 1) (q / 2) B_err mul)
    (S : Negacyclic ℤ d) (hS : ∀ i : Fin d, |S.coeffs i| ≤ (B_S : ℤ))
    (s_in : Fin n → Bool) (bk : Fin n → RGSWCiphertext d q ℓ)
    (e₀ e₁ : Fin n → Fin ℓ → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g (castPoly S) s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) (castPoly S).coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct : LWECiphertext n q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℚ) (outMsg : ZMod p)
    (hct : ct.phase (binarySecret q s_in) = (μ_q : ZMod q))
    (htol : ∃ k_wrap : ℤ,
      |(2 * d : ℚ) / q * μ_q - ((m.val : ℚ) + (k_wrap : ℚ) * (2 * d : ℚ))| ≤ tol)
    (hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ tol + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m)
    (hfm : f m = (((outMsg.val : ℤ) * (q / p : ℕ) : ℤ) : ZMod q))
    (hbudget :
      2 * p * approxPBSNoiseBound n d b_g ℓ B_rgsw B_S B_err b_ks ℓ_ks B_lweks +
        2 * (p - 1) * (q % p) < q) :
    ZMod.modulusSwitch p
      ((approxPBS b_g b_ks mul bk ksk f ct).phase (binarySecret q s_in)) = outMsg := by
  have : NeZero q := ⟨by omega⟩
  obtain ⟨e_out, hpbs_ph, hpbs_bd⟩ := approxPBS_correct b_g b_ks B_rgsw B_S B_err B_lweks hq_g
    hq_ks mul hmul S hS s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf ct m μ_q tol hct htol
    hflat
  rw [hpbs_ph, hfm, ← Int.cast_add, mul_comm (outMsg.val : ℤ)]
  exact Cslib.ForMathlib.ZMod.modulusSwitch_scale_add_val_eq hpbs_bd hbudget

/-! ### 4. Joint-Satisfiability and Boundary Witnesses -/

-- Witness 1: Closed non-degenerate joint-satisfiability instantiation (not an independent numeric
-- evaluation of `approxPBS`) connecting `isApproxNegacyclicMul_of_real_round` (genuinely inexact
-- `+ 1 / 2` real-rounded `mulReal` with `mulReal S S ≠ S * S`) directly to
-- `approxPBS_decode_correct` — alongside `abs_round_ifft_perturbation_le` at binary64-scale
-- `γ = 2 ^ (-40)` (`mulFFT`) — at `d = 4` (`2 ^ 2`), `n = 1`, `p = 3`, `q = 16384` (`q % 3 = 1`),
-- `b_g = ℓ = b_ks = ℓ_ks = 4`, `B_rgsw = B_S = B_lweks = 1`, `B_err = 1`, nontrivial ternary
-- `S = ![1, -1, 0, 1]`, nonzero `bk`/`ksk` masks, nonzero input mask `ct.mask = ![2048]` with
-- `(lweModSwitch 8 ct).mask 0 ≠ 0`, and negative centered `μ_q = -4095` (`k_wrap = -1`,
-- `m = 6 : ZMod 8`, `outMsg = 2 : ZMod 3`).
private example :
    let q := 16384
    let γ : ℝ := (2 : ℝ) ^ (-40 : ℤ)
    let hm : 1 ≤ 2 := by decide
    let mulFFT : Negacyclic ℤ 4 → Negacyclic ℤ 4 → Negacyclic ℤ 4 := fun x y =>
      Negacyclic.ofCoeffs fun i => round (((CKKS.canonicalEmbedRealEquiv hm).symm
        (fun j => ((1 + γ : ℝ) : ℂ) * CKKS.embedInt (pow_ne_zero 2 two_ne_zero) x j *
          CKKS.embedInt (pow_ne_zero 2 two_ne_zero) y j)).coeffs i)
    let mulReal : Negacyclic ℤ 4 → Negacyclic ℤ 4 → Negacyclic ℤ 4 := fun x y =>
      Negacyclic.ofCoeffs fun i => round ((mapPoly (Int.castRingHom ℝ) (x * y) +
        Negacyclic.ofCoeffs fun _ => (1 / 2 : ℝ)).coeffs i)
    let s_in : Fin 1 → Bool := ![true]
    let S : Negacyclic ℤ 4 := Negacyclic.ofCoeffs ![1, -1, 0, 1]
    let e : Negacyclic ℤ 4 := Negacyclic.ofCoeffs fun _ => 1
    let a₀ : Fin 4 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![1, 2, 3, 4]
    let a₁ : Fin 4 → Negacyclic (ZMod q) 4 := fun _ => Negacyclic.ofCoeffs ![5, 6, 7, 8]
    let bk : Fin 1 → RGSWCiphertext 4 q 4 := fun i =>
      rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) a₀ a₁ (fun _ => e) (fun _ => e)
    let ksk : LWEKeySwitchKey 4 1 q 4 := ⟨fun j r =>
      ⟨![7], ![7] ⬝ᵥ binarySecret q s_in +
        ((2 ^ (r.val * 4) : ZMod q) * (castPoly (q := q) S).coeffs j + 1)⟩⟩
    let f : ZMod 8 → ZMod q := fun x =>
      if x.val < 4 then -((2 * (q / 3) : ℕ) : ZMod q) else ((2 * (q / 3) : ℕ) : ZMod q)
    let ct : LWECiphertext 1 q := ⟨![2048], ((-2047 : ℤ) : ZMod q)⟩
    IsApproxNegacyclicMul 4 15 8192 1 mulFFT ∧
      IsApproxNegacyclicMul 4 15 8192 1 mulReal ∧
      mulReal S S ≠ S * S ∧
      (lweModSwitch 8 ct).mask 0 ≠ 0 ∧
      ZMod.modulusSwitch 3
        ((approxPBS 4 4 mulReal bk ksk f ct).phase (binarySecret q s_in)) = (2 : ZMod 3) := by
  intro q γ hm mulFFT mulReal s_in S e a₀ a₁ bk ksk f ct
  have hmul : IsApproxNegacyclicMul 4 15 8192 1 mulFFT := fun x y hx hy i => by
    let emb := CKKS.embedInt (pow_ne_zero 2 two_ne_zero)
    let g : Fin (2 ^ 2 / 2) → ℂ := fun j => ((1 + γ : ℝ) : ℂ) * emb x j * emb y j
    have hbd := abs_round_ifft_perturbation_le hm (B_x := 15) (B_y := 8192) (γ := γ)
      (by norm_num [γ]) x y hx hy g (fun j => by
        have hsub : g j - emb x j * emb y j = (γ : ℂ) * (emb x j * emb y j) := by
          dsimp only [g]
          push_cast
          ring
        rw [hsub, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by norm_num [γ]), mul_assoc]) i
    have hlt : |round (((CKKS.canonicalEmbedRealEquiv hm).symm g).coeffs i) - (x * y).coeffs i| <
        (1 : ℤ) + 1 := by
      exact_mod_cast hbd.trans_lt (by norm_num [γ] : _ < ((1 : ℤ) + 1 : ℝ))
    simpa only [mulFFT, emb, g, Negacyclic.coeffs_sub, Pi.sub_apply, Negacyclic.coeffs_ofCoeffs,
      Nat.cast_one] using Int.lt_add_one_iff.mp hlt
  have hreal : IsApproxNegacyclicMul 4 15 8192 1 mulReal :=
    isApproxNegacyclicMul_of_real_round _ (η := 1 / 2)
      (fun x y _ _ i => by
        simp only [Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly, Int.coe_castRingHom,
          add_sub_cancel_left]
        norm_num) (by norm_num)
  have hinexact : mulReal S S ≠ S * S := fun h => by
    have h0 := congrArg (fun p => p.coeffs 0) h
    simp only [mulReal, Negacyclic.coeffs_add, Pi.add_apply, coeffs_mapPoly,
      Int.coe_castRingHom] at h0
    rw [round_eq, add_assoc, show (1 / 2 : ℝ) + 1 / 2 = ((1 : ℤ) : ℝ) by norm_num,
      ← Int.cast_add, Int.floor_intCast] at h0
    omega
  have hmask_ne : (lweModSwitch 8 ct).mask 0 ≠ 0 := by
    rw [lweModSwitch_mask, show ct.mask 0 = ((2048 : ℤ) : ZMod q) from rfl,
      ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    decide
  have hS : ∀ i : Fin 4, |S.coeffs i| ≤ (1 : ℤ) := fun i => by fin_cases i <;> decide
  have hflat : ∀ δ : ℤ, |(δ : ℚ)| ≤ (1 / 2 : ℚ) + (1 + (BitString.weight s_in : ℚ)) / 2 →
      f (6 + (δ : ZMod 8)) = f 6 := fun δ hδ => by
    rw [show BitString.weight s_in = 1 by decide] at hδ
    have hlt2 : |δ| < 2 := by exact_mod_cast (lt_of_le_of_lt hδ (by norm_num) : |(δ : ℚ)| < (2 : ℤ))
    have ⟨h1, h2⟩ := abs_lt.mp hlt2
    have hcases : δ = -1 ∨ δ = 0 ∨ δ = 1 := by omega
    rcases hcases with rfl | rfl | rfl <;> decide
  exact ⟨hmul, hreal, hinexact, hmask_ne, approxPBS_decode_correct (p := 3) 4 4 1 1 1 1 (by decide)
    (by decide) mulReal
    (by simpa only [show 2 ^ 4 - 1 = 15 by decide, show q / 2 = 8192 by decide] using hreal)
    S hS s_in bk _ _
    (fun i => isRGSW_rgswEncrypt 4 (castPoly S) (if s_in i then 1 else 0) a₀ a₁ _ _)
    (fun _ _ _ => by simp [e]) (fun _ _ _ => by simp [e]) ksk (fun _ _ => 1)
    (fun _ _ => by simp [ksk, LWECiphertext.phase]) (fun _ _ => by simp) f
    (fun k => by fin_cases k <;> decide) ct 6 (-4095) (1 / 2) 2 (by decide)
    ⟨-1, by norm_num [q, show (6 : ZMod 8).val = 6 by decide]⟩ hflat (by decide) (by decide)⟩

-- Witness 2: Concrete `approxPBSNoiseBound` evaluation (`B_err = 0` vs `B_err = 1`) and boundary
-- failure at `B_err = 60` (`approxPBSNoiseBound = 3120`) on the same `d = 4, q = 16384, p = 3`:
-- `hbudget` fails and `ZMod.modulusSwitch 3` maps `3120` to `1 ≠ 0`.
private example :
    let q := 16384
    let B_bad := approxPBSNoiseBound 1 4 4 4 1 1 60 4 4 1
    pbsNoiseBound 1 4 4 4 1 4 4 1 = 720 ∧
      approxPBSNoiseBound 1 4 4 4 1 1 0 4 4 1 = 720 ∧
      approxPBSNoiseBound 1 4 4 4 1 1 1 4 4 1 = 760 ∧
      B_bad = 3120 ∧
      ¬ (2 * 3 * B_bad + 2 * (3 - 1) * (q % 3) < q) ∧
      ZMod.modulusSwitch 3 ((B_bad : ℤ) : ZMod q) = 1 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide, by
    rw [ZMod.modulusSwitch_intCast (by decide), ZMod.round_scale_eq_div (by decide)]
    decide⟩

end Cslib.Crypto.RLWE.TFHE
