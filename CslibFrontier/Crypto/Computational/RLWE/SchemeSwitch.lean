/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.CKKS.ModRaise
public import CslibFrontier.Crypto.Computational.RLWE.InspiRING.Pack
public import CslibFrontier.Crypto.Computational.RLWE.TFHE

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bidirectional CKKS ↔ TFHE Scheme Switching

Formalizes deterministic bidirectional scheme switching between packed CKKS ciphertexts over
`Negacyclic (ZMod q) (2 ^ m)` (`1 ≤ m`, odd `q`, `h = 2 ^ m / 2`) and dimension-`2 ^ m` scalar
LWE/TFHE ciphertexts (`LWECiphertext`), yielding end-to-end slotwise non-polynomial lookup-table
(`LUT`) evaluation on packed CKKS ciphertexts:

1. **Arbitrary-index sample extraction (`sampleExtractAt`, `phase_sampleExtractAt`)**: extracts
   coefficient `r : Fin d` of an RLWE ciphertext into a dimension-`d` scalar LWE ciphertext under
   `S.coeffs` with zero added noise (skipping the monomial multiplication when `r = 0`).
2. **`CKKS → LWE` (`joinHalves`, `ckksToLWE`, `ckksToLWEError`, `ckksToLWE_phase_and_error_le`)**:
   applies `CKKS.slotToCoeff` to a pair `(ctLo, ctHi)` encoding real vectors `zLo, zHi : Fin h → ℝ`,
   converts the canonical-embedding error bound to a coefficient `ℓ_∞` bound via
   `CKKS.abs_coeffs_le_of_canonicalEmbed`, and extracts all `2 ^ m` LWE ciphertexts via
   `sampleExtractAt`.
3. **`LWE → CKKS` (`lweToCKKSHalf`, `lweToCKKS`, `ckksKsNoise`, `lweToCKKSError`,
   `lweToCKKSHalf_phase_and_error_le`, `lweToCKKS_phase_and_error_le`)**: packs `2 ^ m` scalar LWE
   ciphertexts into one RLWE ciphertext via `InspiRING.preprocessPack` and `InspiRING.pack` (for
   odd `q`, with only two automorphism keys), then applies `CKKS.coeffToSlotHalf` for `hi = false`
   and `hi = true` to place the scaled LWE phases into CKKS slots.
4. **Slotwise LUT evaluation (`lweEvalLUT`, `brNoiseBound`, `lweEvalLUT_phase_and_error_le`,
   `ckksEvalLUT`, `ckksEvalLUT_phase_and_error_le`)**: composes `ckksToLWE`, single-ciphertext
   `lweEvalLUT` (`lweKeySwitch` → `lweModSwitch (2 * d)` → `blindRotate` → `sampleExtract`,
   returning directly under `S.coeffs` without a round-trip LWE key switch), and `lweToCKKS` for
   any negacyclic LUT `f` (background: [ChenDaiKimSong2021], [CheonHanKimKimSong2018],
   [CheonKimKimSong2017], [ChillottiGamaGeorgievaIzabachene2016]).

## Scope

This module proves deterministic algebraic identities and worst-case `ℓ_∞` / canonical-embedding
error bounds for bidirectional CKKS ↔ TFHE scheme switching and slotwise negacyclic LUT
evaluation. `lweToCKKS` uses `InspiRING.Pack`, requiring `1 ≤ m` and `Odd q` so that `2 ^ m` is
invertible modulo `q` (with only two automorphism keys). `ckksEvalLUT` evaluates any negacyclic
LUT `f`; full-domain non-negacyclic LUTs, rescaling between stages, BSGS hoisting, security
reductions, and runtime certificates are outside scope. This complements
`CslibFrontier/Crypto/Computational/RLWE/CKKS/ModRaise.lean` (CKKS-internal transforms),
`CslibFrontier/Crypto/Computational/RLWE/TFHE.lean` (LWE-to-LWE PBS), and
`CslibFrontier/Crypto/Computational/RLWE/InspiRING/Pack.lean` (LWE-to-RLWE packing alone).
No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.SchemeSwitch.sampleExtractAt`: extract coefficient `r : Fin d` of an RLWE
  ciphertext as a scalar LWE ciphertext under `S.coeffs`.
* `Cslib.Crypto.RLWE.SchemeSwitch.joinHalves`: assemble lower and upper real slot halves into a
  polynomial in `Negacyclic ℝ (2 ^ m)`.
* `Cslib.Crypto.RLWE.SchemeSwitch.ckksKsNoise`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWEError`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSError`,
  `Cslib.Crypto.RLWE.SchemeSwitch.brNoiseBound`: closed-form noise and canonical-embedding error
  bounds across switching stages.
* `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWE`: switch `(ctLo, ctHi)` into `2 ^ m` scalar LWE
  ciphertexts via `CKKS.slotToCoeff` and `sampleExtractAt`.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSHalf`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKS`: pack `2 ^ m` scalar LWE ciphertexts via
  `InspiRING.pack` and apply `CKKS.coeffToSlotHalf` for one or both halves.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweEvalLUT`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksEvalLUT`: single-ciphertext LWE LUT evaluation under
  `S.coeffs` and end-to-end slotwise CKKS LUT evaluation.

## Main results

* `Cslib.Crypto.RLWE.SchemeSwitch.phase_sampleExtractAt`: exact zero-noise phase identity for
  `sampleExtractAt`.
* `Cslib.Crypto.RLWE.SchemeSwitch.ckksToLWE_phase_and_error_le`: coefficientwise phase and `ℓ_∞`
  error bound for `ckksToLWE` via `CKKS.canonicalEmbedReal_eq_slotToCoeff` and
  `CKKS.abs_coeffs_le_of_canonicalEmbed`.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKSHalf_phase_and_error_le`,
  `Cslib.Crypto.RLWE.SchemeSwitch.lweToCKKS_phase_and_error_le`: canonical-embedding phase and
  error bounds for `lweToCKKSHalf` and `lweToCKKS` for odd `q` and `1 ≤ m`.
* `Cslib.Crypto.RLWE.SchemeSwitch.lweEvalLUT_phase_and_error_le`,
  `Cslib.Crypto.RLWE.SchemeSwitch.ckksEvalLUT_phase_and_error_le`: end-to-end LUT correctness and
  error bounds for `lweEvalLUT` and `ckksEvalLUT` under modulo-`2 * d` approximation and slotwise
  flatness hypotheses (supporting centered negative inputs and torus wraparound).

## References

Background references only.

* [H. Chen, W. Dai, M. Kim, and Y. Song, *Efficient Homomorphic Conversion Between (Ring) LWE
  Ciphertexts*][ChenDaiKimSong2021], ACNS 2021.
* [J. H. Cheon, K. Han, A. Kim, M. Kim, and Y. Song, *Bootstrapping for Approximate Homomorphic
  Encryption*][CheonHanKimKimSong2018], EUROCRYPT 2018.
* [J. H. Cheon, A. Kim, M. Kim, and Y. Song, *Homomorphic Encryption for Arithmetic of Approximate
  Numbers*][CheonKimKimSong2017], ASIACRYPT 2017.
* [I. Chillotti, N. Gama, M. Georgieva, and M. Izabachène, *Faster Fully Homomorphic Encryption:
  Bootstrapping in Less Than 0.1 Seconds*][ChillottiGamaGeorgievaIzabachene2016], ASIACRYPT 2016.
-/

public section

namespace Cslib.Crypto.RLWE.SchemeSwitch

open Cslib Cslib.Negacyclic Cslib.Crypto.RLWE Cslib.Crypto.RLWE.CKKS Cslib.Crypto.RLWE.TFHE

/-! ### Private Helpers -/

private theorem neZero_of_odd {q : ℕ} (hq : Odd q) : NeZero q :=
  ⟨by rcases hq with ⟨k, rfl⟩; omega⟩

private theorem coeffs_zero_negacyclicMonomial_mul_eq {R : Type*} [CommRing R] {d : ℕ} [NeZero d]
    (r : Fin d) (p : Negacyclic R d) :
    (negacyclicMonomial (2 * d - r.val) * p).coeffs 0 = p.coeffs r := by
  conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial p, Finset.mul_sum]
  rw [Negacyclic.coeffs_sum, Finset.sum_apply, Finset.sum_eq_single r]
  · simp only [mul_smul_comm, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      negacyclicMonomial_eq_pow, ← pow_add,
      show 2 * d - r.val + r.val = 2 * d by omega, negacyclicX_pow_two_mul_d,
      Negacyclic.coeffs_one, Fin.val_zero, ↓reduceIte, mul_one]
  · intro j _ hjr
    simp only [mul_smul_comm, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul,
      ← negacyclicMonomial_add, coeffs_negacyclicMonomial]
    have hne : (2 * d - r.val + j.val) % d ≠ 0 := by
      intro hmod
      rcases Nat.dvd_of_mod_eq_zero hmod with ⟨c, hc⟩
      have hr : r.val < d := r.isLt
      have hj : j.val < d := j.isLt
      have hlo : d < 2 * d - r.val + j.val := by omega
      have hhi : 2 * d - r.val + j.val < 3 * d := by omega
      have hc2 : c = 2 := by nlinarith
      subst hc2
      exact hjr (Fin.ext (by omega))
    simp only [Fin.val_zero, hne, ↓reduceIte, mul_zero]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

private theorem norm_mulVec_sub_le {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (v w : Fin n → ℂ) {ε : ℝ} (hM : ∀ j i, ‖M j i‖ = 1) (hvw : ∀ i, ‖v i - w i‖ ≤ ε)
    (j : Fin n) :
    ‖M.mulVec v j - M.mulVec w j‖ ≤ (n : ℝ) * ε := by
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin n, (M j i * v i - M j i * w i)‖
      ≤ ∑ i : Fin n, ‖M j i * (v i - w i)‖ :=
        (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [mul_sub])
    _ ≤ ∑ _i : Fin n, ε := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, hM j i, one_mul]; exact hvw i
    _ = (n : ℝ) * ε := by simp

/-! ### 1. Arbitrary-Index Sample Extraction (`sampleExtractAt`) -/

/-- Extract coefficient `r : Fin d` of an RLWE ciphertext `ct` into a dimension-`d` scalar LWE
ciphertext under `S.coeffs`, skipping the monomial multiplication when `r = 0`. -/
@[expose] def sampleExtractAt {d q : ℕ} [NeZero d] (r : Fin d) (ct : Ciphertext d q) :
    LWECiphertext d q :=
  if r.val = 0 then sampleExtract ct
  else sampleExtract (ct.mulConst (negacyclicMonomial (2 * d - r.val)))

/-- Exact zero-noise phase identity for `sampleExtractAt`:
`(sampleExtractAt r ct).phase S.coeffs = (ct.phase S).coeffs r`. -/
theorem phase_sampleExtractAt {d q : ℕ} [NeZero d] (r : Fin d)
    (S : Negacyclic (ZMod q) d) (ct : Ciphertext d q) :
    (sampleExtractAt r ct).phase S.coeffs = (ct.phase S).coeffs r := by
  unfold sampleExtractAt
  split_ifs with hr
  · rw [phase_sampleExtract]
    exact congrArg (ct.phase S).coeffs (Fin.ext hr.symm)
  · rw [phase_sampleExtract, Ciphertext.phase_mulConst, coeffs_zero_negacyclicMonomial_mul_eq]

/-! ### 2. `CKKS → LWE` Switching (`joinHalves`, `ckksToLWE`) -/

/-- Assemble lower and upper slot vectors `zLo, zHi : Fin (2 ^ m / 2) → ℝ` into a real negacyclic
polynomial in `Negacyclic ℝ (2 ^ m)` (`1 ≤ m`). -/
@[expose] def joinHalves {m : ℕ} (hm : 1 ≤ m) (zLo zHi : Fin (2 ^ m / 2) → ℝ) :
    Negacyclic ℝ (2 ^ m) :=
  Negacyclic.ofCoeffs fun r =>
    if hr : r.val < 2 ^ m / 2 then zLo ⟨r.val, hr⟩
    else zHi ⟨r.val - 2 ^ m / 2, by
      have h2 : 2 * (2 ^ m / 2) = 2 ^ m := Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
      have := r.isLt
      omega⟩

private theorem halfCoeffs_joinHalves {m : ℕ} (hm : 1 ≤ m) (hi : Bool)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ) :
    halfCoeffs hi (joinHalves hm zLo zHi) =
      fun k => ((if hi then zHi k else zLo k : ℝ) : ℂ) := by
  funext k
  cases hi
  · simp only [halfCoeffs, joinHalves, Negacyclic.coeffs_ofCoeffs, Bool.false_eq_true,
      ↓reduceIte, zero_add, k.isLt, ↓reduceDIte]
  · have hnot : ¬ (2 ^ m / 2 + k.val < 2 ^ m / 2) := by omega
    simp only [halfCoeffs, joinHalves, Negacyclic.coeffs_ofCoeffs, ↓reduceIte, hnot, ↓reduceDIte,
      Nat.add_sub_cancel_left]

/-- Key-switching canonical-embedding noise bound for `CKKS.KeySwitchSpec` over `2 ^ m` slots. -/
@[expose] def ckksKsNoise (m : ℕ) (ks : KeySwitchSpec) : ℝ :=
  ((2 ^ m : ℕ) : ℝ) * (ks.ℓ : ℝ) * ((2 ^ m : ℕ) : ℝ) *
    ((2 ^ ks.b - 1 : ℕ) : ℝ) * (ks.noiseBound : ℝ)

/-- Closed-form coefficientwise error bound for `ckksToLWE`. -/
@[expose] def ckksToLWEError (m : ℕ) (ks : KeySwitchSpec) (Δ : ℝ)
    (ε_diag ε_in B_lo B_hi B_errLo B_errHi : ℝ) : ℝ :=
  let h := ((2 ^ m / 2 : ℕ) : ℝ)
  let B_ks := ckksKsNoise m ks
  h * ε_diag * (B_lo + B_hi) +
    (|Δ| * h + h * ε_diag) * (B_errLo + B_errHi + 2 * B_ks) +
    |Δ| * (2 * h * ε_in)

/-- Switch a pair of packed CKKS ciphertexts `(ctLo, ctHi)` into `2 ^ m` scalar LWE ciphertexts
under `S.coeffs` via `CKKS.slotToCoeff` followed by `sampleExtractAt`. -/
@[expose] def ckksToLWE {m q ℓ : ℕ} (b : ℕ)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) : Fin (2 ^ m) → LWECiphertext (2 ^ m) q :=
  let ct := slotToCoeff b rotPow diagLo diagHi ctLo ctHi
  fun r => sampleExtractAt r ct

/-- **`ckksToLWE` phase and `ℓ_∞` error bound**: when `msgLo` and `msgHi` encode real slot vectors
`zLo, zHi` within `ε_in` in canonical embedding and `diagLo, diagHi` approximate
`Δ • slotToCoeffMat m {false, true}` within `ε_diag`, all `2 ^ m` extracted LWE ciphertexts share
one integer vector `v_out` whose `r`-th coefficient approximates
`Δ * (joinHalves hm zLo zHi).coeffs r` within `ckksToLWEError`. -/
theorem ckksToLWE_phase_and_error_le {m q : ℕ} (hm : 1 ≤ m) [NeZero q] (ks : KeySwitchSpec)
    (s : Negacyclic (ZMod q) (2 ^ m))
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ)
    {ε_diag ε_in B_lo B_hi B_errLo B_errHi : ℝ}
    (happroxLo : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLo k) j -
        (Δ : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_diag)
    (happroxHi : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHi k) j -
        (Δ : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_diag)
    (ctLo ctHi : Ciphertext (2 ^ m) q) (msgLo errLo msgHi errHi : Negacyclic ℤ (2 ^ m))
    (hphLo : ctLo.phase s = castPoly (msgLo + errLo))
    (hphHi : ctHi.phase s = castPoly (msgHi + errHi))
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hBerrLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errLo j‖ ≤ B_errLo)
    (hBerrHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errHi j‖ ≤ B_errHi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      ∀ r : Fin (2 ^ m),
        (ckksToLWE ks.b rotPow diagLo diagHi ctLo ctHi r).phase s.coeffs =
          (v_out.coeffs r : ZMod q) ∧
        |(v_out.coeffs r : ℝ) - Δ * (joinHalves hm zLo zHi).coeffs r| ≤
          ckksToLWEError m ks Δ ε_diag ε_in B_lo B_hi B_errLo B_errHi := by
  let hd := pow_ne_zero m two_ne_zero
  obtain ⟨v_out, hph, hbd⟩ := slotToCoeff_phase_and_error_le ks s rotPow hrk diagLo diagHi Δ
    happroxLo happroxHi ctLo ctHi msgLo errLo msgHi errHi hphLo hphHi hmsgLo hmsgHi hBerrLo hBerrHi
  let a_err : Negacyclic ℝ (2 ^ m) :=
    mapPoly (Int.castRingHom ℝ) v_out - Δ • joinHalves hm zLo zHi
  have hslot (j : Fin (2 ^ m / 2)) :
      ‖canonicalEmbedReal (2 ^ m) hd a_err j‖ ≤
        ckksToLWEError m ks Δ ε_diag ε_in B_lo B_hi B_errLo B_errHi := by
    let dLo := (slotToCoeffMat m false).mulVec (embedInt hd msgLo) j -
      (slotToCoeffMat m false).mulVec (fun k => (zLo k : ℂ)) j
    let dHi := (slotToCoeffMat m true).mulVec (embedInt hd msgHi) j -
      (slotToCoeffMat m true).mulVec (fun k => (zHi k : ℂ)) j
    have hlo_mv : ‖dLo‖ ≤ ((2 ^ m / 2 : ℕ) : ℝ) * ε_in :=
      norm_mulVec_sub_le (slotToCoeffMat m false) (embedInt hd msgLo)
        (fun k => (zLo k : ℂ)) (fun a b => by simp [slotToCoeffMat, norm_root]) hencLo j
    have hhi_mv : ‖dHi‖ ≤ ((2 ^ m / 2 : ℕ) : ℝ) * ε_in :=
      norm_mulVec_sub_le (slotToCoeffMat m true) (embedInt hd msgHi)
        (fun k => (zHi k : ℂ)) (fun a b => by simp [slotToCoeffMat, norm_root]) hencHi j
    have hcanon : canonicalEmbedReal (2 ^ m) hd (joinHalves hm zLo zHi) j =
        (slotToCoeffMat m false).mulVec (fun k => (zLo k : ℂ)) j +
          (slotToCoeffMat m true).mulVec (fun k => (zHi k : ℂ)) j := by
      have h := congrFun (canonicalEmbedReal_eq_slotToCoeff (joinHalves hm zLo zHi)) j
      simpa only [Pi.add_apply, halfCoeffs_joinHalves, Bool.false_eq_true, ↓reduceIte] using h
    rw [show canonicalEmbedReal (2 ^ m) hd a_err j =
        (embedInt hd v_out j - (Δ : ℂ) *
            ((slotToCoeffMat m false).mulVec (embedInt hd msgLo) +
              (slotToCoeffMat m true).mulVec (embedInt hd msgHi)) j) +
          (Δ : ℂ) * (dLo + dHi) by
      simp only [a_err, dLo, dHi, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply,
        Complex.real_smul, ← embedInt_eq_canonicalEmbedReal, hcanon, Pi.add_apply]
      ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hmul_le := mul_le_mul_of_nonneg_left
      ((norm_add_le dLo dHi).trans (add_le_add hlo_mv hhi_mv)) (abs_nonneg Δ)
    simp only [ckksToLWEError, ckksKsNoise] at hbd ⊢
    linarith [hbd j]
  refine ⟨v_out, fun r => ⟨?_, ?_⟩⟩
  · simp only [ckksToLWE, phase_sampleExtractAt, hph, coeffs_mapPoly, Int.coe_castRingHom]
  · simpa only [a_err, Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul, coeffs_mapPoly, eq_intCast] using
      abs_coeffs_le_of_canonicalEmbed hm a_err hslot r

/-! ### 3. `LWE → CKKS` Switching (`lweToCKKSHalf`, `lweToCKKS`) -/

/-- Closed-form canonical-embedding error bound for one half of `lweToCKKS` (`InspiRING.pack`
followed by `CKKS.coeffToSlotHalf`). -/
@[expose] def lweToCKKSError (m b_pk ℓ_pk B_pk : ℕ) (ks : KeySwitchSpec)
    (Δ ε_diag B_msg : ℝ) : ℝ :=
  let h := ((2 ^ m / 2 : ℕ) : ℝ)
  let B_ks := ckksKsNoise m ks
  let B_pack := ((2 ^ m : ℕ) : ℝ) * (InspiRING.packNoiseBound m b_pk ℓ_pk B_pk : ℝ)
  2 * (h * ε_diag * (((2 ^ m : ℕ) : ℝ) * B_msg) +
    (|Δ| * h + h * ε_diag) * (B_pack + B_ks)) + B_ks

/-- Pack `2 ^ m` scalar LWE ciphertexts via `InspiRING.pack` and apply `CKKS.coeffToSlotHalf`
using the chosen half-transform diagonals `diagPt`. -/
@[expose] def lweToCKKSHalf {m q ℓ_pk ℓ_c2s : ℕ} (b_pk b_c2s : ℕ)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) : Ciphertext (2 ^ m) q :=
  let pre := InspiRING.preprocessPack b_pk (fun r => (cts r).mask) kb
  let packed := InspiRING.pack pre (fun r => (cts r).body)
  coeffToSlotHalf b_c2s rotPow ck diagPt packed

/-- Switch `2 ^ m` scalar LWE ciphertexts (under `s.coeffs`) into a pair of packed CKKS
ciphertexts `(ctLo, ctHi)` holding the lower and upper halves of the scaled LWE phases, sharing
the `InspiRING.preprocessPack` and `InspiRING.pack` step across both halves. -/
@[expose] def lweToCKKS {m q ℓ_pk ℓ_c2s : ℕ} (b_pk b_c2s : ℕ)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q × Ciphertext (2 ^ m) q :=
  let pre := InspiRING.preprocessPack b_pk (fun r => (cts r).mask) kb
  let packed := InspiRING.pack pre (fun r => (cts r).body)
  (coeffToSlotHalf b_c2s rotPow ck diagLo packed,
   coeffToSlotHalf b_c2s rotPow ck diagHi packed)

/-- Canonical-embedding phase and error bound for one half of `lweToCKKS` (`1 ≤ m`, odd `q`;
`[NeZero q]` is derived from `hq_odd`). -/
theorem lweToCKKSHalf_phase_and_error_le {m q ℓ_pk : ℕ} (hi : Bool)
    (hm : 1 ≤ m) (hq_odd : Odd q) (b_pk B_pk : ℕ) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk) (e5 eNeg : Fin ℓ_pk → Negacyclic ℤ (2 ^ m))
    (hkb : InspiRING.IsKeyBundle b_pk s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ (B_pk : ℤ))
    (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ (B_pk : ℤ))
    (ks : KeySwitchSpec)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (hck : ks.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagPt : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ) {ε_diag B_msg : ℝ}
    (happrox : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagPt k) j -
        (Δ : ℂ) * (slotToCoeffMat m hi).conjTranspose j (j + k)‖ ≤ ε_diag)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) (mu : Fin (2 ^ m) → ℤ)
    (hcts : ∀ r : Fin (2 ^ m), (cts r).phase s.coeffs = (mu r : ZMod q))
    (hmu : ∀ r : Fin (2 ^ m), |(mu r : ℝ)| ≤ B_msg) :
    ∃ v_out : Negacyclic ℤ (2 ^ m),
      (lweToCKKSHalf b_pk ks.b kb rotPow ck diagPt cts).phase s = castPoly v_out ∧
      ∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) v_out j -
            (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) *
              (mu ⟨(if hi then 2 ^ m / 2 else 0) + j.val, by
                have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                  Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
                cases hi <;> simp <;> omega⟩ : ℂ)‖ ≤
          lweToCKKSError m b_pk ℓ_pk B_pk ks Δ ε_diag B_msg := by
  have : NeZero q := neZero_of_odd hq_odd
  let hd := pow_ne_zero m two_ne_zero
  let msg : Negacyclic ℤ (2 ^ m) := Negacyclic.ofCoeffs mu
  let err : Negacyclic ℤ (2 ^ m) :=
    InspiRING.packNoise b_pk (fun r => (cts r).mask) kb e5 eNeg
  have hpacked : (InspiRING.pack (InspiRING.preprocessPack b_pk (fun r => (cts r).mask) kb)
      (fun r => (cts r).body)).phase s = castPoly (msg + err) := by
    rw [InspiRING.pack_phase hm hq_odd b_pk hq_pk s kb e5 eNeg hkb]
    rw [map_add]
    congr 1
    ext r
    simpa only [msg, Negacyclic.coeffs_ofCoeffs, coeffs_mapPoly, Int.coe_castRingHom,
      LWECiphertext.phase] using hcts r
  have hmsg_bd (j : Fin (2 ^ m / 2)) : ‖embedInt hd msg j‖ ≤ ((2 ^ m : ℕ) : ℝ) * B_msg :=
    norm_embedInt_le hd msg (fun r => by simpa only [msg, Negacyclic.coeffs_ofCoeffs] using hmu r) j
  have herr_bd (j : Fin (2 ^ m / 2)) :
      ‖embedInt hd err j‖ ≤
        ((2 ^ m : ℕ) : ℝ) * (InspiRING.packNoiseBound m b_pk ℓ_pk B_pk : ℝ) :=
    norm_embedInt_le hd err (fun r => by
      exact_mod_cast InspiRING.abs_packNoise_le hm b_pk (fun i => (cts i).mask) kb e5 eNeg
        he5 heNeg r) j
  obtain ⟨v_out, hph, hbd⟩ := coeffToSlot_phase_and_error_le hi ks s rotPow ck hrk hck diagPt Δ
    happrox _ msg err hpacked hmsg_bd herr_bd
  refine ⟨v_out, hph, fun j => ?_⟩
  simpa only [lweToCKKSError, ckksKsNoise, halfCoeffs, msg, coeffs_mapPoly, Int.coe_castRingHom,
    Negacyclic.coeffs_ofCoeffs, Complex.ofReal_intCast] using hbd j

/-- Canonical-embedding phase and error bounds for both halves of `lweToCKKS` (`1 ≤ m`, odd `q`;
`[NeZero q]` is derived from `hq_odd`). -/
theorem lweToCKKS_phase_and_error_le {m q ℓ_pk : ℕ}
    (hm : 1 ≤ m) (hq_odd : Odd q) (b_pk B_pk : ℕ) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m))
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk) (e5 eNeg : Fin ℓ_pk → Negacyclic ℤ (2 ^ m))
    (hkb : InspiRING.IsKeyBundle b_pk s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ (B_pk : ℤ))
    (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ (B_pk : ℤ))
    (ks : KeySwitchSpec)
    (rotPow : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ks.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ks.ℓ)
    (hrk : ks.ValidRotKeys s rotPow)
    (hck : ks.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagLo diagHi : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ : ℝ) {ε_diag B_msg : ℝ}
    (happroxLo : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLo k) j -
        (Δ : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_diag)
    (happroxHi : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHi k) j -
        (Δ : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_diag)
    (cts : Fin (2 ^ m) → LWECiphertext (2 ^ m) q) (mu : Fin (2 ^ m) → ℤ)
    (hcts : ∀ r : Fin (2 ^ m), (cts r).phase s.coeffs = (mu r : ZMod q))
    (hmu : ∀ r : Fin (2 ^ m), |(mu r : ℝ)| ≤ B_msg) :
    let out := lweToCKKS b_pk ks.b kb rotPow ck diagLo diagHi cts
    ∃ vLo vHi : Negacyclic ℤ (2 ^ m),
      out.1.phase s = castPoly vLo ∧
      out.2.phase s = castPoly vHi ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vLo j -
            (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) * (mu ⟨j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤
          lweToCKKSError m b_pk ℓ_pk B_pk ks Δ ε_diag B_msg) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vHi j -
            (Δ : ℂ) * ((2 ^ m : ℕ) : ℂ) * (mu ⟨2 ^ m / 2 + j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤
          lweToCKKSError m b_pk ℓ_pk B_pk ks Δ ε_diag B_msg) := by
  obtain ⟨vLo, hphLo, hbdLo⟩ := lweToCKKSHalf_phase_and_error_le false hm hq_odd b_pk B_pk hq_pk
    s kb e5 eNeg hkb he5 heNeg ks rotPow ck hrk hck diagLo Δ happroxLo cts mu hcts hmu
  obtain ⟨vHi, hphHi, hbdHi⟩ := lweToCKKSHalf_phase_and_error_le true hm hq_odd b_pk B_pk hq_pk
    s kb e5 eNeg hkb he5 heNeg ks rotPow ck hrk hck diagHi Δ happroxHi cts mu hcts hmu
  exact ⟨vLo, vHi, hphLo, hphHi,
    fun j => by simpa only [Bool.false_eq_true, ↓reduceIte, zero_add] using hbdLo j,
    fun j => by simpa only [↓reduceIte] using hbdHi j⟩

/-! ### 4. End-to-End Slotwise LUT Evaluation (`lweEvalLUT`, `ckksEvalLUT`) -/

/-- Blind-rotation output noise bound `n * (2 * ℓ_g * d * (2 ^ b_g - 1) * B_rgsw)` (no round-trip
LWE key-switching term). -/
@[expose] def brNoiseBound (n d b_g ℓ_g B_rgsw : ℕ) : ℕ :=
  n * (2 * ℓ_g * d * (2 ^ b_g - 1) * B_rgsw)

/-- Single-ciphertext LUT evaluation on an LWE ciphertext under `S.coeffs`: key-switches to the
binary secret `s_in`, mod-switches to `2 * d`, blind-rotates `testPoly f`, and sample-extracts
coefficient `0` directly back under `S.coeffs`. -/
@[expose] def lweEvalLUT {d q ℓ_g ℓ_ks n : ℕ} [NeZero d] (b_g b_ks : ℕ)
    (bk : Fin n → RGSWCiphertext d q ℓ_g) (ksk : LWEKeySwitchKey d n q ℓ_ks)
    (f : ZMod (2 * d) → ZMod q) (ct : LWECiphertext d q) : LWECiphertext d q :=
  let ct_in := lweKeySwitch b_ks ksk ct
  let ct_ms := lweModSwitch (2 * d) ct_in
  sampleExtract (blindRotate b_g bk ct_ms.mask ct_ms.body (testPoly f))

/-- Correctness and input-independent noise bound for `lweEvalLUT` under a modulo-`2 * d`
approximation and flatness tolerance covering input approximation, LWE key switching, and
modulus-switching rounding. -/
theorem lweEvalLUT_phase_and_error_le {d q ℓ_g ℓ_ks n : ℕ} [NeZero d] [NeZero q]
    (b_g b_ks B_rgsw B_lweks : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks))
    (S : Negacyclic (ZMod q) d) (s_in : Fin n → Bool)
    (bk : Fin n → RGSWCiphertext d q ℓ_g) (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ d)
    (hbk : IsBootstrappingKey b_g S s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey d n q ℓ_ks) (e_ksk : Fin d → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) S.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * d) → ZMod q) (hf : IsNegacyclicLUT d q f)
    (ct : LWECiphertext d q) (m : ZMod (2 * d)) (μ_q : ℤ) (tol : ℝ)
    (hct : ct.phase S.coeffs = (μ_q : ZMod q))
    (htol : ∃ k : ℤ,
      |(2 * d : ℝ) / q * (μ_q : ℝ) - ((m.val : ℝ) + (k : ℝ) * (2 * d : ℝ))| ≤ tol)
    (hflat : ∀ δ : ℤ,
      |(δ : ℝ)| ≤ tol +
        (2 * d : ℝ) / q * ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) +
        (1 + (BitString.weight s_in : ℝ)) / 2 →
      f (m + (δ : ZMod (2 * d))) = f m) :
    ∃ e_out : ℤ,
      (lweEvalLUT b_g b_ks bk ksk f ct).phase S.coeffs = f m + (e_out : ZMod q) ∧
      |e_out| ≤ (brNoiseBound n d b_g ℓ_g B_rgsw : ℤ) := by
  let ct_in := lweKeySwitch b_ks ksk ct
  let e_ks := lweKSNoise b_ks ct.mask e_ksk
  have hks_ph : ct_in.phase (binarySecret q s_in) = ((μ_q - e_ks : ℤ) : ZMod q) := by
    rw [phase_lweKeySwitch b_ks hq_ks (binarySecret q s_in) S.coeffs ksk e_ksk hksk, hct,
      Int.cast_sub]
  have hks_bd : |(e_ks : ℝ)| ≤ ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) := by
    exact_mod_cast abs_lweKSNoise_le b_ks B_lweks ct.mask e_ksk he_ksk
  obtain ⟨μ_ms, hms_ph, hms_bd⟩ := phase_lweModSwitch_error_le (NeZero.pos q)
    (Nat.mul_pos two_pos (NeZero.pos d)) s_in ct_in (μ_q - e_ks) hks_ph
  have hms_real : |(μ_ms : ℝ) - (2 * d : ℝ) / q * ((μ_q : ℝ) - (e_ks : ℝ))| ≤
      (1 + (BitString.weight s_in : ℝ)) / 2 := by
    have hq_cast : ((μ_ms : ℚ) - (2 * d : ℚ) / q * ((μ_q - e_ks : ℤ) : ℚ)) =
        (μ_ms : ℚ) - ((2 * d : ℕ) : ℚ) / q * ((μ_q - e_ks : ℤ) : ℚ) := by push_cast; rfl
    have h := (Rat.cast_le (K := ℝ)).mpr (hq_cast ▸ hms_bd)
    simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
      Rat.cast_intCast, Rat.cast_add, Rat.cast_one, Rat.cast_ofNat, Int.cast_sub] using h
  obtain ⟨k, htol⟩ := htol
  let δ : ℤ := μ_ms - ((m.val : ℤ) + k * (2 * (d : ℤ)))
  have hδ : |(δ : ℝ)| ≤ tol +
      (2 * d : ℝ) / q * ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) +
      (1 + (BitString.weight s_in : ℝ)) / 2 := by
    have hmul : |(2 * d : ℝ) / q * (e_ks : ℝ)| ≤
        (2 * d : ℝ) / q * ((d * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left hks_bd (by positivity)
    set tgt : ℝ := (m.val : ℝ) + (k : ℝ) * (2 * d : ℝ)
    rw [show (δ : ℝ) = ((μ_ms : ℝ) - (2 * d : ℝ) / q * ((μ_q : ℝ) - (e_ks : ℝ))) +
        ((2 * d : ℝ) / q * (μ_q : ℝ) - tgt) - (2 * d : ℝ) / q * (e_ks : ℝ) by
      simp only [δ, tgt]
      push_cast
      ring]
    refine (abs_sub _ _).trans ?_
    have htri := abs_add_le ((μ_ms : ℝ) - (2 * d : ℝ) / q * ((μ_q : ℝ) - (e_ks : ℝ)))
      ((2 * d : ℝ) / q * (μ_q : ℝ) - tgt)
    linarith
  let ct_ms := lweModSwitch (2 * d) ct_in
  obtain ⟨e_br, hbr_ph, hbr_bd⟩ := phase_blindRotate_testPoly_coeff0 b_g B_rgsw hq_g S s_in bk
    e₀ e₁ hbk he₀ he₁ ct_ms.mask ct_ms.body f hf
  refine ⟨e_br.coeffs 0, ?_, by
    simpa only [brNoiseBound, Nat.cast_mul, Nat.cast_ofNat] using hbr_bd 0⟩
  have hms_eq : ct_ms.body - ct_ms.mask ⬝ᵥ binarySecret (2 * d) s_in = (μ_ms : ZMod (2 * d)) :=
    hms_ph
  have hf_eq : f (μ_ms : ZMod (2 * d)) = f m := by
    have h2d : (2 : ZMod (2 * d)) * (d : ZMod (2 * d)) = 0 := by
      exact_mod_cast ZMod.natCast_self (2 * d)
    rw [show (μ_ms : ZMod (2 * d)) = m + (δ : ZMod (2 * d)) by simp [δ, h2d]]
    exact hflat δ hδ
  rw [lweEvalLUT, phase_sampleExtract, hbr_ph, hms_eq, hf_eq, coeffs_mapPoly, Int.coe_castRingHom]

/-- End-to-end slotwise non-polynomial LUT evaluation on packed CKKS ciphertexts: applies
`ckksToLWE`, evaluates `lweEvalLUT` on each of the `2 ^ m` extracted LWE ciphertexts, and packs
the results back into `(ctLo_out, ctHi_out)` via `lweToCKKS`. -/
@[expose] def ckksEvalLUT {m q ℓ_s2c ℓ_g ℓ_ks ℓ_pk ℓ_c2s n : ℕ}
    (b_s2c b_g b_ks b_pk b_c2s : ℕ)
    (rotS2C : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_s2c)
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g)
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks)
    (f : ZMod (2 * 2 ^ m) → ZMod q)
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk)
    (rotC2S : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ℓ_c2s)
    (ck : KeySwitchKey (2 ^ m) q ℓ_c2s)
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m))
    (ctLo ctHi : Ciphertext (2 ^ m) q) :
    Ciphertext (2 ^ m) q × Ciphertext (2 ^ m) q :=
  let cts := ckksToLWE b_s2c rotS2C diagLoS2C diagHiS2C ctLo ctHi
  let evaled := fun r => lweEvalLUT b_g b_ks bk ksk f (cts r)
  lweToCKKS b_pk b_c2s kb rotC2S ck diagLoC2S diagHiC2S evaled

/-- **End-to-end `ckksEvalLUT` phase and canonical-embedding error bound** (`1 ≤ m`, odd `q`;
`[NeZero q]` is derived from `hq_odd`): under modulo-`2 * 2 ^ m` slot approximation (supporting
centered negative inputs and wraparound) and flatness covering the `ckksToLWE` error,
LWE key switching, and modulus-switching rounding, `ckksEvalLUT` returns `(ctLo_out, ctHi_out)`
encoding `Δ_c2s * 2 ^ m * fVal` in their lower and upper slots within
`lweToCKKSError + |Δ_c2s| * 2 ^ m * brNoiseBound`, where `brNoiseBound` accounts for the
blind-rotation output noise carried into `lweToCKKS`. -/
theorem ckksEvalLUT_phase_and_error_le {m q ℓ_g ℓ_ks ℓ_pk n : ℕ}
    (hm : 1 ≤ m) (hq_odd : Odd q)
    (ksS2C ksC2S : KeySwitchSpec)
    (b_g b_ks b_pk B_rgsw B_lweks B_pk : ℕ)
    (hq_g : q ≤ 2 ^ (ℓ_g * b_g)) (hq_ks : q ≤ 2 ^ (ℓ_ks * b_ks)) (hq_pk : q ≤ 2 ^ (ℓ_pk * b_pk))
    (s : Negacyclic (ZMod q) (2 ^ m)) (s_in : Fin n → Bool)
    (rotS2C : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ksS2C.ℓ)
    (hrkS2C : ksS2C.ValidRotKeys s rotS2C)
    (diagLoS2C diagHiS2C : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_s2c : ℝ)
    (zLo zHi : Fin (2 ^ m / 2) → ℝ)
    {ε_s2c ε_in B_lo B_hi B_errLo B_errHi : ℝ}
    (happroxLoS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m false j (j + k)‖ ≤ ε_s2c)
    (happroxHiS2C : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiS2C k) j -
        (Δ_s2c : ℂ) * slotToCoeffMat m true j (j + k)‖ ≤ ε_s2c)
    (ctLo ctHi : Ciphertext (2 ^ m) q) (msgLo errLo msgHi errHi : Negacyclic ℤ (2 ^ m))
    (hphLo : ctLo.phase s = castPoly (msgLo + errLo))
    (hphHi : ctHi.phase s = castPoly (msgHi + errHi))
    (hmsgLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j‖ ≤ B_lo)
    (hmsgHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j‖ ≤ B_hi)
    (hBerrLo : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errLo j‖ ≤ B_errLo)
    (hBerrHi : ∀ j : Fin (2 ^ m / 2), ‖embedInt (pow_ne_zero m two_ne_zero) errHi j‖ ≤ B_errHi)
    (hencLo : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgLo j - (zLo j : ℂ)‖ ≤ ε_in)
    (hencHi : ∀ j : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) msgHi j - (zHi j : ℂ)‖ ≤ ε_in)
    (bk : Fin n → RGSWCiphertext (2 ^ m) q ℓ_g) (e₀ e₁ : Fin n → Fin ℓ_g → Negacyclic ℤ (2 ^ m))
    (hbk : IsBootstrappingKey b_g s s_in bk e₀ e₁)
    (he₀ : ∀ k j i, |(e₀ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (he₁ : ∀ k j i, |(e₁ k j).coeffs i| ≤ (B_rgsw : ℤ))
    (ksk : LWEKeySwitchKey (2 ^ m) n q ℓ_ks) (e_ksk : Fin (2 ^ m) → Fin ℓ_ks → ℤ)
    (hksk : IsLWEKeySwitchKey b_ks (binarySecret q s_in) s.coeffs ksk e_ksk)
    (he_ksk : ∀ j r, |e_ksk j r| ≤ (B_lweks : ℤ))
    (f : ZMod (2 * 2 ^ m) → ZMod q) (hf : IsNegacyclicLUT (2 ^ m) q f)
    (mSlot : Fin (2 ^ m) → ZMod (2 * 2 ^ m)) (fVal : Fin (2 ^ m) → ℤ) (B_f tol : ℝ)
    (hfVal : ∀ r : Fin (2 ^ m), f (mSlot r) = (fVal r : ZMod q))
    (hBf : ∀ r : Fin (2 ^ m), |(fVal r : ℝ)| ≤ B_f)
    (htol : ∀ r : Fin (2 ^ m), ∃ k : ℤ,
      |(2 * (2 ^ m : ℕ) : ℝ) / q * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) -
          (((mSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤ tol)
    (hflat : ∀ (r : Fin (2 ^ m)) (δ : ℤ),
      |(δ : ℝ)| ≤ tol +
        (2 * (2 ^ m : ℕ) : ℝ) / q *
          (ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi B_errLo B_errHi +
            ((2 ^ m * ℓ_ks * (2 ^ b_ks - 1 : ℕ) * B_lweks : ℕ) : ℝ)) +
        (1 + (BitString.weight s_in : ℝ)) / 2 →
      f (mSlot r + (δ : ZMod (2 * 2 ^ m))) = f (mSlot r))
    (kb : InspiRING.KeyBundle (2 ^ m) q ℓ_pk) (e5 eNeg : Fin ℓ_pk → Negacyclic ℤ (2 ^ m))
    (hkb : InspiRING.IsKeyBundle b_pk s kb e5 eNeg)
    (he5 : ∀ j i, |(e5 j).coeffs i| ≤ (B_pk : ℤ))
    (heNeg : ∀ j i, |(eNeg j).coeffs i| ≤ (B_pk : ℤ))
    (rotC2S : Fin (2 ^ m / 2) → KeySwitchKey (2 ^ m) q ksC2S.ℓ)
    (ck : KeySwitchKey (2 ^ m) q ksC2S.ℓ)
    (hrkC2S : ksC2S.ValidRotKeys s rotC2S)
    (hckC2S : ksC2S.ValidConjKey (pow_ne_zero m two_ne_zero) s ck)
    (diagLoC2S diagHiC2S : Fin (2 ^ m / 2) → Negacyclic ℤ (2 ^ m)) (Δ_c2s ε_c2s : ℝ)
    (happroxLoC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagLoC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m false).conjTranspose j (j + k)‖ ≤ ε_c2s)
    (happroxHiC2S : ∀ j k : Fin (2 ^ m / 2),
      ‖embedInt (pow_ne_zero m two_ne_zero) (diagHiC2S k) j -
        (Δ_c2s : ℂ) * (slotToCoeffMat m true).conjTranspose j (j + k)‖ ≤ ε_c2s) :
    let out := ckksEvalLUT ksS2C.b b_g b_ks b_pk ksC2S.b rotS2C diagLoS2C diagHiS2C
      bk ksk f kb rotC2S ck diagLoC2S diagHiC2S ctLo ctHi
    let E_out := lweToCKKSError m b_pk ℓ_pk B_pk ksC2S Δ_c2s ε_c2s
        (B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)) +
      |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ)
    ∃ vLo vHi : Negacyclic ℤ (2 ^ m),
      out.1.phase s = castPoly vLo ∧
      out.2.phase s = castPoly vHi ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vLo j -
            (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal ⟨j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤ E_out) ∧
      (∀ j : Fin (2 ^ m / 2),
        ‖embedInt (pow_ne_zero m two_ne_zero) vHi j -
            (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal ⟨2 ^ m / 2 + j.val, by
              have h2 : 2 * (2 ^ m / 2) = 2 ^ m :=
                Nat.mul_div_cancel' (dvd_pow_self 2 (by omega))
              omega⟩ : ℂ)‖ ≤ E_out) := by
  have : NeZero q := neZero_of_odd hq_odd
  let E_s2c := ckksToLWEError m ksS2C Δ_s2c ε_s2c ε_in B_lo B_hi B_errLo B_errHi
  obtain ⟨v_mid, hmid⟩ := ckksToLWE_phase_and_error_le hm ksS2C s rotS2C hrkS2C diagLoS2C diagHiS2C
    Δ_s2c zLo zHi happroxLoS2C happroxHiS2C ctLo ctHi msgLo errLo msgHi errHi hphLo hphHi hmsgLo
    hmsgHi hBerrLo hBerrHi hencLo hencHi
  have hslot_eval (r : Fin (2 ^ m)) : ∃ e_r : ℤ,
      (lweEvalLUT b_g b_ks bk ksk f
        (ckksToLWE ksS2C.b rotS2C diagLoS2C diagHiS2C ctLo ctHi r)).phase s.coeffs =
          ((fVal r + e_r : ℤ) : ZMod q) ∧
      |e_r| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℤ) := by
    obtain ⟨hph_r, hbd_r⟩ := hmid r
    have htol_r : ∃ k : ℤ, |(2 * (2 ^ m : ℕ) : ℝ) / q * (v_mid.coeffs r : ℝ) -
        (((mSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ))| ≤
        tol + (2 * (2 ^ m : ℕ) : ℝ) / q * E_s2c := by
      obtain ⟨k, htol_k⟩ := htol r
      set α : ℝ := (2 * (2 ^ m : ℕ) : ℝ) / q
      set tgt : ℝ := ((mSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ m : ℕ) : ℝ)
      have hmul : |α * ((v_mid.coeffs r : ℝ) - Δ_s2c * (joinHalves hm zLo zHi).coeffs r)| ≤
          α * E_s2c := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hbd_r (by positivity)
      refine ⟨k, ?_⟩
      rw [show α * (v_mid.coeffs r : ℝ) - tgt =
          α * ((v_mid.coeffs r : ℝ) - Δ_s2c * (joinHalves hm zLo zHi).coeffs r) +
            (α * (Δ_s2c * (joinHalves hm zLo zHi).coeffs r) - tgt) by ring]
      exact (abs_add_le _ _).trans (by linarith [hmul, htol_k])
    obtain ⟨e_r, hph_e, hbd_e⟩ := lweEvalLUT_phase_and_error_le b_g b_ks B_rgsw B_lweks hq_g hq_ks
      s s_in bk e₀ e₁ hbk he₀ he₁ ksk e_ksk hksk he_ksk f hf _ (mSlot r) (v_mid.coeffs r)
      (tol + (2 * (2 ^ m : ℕ) : ℝ) / q * E_s2c) hph_r htol_r
      (fun δ hδ => hflat r δ (by linarith))
    exact ⟨e_r, by rw [hph_e, hfVal r, Int.cast_add], hbd_e⟩
  choose e_lut he_ph he_bd using hslot_eval
  have hmu_bd (r : Fin (2 ^ m)) :
      |((fVal r + e_lut r : ℤ) : ℝ)| ≤ B_f + (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
    have he_r : |(e_lut r : ℝ)| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
      exact_mod_cast he_bd r
    rw [Int.cast_add]
    exact (abs_add_le _ _).trans (add_le_add (hBf r) he_r)
  obtain ⟨vLo, vHi, hphLo_o, hphHi_o, hbdLo_o, hbdHi_o⟩ := lweToCKKS_phase_and_error_le
    hm hq_odd b_pk B_pk hq_pk s kb e5 eNeg hkb he5 heNeg ksC2S rotC2S ck hrkC2S hckC2S
    diagLoC2S diagHiC2S Δ_c2s happroxLoC2S happroxHiC2S _ (fun r => fVal r + e_lut r) he_ph hmu_bd
  have hshift (z : ℂ) (idx : Fin (2 ^ m)) :
      ‖z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal idx : ℂ)‖ ≤
        ‖z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * ((fVal idx + e_lut idx : ℤ) : ℂ)‖ +
          |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
    have he_r : |(e_lut idx : ℝ)| ≤ (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
      exact_mod_cast he_bd idx
    have he_norm : ‖(Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (e_lut idx : ℂ)‖ ≤
        |Δ_c2s| * ((2 ^ m : ℕ) : ℝ) * (brNoiseBound n (2 ^ m) b_g ℓ_g B_rgsw : ℝ) := by
      simpa only [norm_mul, Complex.norm_real, Complex.norm_natCast, Complex.norm_intCast,
        Real.norm_eq_abs] using mul_le_mul_of_nonneg_left he_r (by positivity)
    rw [show z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (fVal idx : ℂ) =
      (z - (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * ((fVal idx + e_lut idx : ℤ) : ℂ)) +
        (Δ_c2s : ℂ) * ((2 ^ m : ℕ) : ℂ) * (e_lut idx : ℂ) by push_cast; ring]
    exact (norm_add_le _ _).trans (add_le_add le_rfl he_norm)
  exact ⟨vLo, vHi, hphLo_o, hphHi_o,
    fun j => (hshift _ _).trans (add_le_add (hbdLo_o j) le_rfl),
    fun j => (hshift _ _).trans (add_le_add (hbdHi_o j) le_rfl)⟩

/-! ### Inline Witnesses -/

-- Witness 1: independent `decide` check of `sampleExtractAt` at `d = 4, q = 17, r = 0, 1, 2, 3`
-- on nonzero `ct` and `S` (including negacyclic sign flips in extracted masks).
private example :
    let S : Negacyclic (ZMod 17) 4 := Negacyclic.ofCoeffs ![2, 3, 5, 7]
    let ct : Ciphertext 4 17 := ⟨Negacyclic.ofCoeffs ![1, 4, 6, 8],
      Negacyclic.ofCoeffs ![10, 11, 12, 13]⟩
    (∀ r : Fin 4, (sampleExtractAt r ct).phase S.coeffs = (ct.phase S).coeffs r) ∧
    (sampleExtractAt (1 : Fin 4) ct).mask 2 = -ct.mask.coeffs 3 ∧
    (sampleExtractAt (0 : Fin 4) ct).mask 0 = ct.mask.coeffs 0 := by
  dsimp only
  refine ⟨fun r => ?_, ?_, ?_⟩
  · fin_cases r <;>
      simp only [sampleExtractAt, LWECiphertext.phase, dotProduct, sampleExtract_mask,
        sampleExtract_body, Fin.reduceFinMk, Fin.isValue, Fin.val_zero, Fin.val_one,
        Fin.val_two, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, Fin.sum_univ_four,
        Matrix.cons_val] <;> decide
  · simp only [sampleExtractAt, sampleExtract_mask, Fin.isValue, Matrix.cons_val, Fin.val_one,
      one_ne_zero, ↓reduceIte, Fin.val_two, OfNat.ofNat_ne_zero, ↓reduceDIte]
    decide
  · simp only [sampleExtractAt, sampleExtract_mask, Fin.isValue, Fin.val_zero, ↓reduceIte,
      ↓reduceDIte]

-- Witness 2: independent `decide` check of `sampleExtractAt` composed with `InspiRING.pack`
-- round-trip at `m = 1, d = 2, q = 17, b = 3, ℓ = 2` (odd `q`, `2 ^ 6 ≥ 17`, noiseless KSKs with
-- zero KSK masks, nonzero secret `S = ![3, 5]`, nonzero ciphertext masks and bodies).
private example :
    let S : Negacyclic (ZMod 17) 2 := Negacyclic.ofCoeffs ![3, 5]
    let ct0 : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩
    let ct1 : Ciphertext 2 17 := ⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩
    let cts : Fin 2 → LWECiphertext 2 17 := fun r =>
      if r = 0 then sampleExtractAt 0 ct0 else sampleExtractAt 1 ct1
    let kskOf (s_in : Negacyclic (ZMod 17) 2) : KeySwitchKey 2 17 2 :=
      ⟨fun j => ⟨0, (2 ^ (j.val * 3) : ZMod 17) • s_in⟩⟩
    let kb : InspiRING.KeyBundle 2 17 2 :=
      { ksk5 := kskOf (galoisAutomorph 5 (by decide) S)
        kskNeg := kskOf (galoisAutomorph 3 (by decide) S) }
    let packed := InspiRING.pack (InspiRING.preprocessPack (m := 1) 3 (fun r => (cts r).mask) kb)
      (fun r => (cts r).body)
    packed.phase S = Negacyclic.ofCoeffs ![(ct0.phase S).coeffs 0, (ct1.phase S).coeffs 1] := by
  dsimp only
  have hm : (fun r : Fin (2 ^ 1) =>
      (if r = 0 then sampleExtractAt 0
          (⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩ : Ciphertext 2 17)
       else sampleExtractAt 1
          (⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩ : Ciphertext 2 17)).mask) =
      fun r j => if r = 0 then (if j = 0 then (2 : ZMod 17) else -4)
                 else (if j = 0 then (7 : ZMod 17) else 6) := by
    funext r j
    fin_cases r <;> fin_cases j <;>
      simp only [sampleExtractAt, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
        sampleExtract_mask, Nat.reducePow, Fin.mk_one, Fin.isValue, Fin.zero_eta] <;> decide
  have hb : (fun r : Fin (2 ^ 1) =>
      (if r = 0 then sampleExtractAt 0
          (⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩ : Ciphertext 2 17)
       else sampleExtractAt 1
          (⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩ : Ciphertext 2 17)).body) =
      fun r => if r = 0 then (11 : ZMod 17) else 15 := by
    funext r
    fin_cases r <;>
      simp only [sampleExtractAt, Fin.val_zero, Fin.val_one, one_ne_zero, ↓reduceIte,
        sampleExtract_body, Nat.reducePow, Fin.mk_one, Fin.isValue, Fin.zero_eta] <;> decide
  have hcheck :
      Ciphertext.phase (Negacyclic.ofCoeffs ![3, 5])
        (InspiRING.pack (InspiRING.preprocessPack (m := 1) 3
          (fun (r j : Fin (2 ^ 1)) =>
            if r = 0 then (if j = 0 then (2 : ZMod 17) else -4)
            else (if j = 0 then (7 : ZMod 17) else 6))
          ({ ksk5 := ⟨fun j : Fin 2 => ⟨0, (2 ^ (j.val * 3) : ZMod 17) •
              galoisAutomorph 5 (by decide) (Negacyclic.ofCoeffs ![3, 5])⟩⟩
             kskNeg := ⟨fun j : Fin 2 => ⟨0, (2 ^ (j.val * 3) : ZMod 17) •
              galoisAutomorph 3 (by decide) (Negacyclic.ofCoeffs ![3, 5])⟩⟩ } :
            InspiRING.KeyBundle (2 ^ 1) 17 2))
          (fun r : Fin (2 ^ 1) => if r = 0 then (11 : ZMod 17) else 15)) =
      Negacyclic.ofCoeffs
        ![(Ciphertext.phase (Negacyclic.ofCoeffs ![3, 5])
            ⟨Negacyclic.ofCoeffs ![2, 4], Negacyclic.ofCoeffs ![11, 13]⟩).coeffs 0,
          (Ciphertext.phase (Negacyclic.ofCoeffs ![3, 5])
            ⟨Negacyclic.ofCoeffs ![6, 7], Negacyclic.ofCoeffs ![9, 15]⟩).coeffs 1] := by
    decide +kernel
  exact (congrArg (Ciphertext.phase _)
    (congrArg₂ InspiRING.pack
      (congrArg (fun mk => InspiRING.preprocessPack (m := 1) 3 mk _) hm) hb)).trans hcheck

-- Witness 3: negative precondition checks showing even `q = 2` has no inverse for `2 ^ 1` mod `q`
-- (required by `InspiRING.Pack`) and `m = 0` violates `2 * (2 ^ m / 2) = 2 ^ m`, plus a concrete
-- nonzero `brNoiseBound` evaluation.
private example :
    (¬ ∃ x : ZMod 2, (2 ^ 1 : ZMod 2) * x = 1) ∧
    (2 * (2 ^ 0 / 2) ≠ 2 ^ 0) ∧
    (brNoiseBound 1 2 3 2 1 = 56) := by
  decide

-- Witness 4 setup: concrete computable `m = 3` (`d = 8`, `q = 2 ^ 36 + 1`) parameters with
-- nonzero secret `s = 1 + X`, nonzero binary LWE secret `![true]`, nonzero masks and noise `1`,
-- and a negacyclic sign LUT returning `±10^6`.
private def witQ : ℕ := 2 ^ 36 + 1
private def witKS : KeySwitchSpec := ⟨1, 37, 1⟩
private def witScale : ℕ := witQ / 16000
private def witConst (c : ℤ) : Negacyclic ℤ 8 :=
  Negacyclic.ofCoeffs fun r => if r.val = 0 then c else 0
private def witS : Negacyclic (ZMod witQ) 8 := 1 + negacyclicX
private def witKSK (s_in' : Negacyclic (ZMod witQ) 8) : KeySwitchKey 8 witQ 37 :=
  ⟨fun j => ⟨1, 1 * witS + (2 ^ (j.val * 1) : ZMod witQ) • s_in' + castPoly (witConst 1)⟩⟩
private def witRot : Fin (2 ^ 3 / 2) → KeySwitchKey 8 witQ 37 :=
  fun k => witKSK (galoisAutomorph (5 ^ k.val) (Odd.pow odd_five) witS)
private def witCK : KeySwitchKey 8 witQ 37 :=
  witKSK (galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_sub_one (pow_ne_zero 3 two_ne_zero)) witS)
private def witBK : Fin 1 → RGSWCiphertext 8 witQ 37 := fun i =>
  rgswEncrypt 1 witS (if (![true] : Fin 1 → Bool) i then 1 else 0)
    (fun _ => 1) (fun _ => 1) (fun _ => witConst 1) (fun _ => witConst 1)
private def witLweKSK : LWEKeySwitchKey 8 1 witQ 37 :=
  ⟨fun j r => ⟨fun _ => 1, (fun _ => (1 : ZMod witQ)) ⬝ᵥ binarySecret witQ ![true] +
    (2 ^ (r.val * 1) : ZMod witQ) * witS.coeffs j + (1 : ℤ)⟩⟩
private def witKB : InspiRING.KeyBundle (2 ^ 3) witQ 37 :=
  { ksk5 := witKSK (galoisAutomorph 5 odd_five witS)
    kskNeg := witKSK (galoisAutomorph (2 * 2 ^ 3 - 1) (odd_two_mul_two_pow_sub_one 3) witS) }
private def witCt (c : ℤ) : Ciphertext 8 witQ :=
  ⟨1, 1 * witS + castPoly (witConst c + witConst 1)⟩
private def witLUT (x : ZMod (2 * 2 ^ 3)) : ZMod witQ :=
  if x.val < 8 then (1000000 : ZMod witQ) else -1000000
private def witMSlot (r : Fin 8) : ZMod (2 * 2 ^ 3) := if r.val < 4 then 3 else 12
private def witFVal (r : Fin 8) : ℤ := if r.val < 4 then 1000000 else -1000000

private theorem witConst_emb (c : ℤ) (j : Fin (2 ^ 3 / 2)) :
    embedInt (pow_ne_zero 3 two_ne_zero) (witConst c) j = (c : ℂ) := by
  simp only [witConst, embedInt_apply, canonicalEmbed_apply, coeffs_mapPoly, Int.coe_castRingHom]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro b _ hb
    simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

private theorem witConst_norm (c : ℤ) (j : Fin (2 ^ 3 / 2)) :
    ‖embedInt (pow_ne_zero 3 two_ne_zero) (witConst c) j‖ ≤ |(c : ℝ)| := by
  have h : embedInt (pow_ne_zero 3 two_ne_zero) (witConst c) j = (c : ℂ) := witConst_emb c j
  rw [h, Complex.norm_intCast]

private theorem witConst_enc (c : ℤ) (j : Fin (2 ^ 3 / 2)) :
    ‖embedInt (pow_ne_zero 3 two_ne_zero) (witConst c) j - ((c : ℝ) : ℂ)‖ ≤ 0 := by
  have h : embedInt (pow_ne_zero 3 two_ne_zero) (witConst c) j = (c : ℂ) := witConst_emb c j
  simp [h]

private theorem witConst_one_bd (r : Fin 8) : |(witConst 1).coeffs r| ≤ (1 : ℤ) := by
  simp only [witConst, Negacyclic.coeffs_ofCoeffs]
  split_ifs <;> norm_num

private theorem witLUT_negacyclic : IsNegacyclicLUT 8 witQ witLUT := by
  have hshift : ∀ x : ZMod 16, (x + 8).val < 8 ↔ ¬ x.val < 8 := by decide
  intro x
  change (if (x + 8 : ZMod 16).val < 8 then (1000000 : ZMod witQ) else -1000000) =
    -(if x.val < 8 then (1000000 : ZMod witQ) else -1000000)
  by_cases h : x.val < 8 <;> simp [hshift, h]

private theorem witTol (r : Fin 8) : ∃ k : ℤ,
    |(2 * (2 ^ 3 : ℕ) : ℝ) / witQ * (1000 * (joinHalves (by omega : 1 ≤ 3)
      (fun _ => (3 * witScale : ℝ)) (fun _ => (-(4 * witScale : ℕ) : ℝ))).coeffs r) -
      (((witMSlot r).val : ℝ) + (k : ℝ) * (2 * (2 ^ 3 : ℕ) : ℝ))| ≤ (1 / 2 : ℝ) := by
  by_cases hr : r.val < 4
  · refine ⟨0, ?_⟩
    simp only [joinHalves, Negacyclic.coeffs_ofCoeffs, witMSlot, hr,
      show (2 ^ 3 / 2 : ℕ) = 4 by norm_num, ↓reduceIte, ↓reduceDIte,
      show (3 : ZMod (2 * 2 ^ 3)).val = 3 by decide]
    norm_num [witScale, witQ]
  · refine ⟨-1, ?_⟩
    simp only [joinHalves, Negacyclic.coeffs_ofCoeffs, witMSlot, hr,
      show (2 ^ 3 / 2 : ℕ) = 4 by norm_num, ↓reduceIte, ↓reduceDIte,
      show (12 : ZMod (2 * 2 ^ 3)).val = 12 by decide]
    norm_num [witScale, witQ]

private theorem witFlat (r : Fin 8) (δ : ℤ) (hδ : |(δ : ℝ)| ≤ 3) :
    witLUT (witMSlot r + (δ : ZMod (2 * 2 ^ 3))) = witLUT (witMSlot r) := by
  have hfin : ∀ k : Fin 7, ((3 : ZMod 16) + (((k.val : ℤ) - 3 : ℤ) : ZMod 16)).val < 8 ∧
      ¬ ((12 : ZMod 16) + (((k.val : ℤ) - 3 : ℤ) : ZMod 16)).val < 8 := by decide
  have ⟨hlo, hhi⟩ := abs_le.mp hδ
  have h1 : -3 ≤ δ := by exact_mod_cast hlo
  have h2 : δ ≤ 3 := by exact_mod_cast hhi
  have hk := hfin ⟨(δ + 3).toNat, by omega⟩
  dsimp only at hk
  rw [show ((δ + 3).toNat : ℤ) - 3 = δ by omega] at hk
  by_cases hr : r.val < 4
  · simp [witMSlot, witLUT, hr, show (3 : ZMod (2 * 2 ^ 3)).val = 3 by decide, hk.1]
  · simp [witMSlot, witLUT, hr, show (12 : ZMod (2 * 2 ^ 3)).val = 12 by decide, hk.2]

private theorem witQ_odd : Odd witQ := ⟨2 ^ 35, by norm_num [witQ]⟩

private theorem witKSK_valid (s' : Negacyclic (ZMod witQ) 8) :
    IsKSK 1 witS s' (witKSK s') (fun _ => witConst 1) := fun _ => by
  simp only [witKSK, Ciphertext.phase, one_mul]
  ring

private theorem witRot_valid :
    letI : NeZero witQ := neZero_of_odd witQ_odd
    witKS.ValidRotKeys witS witRot :=
  ⟨by norm_num [witQ, witKS],
    fun _ => ⟨fun _ => witConst 1, witKSK_valid _, fun _ => witConst_one_bd⟩⟩

private theorem witCK_valid :
    letI : NeZero witQ := neZero_of_odd witQ_odd
    witKS.ValidConjKey (pow_ne_zero 3 two_ne_zero) witS witCK :=
  ⟨by norm_num [witQ, witKS], fun _ => witConst 1, witKSK_valid _, fun _ => witConst_one_bd⟩

private theorem witCt_phase (c : ℤ) :
    (witCt c).phase witS = castPoly (witConst c + witConst 1) := by
  simp only [witCt, Ciphertext.phase]
  ring

private theorem witEnc_bd (M : Fin (2 ^ 3 / 2) → ℂ) (j : Fin (2 ^ 3 / 2)) :
    ‖embedInt (pow_ne_zero 3 two_ne_zero) (encode (by omega : 1 ≤ 3) 1000 M) j -
      (1000 : ℂ) * M j‖ ≤ 4 := by
  simpa only [show ((2 ^ 3 : ℕ) : ℝ) / 2 = 4 by norm_num, Complex.ofReal_ofNat] using
    norm_embedInt_encode_sub_le (by omega : 1 ≤ 3) (by norm_num : (0 : ℝ) < 1000) M j

private theorem witFVal_bd (r : Fin 8) : |(witFVal r : ℝ)| ≤ 1000000 := by
  simp only [witFVal]
  split_ifs <;> norm_num

private theorem witFlat_guard (δ : ℤ)
    (hδ : |(δ : ℝ)| ≤ (1 / 2 : ℝ) + (2 * (2 ^ 3 : ℕ) : ℝ) / witQ *
      (ckksToLWEError 3 witKS 1000 4 0 (3 * witScale) (4 * witScale : ℕ) 1 1 +
        ((2 ^ 3 * 37 * (2 ^ 1 - 1 : ℕ) * 1 : ℕ) : ℝ)) +
      (1 + (BitString.weight (![true] : Fin 1 → Bool) : ℝ)) / 2) : |(δ : ℝ)| ≤ 3 := by
  have hw : BitString.weight (![true] : Fin 1 → Bool) = 1 := by
    simp [BitString.weight_eq_sum_toNat]
  rw [hw] at hδ
  have hnum : (1 / 2 : ℝ) + (2 * (2 ^ 3 : ℕ) : ℝ) / witQ *
      (ckksToLWEError 3 witKS 1000 4 0 (3 * witScale) (4 * witScale : ℕ) 1 1 +
        ((2 ^ 3 * 37 * (2 ^ 1 - 1 : ℕ) * 1 : ℕ) : ℝ)) + (1 + (1 : ℝ)) / 2 ≤ 3 := by
    norm_num [ckksToLWEError, ckksKsNoise, witKS, witScale, witQ]
  linarith

-- Witness 4a: non-collapsed joint-satisfiability instantiation of `ckksToLWE_phase_and_error_le`
-- and `lweToCKKS_phase_and_error_le` on the shared `m = 3` parameters with signed slot halves
-- `zLo = 3 * witScale` and `zHi = -4 * witScale`.
private example :
    let hm : (1 : ℕ) ≤ 3 := by omega
    let dLoS := fun k => encode hm 1000 fun j => slotToCoeffMat 3 false j (j + k)
    let dHiS := fun k => encode hm 1000 fun j => slotToCoeffMat 3 true j (j + k)
    let dLoC := fun k => encode hm 1000 fun j => (slotToCoeffMat 3 false).conjTranspose j (j + k)
    let dHiC := fun k => encode hm 1000 fun j => (slotToCoeffMat 3 true).conjTranspose j (j + k)
    (∃ v : Negacyclic ℤ 8, ∀ r : Fin 8,
      (ckksToLWE 1 witRot dLoS dHiS (witCt (3 * witScale))
        (witCt (-(4 * witScale : ℕ))) r).phase witS.coeffs = (v.coeffs r : ZMod witQ)) ∧
    (∃ vLo vHi : Negacyclic ℤ 8,
      let out := lweToCKKS 1 1 witKB witRot witCK dLoC dHiC
        (fun r => ⟨fun _ => 1, (fun _ => (1 : ZMod witQ)) ⬝ᵥ witS.coeffs + (witFVal r : ZMod witQ)⟩)
      out.1.phase witS = castPoly vLo ∧ out.2.phase witS = castPoly vHi) := by
  intro hm dLoS dHiS dLoC dHiC
  have : NeZero witQ := neZero_of_odd witQ_odd
  have hq_cov : witQ ≤ 2 ^ (37 * 1) := by norm_num [witQ]
  obtain ⟨v, hv⟩ := ckksToLWE_phase_and_error_le hm witKS witS witRot witRot_valid dLoS dHiS 1000
    (fun _ => (3 * witScale : ℝ)) (fun _ => (-(4 * witScale : ℕ) : ℝ)) (ε_in := 0)
    (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j)
    (witCt (3 * witScale)) (witCt (-(4 * witScale : ℕ)))
    (witConst (3 * witScale)) (witConst 1) (witConst (-(4 * witScale : ℕ))) (witConst 1)
    (witCt_phase _) (witCt_phase _)
    (fun j => by simpa [Nat.abs_cast] using witConst_norm (3 * witScale) j)
    (fun j => by simpa [Nat.abs_cast] using witConst_norm (-(4 * witScale : ℕ)) j)
    (fun j => by simpa using witConst_norm 1 j) (fun j => by simpa using witConst_norm 1 j)
    (fun j => by simpa using witConst_enc (3 * witScale) j)
    (fun j => by simpa using witConst_enc (-(4 * witScale : ℕ)) j)
  obtain ⟨vLo, vHi, hLo, hHi, _, _⟩ := lweToCKKS_phase_and_error_le hm witQ_odd 1 1 hq_cov witS
    witKB (fun _ => witConst 1) (fun _ => witConst 1) ⟨witKSK_valid _, witKSK_valid _⟩
    (fun _ => witConst_one_bd) (fun _ => witConst_one_bd) witKS witRot witCK witRot_valid
    witCK_valid dLoC dHiC 1000 (B_msg := 1000000)
    (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j)
    (fun r => ⟨fun _ => 1, (fun _ => (1 : ZMod witQ)) ⬝ᵥ witS.coeffs + (witFVal r : ZMod witQ)⟩)
    witFVal (fun _ => by simp [LWECiphertext.phase]) witFVal_bd
  exact ⟨⟨v, fun r => (hv r).1⟩, ⟨vLo, vHi, hLo, hHi⟩⟩

-- Witness 4b: non-collapsed end-to-end instantiation of `ckksEvalLUT_phase_and_error_le` at
-- `m = 3` with positive `zLo = 3 * witScale` (`mSlot = 3`, `k = 0`) and negative centered
-- `zHi = -4 * witScale` (`mSlot = 12`, `k = -1`), chaining the returned `ckksEvalLUT` error bound
-- directly below `Δ_c2s * 2 ^ 3 * 10^6 < witQ / 2`.
private example :
    let hm : (1 : ℕ) ≤ 3 := by omega
    let dLoS := fun k => encode hm 1000 fun j => slotToCoeffMat 3 false j (j + k)
    let dHiS := fun k => encode hm 1000 fun j => slotToCoeffMat 3 true j (j + k)
    let dLoC := fun k => encode hm 1000 fun j => (slotToCoeffMat 3 false).conjTranspose j (j + k)
    let dHiC := fun k => encode hm 1000 fun j => (slotToCoeffMat 3 true).conjTranspose j (j + k)
    let out := ckksEvalLUT 1 1 1 1 1 witRot dLoS dHiS witBK witLweKSK witLUT witKB witRot witCK
      dLoC dHiC (witCt (3 * witScale)) (witCt (-(4 * witScale : ℕ)))
    ∃ vLo vHi : Negacyclic ℤ 8,
      out.1.phase witS = castPoly vLo ∧
      out.2.phase witS = castPoly vHi ∧
      (∀ j : Fin (2 ^ 3 / 2),
        ‖embedInt (pow_ne_zero 3 two_ne_zero) vLo j -
            (1000 : ℂ) * ((2 ^ 3 : ℕ) : ℂ) * (1000000 : ℂ)‖ <
          (1000 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) * 1000000) ∧
      (∀ j : Fin (2 ^ 3 / 2),
        ‖embedInt (pow_ne_zero 3 two_ne_zero) vHi j -
            (1000 : ℂ) * ((2 ^ 3 : ℕ) : ℂ) * ((-1000000 : ℤ) : ℂ)‖ <
          (1000 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) * 1000000) ∧
      (1000 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) * 1000000 < (witQ : ℝ) / 2 := by
  intro hm dLoS dHiS dLoC dHiC out
  have : NeZero witQ := neZero_of_odd witQ_odd
  have hq_cov : witQ ≤ 2 ^ (37 * 1) := by norm_num [witQ]
  obtain ⟨vLo, vHi, hphLo, hphHi, hbdLo, hbdHi⟩ := ckksEvalLUT_phase_and_error_le hm witQ_odd
    witKS witKS 1 1 1 1 1 1 hq_cov hq_cov hq_cov witS ![true] witRot witRot_valid dLoS dHiS 1000
    (fun _ => (3 * witScale : ℝ)) (fun _ => (-(4 * witScale : ℕ) : ℝ))
    (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j)
    (witCt (3 * witScale)) (witCt (-(4 * witScale : ℕ)))
    (witConst (3 * witScale)) (witConst 1) (witConst (-(4 * witScale : ℕ))) (witConst 1)
    (witCt_phase _) (witCt_phase _)
    (fun j => by simpa [Nat.abs_cast] using witConst_norm (3 * witScale) j)
    (fun j => by simpa [Nat.abs_cast] using witConst_norm (-(4 * witScale : ℕ)) j)
    (fun j => by simpa using witConst_norm 1 j) (fun j => by simpa using witConst_norm 1 j)
    (fun j => by simpa using witConst_enc (3 * witScale) j)
    (fun j => by simpa using witConst_enc (-(4 * witScale : ℕ)) j)
    witBK (fun _ _ => witConst 1) (fun _ _ => witConst 1)
    (fun i => isRGSW_rgswEncrypt 1 witS (if (![true] : Fin 1 → Bool) i then 1 else 0) _ _ _ _)
    (fun _ _ => witConst_one_bd) (fun _ _ => witConst_one_bd)
    witLweKSK (fun _ _ => 1)
    (fun _ _ => by
      simp only [witLweKSK, LWECiphertext.phase]
      ring)
    (fun _ _ => by norm_num) witLUT witLUT_negacyclic witMSlot witFVal 1000000 (1 / 2)
    (fun r => by
      by_cases hr : r.val < 4
      · simp [witLUT, witMSlot, witFVal, hr, show (3 : ZMod (2 * 2 ^ 3)).val = 3 by decide]
      · simp [witLUT, witMSlot, witFVal, hr, show (12 : ZMod (2 * 2 ^ 3)).val = 12 by decide])
    witFVal_bd witTol (fun r δ hδ => witFlat r δ (witFlat_guard δ hδ))
    witKB (fun _ => witConst 1) (fun _ => witConst 1) ⟨witKSK_valid _, witKSK_valid _⟩
    (fun _ => witConst_one_bd) (fun _ => witConst_one_bd)
    witRot witCK witRot_valid witCK_valid dLoC dHiC 1000 4
    (fun j _ => witEnc_bd _ j) (fun j _ => witEnc_bd _ j)
  have hE_lt : lweToCKKSError 3 1 37 1 witKS 1000 4
      (1000000 + (brNoiseBound 1 (2 ^ 3) 1 37 1 : ℝ)) +
      |(1000 : ℝ)| * ((2 ^ 3 : ℕ) : ℝ) * (brNoiseBound 1 (2 ^ 3) 1 37 1 : ℝ) <
      (1000 : ℝ) * ((2 ^ 3 : ℕ) : ℝ) * 1000000 := by
    norm_num [lweToCKKSError, ckksKsNoise, InspiRING.packNoiseBound, brNoiseBound, witKS, witQ]
  exact ⟨vLo, vHi, hphLo, hphHi,
    fun j => lt_of_le_of_lt (by simpa [witFVal, j.isLt] using hbdLo j) hE_lt,
    fun j => lt_of_le_of_lt (by
      simpa [witFVal, show ¬ (2 ^ 3 / 2 + j.val < 4) by omega] using hbdHi j) hE_lt,
    by norm_num [witQ]⟩

end Cslib.Crypto.RLWE.SchemeSwitch
