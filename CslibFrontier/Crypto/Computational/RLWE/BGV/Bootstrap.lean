/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.BGV
public import CslibFrontier.Init

import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtract
import CslibFrontier.Foundations.Data.Polynomial.CoeffList
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End BGV Bootstrapping

Full-polynomial BGV bootstrapping (Gentry–Halevi–Smart quotient-extraction method) for
prime-power plaintext moduli `p ^ e` with `r` noise-extraction digits and target ciphertext
modulus `Q` satisfying `Nat.Coprime p Q`, combining modulus switching, homomorphic linear-phase
and quotient-coefficient evaluation, exact plaintext-modulus division, and digit extraction
(background: [BrakerskiGentryVaikuntanathan2014], [GentryHaleviSmart2012b], [Gentry2009]).

1. **Modulus switch and quotient identity** (`bgvModSwitchQuotient_exists`): switches
   `ct_in : Ciphertext d q_in` to `q₀` (`q₀ ≡ q_in [MOD p ^ e]`, `0 < q₀`) via `BGV.modSwitch`,
   extracts the integer wrap quotient `I` from `b - a * s_in = u + q₀ • I`, and scales `(a, b)` via
   `roundScalePoly (p ^ r) q₀` to obtain `b' - a' * s_in = p ^ r • I + δ` with an explicit
   integer bound on `δ` (`2 * q₀ * |δ_i| ≤ 2 * p ^ r * |u_i| + q₀ * (1 + ∑ l, |s_in_l|)`).
2. **Exact BGV plaintext-modulus division and digit extraction** (`bgvDivPlain`,
   `bgvDivPlain_phase_and_noise_le`, `bgvHornerNoise`, `bgvDigitExtractNoise`, `bgvDigitExtract`,
   `bgvDigitExtract_phase_and_noise_le`):
   under `Nat.Coprime p Q`, multiplying by `(p : ZMod Q)⁻¹` divides a phase divisible by `p`
   modulo `p * t'` cleanly by `p` (shrinking noise to `B / p`). Iterating `BFV.digitLiftPoly` via
   Horner evaluation and `bgvDivPlain` strips the lowest `r` base-`p` digits modulo `p ^ e` using
   one fixed `p ^ (e + r)`-scaled relinearization key.
3. **Homomorphic linear phase, quotient extraction, and full-polynomial repacking**
   (`bgvHomLinearPhaseNoise`, `bgvHomLinearPhase`, `bgvHomLinearPhase_phase_and_noise_le`,
   `bgvBootstrapCoeff`, `bgvBootstrapCoeff_phase_and_noise_le`, `bgvBootstrapNoise`,
   `bgvBootstrap`, `bgvBootstrap_phase_and_noise_le`, `bgvBootstrap_decrypt_eq`): uses a single
   per-coefficient bootstrapping key `bk : Fin d → Ciphertext d Q` encrypting `s_in_j • 1` modulo
   `p ^ (e + r)` under `castPoly s_out` to compute both `z'_i + h` (mod `p ^ (e + r)`) and `z_i`
   (mod `p ^ e`), extracts `I_i` via `bgvDigitExtract`, forms `z_i - q₀ • I_i` (mod `p ^ e`), and
   repacks the `d` coefficients with `negacyclicMonomial i.val`.

## Scope

`bgvBootstrap` performs full-polynomial BGV bootstrapping for any prime-power plaintext modulus
`p ^ e` (with prime `p`, `r` noise-extraction digits, `0 < q₀`, `q₀ ≡ q_in [MOD p ^ e]`, and
`Nat.Coprime p Q`). Correctness holds for valid `p ^ (e + r)`-scaled relinearization key `rlk`
and bootstrapping key `bk`, input phase `ct_in.phase (castPoly s_in) = castPoly v_in` reducing to
`m` modulo `p ^ e` with `∀ k, |v_in.coeffs k| ≤ B_in`, the modulus-switching margin `hmargin`
(unsatisfiable when `r = 0`, or when `p = 2` and `r = 1`), and `2 * bgvBootstrapNoise ... < Q`.
The phase invariant covers both self-bootstrapping (`s_in = s_out`) and key-switching bootstrapping
(`s_in ≠ s_out`).

Compared with existing modules, `CslibFrontier/Crypto/Computational/RLWE/BGV.lean` provides
single-step `modSwitch` and leveled evaluation without refreshing noise,
`CslibFrontier/Crypto/Computational/RLWE/BGV/Basic.lean` defines core encryption and arithmetic,
`CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean` proves BFV scalar digit
extraction (whose `digitLiftPoly`, `eval_digitLiftPoly_modEq`, and `natDegree_digitLiftPoly_le`
this module reuses), and `CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean`
provides prime-`t` SIMD linear transforms. Packed-slot `CoeffToSlot` / `SlotToCoeff` over
prime-power CRT slots, RNS/NTT execution, and circular-security reductions for encrypting `s_in`
under `s_out` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BGV.bgvDivPlain`: multiplies a BGV ciphertext by `(p : ZMod Q)⁻¹` to divide
  plaintext and noise by `p` under `Nat.Coprime p Q`.
* `Cslib.Crypto.RLWE.BGV.bgvHornerNoise`: computable `ℓ_∞` noise bound for centered-coefficient
  Horner polynomial evaluation with a single `T_max`-scaled relinearization key.
* `Cslib.Crypto.RLWE.BGV.bgvDigitExtractNoise`: computable `ℓ_∞` noise bound for `r`-step BGV
  digit extraction with a single `T_max`-scaled relinearization key.
* `Cslib.Crypto.RLWE.BGV.bgvDigitExtract`: unexposed `r`-step BGV lowest-digit stripping via
  `BFV.digitLiftPoly` and `bgvDivPlain`.
* `Cslib.Crypto.RLWE.BGV.bgvHomLinearPhaseNoise`, `Cslib.Crypto.RLWE.BGV.bgvHomLinearPhase`:
  computable `ℓ_∞` noise bound and homomorphic linear-phase evaluator modulo `T` against `bk`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapCoeff`: unexposed single-coefficient quotient-extraction and
  subtraction step for index `i`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapNoise`: computable `ℓ_∞` noise bound for `bgvBootstrap`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrap`: unexposed full-polynomial BGV bootstrapping via modulus
  switching, scaled quotient extraction, and monomial repacking.

## Main results

* `Cslib.Crypto.RLWE.BGV.bgvModSwitchQuotient_exists`: modulus switch, integer wrap quotient `I`,
  and scaled quotient error `δ` for `BGV.modSwitch` and `roundScalePoly (p ^ r) q₀`.
* `Cslib.Crypto.RLWE.BGV.bgvDivPlain_phase_and_noise_le`: exact phase division and `B / p` noise
  bound for `bgvDivPlain` under `Nat.Coprime p Q`.
* `Cslib.Crypto.RLWE.BGV.bgvHornerNoise_le_pow`: power-of-two upper bound on `bgvHornerNoise`
  from its degree-`1` value and per-step multiplier bound `d * B + 1 ≤ 2 ^ c`.
* `Cslib.Crypto.RLWE.BGV.bgvDigitExtract_phase_and_noise_le`: phase invariant and `ℓ_∞` noise
  bound `bgvDigitExtractNoise` for `r`-step `bgvDigitExtract`.
* `Cslib.Crypto.RLWE.BGV.bgvHomLinearPhase_phase_and_noise_le`: phase invariant and `ℓ_∞` noise
  bound for `bgvHomLinearPhase`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrapCoeff_phase_and_noise_le`: per-coefficient phase invariant
  and `ℓ_∞` noise bound for `bgvBootstrapCoeff`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrap_phase_and_noise_le`: full-polynomial phase invariant and
  `ℓ_∞` noise bound `bgvBootstrapNoise` for `bgvBootstrap`.
* `Cslib.Crypto.RLWE.BGV.bgvBootstrap_decrypt_eq`: exact decryption `decrypt (p ^ e)
  (castPoly s_out) (bgvBootstrap ...) = m` under `hmargin`, `Nat.Coprime p Q`, and
  `2 * bgvBootstrapNoise ... < Q`.

## References

Background references only.

* [Zvika Brakerski, Craig Gentry, and Vinod Vaikuntanathan, *(Leveled) Fully Homomorphic
  Encryption without Bootstrapping*, ACM Transactions on Computation Theory, vol. 6, no. 3,
  pp. 1--36, 2014 (conference version in ITCS 2012, pp. 309--325; Cryptology ePrint Archive,
  Paper 2011/277)][BrakerskiGentryVaikuntanathan2014].
* [Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169--178, ACM,
  2009][Gentry2009].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
-/

public section

namespace Cslib.Crypto.RLWE.BGV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Negacyclic

/-! ### Stage 1: Modulus Switching and Quotient Identity -/

/-- Combines `BGV.modSwitch (p ^ e) q₀` with `roundScalePoly (p ^ r) q₀` to produce the integer
wrap quotient `I` (`b - a * s_in = u + q₀ • I`, so `b - a * s_in - q₀ • I ≡ m [MOD p ^ e]`) and
the scaled approximation `b' - a' * s_in = p ^ r • I + δ` with an explicit integer bound on `δ`. -/
theorem bgvModSwitchQuotient_exists {d q_in q₀ p e r B_s B_in : ℕ}
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hp : 0 < p) (hmod : q₀ ≡ q_in [MOD p ^ e])
    (s_in : Negacyclic ℤ d) (hs_in : ∀ k, |s_in.coeffs k| ≤ B_s)
    (ct_in : Ciphertext d q_in) (v_in : Negacyclic ℤ d) (m : Negacyclic (ZMod (p ^ e)) d)
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm : castPoly (q := p ^ e) v_in = m) (hv_in : ∀ k, |v_in.coeffs k| ≤ B_in) :
    let ct_ms := modSwitch (p ^ e) q_in q₀ ct_in
    let a_ms := centerLiftPoly ct_ms.mask
    let b_ms := centerLiftPoly ct_ms.body
    let a_sc := roundScalePoly (p ^ r) q₀ a_ms
    let b_sc := roundScalePoly (p ^ r) q₀ b_ms
    ∃ u I δ : Negacyclic ℤ d,
      ct_ms.phase (castPoly (q := q₀) s_in) = castPoly (q := q₀) u ∧
      castPoly (q := p ^ e) u = m ∧
      (∀ i, 2 * (q_in : ℤ) * |u.coeffs i| ≤
        2 * (q₀ : ℤ) * B_in + (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) ∧
      b_ms - a_ms * s_in = u + (q₀ : ℤ) • I ∧
      b_sc - a_sc * s_in = (p ^ r : ℤ) • I + δ ∧
      ∀ i, 2 * (q₀ : ℤ) * |δ.coeffs i| ≤
        2 * (p ^ r : ℤ) * |u.coeffs i| + (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) := by
  intro ct_ms a_ms b_ms a_sc b_sc
  obtain ⟨u, hu_ph, hu_mod, hu_bd⟩ := modSwitch_phase_and_noise_int (pow_pos hp e) hq_in hmod s_in
    hs_in ct_in v_in hph
  obtain ⟨I, hI⟩ := exists_quot_of_castPoly_eq q₀ (b_ms - a_ms * s_in) u (by
    rw [map_sub, map_mul, castPoly_centerLiftPoly, castPoly_centerLiftPoly]
    exact hu_ph)
  let δ_b : Negacyclic ℤ d := (q₀ : ℤ) • b_sc - (p ^ r : ℤ) • b_ms
  let δ_a : Negacyclic ℤ d := (q₀ : ℤ) • a_sc - (p ^ r : ℤ) • a_ms
  refine ⟨u, I, b_sc - a_sc * s_in - (p ^ r : ℤ) • I, hu_ph, hu_mod.trans hm, fun i => ?_, hI,
    by abel, fun i => ?_⟩
  · have hvi : 2 * (q₀ : ℤ) * |v_in.coeffs i| ≤ 2 * (q₀ : ℤ) * (B_in : ℤ) :=
      mul_le_mul_of_nonneg_left (hv_in i) (by positivity)
    have hbu := hu_bd i
    push_cast at hbu ⊢
    linarith
  · have h2q : (2 : ℤ) • ((q₀ : ℤ) • (b_sc - a_sc * s_in - (p ^ r : ℤ) • I)) =
        (2 : ℤ) • ((p ^ r : ℤ) • u) + (2 : ℤ) • δ_b - ((2 : ℤ) • δ_a) * s_in := by
      have h1 : (q₀ : ℤ) • (b_sc - a_sc * s_in - (p ^ r : ℤ) • I) =
          (p ^ r : ℤ) • u + δ_b - δ_a * s_in := by
        simp only [smul_sub, smul_mul_assoc,
          show (q₀ : ℤ) • ((p ^ r : ℤ) • I) = (p ^ r : ℤ) • (b_ms - a_ms * s_in - u) by
            rw [smul_smul, mul_comm, ← smul_smul]
            exact congrArg ((p ^ r : ℤ) • ·) (by
              rw [hI]
              abel), δ_b, δ_a, sub_mul]
        abel
      simp only [h1, smul_sub, smul_add, smul_mul_assoc]
    have hδ (p₀ : Negacyclic ℤ d) (l : Fin d) :
        |((2 : ℤ) • ((q₀ : ℤ) • roundScalePoly (p ^ r) q₀ p₀ - (p ^ r : ℤ) • p₀)).coeffs l| ≤
          (q₀ : ℤ) := by
      simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide), Nat.cast_pow] using
        two_mul_abs_roundScalePoly_error_le hq₀ (p ^ r) p₀ l
    have hmul : |(((2 : ℤ) • δ_a) * s_in).coeffs i| ≤ (q₀ : ℤ) * ∑ l : Fin d, |s_in.coeffs l| := by
      rw [mul_comm, Negacyclic.coeffs_mul, mul_comm (q₀ : ℤ)]
      exact abs_negacyclicMul_le_sum_abs_mul (hδ a_ms) i
    have habs2 (c : ℕ) (x : Negacyclic ℤ d) :
        |((2 : ℤ) • ((c : ℤ) • x)).coeffs i| = 2 * (c : ℤ) * |x.coeffs i| := by
      simp only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (show (0 : ℤ) ≤ 2 by decide), abs_of_nonneg (Int.natCast_nonneg c), mul_assoc]
    have hi := congrArg (fun x : Negacyclic ℤ d => |x.coeffs i|) h2q
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Pi.sub_apply, Pi.add_apply] at hi
    have hup := habs2 (p ^ r) u
    push_cast at hup
    linarith [habs2 q₀ (b_sc - a_sc * s_in - (p ^ r : ℤ) • I), hi,
      (abs_sub (((2 : ℤ) • ((p ^ r : ℤ) • u)).coeffs i + ((2 : ℤ) • δ_b).coeffs i)
        ((((2 : ℤ) • δ_a) * s_in).coeffs i)).trans (add_le_add
        (abs_add_le (((2 : ℤ) • ((p ^ r : ℤ) • u)).coeffs i) (((2 : ℤ) • δ_b).coeffs i)) le_rfl),
      hup, hδ b_ms i, hmul]

private theorem quotient_digit_modEq {p e r : ℕ} (hp : 0 < p) (I δ : ℤ)
    (hδ : |δ| ≤ ((p ^ r - 1) / 2 : ℕ)) :
    let h := (p ^ r - 1) / 2
    let w := (((p ^ r : ℤ) * I + δ + (h : ℤ)) % (p ^ (e + r) : ℤ)).toNat
    ((w / p ^ r : ℕ) : ZMod (p ^ e)) = (I : ZMod (p ^ e)) := by
  intro h w
  have hpr : 0 < p ^ r := pow_pos hp r
  have hpe : 0 < p ^ e := pow_pos hp e
  have hper : 0 < p ^ (e + r) := pow_pos hp (e + r)
  let shift : ℕ := (δ + (h : ℤ)).toNat
  have hshift_z : (shift : ℤ) = δ + (h : ℤ) :=
    Int.toNat_of_nonneg (by linarith [neg_abs_le δ])
  have h2h : 2 * h ≤ p ^ r - 1 := Nat.mul_div_le (p ^ r - 1) 2
  have hshift_lt : shift < p ^ r := by
    have := le_abs_self δ
    omega
  let qI : ℕ := (I % (p ^ e : ℤ)).toNat
  have hqI_z : (qI : ℤ) = I % (p ^ e : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg I (by positivity))
  have hqI_lt : qI < p ^ e := by
    have hlt := Int.emod_lt_of_pos I (show (0 : ℤ) < (p ^ e : ℤ) by positivity)
    exact_mod_cast (show (qI : ℤ) < (p ^ e : ℤ) by linarith [hqI_z, hlt])
  have hw_eq : w = qI * p ^ r + shift := by
    have hmod_eq : ((p ^ r : ℤ) * I + δ + (h : ℤ)) % (p ^ (e + r) : ℤ) =
        ((qI * p ^ r + shift : ℕ) : ℤ) := by
      have hdiv : I = (p ^ e : ℤ) * (I / (p ^ e : ℤ)) + (qI : ℤ) := by
        rw [hqI_z]
        exact (Int.mul_ediv_add_emod I (p ^ e : ℤ)).symm
      rw [show (p ^ r : ℤ) * I + δ + (h : ℤ) =
            ((qI * p ^ r + shift : ℕ) : ℤ) + (p ^ (e + r) : ℤ) * (I / (p ^ e : ℤ)) by
          conv_lhs => rw [hdiv]
          push_cast
          rw [pow_add]
          linarith [hshift_z],
        Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by positivity) (by
        rw [pow_add]
        exact_mod_cast (show qI * p ^ r + shift < p ^ e * p ^ r by nlinarith))
    simp only [w, hmod_eq, Int.toNat_natCast]
  rw [hw_eq, show qI * p ^ r + shift = shift + qI * p ^ r from add_comm _ _,
    Nat.add_mul_div_right _ _ hpr, Nat.div_eq_of_lt hshift_lt, zero_add]
  rw [← Int.cast_natCast, hqI_z, ZMod.intCast_eq_intCast_iff]
  exact Int.mod_modEq I (p ^ e : ℤ)

/-! ### Stage 2: Exact Plaintext-Modulus Division and Digit Extraction -/

/-- Multiplies a BGV ciphertext by `(p : ZMod Q)⁻¹` to divide plaintext and noise by `p` under
`Nat.Coprime p Q`. -/
@[expose] def bgvDivPlain (p Q : ℕ) {d : ℕ} (ct : Ciphertext d Q) : Ciphertext d Q :=
  (p : ZMod Q)⁻¹ • ct

/-- Under `Nat.Coprime p Q`, if `ct.phase s = castPoly v` reduces modulo `p * t'` to `(p : ℤ) • m'`
and `∀ i, |v.coeffs i| ≤ B`, then `bgvDivPlain p Q ct` has phase `castPoly w` with `v = p • w`,
`castPoly (q := t') w = castPoly (q := t') m'`, and `∀ i, |w.coeffs i| ≤ B / p`. -/
theorem bgvDivPlain_phase_and_noise_le {d p t' Q B : ℕ} (hp : 0 < p) (hcop : Nat.Coprime p Q)
    (s : Negacyclic (ZMod Q) d) (ct : Ciphertext d Q) (v m' : Negacyclic ℤ d)
    (hph : ct.phase s = castPoly v)
    (hmod : castPoly (q := p * t') v = castPoly (q := p * t') ((p : ℤ) • m'))
    (hv : ∀ i, |v.coeffs i| ≤ B) :
    ∃ w : Negacyclic ℤ d,
      v = (p : ℤ) • w ∧
      (bgvDivPlain p Q ct).phase s = castPoly w ∧
      castPoly (q := t') w = castPoly (q := t') m' ∧
      ∀ i, |w.coeffs i| ≤ (B / p : ℕ) := by
  obtain ⟨K, hK⟩ := exists_quot_of_castPoly_eq (p * t') v ((p : ℤ) • m') hmod
  let w : Negacyclic ℤ d := m' + (t' : ℤ) • K
  have hvw : v = (p : ℤ) • w := by
    rw [hK]
    simp only [w, smul_add, smul_smul, Nat.cast_mul]
  refine ⟨w, hvw, ?_, by simp only [w, map_add, castPoly_smul_self, add_zero], fun i => ?_⟩
  · have hinv : (p : ZMod Q)⁻¹ * (p : ZMod Q) = 1 :=
      ZMod.inv_mul_of_unit _ (ZMod.isUnit_iff_coprime p Q |>.mpr hcop)
    rw [bgvDivPlain, Ciphertext.phase_smul, hph, hvw, castPoly_smul_nat, smul_smul, hinv, one_smul]
  · have h1 : (p : ℤ) * |w.coeffs i| ≤ (B : ℤ) := by
      have hi := hv i
      rw [hvw, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
        abs_of_nonneg (Int.natCast_nonneg p)] at hi
      exact hi
    rw [← Int.natCast_natAbs] at h1 ⊢
    exact Int.ofNat_le.mpr (Nat.le_div_iff_mul_le hp |>.mpr (by
      rw [mul_comm]
      exact_mod_cast h1))

private theorem abs_valMinAbs_smul_one_coeffs_le {d T : ℕ} [NeZero T] (x : ZMod T) (k : Fin d) :
    |(x.valMinAbs • (1 : Negacyclic ℤ d)).coeffs k| ≤ (T / 2 : ℕ) := by
  simp only [Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.smul_apply, smul_eq_mul]
  by_cases hk : k.val = 0
  · simpa only [hk, ↓reduceIte, mul_one, ← Int.natCast_natAbs] using
      Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le x)
  · simpa [hk] using Int.natCast_nonneg (T / 2)

/-- Computable `ℓ_∞` noise bound for Horner evaluation of an integer coefficient list of length `n`
(used with `cs.length = natDegree + 1`) with coefficients centered modulo `T`, using a single
`T_max`-scaled relinearization key. -/
@[expose] def bgvHornerNoise (d T T_max b ksLen kskBd B : ℕ) : ℕ → ℕ
  | 0 => T / 2
  | n + 1 =>
      d * B * bgvHornerNoise d T T_max b ksLen kskBd B n +
        T_max * ksLen * d * (2 ^ b - 1) * kskBd + T / 2

private theorem bgvHornerNoise_le_succ (d T T_max b ksLen kskBd B : ℕ) :
    ∀ n : ℕ, bgvHornerNoise d T T_max b ksLen kskBd B n ≤
      bgvHornerNoise d T T_max b ksLen kskBd B (n + 1)
  | 0 => Nat.le_add_left _ _
  | n + 1 => by
      have ih := bgvHornerNoise_le_succ d T T_max b ksLen kskBd B n
      simp only [bgvHornerNoise] at ih ⊢
      gcongr

private theorem bgvHornerNoise_mono {d T T_max b ksLen kskBd B n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    bgvHornerNoise d T T_max b ksLen kskBd B n₁ ≤
      bgvHornerNoise d T T_max b ksLen kskBd B n₂ :=
  monotone_nat_of_le_succ (bgvHornerNoise_le_succ d T T_max b ksLen kskBd B) h

private def bgvHornerCt {d Q : ℕ} (T b ksLen : ℕ) (rlk : KeySwitchKey d Q ksLen)
    (ct : Ciphertext d Q) : List ℤ → Ciphertext d Q
  | [] => ⟨0, 0⟩
  | [a] => ⟨0, castPoly ((a : ZMod T).valMinAbs • (1 : Negacyclic ℤ d))⟩
  | a :: cs =>
      ⟨0, castPoly ((a : ZMod T).valMinAbs • (1 : Negacyclic ℤ d))⟩ +
        mulRelin b ksLen rlk ct (bgvHornerCt T b ksLen rlk ct cs)

private theorem bgvHornerCt_phase_and_noise_le {d T T_max Q b ksLen kskBd B : ℕ}
    [NeZero T] [NeZero Q] (hdvd : T ∣ T_max) (hq : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) d) (rlk : KeySwitchKey d Q ksLen)
    (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (T_max : ℤ) • e_rlk j)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd)
    (ct : Ciphertext d Q) (v : Negacyclic ℤ d) (u : ℕ)
    (hph : ct.phase s = castPoly v)
    (hmod : castPoly (q := T) v = castPoly (q := T) ((u : ℤ) • (1 : Negacyclic ℤ d)))
    (hv : ∀ k, |v.coeffs k| ≤ B) :
    ∀ cs : List ℤ,
      ∃ w : Negacyclic ℤ d,
        (bgvHornerCt T b ksLen rlk ct cs).phase s = castPoly w ∧
        castPoly (q := T) w =
          castPoly (q := T) ((cs.foldr (fun a acc => a + (u : ℤ) * acc) 0) •
            (1 : Negacyclic ℤ d)) ∧
        ∀ k, |w.coeffs k| ≤ bgvHornerNoise d T T_max b ksLen kskBd B cs.length
  | [] => ⟨0, by simp [bgvHornerCt, Ciphertext.phase], by simp,
      fun k => by simpa [bgvHornerNoise] using Int.natCast_nonneg (T / 2)⟩
  | [a] =>
      ⟨(a : ZMod T).valMinAbs • (1 : Negacyclic ℤ d), by simp [bgvHornerCt, Ciphertext.phase], by
          simp only [List.foldr_cons, List.foldr_nil, mul_zero, add_zero, castPoly, mapPoly_smul,
            Int.coe_castRingHom, ZMod.coe_valMinAbs],
        fun k => (abs_valMinAbs_smul_one_coeffs_le (a : ZMod T) k).trans (by
          simp only [List.length_singleton, bgvHornerNoise]
          omega)⟩
  | a :: b₀ :: cs => by
      obtain ⟨w_acc, hph_acc, hm_acc, hbd_acc⟩ := bgvHornerCt_phase_and_noise_le hdvd hq s rlk
        e_rlk hrlk he_rlk ct v u hph hmod hv (b₀ :: cs)
      obtain ⟨m_div, hm_div⟩ := hdvd
      obtain ⟨hph_m, hm_m, hbd_m⟩ := mul_phase_and_noise_le (t := T) b ksLen (m_div * kskBd) B
        (bgvHornerNoise d T T_max b ksLen kskBd B (b₀ :: cs).length) hq s rlk
        (fun j => (m_div : ℤ) • e_rlk j)
        (by
          convert hrlk using 1
          funext j
          rw [smul_smul, ← Nat.cast_mul, ← hm_div])
        (fun j => abs_natSmul_coeffs_le (he_rlk j)) ct _ v w_acc _ _ hph hph_acc hmod hm_acc hv
        hbd_acc
      let w_a : Negacyclic ℤ d := (a : ZMod T).valMinAbs • (1 : Negacyclic ℤ d)
      obtain ⟨hph_s, hm_s, hbd_s⟩ := add_phase_and_noise_le (t := T) s ⟨0, castPoly w_a⟩ _ w_a _
        (castPoly (q := T) (a • (1 : Negacyclic ℤ d))) _ (by simp [Ciphertext.phase]) hph_m
        (by simp only [w_a, castPoly, mapPoly_smul, Int.coe_castRingHom, ZMod.coe_valMinAbs])
        hm_m (abs_valMinAbs_smul_one_coeffs_le (a : ZMod T)) hbd_m
      refine ⟨w_a + _, hph_s, ?_, fun k => (hbd_s k).trans_eq ?_⟩
      · rw [hm_s, ← map_mul, ← map_add]
        refine congrArg (castPoly (q := T)) ?_
        simp only [mul_smul_comm, mul_one, smul_smul, ← add_smul, List.foldr_cons]
        exact congrArg (· • (1 : Negacyclic ℤ d)) (by ring)
      · have htm : T * ksLen * d * (2 ^ b - 1) * (m_div * kskBd) =
            T_max * ksLen * d * (2 ^ b - 1) * kskBd := by
          rw [hm_div]
          ring
        simp only [List.length_cons, bgvHornerNoise]
        omega

/-- Computable `ℓ_∞` noise bound for `r`-step BGV digit extraction starting from plaintext modulus
`p ^ (e + r)` with input noise bound `B` and a single fixed `T_max`-scaled relinearization key. -/
@[expose] def bgvDigitExtractNoise (d p e T_max b ksLen kskBd : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | r + 1, B =>
      let T := p ^ (e + r + 1)
      let B_d := bgvHornerNoise d T T_max b ksLen kskBd B ((2 * (e + r + 1) - 1) * (p - 1) + 1)
      let B' := (B + B_d) / p
      bgvDigitExtractNoise d p e T_max b ksLen kskBd r B'

/-- Unexposed `r`-step BGV digit extraction: repeatedly evaluates `BFV.digitLiftPoly` via Horner's
rule, subtracts the lowest base-`p` digit, and divides by `p` via `bgvDivPlain`. -/
noncomputable def bgvDigitExtract {d Q : ℕ} (p e b ksLen : ℕ)
    (rlk : KeySwitchKey d Q ksLen) : ℕ → Ciphertext d Q → Ciphertext d Q
  | 0, ct => ct
  | r + 1, ct =>
      let T := p ^ (e + r + 1)
      let f := BFV.digitLiftPoly p (e + r + 1)
      let cs := (List.range (f.natDegree + 1)).map f.coeff
      let ct_d := bgvHornerCt T b ksLen rlk ct cs
      let ct_next := bgvDivPlain p Q (ct - ct_d)
      bgvDigitExtract p e b ksLen rlk r ct_next

/-- Phase invariant and `ℓ_∞` noise bound `bgvDigitExtractNoise` for `r`-step `bgvDigitExtract`
using a single fixed `T_max`-scaled relinearization key (`p ^ (e + r) ∣ T_max`, `Nat.Coprime p Q`).
Derives `NeZero Q` from `hp` and `hcop`. -/
theorem bgvDigitExtract_phase_and_noise_le {d Q p e T_max b ksLen kskBd : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime p Q) (hq : Q ≤ 2 ^ (ksLen * b))
    (s : Negacyclic (ZMod Q) d) (rlk : KeySwitchKey d Q ksLen)
    (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (hrlk : IsKSK b s (s ^ 2) rlk fun j => (T_max : ℤ) • e_rlk j)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd) :
    ∀ (r : ℕ) (u B : ℕ) (ct : Ciphertext d Q) (v : Negacyclic ℤ d),
      p ^ (e + r) ∣ T_max →
      ct.phase s = castPoly v →
      castPoly (q := p ^ (e + r)) v =
        castPoly (q := p ^ (e + r)) ((u : ℤ) • (1 : Negacyclic ℤ d)) →
      (∀ k, |v.coeffs k| ≤ B) →
      ∃ v' : Negacyclic ℤ d,
        (bgvDigitExtract p e b ksLen rlk r ct).phase s = castPoly v' ∧
        castPoly (q := p ^ e) v' =
          castPoly (q := p ^ e) (((u / p ^ r : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) ∧
        ∀ k, |v'.coeffs k| ≤ bgvDigitExtractNoise d p e T_max b ksLen kskBd r B
  | 0, u, B, ct, v, _, hph, hm, hv =>
      ⟨v, hph, by simpa using hm, by simpa [bgvDigitExtractNoise] using hv⟩
  | r + 1, u, B, ct, v, hdvd, hph, hm, hv => by
      let T := p ^ (e + r + 1)
      let T' := p ^ (e + r)
      have hQ : NeZero Q := ⟨fun h0 => hp.ne_one (by simpa [h0] using hcop)⟩
      have hT : NeZero T := ⟨pow_ne_zero _ hp.ne_zero⟩
      let f := BFV.digitLiftPoly p (e + r + 1)
      let cs := (List.range (f.natDegree + 1)).map f.coeff
      obtain ⟨w_d, hph_d, hm_d, hbd_d⟩ := bgvHornerCt_phase_and_noise_le (T := T) (T_max := T_max)
        hdvd hq s rlk e_rlk hrlk he_rlk ct v u hph hm hv cs
      have hm_d' : castPoly (q := T) w_d =
          castPoly (q := T) (((u % p : ℕ) : ℤ) • (1 : Negacyclic ℤ d)) := by
        rw [hm_d, show cs.foldr (fun a acc => a + (u : ℤ) * acc) 0 = f.eval (u : ℤ) from
          (Polynomial.eval_ofCoeffList (u : ℤ) cs).symm.trans
            (congrArg (Polynomial.eval (u : ℤ))
              (Polynomial.ofCoeffList_coeffsBelow (Nat.lt_succ_self f.natDegree)))]
        ext k
        simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_smul,
          Negacyclic.coeffs_one, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · simpa only [mul_one] using (ZMod.intCast_eq_intCast_iff _ _ T).mpr (by
            simpa [T, Int.natCast_emod] using BFV.eval_digitLiftPoly_modEq hp (e + r + 1) (u : ℤ))
        · simp
      have hB_d (k : Fin d) : |w_d.coeffs k| ≤
          bgvHornerNoise d T T_max b ksLen kskBd B ((2 * (e + r + 1) - 1) * (p - 1) + 1) :=
        (hbd_d k).trans (Int.ofNat_le.mpr (bgvHornerNoise_mono (by
          simpa [cs] using Nat.succ_le_succ (BFV.natDegree_digitLiftPoly_le p (e + r + 1)))))
      have hsub_mod : castPoly (q := p * T') (v - w_d) =
          castPoly (q := p * T') ((p : ℤ) • (((u / p : ℕ) : ℤ) • (1 : Negacyclic ℤ d))) := by
        have hT_eq : p * T' = T := by
          simp only [T, T', pow_succ]
          ring
        rw [hT_eq, map_sub,
          show castPoly (q := T) v = castPoly (q := T) ((u : ℤ) • (1 : Negacyclic ℤ d)) from hm,
          hm_d', ← map_sub]
        refine congrArg (castPoly (q := T)) ?_
        rw [← sub_smul, smul_smul, ← Int.ofNat_sub (Nat.mod_le u p)]
        exact congrArg (· • (1 : Negacyclic ℤ d)) (by
          exact_mod_cast (show u - u % p = p * (u / p) by
            have := Nat.div_add_mod u p
            omega))
      obtain ⟨w_next, _, hph_n, hm_n, hbd_n⟩ := bgvDivPlain_phase_and_noise_le hp.pos hcop s
        (ct - bgvHornerCt T b ksLen rlk ct cs) (v - w_d) _
        (by rw [Ciphertext.phase_sub, hph, hph_d, ← map_sub]) hsub_mod
        (fun k => (abs_sub _ _).trans (add_le_add (hv k) (hB_d k)))
      obtain ⟨v', hph', hm', hbd'⟩ := bgvDigitExtract_phase_and_noise_le hp hcop hq s rlk
        e_rlk hrlk he_rlk r (u / p)
        ((B + bgvHornerNoise d T T_max b ksLen kskBd B ((2 * (e + r + 1) - 1) * (p - 1) + 1)) / p)
        _ w_next (dvd_trans (pow_dvd_pow p (Nat.le_succ (e + r))) hdvd) hph_n hm_n hbd_n
      exact ⟨v', hph', by simpa only [Nat.div_div_eq_div_mul, ← pow_succ'] using hm', hbd'⟩

/-! ### Stage 3: Homomorphic Linear Phase and Full-Polynomial BGV Bootstrapping -/

/-- Worst-case `ℓ_∞` noise bound `T / 2 + d * (T / 2) * (T_bk / 2 + T_bk * B_bk)` for
`bgvHomLinearPhase`. -/
@[expose] def bgvHomLinearPhaseNoise (d T T_bk B_bk : ℕ) : ℕ :=
  T / 2 + d * (T / 2) * (T_bk / 2 + T_bk * B_bk)

/-- Homomorphic evaluation of the `i`-th linear-phase coefficient `b_val - (a * s_in)_i` modulo `T`
against a per-coefficient bootstrapping key `bk : Fin d → Ciphertext d Q` encrypting `s_in_j • 1`
under `s_out`, centering every scalar coefficient modulo `T` with `ZMod.valMinAbs`. -/
@[expose] def bgvHomLinearPhase {d Q : ℕ} (T : ℕ) (bk : Fin d → Ciphertext d Q)
    (a : Negacyclic ℤ d) (b_val : ZMod T) (i : Fin d) : Ciphertext d Q :=
  let c : Fin d → ℤ := fun j => (rotMatrix (castPoly (q := T) a).coeffs i j).valMinAbs
  ⟨0, castPoly (b_val.valMinAbs • (1 : Negacyclic ℤ d))⟩ -
    { mask := ∑ j : Fin d, (c j : ZMod Q) • (bk j).mask
      body := ∑ j : Fin d, (c j : ZMod Q) • (bk j).body }

/-- Phase invariant and `ℓ_∞` noise bound for `bgvHomLinearPhase`: holds modulo any divisor `T` of
the bootstrapping key's plaintext modulus `T_bk` (deriving `NeZero T` from `hdvd`). -/
theorem bgvHomLinearPhase_phase_and_noise_le {d Q T T_bk B_bk : ℕ} [NeZero T_bk]
    (hdvd : T ∣ T_bk) (s_in s_out : Negacyclic ℤ d)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, (bk j).phase (castPoly s_out) =
      castPoly (centerLiftPoly ((s_in.coeffs j : ZMod T_bk) •
        (1 : Negacyclic (ZMod T_bk) d)) + (T_bk : ℤ) • e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (a : Negacyclic ℤ d) (b_val : ZMod T) (i : Fin d) (u : ℤ)
    (hu : (u : ZMod T) = b_val - (castPoly (q := T) (a * s_in)).coeffs i) :
    ∃ v : Negacyclic ℤ d,
      (bgvHomLinearPhase T bk a b_val i).phase (castPoly s_out) = castPoly v ∧
      castPoly (q := T) v = castPoly (q := T) (u • (1 : Negacyclic ℤ d)) ∧
      ∀ k, |v.coeffs k| ≤ bgvHomLinearPhaseNoise d T T_bk B_bk := by
  have : NeZero T := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne T_bk) hdvd⟩
  let c : Fin d → ℤ := fun j => (rotMatrix (castPoly (q := T) a).coeffs i j).valMinAbs
  let w_j : Fin d → Negacyclic ℤ d := fun j =>
    centerLiftPoly ((s_in.coeffs j : ZMod T_bk) • (1 : Negacyclic (ZMod T_bk) d)) +
      (T_bk : ℤ) • e_bk j
  let v : Negacyclic ℤ d := b_val.valMinAbs • (1 : Negacyclic ℤ d) - ∑ j : Fin d, c j • w_j j
  refine ⟨v, ?_, ?_, fun k => ?_⟩
  · rw [bgvHomLinearPhase, Ciphertext.phase_sub]
    simp only [Ciphertext.phase, zero_mul, sub_zero, v, map_sub, Finset.sum_mul,
      ← Finset.sum_sub_distrib, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [smul_mul_assoc, ← smul_sub, ← Ciphertext.phase, hbk j,
      mapPoly_smul (Int.castRingHom (ZMod Q)) (c j), Int.coe_castRingHom]
  · obtain ⟨q_div, hq_div⟩ := hdvd
    have hw_mod (j k : Fin d) : ((w_j j).coeffs k : ZMod T) =
        ((s_in.coeffs j • (1 : Negacyclic ℤ d)).coeffs k : ZMod T) := by
      have h0 : ((T_bk : ℤ) : ZMod T) * ((e_bk j).coeffs k : ZMod T) = 0 := by
        simp [hq_div]
      simp only [w_j, Negacyclic.coeffs_add, Negacyclic.coeffs_smul, Negacyclic.coeffs_one,
        coeffs_centerLiftPoly, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add,
        Int.cast_mul, h0, add_zero]
      split_ifs
      · simpa only [mul_one, Int.cast_mul, Int.cast_one] using
          (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
            (dvd_trans (Int.natCast_dvd_natCast.mpr ⟨q_div, hq_div⟩)
              ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (ZMod.coe_valMinAbs _)))
      · simp
    ext k
    simp only [v, castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub,
      Negacyclic.coeffs_sum, Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_sub, Int.cast_sum]
    rw [Finset.sum_congr rfl (fun j _ => congrArg ((c j : ZMod T) * ·) (hw_mod j k)),
      ZMod.coe_valMinAbs]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, Int.cast_one, mul_one, Negacyclic.coeffs_smul,
        Negacyclic.coeffs_one, Pi.smul_apply, smul_eq_mul, c, hu, Negacyclic.coeffs_mul,
        negacyclicMul, Matrix.mulVec, dotProduct, castPoly, coeffs_mapPoly, Int.coe_castRingHom,
        ZMod.coe_valMinAbs, Int.cast_sum, Int.cast_mul]
      exact congrArg (b_val - ·) (Finset.sum_congr rfl fun x _ =>
        congrArg (· * (s_in.coeffs x : ZMod T)) (by
          simp only [rotMatrix, Matrix.of_apply]
          split_ifs <;> simp))
    · simp [hk]
  · refine (abs_sub _ _).trans (by
      simpa only [v, Negacyclic.coeffs_sub, Pi.sub_apply, bgvHomLinearPhaseNoise,
        Nat.cast_add] using
        add_le_add (abs_valMinAbs_smul_one_coeffs_le b_val k)
          ((Negacyclic.abs_sum_coeffs_le Finset.univ (fun j => c j • w_j j) k
            (B := fun _ => ((T / 2 : ℕ) : ℤ) * ((T_bk / 2 + T_bk * B_bk : ℕ) : ℤ))
            fun j _ => by
              rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
              exact mul_le_mul (Int.abs_eq_natAbs _ ▸ Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _))
                (abs_encrypt_phase_le _ (he_bk j) k)
                (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq
            (by simp [mul_assoc])))

/-- Single-coefficient BGV bootstrapping step for index `i`: evaluates the scaled linear phase
`b_sc_i + h` modulo `p ^ (e + r)`, strips `r` base-`p` digits via `bgvDigitExtract` to recover the
wrap quotient `I_i`, and subtracts `q₀_c • I_i` from the unscaled linear phase `b_ms_i` modulo
`p ^ e`. -/
noncomputable def bgvBootstrapCoeff {d Q : ℕ} (p e r b ksLen q₀ : ℕ)
    (rlk : KeySwitchKey d Q ksLen) (bk : Fin d → Ciphertext d Q)
    (a_ms b_ms a_sc b_sc : Negacyclic ℤ d) (i : Fin d) : Ciphertext d Q :=
  let h : ZMod (p ^ (e + r)) := (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))
  let q₀_c : ℤ := (q₀ : ZMod (p ^ e)).valMinAbs
  let ct_z' := bgvHomLinearPhase (p ^ (e + r)) bk a_sc (b_sc.coeffs i + h) i
  let ct_I := bgvDigitExtract p e b ksLen rlk r ct_z'
  let ct_z := bgvHomLinearPhase (p ^ e) bk a_ms (b_ms.coeffs i) i
  ct_z - (q₀_c : ZMod Q) • ct_I

/-- Per-coefficient phase invariant and `ℓ_∞` noise bound for `bgvBootstrapCoeff` (deriving
`NeZero Q` from `hp` and `hcop`). -/
theorem bgvBootstrapCoeff_phase_and_noise_le {d Q p e r b ksLen kskBd q₀ B_bk : ℕ}
    (hp : p.Prime) (hcop : Nat.Coprime p Q) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, (bk j).phase (castPoly s_out) =
      castPoly (centerLiftPoly ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d)) + (p ^ (e + r) : ℤ) • e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (a_ms b_ms a_sc b_sc u I δ : Negacyclic ℤ d) (i : Fin d) (m_i : ZMod (p ^ e))
    (hI : b_ms - a_ms * s_in = u + (q₀ : ℤ) • I)
    (hI' : b_sc - a_sc * s_in = (p ^ r : ℤ) • I + δ)
    (hδ_i : |δ.coeffs i| ≤ ((p ^ r - 1) / 2 : ℕ))
    (hu_mod : (u.coeffs i : ZMod (p ^ e)) = m_i) :
    ∃ v_i : Negacyclic ℤ d,
      (bgvBootstrapCoeff p e r b ksLen q₀ rlk bk a_ms b_ms a_sc b_sc i).phase (castPoly s_out) =
        castPoly v_i ∧
      castPoly (q := p ^ e) v_i = m_i • (1 : Negacyclic (ZMod (p ^ e)) d) ∧
      ∀ k, |v_i.coeffs k| ≤ bgvHomLinearPhaseNoise d (p ^ e) (p ^ (e + r)) B_bk +
        (q₀ : ZMod (p ^ e)).valMinAbs.natAbs *
          bgvDigitExtractNoise d p e (p ^ (e + r)) b ksLen kskBd r
            (bgvHomLinearPhaseNoise d (p ^ (e + r)) (p ^ (e + r)) B_bk) := by
  let h : ℕ := (p ^ r - 1) / 2
  let q₀_c : ℤ := (q₀ : ZMod (p ^ e)).valMinAbs
  have hT : NeZero (p ^ (e + r)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hpe : NeZero (p ^ e) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let w_i : ℕ := (((p ^ r : ℤ) * I.coeffs i + δ.coeffs i + (h : ℤ)) % (p ^ (e + r) : ℤ)).toNat
  have hw_mod : ((w_i : ℤ) : ZMod (p ^ (e + r))) =
      (b_sc.coeffs i + (h : ZMod (p ^ (e + r)))) -
        (castPoly (q := p ^ (e + r)) (a_sc * s_in)).coeffs i := by
    have h1 := congrArg (fun x : Negacyclic ℤ d => (x.coeffs i : ZMod (p ^ (e + r)))) hI'
    simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_add,
      Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h1
    have hwm : ((w_i : ℤ) : ZMod (p ^ (e + r))) =
        ((p ^ r : ℤ) * I.coeffs i + δ.coeffs i + (h : ℤ) : ZMod (p ^ (e + r))) := by
      rw [show (w_i : ℤ) = _ % (p ^ (e + r) : ℤ) from Int.toNat_of_nonneg (Int.emod_nonneg _
        (by exact_mod_cast (pow_pos hp.pos (e + r)).ne'))]
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
        (ZMod.intCast_eq_intCast_iff
          (((p ^ r : ℤ) * I.coeffs i + δ.coeffs i + (h : ℤ)) % (p ^ (e + r) : ℤ))
          ((p ^ r : ℤ) * I.coeffs i + δ.coeffs i + (h : ℤ)) (p ^ (e + r))).mpr (Int.mod_modEq _ _)
    rw [hwm, castPoly, coeffs_mapPoly]
    push_cast at h1 ⊢
    linear_combination -h1
  obtain ⟨v_z', hph_z', hm_z', hbd_z'⟩ := bgvHomLinearPhase_phase_and_noise_le (dvd_refl _)
    s_in s_out bk e_bk hbk he_bk a_sc (b_sc.coeffs i + (h : ZMod (p ^ (e + r)))) i (w_i : ℤ) hw_mod
  obtain ⟨v_I, hph_I, hm_I, hbd_I⟩ := bgvDigitExtract_phase_and_noise_le hp hcop hQ_len
    (castPoly s_out) rlk e_rlk hrlk he_rlk r w_i _ _ v_z' (dvd_refl _) hph_z' hm_z' hbd_z'
  obtain ⟨v_z, hph_z, hm_z, hbd_z⟩ := bgvHomLinearPhase_phase_and_noise_le
    (pow_dvd_pow p (Nat.le_add_right e r)) s_in s_out bk e_bk hbk he_bk a_ms (b_ms.coeffs i) i
    (b_ms.coeffs i - (a_ms * s_in).coeffs i) (Int.cast_sub _ _)
  refine ⟨v_z - q₀_c • v_I, ?_, ?_, fun k => ?_⟩
  · rw [bgvBootstrapCoeff, Ciphertext.phase_sub, Ciphertext.phase_smul, hph_z, hph_I, map_sub,
      mapPoly_smul (Int.castRingHom (ZMod Q)) q₀_c, Int.coe_castRingHom]
  · have hsub_u : b_ms.coeffs i - (a_ms * s_in).coeffs i - q₀ * I.coeffs i = u.coeffs i := by
      have hi := congrArg (fun x : Negacyclic ℤ d => x.coeffs i) hI
      simp only [Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi
      linarith
    rw [map_sub, hm_z, mapPoly_smul (Int.castRingHom (ZMod (p ^ e))) q₀_c, hm_I]
    ext k
    simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub,
      Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_mul, Int.cast_natCast, q₀_c, ZMod.coe_valMinAbs]
    split_ifs
    · have hdig := quotient_digit_modEq (e := e) (r := r) hp.pos (I.coeffs i) (δ.coeffs i) hδ_i
      simp only [mul_one, w_i, h] at hdig ⊢
      rw [hdig, ← hu_mod, ← hsub_u]
      push_cast
      ring
    · simp
  · exact (abs_sub _ _).trans (by
      simpa only [Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Nat.cast_add, Nat.cast_mul, abs_mul, Int.abs_eq_natAbs] using
        add_le_add (hbd_z k) (mul_le_mul_of_nonneg_left (hbd_I k) (Int.natCast_nonneg _)))

/-- Computable worst-case `ℓ_∞` noise bound for full-polynomial `bgvBootstrap`. -/
@[expose] def bgvBootstrapNoise (d p e r b ksLen kskBd B_bk q₀ : ℕ) : ℕ :=
  let T_bk := p ^ (e + r)
  let B_z' := bgvHomLinearPhaseNoise d T_bk T_bk B_bk
  let B_I := bgvDigitExtractNoise d p e T_bk b ksLen kskBd r B_z'
  let B_z := bgvHomLinearPhaseNoise d (p ^ e) T_bk B_bk
  d * (B_z + (q₀ : ZMod (p ^ e)).valMinAbs.natAbs * B_I)

/-- Full-polynomial BGV bootstrapping: switches `ct_in` to `q₀`, scales by `p ^ r / q₀`, extracts
each wrap quotient coefficient `I_i` via `bgvBootstrapCoeff`, and repacks with
`negacyclicMonomial i.val`. -/
noncomputable def bgvBootstrap {d q_in q₀ Q : ℕ} (p e r b ksLen : ℕ)
    (rlk : KeySwitchKey d Q ksLen) (bk : Fin d → Ciphertext d Q)
    (ct_in : Ciphertext d q_in) : Ciphertext d Q :=
  let ct_ms := modSwitch (p ^ e) q_in q₀ ct_in
  let a_ms := centerLiftPoly ct_ms.mask
  let b_ms := centerLiftPoly ct_ms.body
  let a_sc := roundScalePoly (p ^ r) q₀ a_ms
  let b_sc := roundScalePoly (p ^ r) q₀ b_ms
  let term : Fin d → Ciphertext d Q := fun i =>
    Ciphertext.mulConst (negacyclicMonomial i.val)
      (bgvBootstrapCoeff p e r b ksLen q₀ rlk bk a_ms b_ms a_sc b_sc i)
  { mask := ∑ i : Fin d, (term i).mask
    body := ∑ i : Fin d, (term i).body }

/-- Full-polynomial phase invariant and `ℓ_∞` noise bound for `bgvBootstrap` under valid
`p ^ (e + r)`-scaled relinearization and bootstrapping keys, `q₀ ≡ q_in [MOD p ^ e]`,
`Nat.Coprime p Q`, and the scaled quotient margin `hmargin` (deriving `NeZero Q` from `hp` and
`hcop`). -/
theorem bgvBootstrap_phase_and_noise_le {d q_in q₀ Q p e r b ksLen kskBd B_s B_in B_bk : ℕ}
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hp : p.Prime)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ d) (hs_in : ∀ k, |s_in.coeffs k| ≤ B_s)
    (rlk : KeySwitchKey d Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, (bk j).phase (castPoly s_out) =
      castPoly (centerLiftPoly ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d)) + (p ^ (e + r) : ℤ) • e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (v_in : Negacyclic ℤ d) (m : Negacyclic (ZMod (p ^ e)) d)
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm : castPoly (q := p ^ e) v_in = m) (hv_in : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_out : Negacyclic ℤ d,
      (bgvBootstrap (q₀ := q₀) p e r b ksLen rlk bk ct_in).phase (castPoly s_out) =
        castPoly v_out ∧
      castPoly (q := p ^ e) v_out = m ∧
      ∀ k, |v_out.coeffs k| ≤ bgvBootstrapNoise d p e r b ksLen kskBd B_bk q₀ := by
  let ct_ms := modSwitch (p ^ e) q_in q₀ ct_in
  let a_ms := centerLiftPoly ct_ms.mask
  let b_ms := centerLiftPoly ct_ms.body
  let a_sc := roundScalePoly (p ^ r) q₀ a_ms
  let b_sc := roundScalePoly (p ^ r) q₀ b_ms
  obtain ⟨u, I, δ, -, hu_mod, hu_bd, hI, hI', hδ_bd⟩ :=
    bgvModSwitchQuotient_exists (r := r) hq_in hq₀ hp.pos hmod s_in hs_in ct_in v_in m hph hm
      hv_in
  have hcoeff (i : Fin d) := bgvBootstrapCoeff_phase_and_noise_le hp hcop hQ_len s_in s_out rlk
    e_rlk hrlk he_rlk bk e_bk hbk he_bk a_ms b_ms a_sc b_sc u I δ i (m.coeffs i) hI hI'
    (by
      have hu_i : |u.coeffs i| ≤ (2 * (q₀ : ℤ) * B_in +
          (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ)) :=
        Int.le_ediv_of_mul_le (by positivity) (by linarith [hu_bd i])
      have hpr_u := mul_le_mul_of_nonneg_left hu_i (show (0 : ℤ) ≤ 2 * (p ^ r : ℤ) by positivity)
      exact le_of_mul_le_mul_left (by linarith [hδ_bd i, hpr_u, hmargin])
        (show (0 : ℤ) < 2 * (q₀ : ℤ) by positivity))
    (congrArg (fun x : Negacyclic (ZMod (p ^ e)) d => x.coeffs i) hu_mod)
  choose v hv_ph hv_mod hv_bd using hcoeff
  refine ⟨∑ i : Fin d, negacyclicMonomial i.val * v i, ?_, ?_, fun k => ?_⟩
  · rw [bgvBootstrap, Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Ciphertext.phase, Ciphertext.phase_mulConst, hv_ph i,
      ← mapPoly_negacyclicMonomial (Int.castRingHom (ZMod Q)) i.val]
    change castPoly (negacyclicMonomial i.val) * _ = _
    rw [← map_mul]
  · rw [map_sum]
    conv_rhs => rw [eq_sum_coeffs_smul_negacyclicMonomial m]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hv_mod i, mapPoly_negacyclicMonomial]
    simp only [mul_smul_comm, mul_one]
  · refine (Negacyclic.abs_sum_coeffs_le Finset.univ (fun i => negacyclicMonomial i.val * v i) k
      (B := fun _ => (bgvHomLinearPhaseNoise d (p ^ e) (p ^ (e + r)) B_bk +
        (q₀ : ZMod (p ^ e)).valMinAbs.natAbs *
          bgvDigitExtractNoise d p e (p ^ (e + r)) b ksLen kskBd r
            (bgvHomLinearPhaseNoise d (p ^ (e + r)) (p ^ (e + r)) B_bk) : ℕ))
      fun i _ => abs_negacyclicMonomial_mul_le i.val (hv_bd i) k).trans_eq ?_
    simp [bgvBootstrapNoise]

/-- Exact decryption correctness of full-polynomial `bgvBootstrap` under valid `p ^ (e + r)`-scaled
relinearization and bootstrapping keys, `q₀ ≡ q_in [MOD p ^ e]`, `Nat.Coprime p Q`, `hmargin`, and
`2 * bgvBootstrapNoise ... < Q`. -/
theorem bgvBootstrap_decrypt_eq {d q_in q₀ Q p e r b ksLen kskBd B_s B_in B_bk : ℕ}
    (hq_in : 0 < q_in) (hq₀ : 0 < q₀) (hp : p.Prime)
    (hmod : q₀ ≡ q_in [MOD p ^ e]) (hcop : Nat.Coprime p Q) (hQ_len : Q ≤ 2 ^ (ksLen * b))
    (s_in s_out : Negacyclic ℤ d) (hs_in : ∀ k, |s_in.coeffs k| ≤ B_s)
    (rlk : KeySwitchKey d Q ksLen) (e_rlk : Fin ksLen → Negacyclic ℤ d)
    (hrlk : IsKSK b (castPoly s_out) (castPoly s_out ^ 2) rlk
      (fun j => (p ^ (e + r) : ℤ) • e_rlk j))
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, (bk j).phase (castPoly s_out) =
      castPoly (centerLiftPoly ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d)) + (p ^ (e + r) : ℤ) • e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (v_in : Negacyclic ℤ d) (m : Negacyclic (ZMod (p ^ e)) d)
    (hph : ct_in.phase (castPoly (q := q_in) s_in) = castPoly (q := q_in) v_in)
    (hm : castPoly (q := p ^ e) v_in = m) (hv_in : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      2 * (p ^ r : ℤ) * ((2 * (q₀ : ℤ) * B_in +
        (q_in : ℤ) * (p ^ e : ℤ) * (1 + (d : ℤ) * B_s)) / (2 * (q_in : ℤ))) +
        (q₀ : ℤ) * (1 + ∑ l : Fin d, |s_in.coeffs l|) ≤
        2 * (q₀ : ℤ) * ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * bgvBootstrapNoise d p e r b ksLen kskBd B_bk q₀ < Q) :
    decrypt (p ^ e) (castPoly s_out) (bgvBootstrap (q₀ := q₀) p e r b ksLen rlk bk ct_in) = m := by
  have : NeZero Q := ⟨by omega⟩
  obtain ⟨v_out, hph_out, hm_out, hbd_out⟩ := bgvBootstrap_phase_and_noise_le hq_in hq₀ hp hmod
    hcop hQ_len s_in s_out hs_in rlk e_rlk hrlk he_rlk bk e_bk hbk he_bk ct_in v_in m hph hm hv_in
    hmargin
  exact decrypt_of_phase (castPoly s_out) _ v_out m hph_out hm_out fun i =>
    by linarith [hbd_out i]

/-- Power-of-two upper bound on `bgvHornerNoise`: if the degree-`1` bound fits within `2 ^ a` and
the per-step multiplier `d * B + 1` fits within `2 ^ c`, then for every degree `n : ℕ`,
`bgvHornerNoise d T T_max b ksLen kskBd B n ≤ 2 ^ (a + (n - 1) * c)`. -/
theorem bgvHornerNoise_le_pow {d T T_max b ksLen kskBd B a c : ℕ}
    (h1 : d * B * (T / 2) + (T_max * ksLen * d * (2 ^ b - 1) * kskBd + T / 2) ≤ 2 ^ a)
    (h2 : d * B + 1 ≤ 2 ^ c) :
    ∀ n : ℕ, bgvHornerNoise d T T_max b ksLen kskBd B n ≤ 2 ^ (a + (n - 1) * c)
  | 0 => by
      simp only [bgvHornerNoise, Nat.zero_sub, zero_mul, add_zero]
      omega
  | 1 => by simpa [bgvHornerNoise, add_assoc] using h1
  | n + 2 =>
      have hK : T_max * ksLen * d * (2 ^ b - 1) * kskBd + T / 2 ≤ 2 ^ a :=
        Nat.le_of_add_left_le h1
      calc bgvHornerNoise d T T_max b ksLen kskBd B (n + 2)
          = d * B * bgvHornerNoise d T T_max b ksLen kskBd B (n + 1) +
              (T_max * ksLen * d * (2 ^ b - 1) * kskBd + T / 2) := by
            simp [bgvHornerNoise, add_assoc]
        _ ≤ d * B * 2 ^ (a + n * c) + 2 ^ (a + n * c) := Nat.add_le_add
            (Nat.mul_le_mul_left _ (bgvHornerNoise_le_pow h1 h2 (n + 1)))
            (hK.trans (Nat.pow_le_pow_right (by decide) (by omega)))
        _ = (d * B + 1) * 2 ^ (a + n * c) := by ring
        _ ≤ 2 ^ c * 2 ^ (a + n * c) := Nat.mul_le_mul_right _ h2
        _ = 2 ^ (a + (n + 1) * c) := by
            rw [← pow_add, show c + (a + n * c) = a + (n + 1) * c by ring]

/-! ### Concrete Witnesses -/

private theorem witness_hQ_ok : 2 * bgvBootstrapNoise 2 2 1 3 32 84 1 1 17 < 2 ^ 2688 - 1 := by
  have h2add {a b : ℕ} (h : a < b) : 2 ^ a + 2 ^ a ≤ 2 ^ b :=
    (show 2 ^ a + 2 ^ a = 2 ^ (a + 1) by rw [pow_succ, mul_two]) ▸
      Nat.pow_le_pow_right (by decide) h
  have hB1 : (392 + bgvHornerNoise 2 16 16 32 84 1 392 8) / 2 < 2 ^ 110 := by
    norm_num [bgvHornerNoise]
  have hstep : ∀ {T B m a n k kT : ℕ}, T ≤ 16 → T / 2 = 2 ^ kT →
      a + (n - 1) * (m + 1) = k → B < 2 ^ m → m + kT + 1 < a → 44 ≤ m + kT + 1 → m < k →
      (B + bgvHornerNoise 2 T 16 32 84 1 B n) / 2 < 2 ^ k :=
    fun {T B m a n k kT} hT hkT hidx hB ha h44 hmk => by
      have hKT : 16 * 84 * 2 * (2 ^ 32 - 1) * 1 + T / 2 ≤ 2 ^ 44 :=
        (Nat.add_le_add (by simp : 16 * 84 * 2 * (2 ^ 32 - 1) * 1 ≤ 16 * 84 * 2 * 2 ^ 32)
          (by omega : T / 2 ≤ 8)).trans (by norm_num)
      have ha_pow : 2 * 2 ^ m * 2 ^ kT + 2 ^ 44 ≤ 2 ^ a := by
        rw [show 2 * 2 ^ m * 2 ^ kT = 2 ^ (m + kT + 1) by rw [mul_assoc, ← pow_add, ← pow_succ']]
        exact (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) h44) _).trans (h2add ha)
      have hH := bgvHornerNoise_le_pow (d := 2) (T := T) (T_max := 16) (b := 32) (ksLen := 84)
        (kskBd := 1) (B := B) (a := a) (c := m + 1)
        (by
          rw [← hkT] at ha_pow
          exact (Nat.add_le_add (Nat.mul_le_mul_right _
            (Nat.mul_le_mul_left 2 (Nat.le_of_lt hB))) hKT).trans ha_pow)
        ((Nat.succ_le_of_lt (Nat.mul_lt_mul_of_pos_left hB (by decide))).trans
          (by rw [← pow_succ'])) n
      rw [hidx] at hH
      exact Nat.div_lt_of_lt_mul (by
        linarith [Nat.add_lt_add_of_lt_of_le
          (hB.trans (Nat.pow_lt_pow_right (show 1 < 2 by decide) hmk)) hH])
  have hstep1 := hstep (T := 8) (m := 110) (a := 114) (n := 6) (k := 669) (kT := 2)
    (by decide) (by decide) (by decide) hB1 (by decide) (by decide) (by decide)
  have hstep2 := hstep (T := 4) (m := 669) (a := 672) (n := 4) (k := 2682) (kT := 1)
    (by decide) (by decide) (by decide) hstep1 (by decide) (by decide) (by decide)
  have h49 : 49 ≤ 2 ^ 2682 :=
    (by decide : 49 ≤ 2 ^ 6).trans (pow_le_pow_right₀ (by decide) (by decide : 6 ≤ 2682))
  have hfin : 2 * bgvBootstrapNoise 2 2 1 3 32 84 1 1 17 ≤ 2 ^ 2685 :=
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 2
      (Nat.add_le_add h49 (Nat.le_of_lt hstep2)))).trans_eq (by
        rw [← two_mul, ← mul_assoc, ← mul_assoc, show 2 * 2 * 2 = 2 ^ 3 by decide, ← pow_add,
          show 3 + 2682 = 2685 by decide])
  have h1 := h2add (a := 2685) (b := 2688) (by decide)
  have h2 : 1 < 2 ^ 2685 :=
    (by decide : 1 < 2 ^ 1).trans_le (pow_le_pow_right₀ (by decide) (by decide : 1 ≤ 2685))
  omega

-- Witness 1: Closed non-trivial instantiation at `d = 2, p = 2, e = 1, r = 3, q_in = 129, q₀ = 17`
-- (`q₀ ≡ q_in [MOD 2]`), odd `Q = 2 ^ 2688 - 1` (`Nat.Coprime 2 Q`), `b = 32, ksLen = 84`,
-- nonzero ternary `s_in = s_out = 1 - X`, non-constant `m = 1 + X`, nonzero noise `e_in = s`,
-- nonzero `ct_in` / `bk` / `rlk` masks, using `kskEncrypt` / `isKSK_kskEncrypt`.
private example :
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let m : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
    let msk_in : Negacyclic (ZMod 129) 2 := Negacyclic.ofCoeffs ![3, 5]
    let ct_in : Ciphertext 2 129 := encrypt 2 (castPoly s) msk_in s m
    let P (Q : ℕ) : Prop :=
      let msk : Negacyclic (ZMod Q) 2 := castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])
      let rlk : KeySwitchKey 2 Q 84 :=
        kskEncrypt 32 (castPoly s) (castPoly s ^ 2) (fun _ => msk) (fun _ => (16 : ℤ) • s)
      let bk : Fin 2 → Ciphertext 2 Q := fun j =>
        encrypt 16 (castPoly s) msk s ((s.coeffs j : ZMod 16) • 1)
      m.coeffs 0 = 1 ∧ m.coeffs 1 = 1 ∧
        2 * bgvBootstrapNoise 2 2 1 3 32 84 1 1 17 < Q ∧
        decrypt 2 (castPoly s) (bgvBootstrap (q₀ := 17) 2 1 3 32 84 rlk bk ct_in) = m
    P (2 ^ 2688 - 1) := by
  intro s m msk_in ct_in P
  suffices h : ∀ Q : ℕ, 2 * bgvBootstrapNoise 2 2 1 3 32 84 1 1 17 < Q →
      Nat.Coprime 2 Q → Q ≤ 2 ^ (84 * 32) → P Q from
    h (2 ^ 2688 - 1) witness_hQ_ok
      (Nat.coprime_two_left.mpr ⟨2 ^ 2687 - 1, by
        have : 0 < 2 ^ 2687 := pow_pos (by decide) 2687
        rw [show (2688 : ℕ) = 2687 + 1 from rfl, pow_succ']
        omega⟩)
      (by
        rw [show 84 * 32 = 2688 from rfl]
        exact Nat.sub_le _ _)
  intro Q hQ_ok hcop hQ_len
  dsimp only [P]
  have hs : ∀ k : Fin 2, |s.coeffs k| ≤ (1 : ℕ) := fun k => by fin_cases k <;> decide
  have hmargin :
      2 * (2 ^ 3 : ℤ) * ((2 * (17 : ℤ) * (3 : ℕ) +
        (129 : ℤ) * (2 ^ 1 : ℤ) * (1 + (2 : ℤ) * (1 : ℕ))) / (2 * (129 : ℤ))) +
        (17 : ℤ) * (1 + ∑ l : Fin 2, |s.coeffs l|) ≤
        2 * (17 : ℤ) * ((2 ^ 3 - 1) / 2 : ℕ) := by
    rw [Fin.sum_univ_two]
    norm_num [s]
  have hv_in : ∀ k : Fin 2, |(centerLiftPoly m + (2 : ℤ) • s).coeffs k| ≤ (3 : ℕ) :=
    fun k => by fin_cases k <;> decide
  exact ⟨rfl, rfl, hQ_ok, bgvBootstrap_decrypt_eq (q_in := 129) (q₀ := 17) (Q := Q) (p := 2)
    (e := 1) (r := 3) (b := 32) (ksLen := 84) (kskBd := 1) (B_s := 1) (B_in := 3) (B_bk := 1)
    (by decide) (by decide) Nat.prime_two (by decide) hcop hQ_len s s hs _ (fun _ => s)
    (isKSK_kskEncrypt 32 (castPoly s) (castPoly s ^ 2) _ _) (fun _ => hs) _ (fun _ => s)
    (fun j => phase_encrypt 16 (castPoly s) _ s _) (fun _ => hs) ct_in
    (centerLiftPoly m + (2 : ℤ) • s) m (phase_encrypt 2 (castPoly s) msk_in s m)
    (by
      rw [map_add, castPoly_centerLiftPoly]
      ext k
      fin_cases k <;> decide)
    hv_in hmargin hQ_ok⟩

-- Witness 2: Boundary check showing `2 * bgvBootstrapNoise < Q'` fails at odd `Q' = 65` alongside
-- an explicit noise-34 ciphertext whose `BGV.decrypt` flips `0` to `1`.
private example :
    let Q' := 65
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let ct_bad : Ciphertext 2 Q' := encrypt 2 (castPoly s) (Negacyclic.ofCoeffs ![3, 5])
      (Negacyclic.ofCoeffs ![17, 0]) 0
    ¬ (2 * bgvBootstrapNoise 2 2 1 3 16 1 1 1 17 < Q') ∧
      decrypt 2 (castPoly s) ct_bad ≠ 0 :=
  ⟨by decide +kernel, by decide +kernel⟩

end Cslib.Crypto.RLWE.BGV
