/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.RLWE.AsymModSwitch
public import CslibFrontier.Crypto.Computational.RLWE.BFV.DigitExtract
public import CslibFrontier.Init

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# End-to-End BFV Bootstrapping

Full-polynomial BFV bootstrapping for prime-power plaintext moduli `p ^ e` with `r`
noise-extraction digits and target ciphertext modulus `Q` satisfying `p ^ (e + r) ∣ Q`, combining
modulus switching, plaintext-`p ^ (e + r)` phase inner-product evaluation, and digit extraction
(background: [FanVercauteren2012], [GentryHaleviSmart2012b], [Gentry2009]).

1. **Modulus switching** (`bfvModSwitch_phase_le`): switches an input ciphertext
   `ct_in : Ciphertext d q_in` (plaintext modulus `p ^ e`, noise `v_in`) coefficientwise
   to `q₀ = p ^ (e + r)` via `ciphertextModSwitch`, reusing
   `ciphertextModSwitch_phase_error_le`.
2. **Homomorphic phase-coefficient evaluation** (`bfvHomCoeffPhase`, `bfvHomCoeffPhaseNoise`,
   `bfvHomCoeffPhase_phase_and_noise_le`): for each coefficient index `i : Fin d`, homomorphically
   evaluates the shifted decryption-phase coefficient
   `(ct_ms.body - ct_ms.mask * s_in)_i + ⌊(p ^ r - 1) / 2⌋` modulo `p ^ (e + r)` against a
   per-coefficient bootstrapping key `bk : Fin d → Ciphertext d Q` encrypting `s_in_j • 1` under
   `s_out`, with centered negacyclic rotation scalars and zero wrap-around scaling error under
   `p ^ (e + r) ∣ Q`.
3. **Digit extraction and full-polynomial repacking** (`bfvBootstrapCoeff`, `bfvBootstrap`,
   `bfvBootstrapNoise`, `bfvBootstrapCoeff_phase_and_noise_le`, `bfvBootstrap_phase_and_noise_le`,
   `bfvBootstrap_decrypt_eq`): strips the lowest `r` noise digits of each shifted coefficient via
   `bfvDigitExtract` and repacks the `d` outputs with `Ciphertext.mulConst (negacyclicMonomial
   i.val)`. `bfvBootstrap` applies `bfvBootstrapCoeff` at each `i : Fin d`, multiplies by
   `negacyclicMonomial i.val`, and sums the `mask` and `body` components because `Ciphertext`
   carries no `AddCommMonoid` instance.

## Scope

`bfvBootstrap` performs full-polynomial BFV bootstrapping for any prime-power plaintext modulus
`p ^ e` (with prime `p`, `r` noise-extraction digits, and `p ^ (e + r) ∣ Q`) by modulus-switching
`ct_in` to `p ^ (e + r)`, evaluating the `d` negacyclic decryption-phase coefficients modulo
`p ^ (e + r)` against a per-coefficient bootstrapping key `bk : Fin d → Ciphertext d Q`, stripping
the lowest `r` digits of each via `bfvDigitExtract`, and repacking with `X ^ i`. Correctness holds
for valid relinearization and bootstrapping keys, valid input `PhaseRel` and noise `v_in`, and the
modulus-switching margin `hmargin` bounding the switched noise by `⌊(p ^ r - 1) / 2⌋`. Only the
output noise bound formula `bfvBootstrapNoise d Q p e r B_bk P` is independent of `q_in` and `B_in`;
correctness depends on both through `hmargin` (and, for decryption, on
`2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q`). Because `⌊(p ^ r - 1) / 2⌋ = 0` when `r = 0`
or when `p = 2` and `r = 1`, while the rounding term `(1 + ∑ l, |s_in_l|) / 2` is at least `1 / 2`,
`hmargin` is unsatisfiable in those cases. The phase invariant holds for both self-bootstrapping
(`s_in = s_out`) and key-switching bootstrapping (`s_in ≠ s_out`).

Compared with existing modules, `CslibFrontier/Crypto/Computational/RLWE/BFV/DigitExtract.lean`
proves scalar digit extraction without modulus switching or homomorphic decryption,
`CslibFrontier/Crypto/Computational/RLWE/CKKS/Chebyshev.lean` handles homomorphic Chebyshev
polynomial evaluation for approximate CKKS ciphertexts, and
`CslibFrontier/Crypto/Computational/RLWE/SlotBatching/Linear.lean` provides prime-`t` SIMD
`CoeffToSlot` and `SlotToCoeff` transforms. Packed-slot `CoeffToSlot` and `SlotToCoeff` over
prime-power CRT slots, Chen–Han lowest-digit-removal polynomials, RNS/NTT execution, and
circular-security reductions for encrypting `s_in` under `s_out` are out of scope.

No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.BFV.bfvHomCoeffPhaseNoise`: computable `ℓ_∞` noise bound
  `d * (p ^ (e + r) / 2) * B_bk` for `bfvHomCoeffPhase`.
* `Cslib.Crypto.RLWE.BFV.bfvHomCoeffPhase`: homomorphic evaluation of the shifted `i`-th
  decryption-phase coefficient modulo `p ^ (e + r)` against `bk`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapNoise`: computable `ℓ_∞` noise bound formula
  `d * bfvDigitExtractNoise d Q p e r P (bfvHomCoeffPhaseNoise d p e r B_bk)` for `bfvBootstrap`
  (the formula itself does not depend on `q_in` or `B_in`).
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapCoeff`: unexposed single-coefficient BFV bootstrapping
  (modulus switch, `bfvHomCoeffPhase`, and `bfvDigitExtract`).
* `Cslib.Crypto.RLWE.BFV.bfvBootstrap`: unexposed full-polynomial BFV bootstrapping defined by
  applying `bfvBootstrapCoeff` to each `i : Fin d` and repacking with `negacyclicMonomial i.val`.

## Main results

* `Cslib.Crypto.RLWE.BFV.bfvModSwitch_phase_le`: phase identity and pointwise rational `ℓ_∞` noise
  bound (in terms of `|(v_in.coeffs i : ℚ)|`) for `ciphertextModSwitch (p ^ (e + r)) ct_in`.
* `Cslib.Crypto.RLWE.BFV.bfvHomCoeffPhase_phase_and_noise_le`: `PhaseRel` invariant and `ℓ_∞`
  noise bound `bfvHomCoeffPhaseNoise d p e r B_bk` for `bfvHomCoeffPhase`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrapCoeff_phase_and_noise_le`: single-coefficient `PhaseRel`
  invariant and `ℓ_∞` noise bound `bfvDigitExtractNoise d Q p e r P
  (bfvHomCoeffPhaseNoise d p e r B_bk)` for `bfvBootstrapCoeff`, under valid keys, input `PhaseRel`
  and pointwise noise `|v_in.coeffs i| ≤ B_in`, and `hmargin`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrap_phase_and_noise_le`: full-polynomial `PhaseRel` invariant
  and `ℓ_∞` noise bound `bfvBootstrapNoise d Q p e r B_bk P` for `bfvBootstrap`, under valid keys,
  input `PhaseRel` and noise `∀ k, |v_in.coeffs k| ≤ B_in`, and `hmargin`.
* `Cslib.Crypto.RLWE.BFV.bfvBootstrap_decrypt_eq`: exact decryption `decrypt (p ^ e)
  (castPoly s_out) (bfvBootstrap p e r P rlk bk ct_in) = m` under valid keys, input `PhaseRel` and
  noise, `hmargin`, `p ^ (e + r) ∣ Q`, and
  `2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q`.

## References

Background references only.

* [Junfeng Fan and Frederik Vercauteren, *Somewhat Practical Fully Homomorphic Encryption*,
  Cryptology ePrint Archive, Paper 2012/144, 2012][FanVercauteren2012].
* [Craig Gentry, *Fully Homomorphic Encryption Using Ideal Lattices*, Proceedings of the
  Forty-First Annual ACM Symposium on Theory of Computing, STOC '09, pp. 169--178, ACM,
  2009][Gentry2009].
* [Craig Gentry, Shai Halevi, and Nigel P. Smart, *Homomorphic Evaluation of the AES Circuit*,
  Advances in Cryptology -- CRYPTO 2012, Lecture Notes in Computer Science, vol. 7417,
  pp. 850--867, Springer, 2012 (full version: Cryptology ePrint Archive, Paper
  2012/099)][GentryHaleviSmart2012b].
-/

public section

namespace Cslib.Crypto.RLWE.BFV

open Cslib Cslib.Crypto Cslib.Crypto.RLWE Cslib.Negacyclic

/-! ### Modulus Switching to `p ^ (e + r)` -/

/-- Phase identity and pointwise rational `ℓ_∞` noise bound for modulus-switching a BFV ciphertext
from `q_in` (plaintext modulus `p ^ e`) to `p ^ (e + r)`. -/
theorem bfvModSwitch_phase_le {d q_in p e r : ℕ}
    (hq : 0 < q_in) (hp : 0 < p) (s_in : Negacyclic ℤ d)
    (ct_in : Ciphertext d q_in) (m : Negacyclic (ZMod (p ^ e)) d) (v_in : Negacyclic ℤ d)
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift m) v_in) :
    ∃ v_ms : Negacyclic ℤ d,
      (ciphertextModSwitch (p ^ (e + r)) ct_in).phase (castPoly s_in) =
        castPoly ((p ^ r : ℤ) • plainLift m + v_ms) ∧
      ∀ i, |(v_ms.coeffs i : ℚ)| ≤
        (p ^ (e + r) : ℚ) / q_in * |(v_in.coeffs i : ℚ)| +
          ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
          (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 := by
  have : NeZero (p ^ e) := ⟨(pow_pos hp e).ne'⟩
  let e_tot : Negacyclic ℤ d := (delta q_in (p ^ e) : ℤ) • plainLift m + v_in
  obtain ⟨e', he'_ph, he'_near⟩ := ciphertextModSwitch_phase_error_le (q' := p ^ (e + r)) hq s_in
    ct_in e_tot hphase
  refine ⟨e' - (p ^ r : ℤ) • plainLift m, by rw [he'_ph, add_sub_cancel], fun i => ?_⟩
  have hq0 : (q_in : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hdiv_nat : delta q_in (p ^ e) * p ^ e + q_in % p ^ e = q_in := by
    rw [delta, mul_comm, Nat.div_add_mod]
  have hdiv : (delta q_in (p ^ e) : ℚ) * p ^ e = q_in - (q_in % p ^ e : ℕ) :=
    eq_sub_of_add_eq (by exact_mod_cast hdiv_nat)
  set c₁ : ℚ := (p ^ (e + r) : ℚ) / q_in
  set c₂ : ℚ := ((p ^ r * (q_in % p ^ e) : ℕ) : ℚ) / q_in
  have hc₁ : 0 ≤ c₁ := div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
  have hc₂ : 0 ≤ c₂ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have heq : ((e' - (p ^ r : ℤ) • plainLift m).coeffs i : ℚ) =
      ((e'.coeffs i : ℚ) - c₁ * e_tot.coeffs i) +
        (c₁ * v_in.coeffs i - c₂ * (plainLift m).coeffs i) := by
    simp only [e_tot, c₁, c₂, Negacyclic.coeffs_sub, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Nat.cast_mul,
      Nat.cast_pow]
    field_simp [hq0]
    rw [pow_add]
    linear_combination (p ^ r : ℚ) * ((plainLift m).coeffs i : ℚ) * hdiv
  have h1 : |(e'.coeffs i : ℚ) - c₁ * e_tot.coeffs i| ≤
      (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 := by
    simpa [c₁] using he'_near i
  have h3 : |((plainLift m).coeffs i : ℚ)| ≤ ((p ^ e - 1 : ℕ) : ℚ) := by
    exact_mod_cast abs_plainLift_le m i
  have hsub := abs_sub (c₁ * (v_in.coeffs i : ℚ)) (c₂ * ((plainLift m).coeffs i : ℚ))
  rw [abs_mul, abs_mul, abs_of_nonneg hc₁, abs_of_nonneg hc₂] at hsub
  have hadd := abs_add_le ((e'.coeffs i : ℚ) - c₁ * e_tot.coeffs i)
    (c₁ * (v_in.coeffs i : ℚ) - c₂ * ((plainLift m).coeffs i : ℚ))
  rw [heq, Nat.cast_mul, mul_div_right_comm]
  linarith [mul_le_mul_of_nonneg_left h3 hc₂]

/-! ### Homomorphic Evaluation of Shifted Phase Coefficients -/

/-- Worst-case `ℓ_∞` noise bound `d * (p ^ (e + r) / 2) * B_bk` for `bfvHomCoeffPhase`. -/
@[expose] def bfvHomCoeffPhaseNoise (d p e r B_bk : ℕ) : ℕ :=
  d * (p ^ (e + r) / 2) * B_bk

/-- Homomorphic evaluation of the shifted `i`-th decryption-phase coefficient
`(ct_ms.body - ct_ms.mask * s_in)_i + ⌊(p ^ r - 1) / 2⌋` modulo `T = p ^ (e + r)`, given a
per-coefficient bootstrapping key `bk : Fin d → Ciphertext d Q` encrypting `s_in_j • 1` under
`s_out`. Mask coefficients from `rotMatrix ct_ms.mask.coeffs i j` are centered with
`ZMod.valMinAbs` before scaling `bk j`. -/
@[expose] def bfvHomCoeffPhase {d Q : ℕ} (p e r : ℕ)
    (bk : Fin d → Ciphertext d Q) (ct_ms : Ciphertext d (p ^ (e + r)))
    (i : Fin d) : Ciphertext d Q :=
  let T := p ^ (e + r)
  let h := (p ^ r - 1) / 2
  let b_i : ℕ := (ct_ms.body.coeffs i + (h : ZMod T)).val
  let c : Fin d → ℤ := fun j => (rotMatrix ct_ms.mask.coeffs i j).valMinAbs
  trivialCt T ((b_i : ℤ) • (1 : Negacyclic ℤ d)) -
    { mask := ∑ j : Fin d, (c j : ZMod Q) • (bk j).mask
      body := ∑ j : Fin d, (c j : ZMod Q) • (bk j).body }

/-- Phase invariant and `ℓ_∞` noise bound for `bfvHomCoeffPhase`: under `p ^ (e + r) ∣ Q`, the
output encrypts `((u : ZMod (p ^ (e + r))) • 1)` under `castPoly s_out` with noise at most
`bfvHomCoeffPhaseNoise d p e r B_bk` whenever `u` equals the shifted `i`-th phase coefficient
modulo `p ^ (e + r)`. -/
theorem bfvHomCoeffPhase_phase_and_noise_le {d Q p e r B_bk : ℕ}
    (hp : 0 < p) (hdvd : p ^ (e + r) ∣ Q) (s_in s_out : Negacyclic ℤ d)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_ms : Ciphertext d (p ^ (e + r))) (i : Fin d) (u : ℕ)
    (hu : (u : ZMod (p ^ (e + r))) =
      (ct_ms.phase (castPoly s_in)).coeffs i + (((p ^ r - 1) / 2 : ℕ) : ZMod (p ^ (e + r)))) :
    ∃ v_ip : Negacyclic ℤ d,
      PhaseRel (p ^ (e + r)) (castPoly s_out) (bfvHomCoeffPhase p e r bk ct_ms i)
        (plainLift ((u : ZMod (p ^ (e + r))) • (1 : Negacyclic (ZMod (p ^ (e + r))) d))) v_ip ∧
      ∀ k, |v_ip.coeffs k| ≤ bfvHomCoeffPhaseNoise d p e r B_bk := by
  let T := p ^ (e + r)
  have hT : NeZero T := ⟨(pow_pos hp (e + r)).ne'⟩
  let b_i : ℕ := (ct_ms.body.coeffs i + (((p ^ r - 1) / 2 : ℕ) : ZMod T)).val
  let c : Fin d → ℤ := fun j => (rotMatrix ct_ms.mask.coeffs i j).valMinAbs
  let M : Fin d → Negacyclic ℤ d := fun j =>
    plainLift ((s_in.coeffs j : ZMod T) • (1 : Negacyclic (ZMod T) d))
  let M_comb : Negacyclic ℤ d := (b_i : ℤ) • 1 - ∑ j : Fin d, c j • M j
  have hmod : castPoly (q := T) M_comb =
      castPoly (q := T) (plainLift ((u : ZMod T) • (1 : Negacyclic (ZMod T) d))) := by
    rw [castPoly_plainLift]
    ext k
    simp only [M_comb, M, castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_sub,
      Negacyclic.coeffs_sum, Negacyclic.coeffs_smul, Negacyclic.coeffs_one, coeffs_plainLift,
      Finset.sum_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub, Int.cast_sum,
      Int.cast_mul, Int.cast_natCast]
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceIte, mul_one, ZMod.natCast_zmod_val, b_i, c, ZMod.coe_valMinAbs, hu,
        Ciphertext.phase, Negacyclic.coeffs_sub, Negacyclic.coeffs_mul, Pi.sub_apply, negacyclicMul,
        Matrix.mulVec, dotProduct, castPoly, coeffs_mapPoly, Int.coe_castRingHom]
      ring
    · simp [hk]
  obtain ⟨K, hK⟩ := exists_quot_of_castPoly_eq T M_comb _ hmod
  refine ⟨-∑ j : Fin d, c j • e_bk j, ?_, fun k => ?_⟩
  · have hsum_ph : ({ mask := ∑ j : Fin d, (c j : ZMod Q) • (bk j).mask
                      body := ∑ j : Fin d, (c j : ZMod Q) • (bk j).body } : Ciphertext d Q).phase
        (castPoly s_out) =
        castPoly ((delta Q T : ℤ) • ∑ j : Fin d, c j • M j + ∑ j : Fin d, c j • e_bk j) := by
      simp only [Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib, map_add, map_sum]
      rw [Finset.smul_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hj := phaseRel_smul (c j) (hbk j)
      simpa [PhaseRel, Ciphertext.phase, smul_sub, smul_mul_assoc, map_add, M, T] using hj
    have hkill : castPoly (q := Q) ((delta Q T : ℤ) • ((T : ℤ) • K)) = 0 := by
      rw [castPoly_delta_mul_t, Nat.mod_eq_zero_of_dvd hdvd]
      simp
    rw [PhaseRel, bfvHomCoeffPhase, Ciphertext.phase_sub, phase_trivialCt]
    dsimp only
    rw [hsum_ph]
    calc castPoly ((delta Q T : ℤ) • ((b_i : ℤ) • 1)) -
          castPoly ((delta Q T : ℤ) • ∑ j : Fin d, c j • M j + ∑ j : Fin d, c j • e_bk j)
        = castPoly ((delta Q T : ℤ) • M_comb + -∑ j : Fin d, c j • e_bk j) := by
          simp only [M_comb, smul_sub, map_sub, map_add, map_neg]
          ring
      _ = _ := by rw [hK, smul_add, map_add, map_add, hkill, add_zero, map_add]
  · rw [Negacyclic.coeffs_neg, Pi.neg_apply, abs_neg]
    refine (Negacyclic.abs_sum_coeffs_le Finset.univ (fun j => c j • e_bk j) k
      (B := fun _ => ((T / 2 : ℕ) : ℤ) * (B_bk : ℤ)) fun j _ => ?_).trans_eq ?_
    · rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
      have hc : |c j| ≤ (T / 2 : ℕ) := by
        rw [Int.abs_eq_natAbs]
        exact Int.ofNat_le.mpr (ZMod.natAbs_valMinAbs_le _)
      exact mul_le_mul hc (he_bk j k) (abs_nonneg _) (Nat.cast_nonneg _)
    · simp [bfvHomCoeffPhaseNoise, mul_assoc, T]

/-! ### Single-Coefficient and Full-Polynomial BFV Bootstrapping -/

/-- Computable worst-case `ℓ_∞` noise bound formula for full-polynomial `bfvBootstrap`. Only this
bound formula is independent of `q_in` and `B_in`; correctness still depends on both via
`hmargin`. -/
@[expose] def bfvBootstrapNoise (d Q p e r B_bk : ℕ) (P : LeveledParams Q) : ℕ :=
  d * bfvDigitExtractNoise d Q p e r P (bfvHomCoeffPhaseNoise d p e r B_bk)

/-- Single-coefficient BFV bootstrapping: switches `ct_in` to `p ^ (e + r)`, evaluates the shifted
`i`-th decryption-phase coefficient homomorphically via `bfvHomCoeffPhase`, and strips the lowest
`r` noise digits via `bfvDigitExtract`. -/
noncomputable def bfvBootstrapCoeff {d q_in Q : ℕ} (p e r : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey d Q P.ksLen) (bk : Fin d → Ciphertext d Q)
    (ct_in : Ciphertext d q_in) (i : Fin d) : Ciphertext d Q :=
  let ct_ms := ciphertextModSwitch (p ^ (e + r)) ct_in
  bfvDigitExtract d Q p e r P rlk (bfvHomCoeffPhase p e r bk ct_ms i)

/-- Full-polynomial BFV bootstrapping: applies `bfvBootstrapCoeff` to each coefficient index
`i : Fin d`, multiplies by `negacyclicMonomial i.val`, and sums the `mask` and `body`
components. -/
noncomputable def bfvBootstrap {d q_in Q : ℕ} (p e r : ℕ) (P : LeveledParams Q)
    (rlk : KeySwitchKey d Q P.ksLen) (bk : Fin d → Ciphertext d Q)
    (ct_in : Ciphertext d q_in) : Ciphertext d Q :=
  let term : Fin d → Ciphertext d Q := fun i =>
    Ciphertext.mulConst (negacyclicMonomial i.val) (bfvBootstrapCoeff p e r P rlk bk ct_in i)
  { mask := ∑ i : Fin d, (term i).mask
    body := ∑ i : Fin d, (term i).body }

/-- Single-coefficient `PhaseRel` invariant and `ℓ_∞` noise bound for `bfvBootstrapCoeff` under
valid relinearization and bootstrapping keys, input `PhaseRel` and pointwise noise
`|v_in.coeffs i| ≤ B_in`, `p ^ (e + r) ∣ Q`, and the modulus-switching margin `hmargin` (which is
unsatisfiable when `r = 0`, or when `p = 2` and `r = 1`). -/
theorem bfvBootstrapCoeff_phase_and_noise_le {d q_in Q p e r B_in B_bk : ℕ} [NeZero Q]
    (hq : 0 < q_in) (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs_out : ∀ k, |s_out.coeffs k| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (m : Negacyclic (ZMod (p ^ e)) d) (v_in : Negacyclic ℤ d)
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift m) v_in)
    (i : Fin d) (hv : |v_in.coeffs i| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_i : Negacyclic ℤ d,
      PhaseRel (p ^ e) (castPoly s_out) (bfvBootstrapCoeff p e r P rlk bk ct_in i)
        (plainLift (m.coeffs i • (1 : Negacyclic (ZMod (p ^ e)) d))) v_i ∧
      ∀ k, |v_i.coeffs k| ≤
        bfvDigitExtractNoise d Q p e r P (bfvHomCoeffPhaseNoise d p e r B_bk) := by
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨v_ms, hms_ph, hms_bd⟩ := bfvModSwitch_phase_le (r := r) hq hp.pos s_in ct_in m v_in
    hphase
  set h := (p ^ r - 1) / 2
  have hv_le : |v_ms.coeffs i| ≤ (h : ℤ) := by
    have hvq : |(v_in.coeffs i : ℚ)| ≤ B_in := by exact_mod_cast hv
    have hc₁ : 0 ≤ (p ^ (e + r) : ℚ) / q_in :=
      div_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (Nat.cast_nonneg _)
    have hms_q : |(v_ms.coeffs i : ℚ)| ≤ (h : ℚ) := by
      linarith [hms_bd i, mul_le_mul_of_nonneg_left hvq hc₁, hmargin]
    exact_mod_cast hms_q
  have hpr : 0 < p ^ r := pow_pos hp.pos r
  let shift : ℕ := (v_ms.coeffs i + (h : ℤ)).toNat
  have hshift_z : (shift : ℤ) = v_ms.coeffs i + (h : ℤ) :=
    Int.toNat_of_nonneg (by linarith [neg_abs_le (v_ms.coeffs i)])
  have hshift_lt : shift < p ^ r := by
    have := le_abs_self (v_ms.coeffs i)
    omega
  let u_i : ℕ := (m.coeffs i).val * p ^ r + shift
  have hu : (u_i : ZMod (p ^ (e + r))) =
      ((ciphertextModSwitch (p ^ (e + r)) ct_in).phase (castPoly s_in)).coeffs i +
        (h : ZMod (p ^ (e + r))) := by
    have hi := congrArg (fun x => x.coeffs i) hms_ph
    simp only [castPoly, coeffs_mapPoly, Int.coe_castRingHom, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, coeffs_plainLift, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] at hi
    rw [hi]
    have hsz : (shift : ZMod (p ^ (e + r))) = (v_ms.coeffs i : ZMod (p ^ (e + r))) + h := by
      have := congrArg (Int.cast (R := ZMod (p ^ (e + r)))) hshift_z
      simpa using this
    simp only [u_i, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, hsz]
    ring
  have hdiv : u_i / p ^ r = (m.coeffs i).val := by
    rw [show u_i = shift + (m.coeffs i).val * p ^ r from add_comm _ _,
      Nat.add_mul_div_right _ _ hpr, Nat.div_eq_of_lt hshift_lt, zero_add]
  have hip := bfvHomCoeffPhase_phase_and_noise_le hp.pos hdvd s_in s_out bk e_bk hbk he_bk
    (ciphertextModSwitch (p ^ (e + r)) ct_in) i u_i hu
  have hex := bfvDigitExtract_phase_and_noise_le (e := e) hp P s_out rlk e_rlk hs_out hrlk
    he_rlk r u_i (bfvHomCoeffPhaseNoise d p e r B_bk) _ hdvd hip
  simpa [bfvBootstrapCoeff, hdiv, ZMod.natCast_zmod_val] using hex

/-- Full-polynomial `PhaseRel` invariant and `ℓ_∞` noise bound for `bfvBootstrap` under valid
relinearization and bootstrapping keys, input `PhaseRel` and noise `∀ k, |v_in.coeffs k| ≤ B_in`,
`p ^ (e + r) ∣ Q`, and `hmargin` (unsatisfiable when `r = 0`, or when `p = 2` and `r = 1`). Only
the output noise bound formula `bfvBootstrapNoise d Q p e r B_bk P` is independent of `q_in` and
`B_in`; correctness depends on both through `hmargin`. -/
theorem bfvBootstrap_phase_and_noise_le {d q_in Q p e r B_in B_bk : ℕ} [NeZero Q]
    (hq : 0 < q_in) (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs_out : ∀ k, |s_out.coeffs k| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (m : Negacyclic (ZMod (p ^ e)) d) (v_in : Negacyclic ℤ d)
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift m) v_in)
    (hv : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ)) :
    ∃ v_out : Negacyclic ℤ d,
      PhaseRel (p ^ e) (castPoly s_out) (bfvBootstrap p e r P rlk bk ct_in) (plainLift m) v_out ∧
      ∀ k, |v_out.coeffs k| ≤ bfvBootstrapNoise d Q p e r B_bk P := by
  have hall := fun i => bfvBootstrapCoeff_phase_and_noise_le (e := e) (r := r) hq hp hdvd P s_in
    s_out rlk e_rlk hs_out hrlk he_rlk bk e_bk hbk he_bk ct_in m v_in hphase i (hv i) hmargin
  choose v hv_ph hv_bd using hall
  refine ⟨∑ i : Fin d, negacyclicMonomial i.val * v i, ?_, fun k => ?_⟩
  · have hm : plainLift m = ∑ i : Fin d,
        negacyclicMonomial i.val * plainLift (m.coeffs i • (1 : Negacyclic (ZMod (p ^ e)) d)) := by
      conv_lhs => rw [eq_sum_coeffs_smul_negacyclicMonomial (plainLift m)]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hpl : plainLift (m.coeffs i • (1 : Negacyclic (ZMod (p ^ e)) d)) =
          (plainLift m).coeffs i • (1 : Negacyclic ℤ d) := by
        ext k
        simp only [coeffs_plainLift, Negacyclic.coeffs_smul, Negacyclic.coeffs_one, Pi.smul_apply,
          smul_eq_mul]
        split_ifs <;> simp
      rw [hpl, mul_smul_comm, mul_one]
    rw [PhaseRel, bfvBootstrap, Ciphertext.phase, Finset.sum_mul, ← Finset.sum_sub_distrib, hm,
      Finset.smul_sum, map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Ciphertext.phase, Ciphertext.phase_mulConst, hv_ph i,
      ← mapPoly_negacyclicMonomial (Int.castRingHom (ZMod Q)) i.val]
    change castPoly (negacyclicMonomial i.val) * _ = _
    rw [← map_mul, mul_add, mul_smul_comm, map_add]
  · refine (Negacyclic.abs_sum_coeffs_le Finset.univ (fun i => negacyclicMonomial i.val * v i) k
      (B := fun _ =>
        (bfvDigitExtractNoise d Q p e r P (bfvHomCoeffPhaseNoise d p e r B_bk) : ℤ))
      fun i _ => abs_negacyclicMonomial_mul_le i.val (hv_bd i) k).trans_eq ?_
    simp [bfvBootstrapNoise]

/-- Exact decryption correctness of full-polynomial `bfvBootstrap`: under valid relinearization and
bootstrapping keys, input `PhaseRel` and noise `∀ k, |v_in.coeffs k| ≤ B_in`, the modulus-switching
margin `hmargin` (unsatisfiable when `r = 0`, or when `p = 2` and `r = 1`), `p ^ (e + r) ∣ Q`, and
`2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q`, decrypting the bootstrapped ciphertext under
`castPoly s_out` recovers `m : Negacyclic (ZMod (p ^ e)) d`. -/
theorem bfvBootstrap_decrypt_eq {d q_in Q p e r B_in B_bk : ℕ}
    (hq : 0 < q_in) (hp : p.Prime) (hdvd : p ^ (e + r) ∣ Q) (P : LeveledParams Q)
    (s_in s_out : Negacyclic ℤ d)
    (rlk : KeySwitchKey d Q P.ksLen) (e_rlk : Fin P.ksLen → Negacyclic ℤ d)
    (hs_out : ∀ k, |s_out.coeffs k| ≤ P.secretBd)
    (hrlk : IsKSK P.b (castPoly s_out) (castPoly s_out ^ 2) rlk e_rlk)
    (he_rlk : ∀ j k, |(e_rlk j).coeffs k| ≤ P.kskBd)
    (bk : Fin d → Ciphertext d Q) (e_bk : Fin d → Negacyclic ℤ d)
    (hbk : ∀ j, PhaseRel (p ^ (e + r)) (castPoly s_out) (bk j)
      (plainLift ((s_in.coeffs j : ZMod (p ^ (e + r))) •
        (1 : Negacyclic (ZMod (p ^ (e + r))) d))) (e_bk j))
    (he_bk : ∀ j k, |(e_bk j).coeffs k| ≤ B_bk)
    (ct_in : Ciphertext d q_in) (m : Negacyclic (ZMod (p ^ e)) d) (v_in : Negacyclic ℤ d)
    (hphase : PhaseRel (p ^ e) (castPoly s_in) ct_in (plainLift m) v_in)
    (hv : ∀ k, |v_in.coeffs k| ≤ B_in)
    (hmargin :
      (p ^ (e + r) : ℚ) / q_in * B_in +
        ((p ^ r * (q_in % p ^ e) * (p ^ e - 1) : ℕ) : ℚ) / q_in +
        (1 + ∑ l : Fin d, |(s_in.coeffs l : ℚ)|) / 2 ≤ ((p ^ r - 1) / 2 : ℕ))
    (hQ : 2 * p ^ e * bfvBootstrapNoise d Q p e r B_bk P < Q) :
    decrypt (p ^ e) (castPoly s_out) (bfvBootstrap p e r P rlk bk ct_in) = m := by
  have : NeZero Q := ⟨by omega⟩
  have : NeZero (p ^ e) := ⟨pow_ne_zero e hp.ne_zero⟩
  obtain ⟨v_out, hph, hv_out⟩ := bfvBootstrap_phase_and_noise_le hq hp hdvd P s_in s_out rlk e_rlk
    hs_out hrlk he_rlk bk e_bk hbk he_bk ct_in m v_in hphase hv hmargin
  have hpe_dvd : p ^ e ∣ Q := dvd_trans (pow_dvd_pow p (Nat.le_add_right e r)) hdvd
  refine decrypt_correct_of_nat_bound (castPoly s_out) _ m v_out hph hv_out ?_
  rw [Nat.mod_eq_zero_of_dvd hpe_dvd]
  simpa [mul_assoc] using hQ

/-! ### Concrete Witnesses -/

-- Joint-satisfiability instantiation at `d = 2, p = 2, e = 1, r = 3` (`q₀ = 16`, `p ^ r = 8`,
-- `h = 3`), odd input modulus `q_in = 33` (nonzero `q_in % 2 = 1`), `Q = 2 ^ 1024` (`16 ∣ Q`),
-- `b = 4, ksLen = 256`, nonzero ternary `s_in = s_out = 1 - X`, non-constant plaintext
-- `m = 1 + X`, nonzero mask `3 + 5 X`, and nonzero `B_in = B_bk = secretBd = kskBd = 1`.
-- Directly discharges the computable noise guard `2 * 2 * bfvBootstrapNoise ... < Q` and the
-- `bfvModSwitch` margin, and instantiates `bfvBootstrap_decrypt_eq`.
private example :
    ∃ (Q : ℕ) (hdec_Q : Q ≤ 2 ^ (256 * 4)), Q = 2 ^ 1024 ∧
      let P : LeveledParams Q := ⟨4, 256, 1, 1, hdec_Q⟩
      let q_in := 33
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
      let m : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
      let msk_in : Negacyclic (ZMod q_in) 2 := Negacyclic.ofCoeffs ![3, 5]
      let msk : Negacyclic (ZMod Q) 2 := castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])
      let rlk : KeySwitchKey 2 Q 256 :=
        kskEncrypt 4 (castPoly s) (castPoly s ^ 2) (fun _ => msk) (fun _ => s)
      let bk : Fin 2 → Ciphertext 2 Q := fun j =>
        encrypt 16 (castPoly s) msk s ((s.coeffs j : ZMod 16) • 1)
      let ct_in : Ciphertext 2 q_in := encrypt 2 (castPoly s) msk_in s m
      m.coeffs 0 = 1 ∧ m.coeffs 1 = 1 ∧
        2 * 2 ^ 1 * bfvBootstrapNoise 2 Q 2 1 3 1 P < Q ∧
        decrypt 2 (castPoly s) (bfvBootstrap 2 1 3 P rlk bk ct_in) = m := by
  have hQ_ok : 2 * 2 ^ 1 * bfvBootstrapNoise 2 (2 ^ 1024) 2 1 3 1
      ⟨4, 256, 1, 1, by rw [show 256 * 4 = 1024 from rfl]⟩ < 2 ^ 1024 := by decide +kernel
  have hdec0 : 2 ^ 1024 ≤ 2 ^ (256 * 4) := by rw [show 256 * 4 = 1024 from rfl]
  have hdvd : 2 ^ (1 + 3) ∣ 2 ^ 1024 :=
    ⟨2 ^ 1020, by rw [show 2 ^ (1 + 3) = 2 ^ 4 from rfl, ← pow_add]⟩
  have hgen : ∀ (Q : ℕ) (hdec_Q : Q ≤ 2 ^ (256 * 4)),
      let P : LeveledParams Q := ⟨4, 256, 1, 1, hdec_Q⟩
      2 ^ (1 + 3) ∣ Q → 2 * 2 ^ 1 * bfvBootstrapNoise 2 Q 2 1 3 1 P < Q →
      let q_in := 33
      let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
      let m : Negacyclic (ZMod 2) 2 := Negacyclic.ofCoeffs ![1, 1]
      let msk_in : Negacyclic (ZMod q_in) 2 := Negacyclic.ofCoeffs ![3, 5]
      let msk : Negacyclic (ZMod Q) 2 := castPoly (Negacyclic.ofCoeffs ![(3 : ℤ), 5])
      let rlk : KeySwitchKey 2 Q 256 :=
        kskEncrypt 4 (castPoly s) (castPoly s ^ 2) (fun _ => msk) (fun _ => s)
      let bk : Fin 2 → Ciphertext 2 Q := fun j =>
        encrypt 16 (castPoly s) msk s ((s.coeffs j : ZMod 16) • 1)
      let ct_in : Ciphertext 2 q_in := encrypt 2 (castPoly s) msk_in s m
      m.coeffs 0 = 1 ∧ m.coeffs 1 = 1 ∧
        2 * 2 ^ 1 * bfvBootstrapNoise 2 Q 2 1 3 1 P < Q ∧
        decrypt 2 (castPoly s) (bfvBootstrap 2 1 3 P rlk bk ct_in) = m := by
    intro Q hdec_Q P hdv hQ q_in s m msk_in msk rlk bk ct_in
    have hs : ∀ k : Fin 2, |s.coeffs k| ≤ (1 : ℕ) := fun k => by
      fin_cases k <;> decide
    have hrlk : IsKSK P.b (castPoly s) (castPoly s ^ 2) rlk (fun _ => s) :=
      isKSK_kskEncrypt 4 (castPoly s) (castPoly s ^ 2) (fun _ => msk) (fun _ => s)
    have hbk : ∀ j : Fin 2, PhaseRel 16 (castPoly s) (bk j)
        (plainLift ((s.coeffs j : ZMod 16) • (1 : Negacyclic (ZMod 16) 2))) s :=
      fun j => phase_encrypt 16 (castPoly s) msk s _
    have hmargin :
        (2 ^ (1 + 3) : ℚ) / q_in * (1 : ℕ) +
          ((2 ^ 3 * (q_in % 2 ^ 1) * (2 ^ 1 - 1) : ℕ) : ℚ) / q_in +
          (1 + ∑ l : Fin 2, |(s.coeffs l : ℚ)|) / 2 ≤ ((2 ^ 3 - 1) / 2 : ℕ) := by
      rw [Fin.sum_univ_two]
      dsimp only [q_in, s]
      norm_num
    exact ⟨rfl, rfl, hQ, bfvBootstrap_decrypt_eq (e := 1) (r := 3) (B_in := 1) (B_bk := 1)
      (by decide : 0 < q_in) Nat.prime_two hdv P s s rlk (fun _ => s) hs hrlk (fun _ => hs)
      bk (fun _ => s) hbk (fun _ => hs) ct_in m s (phase_encrypt 2 (castPoly s) msk_in s m)
      hs hmargin hQ⟩
  exact ⟨2 ^ 1024, hdec0, rfl, hgen (2 ^ 1024) hdec0 hdvd hQ_ok⟩

-- Concrete boundary checks: evaluates `bfvHomCoeffPhaseNoise` at `d = 2, p = 2, e = 1, r = 3,
-- B_bk = 1`, verifies that `Q' = 64` (`16 ∣ Q'`) violates the `decrypt_correct_of_nat_bound`
-- threshold `2 * 2 ^ 1 * bfvBootstrapNoise ... < Q'` (not `hmargin`), and exhibits a ciphertext at
-- `Q' = 64` encrypting `0` with noise `16 ≤ bfvBootstrapNoise ...` whose decryption fails
-- (`decrypt 2 (castPoly s) ct_bad ≠ 0`).
private example :
    let Q' := 64
    let P' : LeveledParams Q' := ⟨4, 2, 1, 1, by decide⟩
    let s : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![1, -1]
    let v_bad : Negacyclic ℤ 2 := Negacyclic.ofCoeffs ![16, 0]
    let ct_bad : Ciphertext 2 Q' := encrypt 2 (castPoly s) (Negacyclic.ofCoeffs ![3, 5]) v_bad 0
    bfvHomCoeffPhaseNoise 2 2 1 3 1 = 16 ∧
      ¬ (2 * 2 ^ 1 * bfvBootstrapNoise 2 Q' 2 1 3 1 P' < Q') ∧
      (∀ k : Fin 2, |v_bad.coeffs k| ≤ bfvBootstrapNoise 2 Q' 2 1 3 1 P') ∧
      decrypt 2 (castPoly s) ct_bad ≠ 0 := by
  intro Q' P' s v_bad ct_bad
  refine ⟨by decide, by decide +kernel, fun k => ?_, ?_⟩
  · fin_cases k <;> decide +kernel
  · decide +kernel

end Cslib.Crypto.RLWE.BFV
