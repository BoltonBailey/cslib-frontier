/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rasoul Akhavan Mahdavi
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt
public import CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Smudging
public import CslibFrontier.Crypto.Protocols.SecretSharing.Shamir.Interpolation
public import CslibFrontier.Crypto.Protocols.ThresholdRSA
public import CslibFrontier.Probability.IID.Fintype

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Shamir Threshold BFV and BGV Decryption and Smudging Simulation

Defines and analyzes 1-round, coalition-independent `(k + 1)`-of-`n` Shamir threshold BFV and BGV
decryption with integer denominator clearing `Δ = n!` over `Negacyclic (ZMod q) d` (prime `q`,
`k < n < q`, `Nat.Coprime (Nat.factorial n) t`), together with unconditional multi-ciphertext
static-passive polynomial-smudging simulation. Background: Shamir secret sharing [Shamir1979],
integer `n!` denominator clearing for Lagrange coefficients [Shoup2000Threshold], and 1-round
threshold decryption via noise smudging [AsharovJainLopezAltTromerVaikuntanathanWichs2012,
BonehGennaroGoldfederJainKimRasmussenSahai2018].

## Scope

* Coefficientwise Shamir sharing (`shamirShare`), coalition-independent `n!`-scaled partial
  decryption (`shamirPartial`), integer-Lagrange combination (`shamirCombine`), and BFV/BGV final
  decryption (`shamirBfvDecrypt`, `shamirBgvDecrypt`), scaling the plaintext by `(n!)^2` and
  inverting that factor modulo `t` when `Nat.Coprime (Nat.factorial n) t`.
* Unconditional fixed-`Q` static-passive smudging simulation (`multiShamirReal`, `multiShamirSim`,
  `multiShamir_closeTo`) against every unauthorized coalition `C` and `k`-element padding set
  `L ⊇ C` (including `C ⊈ S`) and every participating set `S` (including `S.card > k + 1`),
  specializing to BFV at `scale = 1` and BGV at `scale = t`.
* Contrast with related library modules:
  - `CslibFrontier.Crypto.Computational.RLWE.ThresholdFHE.Decrypt` and `Simulation` treat additive
    `n`-of-`n` sharing and general monotone access structures via `replicatedAccessScheme`, where
    each party holds shares indexed by maximal unqualified sets avoiding it rather than a single
    polynomial in `Negacyclic (ZMod q) d`.
  - `CslibFrontier.Crypto.Protocols.SecretSharing.ThresholdElGamal` combines Shamir decryption
    shares directly over a prime-order group without noise smudging or integer denominator clearing.
  - `CslibFrontier.Crypto.Protocols.ThresholdRSA` supplies the reused `n!`-clearing primitives
    (`lagrangeInt`, `lagrangeDenom_dvd_delta`, `prod_dvd_factorial_of_injOn`,
    `sum_lagrangeInt_mul_eval`);
    `CslibFrontier.Crypto.Computational.ThresholdRSA.Security.ShareSim` provides a `List ℕ`
    counterpart (`simLagrangeInt0`, `simLagrangeIntAt`) for RSA simulation.
* Tradeoff of `Δ = n!` denominator clearing: each party stores one polynomial in
  `Negacyclic (ZMod q) d` and partial decryptions do not depend on `S`, whereas clearing avoids
  modular Lagrange blow-up on small error polynomials (which would occur under naive `ZMod q`
  Lagrange conversion when `C ⊈ S` or `S.card > k + 1`), at the cost of an `(n!)^2` noise and
  smudging factor, prime `q > n`, and `Nat.Coprime (Nat.factorial n) t`.
* `multiShamirSim` is a `noncomputable` ideal `PMF` with no PPT witness. Distributed key
  generation, active or malicious security, share verification, and adaptive corruptions are
  outside scope. No `CslibFrontierResults/` entry is claimed.

## Main definitions

* `Cslib.Crypto.RLWE.ThresholdFHE.shamirShare`: coefficientwise `(k + 1)`-of-`n` Shamir sharing
  over `Negacyclic (ZMod q) d` at evaluation points `1, …, n`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirPartial`: coalition-independent partial decryption scaling
  the party's share by `n!` via `partialScaled`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirCombine`: integer-Lagrange combination of partial
  decryptions over `S` against the `(n!)^2`-scaled ciphertext via `combine`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvDecrypt`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvDecrypt`: final threshold BFV and BGV decryption
  inverting `(n!)^2` modulo `t`.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiShamirReal`,
  `Cslib.Crypto.RLWE.ThresholdFHE.multiShamirSim`: real and simulated `Q`-ciphertext transcripts
  (corrupt shares on `C` paired with honest partial decryptions on `S \ C`).

## Main results

* `Cslib.Crypto.RLWE.ThresholdFHE.abs_lagrangeInt_le`: upper bound
  `|ThresholdRSA.lagrangeInt n S i| ≤ (n!) ^ 2` on cleared integer Lagrange weights.
* `Cslib.Crypto.RLWE.ThresholdFHE.sum_lagrangeInt_smul_shamirShare`: integer-Lagrange
  reconstruction of `shamirShare` gives `(n!) • s` for every `S` with `k + 1 ≤ S.card`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirCombine_scaled_eq`: exact combined phase identity yielding
  `(n!)^2 • ct.phase s - castPoly (scale • ∑ i ∈ S, lagrangeInt n S i • e_sm i)`.
* `Cslib.Crypto.RLWE.ThresholdFHE.shamirBfvDecrypt_correct`,
  `Cslib.Crypto.RLWE.ThresholdFHE.shamirBgvDecrypt_correct`: exact plaintext recovery for BFV and
  BGV under `k + 1 ≤ S.card`, `Nat.Coprime (Nat.factorial n) t`, and the respective noise budgets.
* `Cslib.Crypto.RLWE.ThresholdFHE.multiShamir_closeTo`: unconditional statistical-closeness bound
  between `multiShamirReal` and `multiShamirSim` for every `C ⊆ L` with `L.card = k` and every `S`.

## References

Background references only.

* [A. Shamir, *How to Share a Secret*][Shamir1979], Communications of the ACM 22(11), 1979,
  pp. 612–613 — polynomial threshold secret sharing.
* [V. Shoup, *Practical Threshold Signatures*][Shoup2000Threshold], EUROCRYPT 2000, LNCS 1807,
  pp. 207–220 — integer `n!` denominator clearing for Lagrange interpolation.
* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012, LNCS 7237,
  pp. 483–501 — 1-round threshold decryption and noise smudging.
* [D. Boneh, R. Gennaro, S. Goldfeder, A. Jain, S. Kim, P. M. R. Rasmussen, and A. Sahai,
  *Threshold Cryptosystems from Threshold Fully Homomorphic
  Encryption*][BonehGennaroGoldfederJainKimRasmussenSahai2018], CRYPTO 2018, LNCS 10991,
  pp. 565–596 — threshold FHE decryption and simulation framework.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Crypto.Protocols
open Cslib.Crypto.Protocols.SecretSharing Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal

/-! ### 1. Coefficientwise Shamir Sharing and `Δ = n!` Reconstruction -/

/-- Coefficientwise `(k + 1)`-of-`n` Shamir secret sharing of `s : Negacyclic (ZMod q) d` using
evaluation points `1, …, n` (`Shamir.zmodShamirParams hkn hnq`). -/
@[expose] noncomputable def shamirShare {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) : Fin n → Negacyclic (ZMod q) d :=
  fun i => Negacyclic.ofCoeffs fun j => Shamir.share (Shamir.zmodShamirParams hkn hnq) (r j)
    (s.coeffs j) i

private theorem sum_lagrangeInt_mul_share {q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (r : Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)) (a : ZMod q)
    (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) :
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod q) *
        Shamir.share (Shamir.zmodShamirParams hkn hnq) r a i =
      (Nat.factorial n : ZMod q) * a := by
  let p := Shamir.Polynomial.sharingPolynomial a (Shamir.Polynomial.tailPolynomial k r)
  let f : Polynomial ℤ :=
    ∑ m ∈ Finset.range (k + 1), Polynomial.C ((p.coeff m).val : ℤ) * Polynomial.X ^ m
  have hf_deg : f.degree < (S.card : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_sum_le _ _) ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    have hmk : m < k + 1 := Finset.mem_range.mp hm
    calc (Polynomial.C ((p.coeff m).val : ℤ) * Polynomial.X ^ m).degree
        ≤ (m : WithBot ℕ) := Polynomial.degree_C_mul_X_pow_le m _
      _ < (S.card : WithBot ℕ) := by exact_mod_cast lt_of_lt_of_le hmk hS
  have hp_deg : p.natDegree < k + 1 := by
    have hlt := Shamir.Polynomial.degree_sharingPolynomial_tailPolynomial_lt_succ a k r
    by_cases hp0 : p = 0
    · simp [hp0]
    · rw [Polynomial.degree_eq_natDegree hp0] at hlt
      exact_mod_cast hlt
  have hf_eval (z : ℤ) : ((f.eval z : ℤ) : ZMod q) = p.eval (z : ZMod q) := by
    simp only [f, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Int.cast_pow, ZMod.natCast_zmod_val]
    conv_rhs => rw [p.as_sum_range_C_mul_X_pow]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hp_deg)) fun m _ hm => by
      simp only [Finset.mem_range] at hm
      simp [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < m)]]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
  have hZ := congrArg (fun z : ℤ => (z : ZMod q)) (ThresholdRSA.sum_lagrangeInt_mul_eval hf_deg)
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, hf_eval, Int.cast_add, Int.cast_one,
    Int.cast_zero] at hZ
  have hp0 : p.eval 0 = a := by simp [p]
  rw [hp0] at hZ
  exact (Finset.sum_congr rfl fun i _ => by
    simp [Shamir.share, Shamir.zmodShamirParams, p]).trans hZ

/-- Integer-Lagrange reconstruction of `shamirShare`: for prime `q`, `k < n < q`, and any
coalition `S` with `k + 1 ≤ S.card`, weighting `shamirShare hkn hnq r s` by
`ThresholdRSA.lagrangeInt n S` recovers `(n!) • s`. -/
theorem sum_lagrangeInt_smul_shamirShare {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card) :
    ∑ i ∈ S, (ThresholdRSA.lagrangeInt n S i : ZMod q) • shamirShare hkn hnq r s i =
      (Nat.factorial n : ZMod q) • s := by
  ext j
  simpa only [Negacyclic.coeffs_sum, Finset.sum_apply, Negacyclic.coeffs_smul, Pi.smul_apply,
    smul_eq_mul, shamirShare, Negacyclic.coeffs_ofCoeffs] using
    sum_lagrangeInt_mul_share hkn hnq (r j) (s.coeffs j) S hS

/-! ### 2. Partial Decryption, Combination, and BFV / BGV Correctness -/

/-- Coalition-independent partial decryption scaling party `i`'s share by `Δ = n!` and adding
`scale • e_sm` via `partialScaled`. -/
@[expose] def shamirPartial (n : ℕ) (scale : ℤ) {d q : ℕ} (ct : Ciphertext d q)
    (s_i : Negacyclic (ZMod q) d) (e_sm : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
  partialScaled scale ct ((Nat.factorial n : ZMod q) • s_i) e_sm

/-- Combine partial decryptions over `S` using `ThresholdRSA.lagrangeInt n S` against the
`(n!)^2`-scaled ciphertext via `combine`. -/
@[expose] def shamirCombine {d q n : ℕ} (S : Finset (Fin n)) (ct : Ciphertext d q)
    (partials : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod q) d :=
  combine S
    ⟨((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.mask,
      ((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.body⟩
    fun i => (ThresholdRSA.lagrangeInt n S i : ZMod q) • partials i

/-- Exact combined phase identity for `shamirCombine` and `shamirPartial`: for `k + 1 ≤ S.card`,
combining yields `(n!)^2 • ct.phase s - castPoly (scale • ∑ i ∈ S, lagrangeInt n S i • e_sm i)`. -/
theorem shamirCombine_scaled_eq (scale : ℤ) {d q k n : ℕ} [Fact q.Prime] (hkn : k < n)
    (hnq : n < q) (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (e_sm : Fin n → Negacyclic ℤ d) :
    shamirCombine S ct
        (fun i => shamirPartial n scale ct (shamirShare hkn hnq r s i) (e_sm i)) =
      ((Nat.factorial n ^ 2 : ℕ) : ZMod q) • ct.phase s -
        castPoly (scale • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i) := by
  have hrec := sum_lagrangeInt_smul_shamirShare hkn hnq r s S hS
  have hterm (i : Fin n) :
      (ThresholdRSA.lagrangeInt n S i : ZMod q) •
          shamirPartial n scale ct (shamirShare hkn hnq r s i) (e_sm i) =
        (Nat.factorial n : ZMod q) •
            (ct.mask * ((ThresholdRSA.lagrangeInt n S i : ZMod q) • shamirShare hkn hnq r s i)) +
          castPoly (scale • (ThresholdRSA.lagrangeInt n S i • e_sm i)) := by
    simp only [shamirPartial, partialScaled, smul_add, mul_smul_comm]
    congr 1
    · rw [smul_comm]
    · rw [map_zsmul, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul (ZMod q), smul_comm]
  simp only [shamirCombine, combine, Ciphertext.phase, hterm, Finset.sum_add_distrib,
    ← Finset.smul_sum, ← Finset.mul_sum, hrec, ← map_sum, smul_sub]
  rw [mul_smul_comm, ← mul_smul, ← sq, Nat.cast_pow]
  abel

/-- Upper bound `|ThresholdRSA.lagrangeInt n S i| ≤ (n!) ^ 2` on cleared integer Lagrange
weights. -/
theorem abs_lagrangeInt_le (n : ℕ) (S : Finset (Fin n)) (i : Fin n) :
    |ThresholdRSA.lagrangeInt n S i| ≤ ((Nat.factorial n ^ 2 : ℕ) : ℤ) := by
  have hnum_dvd : (∏ j ∈ S.erase i, (j.val + 1)) ∣ Nat.factorial n :=
    ThresholdRSA.prod_dvd_factorial_of_injOn (fun j : Fin n => j.val + 1)
      (fun a _ b _ h => Fin.ext (by dsimp only at h; omega))
      (fun j _ => Finset.mem_Icc.mpr ⟨by omega, j.isLt⟩)
  have hnum_le : |ThresholdRSA.lagrangeNum n S i| ≤ (Nat.factorial n : ℤ) := by
    have hle := Int.ofNat_le.mpr (Nat.le_of_dvd (Nat.factorial_pos n) hnum_dvd)
    rw [ThresholdRSA.lagrangeNum, abs_of_nonneg (Finset.prod_nonneg fun j _ => by positivity)]
    simpa only [Nat.cast_prod, Nat.cast_add, Nat.cast_one] using hle
  have hquo_le : |(Nat.factorial n : ℤ) / ThresholdRSA.lagrangeDenom n S i| ≤
      (Nat.factorial n : ℤ) :=
    (Int.abs_ediv_le_abs _ _).trans (by simp)
  rw [ThresholdRSA.lagrangeInt, abs_mul, Nat.cast_pow, sq]
  exact mul_le_mul hquo_le hnum_le (abs_nonneg _) (Int.natCast_nonneg _)

private theorem abs_sum_lagrangeInt_smul_le {d n B_sm : ℕ} (S : Finset (Fin n))
    (e_sm : Fin n → Negacyclic ℤ d)
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ)) (j : Fin d) :
    |(∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs j| ≤
      ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ) := by
  rw [Negacyclic.coeffs_sum, Finset.sum_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ S, |(ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs j|
      ≤ ∑ _i ∈ S, ((Nat.factorial n ^ 2 : ℕ) : ℤ) * (B_sm : ℤ) := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul (abs_lagrangeInt_le n S i) (hsm i hi j) (abs_nonneg _)
          (Int.natCast_nonneg _)
    _ = ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ) := by
        simp [mul_assoc]

/-- Final threshold BFV decryption: runs `BFV.decrypt` on `shamirCombine S ct partials` and
multiplies by the inverse of `(n!)^2` modulo `t`. -/
@[expose] def shamirBfvDecrypt (t : ℕ) {d q n : ℕ} (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (ct : Ciphertext d q)
    (partials : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
    BFV.decrypt t 0 ⟨0, shamirCombine S ct partials⟩

/-- Final threshold BGV decryption: runs `BGV.decrypt` on `shamirCombine S ct partials` and
multiplies by the inverse of `(n!)^2` modulo `t`. -/
@[expose] def shamirBgvDecrypt (t : ℕ) {d q n : ℕ} (hcop : Nat.Coprime (Nat.factorial n) t)
    (S : Finset (Fin n)) (ct : Ciphertext d q)
    (partials : Fin n → Negacyclic (ZMod q) d) : Negacyclic (ZMod t) d :=
  (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
    BGV.decrypt t 0 ⟨0, shamirCombine S ct partials⟩

private theorem cancel_unit_factorial_sq {d t n : ℕ} (hcop : Nat.Coprime (Nat.factorial n) t)
    (m : Negacyclic (ZMod t) d) :
    (((ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2))⁻¹ : (ZMod t)ˣ) : ZMod t) •
        (((Nat.factorial n ^ 2 : ℕ) : ZMod t) • m) = m := by
  let u := ZMod.unitOfCoprime (Nat.factorial n ^ 2) (hcop.pow_left 2)
  change ((u⁻¹ : (ZMod t)ˣ) : ZMod t) • ((u : ZMod t) • m) = m
  rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]

/-- Threshold BFV decryption correctness: under `k + 1 ≤ S.card`, `Nat.Coprime (Nat.factorial n) t`,
and the noise budget `hq`, `shamirBfvDecrypt` recovers `m` exactly. -/
theorem shamirBfvDecrypt_correct {d t q k n B_e B_sm : ℕ} [Fact q.Prime] [NeZero t]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (m : Negacyclic (ZMod t) d) (e : Negacyclic ℤ d)
    (e_sm : Fin n → Negacyclic ℤ d)
    (hphase : ct.phase s = castPoly ((BFV.delta q t : ℤ) • BFV.plainLift m + e))
    (he : ∀ j : Fin d, |e.coeffs j| ≤ (B_e : ℤ))
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (t * (Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm) +
      (q % t) * (Nat.factorial n ^ 2 * (t - 1))) < q) :
    shamirBfvDecrypt t hcop S ct
        (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i)) = m := by
  let m_int : Negacyclic ℤ d := ((Nat.factorial n ^ 2 : ℕ) : ℤ) • BFV.plainLift m
  let v : Negacyclic ℤ d :=
    ((Nat.factorial n ^ 2 : ℕ) : ℤ) • e - ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  have hdec : BFV.decrypt t 0 ⟨0, shamirCombine S ct
      (fun i => shamirPartial n 1 ct (shamirShare hkn hnq r s i) (e_sm i))⟩ =
      castPoly (q := t) m_int := by
    refine BFV.decrypt_correct_int 0 _ m_int v ?_ fun j => ?_
    · rw [Ciphertext.phase, mul_zero, sub_zero,
        shamirCombine_scaled_eq 1 hkn hnq r s S hS ct e_sm, hphase, one_smul]
      ext j
      simp only [m_int, v, Negacyclic.coeffs_sub, Negacyclic.coeffs_add, Negacyclic.coeffs_smul,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, coeffs_mapPoly, Int.coe_castRingHom,
        smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast]
      ring
    · have hm_j : |m_int.coeffs j| ≤ ((Nat.factorial n ^ 2 * (t - 1) : ℕ) : ℤ) := by
        simpa only [m_int, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          Int.abs_natCast, Nat.cast_mul] using
          mul_le_mul_of_nonneg_left (BFV.abs_plainLift_le m j) (Int.natCast_nonneg _)
      have hv_j : |v.coeffs j| ≤
          ((Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ) := by
        have h1 : |(((Nat.factorial n ^ 2 : ℕ) : ℤ) • e).coeffs j| ≤
            ((Nat.factorial n ^ 2 * B_e : ℕ) : ℤ) := by
          rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
            Nat.cast_mul]
          exact mul_le_mul_of_nonneg_left (he j) (Int.natCast_nonneg _)
        simpa only [v, Negacyclic.coeffs_sub, Pi.sub_apply, Nat.cast_add] using
          (abs_sub _ _).trans (add_le_add h1 (abs_sum_lagrangeInt_smul_le S e_sm hsm j))
      have hq' : (2 : ℤ) * ((t : ℤ) *
          ((Nat.factorial n ^ 2 * B_e + S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ) +
          ((q % t : ℕ) : ℤ) * ((Nat.factorial n ^ 2 * (t - 1) : ℕ) : ℤ)) < (q : ℤ) := by
        exact_mod_cast hq
      nlinarith [Int.natCast_nonneg t, Int.natCast_nonneg (q % t)]
  rw [shamirBfvDecrypt, hdec]
  dsimp only [m_int]
  rw [map_zsmul, BFV.castPoly_plainLift, ← Int.cast_smul_eq_zsmul (ZMod t), Int.cast_natCast]
  exact cancel_unit_factorial_sq hcop m

/-- Threshold BGV decryption correctness: under `k + 1 ≤ S.card`, `Nat.Coprime (Nat.factorial n) t`,
and the noise budget `hq`, `shamirBgvDecrypt` recovers `m` exactly. -/
theorem shamirBgvDecrypt_correct {d t q k n B_v B_sm : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (hcop : Nat.Coprime (Nat.factorial n) t)
    (r : Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))
    (s : Negacyclic (ZMod q) d) (S : Finset (Fin n)) (hS : k + 1 ≤ S.card)
    (ct : Ciphertext d q) (v : Negacyclic ℤ d) (m : Negacyclic (ZMod t) d)
    (e_sm : Fin n → Negacyclic ℤ d) (hphase : ct.phase s = castPoly v)
    (hmod : castPoly (q := t) v = m) (hv : ∀ j : Fin d, |v.coeffs j| ≤ (B_v : ℤ))
    (hsm : ∀ i ∈ S, ∀ j : Fin d, |(e_sm i).coeffs j| ≤ (B_sm : ℤ))
    (hq : 2 * (Nat.factorial n ^ 2 * B_v + S.card * Nat.factorial n ^ 2 * t * B_sm) < q) :
    shamirBgvDecrypt t hcop S ct
        (fun i => shamirPartial n (t : ℤ) ct (shamirShare hkn hnq r s i) (e_sm i)) = m := by
  let v' : Negacyclic ℤ d :=
    ((Nat.factorial n ^ 2 : ℕ) : ℤ) • v -
      (t : ℤ) • ∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i
  have hdec : BGV.decrypt t 0 ⟨0, shamirCombine S ct
      (fun i => shamirPartial n (t : ℤ) ct (shamirShare hkn hnq r s i) (e_sm i))⟩ =
      ((Nat.factorial n ^ 2 : ℕ) : ZMod t) • m := by
    refine BGV.decrypt_of_phase 0 _ v' _ ?_ ?_ fun j => ?_
    · rw [Ciphertext.phase, mul_zero, sub_zero,
        shamirCombine_scaled_eq (t : ℤ) hkn hnq r s S hS ct e_sm, hphase]
      ext j
      simp only [v', Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
        coeffs_mapPoly, Int.coe_castRingHom, smul_eq_mul, Int.cast_sub, Int.cast_mul,
        Int.cast_natCast]
    · simp only [v', map_sub, castPoly_smul_self, sub_zero]
      rw [map_zsmul, hmod, ← Int.cast_smul_eq_zsmul (ZMod t), Int.cast_natCast]
    · have h1 : |(((Nat.factorial n ^ 2 : ℕ) : ℤ) • v).coeffs j| ≤
          ((Nat.factorial n ^ 2 * B_v : ℕ) : ℤ) := by
        simpa only [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Int.abs_natCast,
          Nat.cast_mul] using mul_le_mul_of_nonneg_left (hv j) (Int.natCast_nonneg _)
      have h2 := abs_sum_lagrangeInt_smul_le S e_sm hsm j
      have hq' : (2 : ℤ) * (((Nat.factorial n ^ 2 * B_v : ℕ) : ℤ) +
          (t : ℤ) * ((S.card * Nat.factorial n ^ 2 * B_sm : ℕ) : ℤ)) < (q : ℤ) := by
        have : Nat.factorial n ^ 2 * B_v + t * (S.card * Nat.factorial n ^ 2 * B_sm) =
            Nat.factorial n ^ 2 * B_v + S.card * Nat.factorial n ^ 2 * t * B_sm := by ring
        rw [← this] at hq
        exact_mod_cast hq
      have hv'j : v'.coeffs j = (((Nat.factorial n ^ 2 : ℕ) : ℤ) • v).coeffs j -
          (t : ℤ) * (∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs j := by
        simp only [v', Negacyclic.coeffs_sub, Negacyclic.coeffs_smul, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
      have htri := abs_sub ((((Nat.factorial n ^ 2 : ℕ) : ℤ) • v).coeffs j)
        ((t : ℤ) * (∑ i ∈ S, ThresholdRSA.lagrangeInt n S i • e_sm i).coeffs j)
      rw [abs_mul, Int.abs_natCast] at htri
      rw [hv'j]
      nlinarith [Int.natCast_nonneg t]
  rw [shamirBgvDecrypt, hdec]
  exact cancel_unit_factorial_sq hcop m

/-! ### 3. Unconditional Multi-Ciphertext Smudging Simulation -/

/-- Real `Q`-ciphertext transcript for static-passive `(k + 1)`-of-`n` Shamir threshold decryption:
corrupt shares on `C` paired with honest `n!`-scaled partial decryptions on `S \ C`. -/
@[expose] noncomputable def multiShamirReal {d q k n Q : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (S C : Finset (Fin n)) :
    PMF ((C → Negacyclic (ZMod q) d) × (Fin Q → ↥(S \ C) → Negacyclic (ZMod q) d)) :=
  (PMF.uniformOfFintype (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq))).bind fun r =>
    let shares := shamirShare hkn hnq r s
    (piFintype fun _ : Fin Q => piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm =>
      (fun i : C => shares i.val,
        fun cIdx i => shamirPartial n scale (cts cIdx) (shares i.val) (e_sm cIdx i))

/-- Simulated `Q`-ciphertext transcript for `C` using an explicit padding set `L ⊇ C`, given only
the target phases `targets : Fin Q → Negacyclic (ZMod q) d` (independent of `s`). -/
@[expose] noncomputable def multiShamirSim {d q k n Q : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale : ℤ) (B_sm : ℕ)
    (cts : Fin Q → Ciphertext d q) (targets : Fin Q → Negacyclic (ZMod q) d)
    (S C L : Finset (Fin n)) (hCL : C ⊆ L) :
    PMF ((C → Negacyclic (ZMod q) d) × (Fin Q → ↥(S \ C) → Negacyclic (ZMod q) d)) :=
  let params := Shamir.zmodShamirParams hkn hnq
  (PMF.uniformOfFintype (L → Negacyclic (ZMod q) d)).bind fun s_L =>
    (piFintype fun _ : Fin Q => piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm).map fun e_sm =>
      (fun i : C => s_L ⟨i.val, hCL i.property⟩,
        fun cIdx i =>
          ((Nat.factorial n : ZMod q) *
            (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval
              (params.point i.val)) • ((cts cIdx).body - targets cIdx) +
          (∑ l : L,
            ((Nat.factorial n : ZMod q) *
              (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
                (params.point i.val)) • ((cts cIdx).mask * s_L l)) +
          castPoly (scale • e_sm cIdx i))

private theorem exists_int_factorial_mul_basis_none {q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (L : Finset (Fin n)) (i : Fin n) :
    ∃ c : ℤ,
      (c : ZMod q) = (Nat.factorial n : ZMod q) *
        (Lagrange.basis (Finset.insertNone L) (Shamir.zmodShamirParams hkn hnq).pointOrZero
          none).eval ((Shamir.zmodShamirParams hkn hnq).point i) ∧
      |c| ≤ ((Nat.factorial n ^ 2 : ℕ) : ℤ) := by
  let params := Shamir.zmodShamirParams hkn hnq
  by_cases hi : i ∈ L
  · refine ⟨0, ?_, by positivity⟩
    have heval : (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval
        (params.point i) = 0 := by
      rw [← params.pointOrZero_some i]
      exact Lagrange.eval_basis_of_ne (by simp) (Finset.some_mem_insertNone.mpr hi)
    change ((0 : ℤ) : ZMod q) = (Nat.factorial n : ZMod q) * _
    rw [Int.cast_zero, heval, mul_zero]
  · let num : ℤ := ∏ l ∈ L, ((l.val : ℤ) - (i.val : ℤ))
    let den : ℤ := ∏ l ∈ L, ((l.val : ℤ) + 1)
    have hden_dvd : den ∣ (Nat.factorial n : ℤ) := by
      have hdvd := ThresholdRSA.prod_dvd_factorial_of_injOn (s := L) (fun l : Fin n => l.val + 1)
        (fun a _ b _ h => Fin.ext (by dsimp only at h; omega))
        (fun l _ => Finset.mem_Icc.mpr ⟨by omega, l.isLt⟩)
      simpa only [den, ← Int.natCast_dvd_natCast, Nat.cast_prod, Nat.cast_add, Nat.cast_one]
        using hdvd
    have hden_ne : (den : ZMod q) ≠ 0 := by
      simp only [den, Int.cast_prod, Int.cast_add, Int.cast_natCast, Int.cast_one,
        Finset.prod_ne_zero_iff]
      intro l _ h0
      have hdvd := (ZMod.natCast_eq_zero_iff (l.val + 1) q).mp (by simpa using h0)
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    have hnum_le : |num| ≤ (Nat.factorial n : ℤ) := by
      have heq : num = ThresholdRSA.lagrangeDenom n (insert i L) i := by
        simp [num, ThresholdRSA.lagrangeDenom, Finset.erase_insert hi]
      rw [heq]
      exact (Int.natCast_natAbs _).symm.trans_le <| Int.ofNat_le.mpr <|
        Nat.le_of_dvd (Nat.factorial_pos n) <| by
          simpa only [Int.natAbs_natCast] using
            Int.natAbs_dvd_natAbs.mpr (ThresholdRSA.lagrangeDenom_dvd_delta n (insert i L) i)
    refine ⟨((Nat.factorial n : ℤ) / den) * num, ?_, ?_⟩
    · have hquo : (((Nat.factorial n : ℤ) / den : ℤ) : ZMod q) =
          (Nat.factorial n : ZMod q) / (den : ZMod q) := by
        rw [eq_div_iff hden_ne, ← Int.cast_mul, Int.ediv_mul_cancel hden_dvd, Int.cast_natCast]
      have hbasis : (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval
          (params.point i) = (num : ZMod q) / (den : ZMod q) := by
        have herase : (Finset.insertNone L).erase none = L.image some := by
          ext (_ | l) <;> simp
        rw [Lagrange.eval_basis, herase,
          Finset.prod_image (fun _ _ _ _ h => Option.some.inj h)]
        dsimp only [num, den]
        rw [Int.cast_prod, Int.cast_prod, ← Finset.prod_div_distrib]
        refine Finset.prod_congr rfl fun l _ => ?_
        simp only [params, Shamir.Params.pointOrZero_none, Shamir.Params.pointOrZero_some,
          Shamir.zmodShamirParams, Nat.cast_add, Nat.cast_one, Int.cast_sub, Int.cast_natCast,
          Int.cast_add, Int.cast_one, zero_sub]
        rw [show ((i.val : ZMod q) + 1) - ((l.val : ZMod q) + 1) =
              -(((l.val : ZMod q) - (i.val : ZMod q))) by ring, neg_div_neg_eq]
      rw [Int.cast_mul, hquo, hbasis]
      ring
    · rw [abs_mul, Nat.cast_pow, sq]
      exact mul_le_mul ((Int.abs_ediv_le_abs _ _).trans (by simp)) hnum_le (abs_nonneg _)
        (Int.natCast_nonneg _)

private noncomputable def polyRandomnessEquiv {d q k n : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (L : Finset (Fin n)) (hL : L.card = k)
    (s : Negacyclic (ZMod q) d) :
    (Fin d → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq)) ≃
      (L → Negacyclic (ZMod q) d) where
  toFun r l := shamirShare hkn hnq r s l.val
  invFun s_L j := Shamir.interpCoeffs (Shamir.zmodShamirParams hkn hnq) L hL.le (s.coeffs j)
    (fun l => (s_L l).coeffs j)
  left_inv r := funext fun j =>
    Shamir.interpCoeffs_restrict_share (Shamir.zmodShamirParams hkn hnq) hL (s.coeffs j) (r j)
  right_inv s_L := funext fun l => by
    ext j
    exact Shamir.share_interpCoeffs (Shamir.zmodShamirParams hkn hnq) L hL.le (s.coeffs j)
      (fun l' => (s_L l').coeffs j) l

private theorem piFintype_map_coord {E α β : Type*} [Fintype E] (p : E → PMF α) (g : E → α → β) :
    (piFintype p).map (fun w x => g x (w x)) = piFintype (fun x => (p x).map (g x)) := by
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  rw [piFintype_eq_map_piFin p e, piFintype_eq_map_piFin _ e, _root_.PMF.map_comp, piFin_map,
    _root_.PMF.map_comp]
  exact congrArg (fun f => (piFin fun i => p (e i)).map f)
    (funext fun v => funext fun x => by simp [e])

private theorem closeTo_piFintype_sum {E α : Type*} [Fintype E] {p q : E → PMF α}
    {δ : E → ℝ≥0∞} (h : ∀ x, CloseTo (p x) (q x) (δ x)) :
    CloseTo (piFintype p) (piFintype q) (∑ x : E, δ x) := by
  let e : Fin (Fintype.card E) ≃ E := (Fintype.equivFin E).symm
  rw [piFintype_eq_map_piFin p e, piFintype_eq_map_piFin q e]
  refine ((CloseTo.piFin_sum fun j => h (e j)).map _).mono (le_of_eq ?_)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

private theorem shamirPartial_eq_sim {d q k n : ℕ} [Fact q.Prime] (hkn : k < n) (hnq : n < q)
    (scale : ℤ) (s : Negacyclic (ZMod q) d) (L : Finset (Fin n)) (hL : L.card = k)
    (s_L : L → Negacyclic (ZMod q) d) (ct : Ciphertext d q) (target : Negacyclic (ZMod q) d)
    (err e_sm : Negacyclic ℤ d)
    (hphase : ct.phase s = target + castPoly (scale • err))
    (i : Fin n) (c : ℤ)
    (hc : (c : ZMod q) = (Nat.factorial n : ZMod q) *
      (Lagrange.basis (Finset.insertNone L) (Shamir.zmodShamirParams hkn hnq).pointOrZero
        none).eval ((Shamir.zmodShamirParams hkn hnq).point i)) :
    let params := Shamir.zmodShamirParams hkn hnq
    let r := (polyRandomnessEquiv hkn hnq L hL s).symm s_L
    shamirPartial n scale ct (shamirShare hkn hnq r s i) e_sm =
      ((Nat.factorial n : ZMod q) *
        (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval
          (params.point i)) • (ct.body - target) +
      (∑ l : L,
        ((Nat.factorial n : ZMod q) *
          (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
            (params.point i)) • (ct.mask * s_L l)) +
      castPoly (scale • (e_sm - c • err)) := by
  dsimp only
  let params := Shamir.zmodShamirParams hkn hnq
  let r := (polyRandomnessEquiv hkn hnq L hL s).symm s_L
  have hshare : shamirShare hkn hnq r s i =
      (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval (params.point i) • s +
      ∑ l : L, (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
        (params.point i) • s_L l := by
    ext j
    simp only [shamirShare, Negacyclic.coeffs_ofCoeffs, Negacyclic.coeffs_add,
      Negacyclic.coeffs_smul, Negacyclic.coeffs_sum, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    rw [Shamir.share_eq_eval_basis_mul_add_sum params (r j) (s.coeffs j) hL.ge i,
      ← Finset.sum_attach L]
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    exact congrArg (fun p : Negacyclic (ZMod q) d => p.coeffs j)
      (congrFun ((polyRandomnessEquiv hkn hnq L hL s).apply_symm_apply s_L) l)
  have hmask : ct.mask * s = (ct.body - target) - castPoly (scale • err) := by
    rw [Ciphertext.phase] at hphase
    linear_combination -hphase
  have hc_cast : (c : ZMod q) • castPoly (q := q) (scale • err) =
      castPoly (q := q) (scale • (c • err)) := by
    rw [map_zsmul, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul (ZMod q), smul_comm]
  rw [shamirPartial, partialScaled, mul_smul_comm]
  change (Nat.factorial n : ZMod q) • (ct.mask * shamirShare hkn hnq r s i) + _ = _
  rw [hshare, mul_add, smul_add, mul_smul_comm, ← mul_smul, hmask, smul_sub, ← hc, hc_cast,
    Finset.mul_sum, Finset.smul_sum, smul_sub scale, map_sub]
  simp_rw [mul_smul_comm, ← mul_smul]
  abel

/-- Unconditional multi-ciphertext static-passive smudging simulation: for every unauthorized
coalition `C`, every `k`-element padding set `L ⊇ C` (which callers with `C.card ≤ k` obtain via
`Finset.exists_superset_card_eq`), and every participating set `S` (including `C ⊈ S` and
`S.card > k + 1`), the statistical distance between `multiShamirReal` and `multiShamirSim` is at
most `∑ cIdx, (((S \ C).card * d * (n!)^2 * B_e cIdx : ℕ) : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem multiShamir_closeTo {d q k n Q : ℕ} [Fact q.Prime]
    (hkn : k < n) (hnq : n < q) (scale : ℤ) (B_sm : ℕ)
    (s : Negacyclic (ZMod q) d) (cts : Fin Q → Ciphertext d q)
    (targets : Fin Q → Negacyclic (ZMod q) d) (errs : Fin Q → Negacyclic ℤ d)
    (B_e : Fin Q → ℕ) (S C L : Finset (Fin n)) (hCL : C ⊆ L) (hL : L.card = k)
    (hphase : ∀ cIdx : Fin Q, (cts cIdx).phase s = targets cIdx + castPoly (scale • errs cIdx))
    (herr : ∀ cIdx : Fin Q, ∀ j : Fin d, |(errs cIdx).coeffs j| ≤ (B_e cIdx : ℤ)) :
    CloseTo (multiShamirReal hkn hnq scale B_sm s cts S C)
      (multiShamirSim hkn hnq scale B_sm cts targets S C L hCL)
      (∑ cIdx : Fin Q,
        ((((S \ C).card * d * Nat.factorial n ^ 2 * B_e cIdx : ℕ) : ℝ≥0) /
          (2 * B_sm + 1) : ℝ≥0)) := by
  let eqv := polyRandomnessEquiv hkn hnq L hL s
  let params := Shamir.zmodShamirParams hkn hnq
  let simCoord (s_L : L → Negacyclic (ZMod q) d) (cIdx : Fin Q) (i : ↥(S \ C))
      (e : Negacyclic ℤ d) : Negacyclic (ZMod q) d :=
    ((Nat.factorial n : ZMod q) *
      (Lagrange.basis (Finset.insertNone L) params.pointOrZero none).eval
        (params.point i.val)) • ((cts cIdx).body - targets cIdx) +
    (∑ l : L,
      ((Nat.factorial n : ZMod q) *
        (Lagrange.basis (Finset.insertNone L) params.pointOrZero (some l.val)).eval
          (params.point i.val)) • ((cts cIdx).mask * s_L l)) +
    castPoly (scale • e)
  let simView (s_L : L → Negacyclic (ZMod q) d)
      (e_sm : Fin Q → ↥(S \ C) → Negacyclic ℤ d) :=
    (fun i : C => s_L ⟨i.val, hCL i.property⟩,
      fun cIdx i => simCoord s_L cIdx i (e_sm cIdx i))
  set μ_e := piFintype fun _ : Fin Q => piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm
  choose cInt hc_eq hc_bd using exists_int_factorial_mul_basis_none hkn hnq L
  have hreal : multiShamirReal hkn hnq scale B_sm s cts S C =
      (PMF.uniformOfFintype (L → Negacyclic (ZMod q) d)).bind fun s_L =>
        (piFintype fun cIdx : Fin Q => piFintype fun i : ↥(S \ C) =>
          (polyUniformPMF d B_sm).map (· - cInt i.val • errs cIdx)).map (simView s_L) := by
    rw [multiShamirReal]
    relabel_uniform ← eqv.symm with s_L
    have hshift : (piFintype fun cIdx : Fin Q => piFintype fun i : ↥(S \ C) =>
        (polyUniformPMF d B_sm).map (· - cInt i.val • errs cIdx)) =
        μ_e.map (fun e_sm cIdx i => e_sm cIdx i - cInt i.val • errs cIdx) := by
      simp_rw [← piFintype_map_coord (fun _ : ↥(S \ C) => polyUniformPMF d B_sm),
        ← piFintype_map_coord
          (fun _ : Fin Q => piFintype fun _ : ↥(S \ C) => polyUniformPMF d B_sm)]
      rfl
    rw [hshift, _root_.PMF.map_comp]
    refine congrArg (fun f => μ_e.map f) (funext fun e_sm => Prod.ext (funext fun i => ?_)
      (funext fun cIdx => funext fun i => ?_))
    · exact congrFun (eqv.apply_symm_apply s_L) ⟨i.val, hCL i.property⟩
    · exact shamirPartial_eq_sim hkn hnq scale s L hL s_L (cts cIdx) (targets cIdx)
        (errs cIdx) (e_sm cIdx i) (hphase cIdx) i.val (cInt i.val) (hc_eq i.val)
  have hsim : multiShamirSim hkn hnq scale B_sm cts targets S C L hCL =
      (PMF.uniformOfFintype (L → Negacyclic (ZMod q) d)).bind fun s_L =>
        μ_e.map (simView s_L) := rfl
  rw [hreal, hsim]
  refine CloseTo.bind_right _ fun s_L _ => CloseTo.map ?_ (simView s_L)
  refine (closeTo_piFintype_sum fun cIdx =>
    (closeTo_piFintype_sum fun i : ↥(S \ C) =>
      (polySmudging_sub_closeTo (B_e := Nat.factorial n ^ 2 * B_e cIdx) (cInt i.val • errs cIdx)
        fun j => by
          rw [Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, abs_mul, Nat.cast_mul]
          exact mul_le_mul (hc_bd i.val) (herr cIdx j) (abs_nonneg _)
            (Int.natCast_nonneg _)).symm)).mono (Finset.sum_le_sum fun cIdx _ => ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_coe_nnreal]
  exact le_of_eq (congrArg ENNReal.ofReal (by push_cast; ring))

/-! ### 4. Boundary and Non-Vacuity Witnesses -/

-- End-to-end threshold BFV and BGV decryption witness at `n = 3, k = 1, q = 1511, t = 5, d = 1`,
-- `S = {1, 2}` (with `C = {0} ⊈ S`), nonzero secret `s = 7`, message `m = 2`, and nonzero noise.
private example :
    ∃ hq : Fact (Nat.Prime 1511),
      let _ := hq
      let hkn : 1 < 3 := by decide
      let hnq : 3 < 1511 := by decide
      let hcop : Nat.Coprime (Nat.factorial 3) 5 := by decide
      let S : Finset (Fin 3) := {1, 2}
      let s : Negacyclic (ZMod 1511) 1 := Negacyclic.ofCoeffs ![7]
      let r : Fin 1 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 4
      let shares := shamirShare hkn hnq r s
      let m : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![2]
      let e : Negacyclic ℤ 1 := Negacyclic.ofCoeffs ![1]
      let e_sm : Fin 3 → Negacyclic ℤ 1 := fun _ => Negacyclic.ofCoeffs ![1]
      let ctBfv : Ciphertext 1 1511 :=
        ⟨Negacyclic.ofCoeffs ![13],
          Negacyclic.ofCoeffs ![13] * s + castPoly ((BFV.delta 1511 5 : ℤ) • BFV.plainLift m + e)⟩
      let ctBgv : Ciphertext 1 1511 :=
        ⟨Negacyclic.ofCoeffs ![13],
          Negacyclic.ofCoeffs ![13] * s + castPoly (Negacyclic.ofCoeffs ![7])⟩
      2 * (5 * (Nat.factorial 3 ^ 2 * 1 + S.card * Nat.factorial 3 ^ 2 * 1) +
          (1511 % 5) * (Nat.factorial 3 ^ 2 * 4)) < 1511 ∧
        2 * (Nat.factorial 3 ^ 2 * 7 + S.card * Nat.factorial 3 ^ 2 * 5 * 1) < 1511 ∧
        shamirBfvDecrypt 5 hcop S ctBfv
          (fun i => shamirPartial 3 1 ctBfv (shares i) (e_sm i)) = m ∧
        shamirBgvDecrypt 5 hcop S ctBgv
          (fun i => shamirPartial 3 5 ctBgv (shares i) (e_sm i)) = m := by
  have hbfv :
      let s : Negacyclic (ZMod 1511) 1 := Negacyclic.ofCoeffs ![7]
      let m : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![2]
      let ct : Ciphertext 1 1511 := ⟨Negacyclic.ofCoeffs ![13],
        Negacyclic.ofCoeffs ![13] * s +
          castPoly ((BFV.delta 1511 5 : ℤ) • BFV.plainLift m + Negacyclic.ofCoeffs ![1])⟩
      shamirBfvDecrypt 5 (by decide) {1, 2} ct
        (fun i : Fin 3 => shamirPartial 3 1 ct
          (Negacyclic.ofCoeffs ![7 + 4 * ((i.val + 1 : ℕ) : ZMod 1511)])
          (Negacyclic.ofCoeffs ![1])) = m := by
    decide +kernel
  have hbgv :
      let s : Negacyclic (ZMod 1511) 1 := Negacyclic.ofCoeffs ![7]
      let m : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![2]
      let ct : Ciphertext 1 1511 := ⟨Negacyclic.ofCoeffs ![13],
        Negacyclic.ofCoeffs ![13] * s + castPoly (Negacyclic.ofCoeffs ![7])⟩
      shamirBgvDecrypt 5 (by decide) {1, 2} ct
        (fun i : Fin 3 => shamirPartial 3 5 ct
          (Negacyclic.ofCoeffs ![7 + 4 * ((i.val + 1 : ℕ) : ZMod 1511)])
          (Negacyclic.ofCoeffs ![1])) = m := by
    decide +kernel
  have hq : Fact (Nat.Prime 1511) := ⟨by norm_num⟩
  refine ⟨hq, ?_⟩
  have hsh : ∀ i : Fin 3, shamirShare (d := 1) (q := 1511) (k := 1) (n := 3)
      (by decide) (by decide) (fun _ _ => 4) (Negacyclic.ofCoeffs ![7]) i =
      Negacyclic.ofCoeffs ![7 + 4 * ((i.val + 1 : ℕ) : ZMod 1511)] := fun i => by
    ext j
    fin_cases j
    simp [shamirShare, Shamir.share, Shamir.zmodShamirParams,
      Shamir.Polynomial.sharingPolynomial_eval, Shamir.Polynomial.eval_tailPolynomial, mul_comm]
  refine ⟨by decide, by decide, ?_, ?_⟩
  · change shamirBfvDecrypt _ _ _ _ (fun i => shamirPartial 3 1 _
        (shamirShare _ _ _ _ i) _) = _
    simp_rw [hsh]
    exact hbfv
  · change shamirBgvDecrypt _ _ _ _ (fun i => shamirPartial 3 5 _
        (shamirShare _ _ _ _ i) _) = _
    simp_rw [hsh]
    exact hbgv

-- Non-vacuous `C ⊈ S`, `S.card > k + 1` simulation witness at `n = 4, k = 1, q = 5, d = 1`,
-- `C = L = {0}`, `S = {1, 2, 3}`, `B_sm = 2000`: verifies `C ⊆ L`, `L.card = 1`, `2 < S.card`,
-- `C ∩ S = ∅`, instantiates `multiShamir_closeTo`, and shows its bound is strictly below `1`.
private example :
    have hq : Nat.Prime 5 := by decide
    letI : Fact (Nat.Prime 5) := ⟨hq⟩
    let C : Finset (Fin 4) := {0}
    let L : Finset (Fin 4) := {0}
    let S : Finset (Fin 4) := {1, 2, 3}
    let hCL : C ⊆ L := by decide
    C ⊆ L ∧ L.card = 1 ∧ 2 < S.card ∧ C ∩ S = ∅ ∧
      ((((S \ C).card * 1 * Nat.factorial 4 ^ 2 * 1 : ℕ) : ℝ≥0) / (2 * 2000 + 1) : ℝ≥0) < 1 ∧
      CloseTo
        (multiShamirReal (d := 1) (q := 5) (Q := 1) (by decide : 1 < 4) (by decide : 4 < 5)
          1 2000 0 (fun _ => ⟨0, 0⟩) S C)
        (multiShamirSim (d := 1) (q := 5) (Q := 1) (by decide : 1 < 4) (by decide : 4 < 5)
          1 2000 (fun _ => ⟨0, 0⟩) (fun _ => 0) S C L hCL)
        (∑ cIdx : Fin 1,
          ((((S \ C).card * 1 * Nat.factorial 4 ^ 2 * (fun _ : Fin 1 => 1) cIdx : ℕ) : ℝ≥0) /
            (2 * 2000 + 1) : ℝ≥0)) := by
  have hq : Nat.Prime 5 := by decide
  let : Fact (Nat.Prime 5) := ⟨hq⟩
  have hcard : (({1, 2, 3} : Finset (Fin 4)) \ {0}).card = 3 := by decide
  have hCL : ({0} : Finset (Fin 4)) ⊆ {0} := by decide
  have hL : ({0} : Finset (Fin 4)).card = 1 := by decide
  refine ⟨hCL, hL, by decide, by decide, ?_, ?_⟩
  · simp only [hcard]
    norm_num [Nat.factorial]
  · exact multiShamir_closeTo (d := 1) (q := 5) (Q := 1) (by decide) (by decide)
      1 2000 0 (fun _ => ⟨0, 0⟩) (fun _ => 0) (fun _ => 0) (fun _ => 1)
      {1, 2, 3} {0} {0} hCL hL
      (fun _ => by simp only [Ciphertext.phase, mul_zero, sub_zero, smul_zero, map_zero, add_zero])
      (fun _ _ => by simp only [Negacyclic.coeffs_zero, Pi.zero_apply, abs_zero, Nat.cast_one,
        zero_le_one])

-- Coprimality necessity: at `n = 2, t = 2`, `¬ Nat.Coprime 2! 2` and `(2!)^2 ≡ 0 (mod 2)`.
private example :
    ¬ Nat.Coprime (Nat.factorial 2) 2 ∧ ((Nat.factorial 2 ^ 2 : ℕ) : ZMod 2) = 0 := by
  decide

-- Threshold necessity: at `n = 3, k = 1, q = 5`, two distinct secrets (`0` and `1`) yield the same
-- share at party `0`, so the singleton `{0}` (`card = 1 < 2`) cannot determine the secret.
private example :
    have hq : Nat.Prime 5 := by decide
    letI : Fact (Nat.Prime 5) := ⟨hq⟩
    let hkn : 1 < 3 := by decide
    let hnq : 3 < 5 := by decide
    let s₀ : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![0]
    let s₁ : Negacyclic (ZMod 5) 1 := Negacyclic.ofCoeffs ![1]
    let r₀ : Fin 1 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 0
    let r₁ : Fin 1 → Shamir.Randomness (Shamir.zmodShamirParams hkn hnq) := fun _ _ => 4
    s₀ ≠ s₁ ∧ shamirShare hkn hnq r₀ s₀ 0 = shamirShare hkn hnq r₁ s₁ 0 := by
  refine ⟨by decide, ?_⟩
  ext j
  fin_cases j
  simp only [shamirShare, Shamir.share, Shamir.zmodShamirParams,
    Shamir.Polynomial.sharingPolynomial_eval, Shamir.Polynomial.eval_tailPolynomial, Fin.isValue,
    Negacyclic.coeffs_ofCoeffs, Fin.sum_univ_one, Fin.val_zero, zero_add, pow_zero, mul_one,
    Nat.cast_one, one_mul, add_zero]
  decide

end Cslib.Crypto.RLWE.ThresholdFHE
