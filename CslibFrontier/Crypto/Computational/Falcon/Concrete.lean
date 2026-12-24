/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.ControlTime.Composition
public import CslibFrontier.Crypto.Computational.Falcon.BaseSampler
public import CslibFrontier.Crypto.Computational.Falcon.BerExp
public import CslibFrontier.Crypto.Computational.Falcon.BerExpLazy
public import CslibFrontier.Crypto.Computational.Falcon.Compression
public import CslibFrontier.Crypto.Computational.Falcon.Verification
public import CslibFrontier.Crypto.Computational.SIS.Ajtai.Concrete
public import CslibFrontier.Crypto.Computational.SIS.Ell2
public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Crypto.Computational.SIS.Native
public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.IID
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.BinaryDiv
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Foundations.Data.ZMod.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.RealizePPT

/-!
# Concrete verification, sampling, NTRU-SIS, and sharpness bounds for Falcon

Concrete parameter regimes, sampling closeness bounds, finite-control reductions to structured
`[1 | h]` NTRU-SIS (`falconVerificationMatrix`), and certified break witnesses built atop the
verification, compression, and Gaussian sampler specifications of [Falcon2020].

Scope: this module covers algebraic verification regimes, reference signature compression
capacity and bit-length bounds, `BerExp`/`BerExpLazy`/`BaseSampler` sampling bounds, and `[1 | h]`
`ℓ₂`-SIS transfer bounds for an arbitrary caller-supplied key distribution `setup`, together with
sharpness break witnesses. It does not formalize Falcon key generation (NTRU trapdoor sampling),
trapdoor signing, the random oracle model (ROM/QROM), or EUF-CMA signature security.

## Main definitions

* `Cslib.Crypto.Falcon.berExpError`: explicit `ℝ≥0` total-variation error `(k * δ) / 2 ^ 64` for
  `k` bounded-discrepancy Bernoulli exponential threshold draws.
* `Cslib.Crypto.Falcon.falconVerificationModuleMatrix`,
  `Cslib.Crypto.Falcon.falconVerificationMatrix`, `Cslib.Crypto.Falcon.falconPairVec`: the
  structured `[1 | h]` verification matrix and flattened signature vector `(s₁, s₂)`.
* `Cslib.Crypto.Falcon.FalconFamily`, `Cslib.Crypto.Falcon.FalconFamily.toSISParams`,
  `Cslib.Crypto.Falcon.IsFalconParityEll2Solution`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyZeroGame`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyCollisionGame`,
  `Cslib.Crypto.Falcon.FalconFamily.falconParityEll2SISGame`: parameterized concrete games and
  finite-control (`WithinControlProfile`) admissibility predicates.
* `Cslib.Crypto.Falcon.FalconFamily.falconZeroToEll2Solver`,
  `Cslib.Crypto.Falcon.FalconFamily.falconCollisionToEll2Solver`: explicit reductions into
  `falconParityEll2SISGame`.
* `Cslib.Crypto.Falcon.zeroTargetSampler`, `Cslib.Crypto.Falcon.falconQBasisZeroSolver`,
  `Cslib.Crypto.Falcon.falconUnitBasisZeroSolver`,
  `Cslib.Crypto.Falcon.falconTrivialCollisionSolver`: concrete sharpness and break witnesses.

## Main results

* `Cslib.Crypto.Falcon.isCentered_of_two_mul_natAbs_lt`,
  `Cslib.Crypto.Falcon.isCentered_of_pairSquaredNorm_le`,
  `Cslib.Crypto.Falcon.verify_of_signingRelation_of_bound`,
  `Cslib.Crypto.Falcon.not_isCentered_of_pairSquaredNorm_falcon1024`,
  `Cslib.Crypto.Falcon.reduce_eq_iff_of_isCentered`,
  `Cslib.Crypto.Falcon.isCentered_of_verify`: exact centering threshold `4 * B < q ^ 2`
  separating Falcon-512 from Falcon-1024, general relation-to-verification acceptance without a
  centering guard, and mod-`q` injectivity on centered signatures.
* `Cslib.Crypto.Falcon.isCentered_of_referenceCoefficientRange`,
  `Cslib.Crypto.Falcon.compressedBitLength_ge_nine_mul`,
  `Cslib.Crypto.Falcon.compressedBitLength_le_of_referenceCoefficientRange`,
  `Cslib.Crypto.Falcon.compressedByteLength_le_of_referenceCoefficientRange`,
  `Cslib.Crypto.Falcon.not_referenceCompressible_of_capacity_lt`,
  `Cslib.Crypto.Falcon.falcon_compressedPayloadBytes_feasible`,
  `Cslib.Crypto.Falcon.pairSquaredNorm_reconstructFirst_zero_le`,
  `Cslib.Crypto.Falcon.verify_zero_eq_true_of_squaredNormBound_ge`: sharp compression byte-budget
  and trivial norm-bound thresholds.
* `Cslib.Crypto.Falcon.berExpLazy_threshold_indistinguishableWithin`,
  `Cslib.Crypto.Falcon.eval_berExpLazyCoin_bytesRead_eq_one`,
  `Cslib.Crypto.Falcon.eval_baseSampler_gt`: `k`-sample Bernoulli closeness, early-stop
  probability, and concrete `BaseSampler` tail bounds.
* `Cslib.Crypto.Falcon.isEll2Solution_falconVerificationMatrix_of_verify_zero`,
  `Cslib.Crypto.Falcon.FalconFamily.sqrt_squaredNormBound_le_toSISParams_beta`,
  `Cslib.Crypto.Falcon.FalconFamily.isEll2Solution_toSISParams_of_verify_zero`,
  `Cslib.Crypto.Falcon.isEll2Solution_falconVerificationMatrix_of_verify_collision`,
  `Cslib.Crypto.Falcon.isFalconParityEll2Solution_iff_of_lt_q`,
  `Cslib.Crypto.Falcon.isFalconParityEll2Solution_of_verify_zero`,
  `Cslib.Crypto.Falcon.isFalconParityEll2Solution_of_verify_collision`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyZero_control_of_ell2SIS`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyCollision_control_of_ell2SIS`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyZeroSecure_of_ell2SISControlWithin`,
  `Cslib.Crypto.Falcon.FalconFamily.falconVerifyCollisionSecure_of_ell2SISControlWithin`: concrete
  finite-control reductions with explicit `ControlTime.ControlProfile` overhead constants and
  asymptotic uniform-PPT recovery over scaling parameter schedules.
* `Cslib.Crypto.Falcon.isPPT_falconQBasisZeroSolver`,
  `Cslib.Crypto.Falcon.isPPT_falconUnitBasisZeroSolver`,
  `Cslib.Crypto.Falcon.isPPT_falconTrivialCollisionSolver`,
  `Cslib.Crypto.Falcon.isPPT_zeroTargetSampler`,
  `Cslib.Crypto.Falcon.not_falconVerifyZero_of_q_sq_le_bound`,
  `Cslib.Crypto.Falcon.not_falconVerifyZeroSecure_of_frequently_q_sq_le_bound`,
  `Cslib.Crypto.Falcon.succProbability_falconParityEll2SIS_qBasisSolver_eq_zero`,
  `Cslib.Crypto.Falcon.not_falconParityEll2SIS_of_normBall_le_beta`,
  `Cslib.Crypto.Falcon.not_falconVerifyZero_of_normBall_le_bound`,
  `Cslib.Crypto.Falcon.not_falconVerifyCollision_of_normBall_le_bound`,
  `Cslib.Crypto.Falcon.not_falconVerifyZero_of_zeroSetup`,
  `Cslib.Crypto.Falcon.not_falconVerifyZeroSecure_const_uniform`: PPT certificates and breaks
  showing parameter, scaling, and setup hypotheses are load-bearing.

## References

* [P.-A. Fouque, J. Hoffstein, P. Kirchner, V. Lyubashevsky, T. Pornin, T. Prest,
  T. Ricosset, G. Seiler, W. Whyte, Z. Zhang, *FALCON: Fast-Fourier Lattice-Based Compact
  Signatures over NTRU*][Falcon2020], Sections 2.2.1, 2.3.2, and 3.13, Algorithms 10, 12, 14,
  16, 17, Table 3.1, and Table 3.3.
-/

public section

namespace Cslib.Crypto.Falcon

open Cslib Cslib.Probability Cslib.Probability.ControlTime
open Cslib.Crypto Turing.MultiTapeTM
open scoped BigOperators ENNReal NNReal Matrix

/-! ### Section 1: Concrete verification, centering, and compression regimes -/

section VerificationRegimes

/-- An integer polynomial whose coordinates satisfy `2 * (s i).natAbs < P.q` is already centered
modulo `P.q`. -/
theorem isCentered_of_two_mul_natAbs_lt {P : VerificationParams} {s : IntegerPolynomial P}
    (hs : ∀ i, 2 * (s i).natAbs < P.q) : IsCentered P s := by
  intro i
  have hcoe : (((s i : ZMod P.q).valMinAbs - s i : ℤ) : ZMod P.q) = 0 := by
    simp [ZMod.coe_valMinAbs]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ P.q).mp hcoe
  have hmin : ((s i : ZMod P.q).valMinAbs).natAbs ≤ P.q / 2 := ZMod.natAbs_valMinAbs_le _
  have hsi := hs i
  have hq : 0 < P.q := P.q_pos
  have hdiff : ((s i : ZMod P.q).valMinAbs - s i).natAbs < P.q := by omega
  have hk0 : k = 0 := by
    have hmul : P.q * k.natAbs = ((s i : ZMod P.q).valMinAbs - s i).natAbs := by
      rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
    rcases eq_or_ne k 0 with rfl | hkne
    · rfl
    · have : P.q ≤ P.q * k.natAbs := Nat.le_mul_of_pos_right P.q (Int.natAbs_pos.mpr hkne)
      omega
  subst hk0
  omega

/-- Whenever `4 * P.squaredNormBound < P.q ^ 2`, any short signature pair with
`pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound` automatically has `IsCentered P s₁`. -/
theorem isCentered_of_pairSquaredNorm_le {P : VerificationParams}
    (hq : 4 * P.squaredNormBound < P.q ^ 2) {s₁ s₂ : IntegerPolynomial P}
    (hnorm : pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound) : IsCentered P s₁ := by
  refine isCentered_of_two_mul_natAbs_lt fun i => ?_
  have hi_le : (s₁ i).natAbs ^ 2 ≤ pairSquaredNorm P s₁ s₂ := by
    have hterm : (s₁ i).natAbs ^ 2 ≤ ∑ j, (s₁ j).natAbs ^ 2 :=
      Finset.single_le_sum (f := fun j => (s₁ j).natAbs ^ 2)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    exact hterm.trans (Nat.le_add_right _ _)
  have hsq : (2 * (s₁ i).natAbs) ^ 2 < P.q ^ 2 := by
    calc (2 * (s₁ i).natAbs) ^ 2 = 4 * (s₁ i).natAbs ^ 2 := by ring
      _ ≤ 4 * P.squaredNormBound := Nat.mul_le_mul_left 4 (hi_le.trans hnorm)
      _ < P.q ^ 2 := hq
  exact (Nat.pow_lt_pow_iff_left (by omega : 2 ≠ 0)).mp hsq

/-- For any `VerificationParams`, `SigningRelation` and the squared-norm bound alone imply
`verify P h c s₂ = true` without requiring `IsCentered P s₁` or `4 * B < q ^ 2`. -/
theorem verify_of_signingRelation_of_bound {P : VerificationParams}
    {h c : Polynomial P} {s₁ s₂ : IntegerPolynomial P}
    (hrel : SigningRelation P h c s₁ s₂)
    (hnorm : pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound) :
    verify P h c s₂ = true := by
  have hrec : ∀ i, (reconstructFirst P h c s₂ i).natAbs ≤ (s₁ i).natAbs := fun i => by
    have hcoeff : reconstructFirst P h c s₂ i = ((s₁ i : ZMod P.q).valMinAbs) := by
      simp [reconstructFirst, SIS.liftCentered, reconstructResidue_eq_reduce P hrel]
    rw [hcoeff]
    exact ZMod.natAbs_min_of_le_div_two P.q ((s₁ i : ZMod P.q).valMinAbs) (s₁ i)
      (by rw [ZMod.coe_valMinAbs]) (ZMod.natAbs_valMinAbs_le _)
  have hpair : pairSquaredNorm P (reconstructFirst P h c s₂) s₂ ≤ pairSquaredNorm P s₁ s₂ :=
    Nat.add_le_add_right
      (Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left (hrec i) 2) _
  exact (verify_eq_true_iff P h c s₂).mpr (hpair.trans hnorm)

/-- Concrete sharpness for Falcon-1024 (`4 * 70265242 > 12289 ^ 2`): the polynomial with
`s₁ 0 = 6145` satisfies `pairSquaredNorm .falcon1024 s₁ 0 ≤ 70265242`, yet `¬ IsCentered` and
reconstruction flips coordinate `0` from `6145` to `-6144`. -/
theorem not_isCentered_of_pairSquaredNorm_falcon1024 (h : Polynomial .falcon1024) :
    let s₁ : IntegerPolynomial .falcon1024 := fun i => if (i : ℕ) = 0 then 6145 else 0
    pairSquaredNorm .falcon1024 s₁ 0 ≤ VerificationParams.falcon1024.squaredNormBound ∧
      ¬ IsCentered .falcon1024 s₁ ∧
      reconstructFirst .falcon1024 h (reduce .falcon1024 s₁) 0 ⟨0, by decide⟩ = -6144 := by
  intro s₁
  have hsum : (∑ i : Fin VerificationParams.falcon1024.n, (s₁ i).natAbs ^ 2) = 6145 ^ 2 := by
    rw [Finset.sum_eq_single (⟨0, by decide⟩ : Fin VerificationParams.falcon1024.n)
      (fun j _ hj => by simp [s₁, Fin.ext_iff.not.mp hj]) (by simp)]
    simp [s₁]
  have hnorm : pairSquaredNorm .falcon1024 s₁ 0 ≤
      VerificationParams.falcon1024.squaredNormBound := by
    change (∑ i, (s₁ i).natAbs ^ 2) + (∑ i, ((0 : IntegerPolynomial .falcon1024) i).natAbs ^ 2) ≤
      70265242
    simp [hsum]
  have hnot : ¬ IsCentered .falcon1024 s₁ := fun hc =>
    absurd (hc ⟨0, by decide⟩) (by decide)
  have hrec : reconstructFirst .falcon1024 h (reduce .falcon1024 s₁) 0 ⟨0, by decide⟩ = -6144 := by
    have hrec0 : reconstructResidue .falcon1024 h (reduce .falcon1024 s₁) 0 =
        reduce .falcon1024 s₁ := by
      ext j
      have hzero : (reduce .falcon1024 (0 : IntegerPolynomial .falcon1024)).coeffs = 0 :=
        funext fun _ => by simp [reduce]
      rw [reconstructResidue, Negacyclic.coeffs_sub, Negacyclic.coeffs_mul, hzero,
        zero_negacyclicMul, sub_zero]
    rw [reconstructFirst, SIS.liftCentered, hrec0, reduce_coeffs]
    decide
  exact ⟨hnorm, hnot, hrec⟩

/-- Centered integer polynomials are uniquely determined by their mod-`q` reduction `reduce P`. -/
theorem reduce_eq_iff_of_isCentered {P : VerificationParams} {s s' : IntegerPolynomial P}
    (hs : IsCentered P s) (hs' : IsCentered P s') :
    reduce P s = reduce P s' ↔ s = s' := by
  refine ⟨fun h => funext fun i => ?_, congrArg (reduce P)⟩
  have hi : (s i : ZMod P.q) = (s' i : ZMod P.q) := by
    simpa only [reduce_coeffs] using congrFun (congrArg Negacyclic.coeffs h) i
  rw [← hs i, ← hs' i, hi]

/-- Whenever `4 * P.squaredNormBound < P.q ^ 2` (such as `VerificationParams.falcon512`), any
accepted signature `verify P h c s₂ = true` already has `IsCentered P s₂`. -/
theorem isCentered_of_verify {P : VerificationParams} (hq : 4 * P.squaredNormBound < P.q ^ 2)
    {h c : Polynomial P} {s₂ : IntegerPolynomial P} (hv : verify P h c s₂ = true) :
    IsCentered P s₂ := by
  have hsymm : pairSquaredNorm P s₂ (reconstructFirst P h c s₂) ≤ P.squaredNormBound := by
    simpa only [pairSquaredNorm, Nat.add_comm] using (verify_eq_true_iff P h c s₂).mp hv
  exact isCentered_of_pairSquaredNorm_le hq hsymm

/-- Whenever `4095 ≤ P.q`, every polynomial in `ReferenceCoefficientRange` is centered modulo
`P.q`. -/
theorem isCentered_of_referenceCoefficientRange {P : VerificationParams} (hq : 4095 ≤ P.q)
    {s : IntegerPolynomial P} (hs : ReferenceCoefficientRange P s) : IsCentered P s :=
  isCentered_of_two_mul_natAbs_lt fun i => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (hs i)) (by omega)

/-- Every polynomial of dimension `P.n` uses at least `9 * P.n` compressed bits. -/
theorem compressedBitLength_ge_nine_mul (P : VerificationParams) (s : IntegerPolynomial P) :
    9 * P.n ≤ compressedBitLength P s := by
  calc 9 * P.n = ∑ _i : Fin P.n, 9 := by simp [Nat.mul_comm]
    _ ≤ ∑ i : Fin P.n, (9 + (s i).natAbs / 128) :=
      Finset.sum_le_sum fun i _ => Nat.le_add_right 9 _

/-- Every polynomial in `ReferenceCoefficientRange` uses at most `24 * P.n` compressed bits. -/
theorem compressedBitLength_le_of_referenceCoefficientRange {P : VerificationParams}
    {s : IntegerPolynomial P} (hs : ReferenceCoefficientRange P s) :
    compressedBitLength P s ≤ 24 * P.n := by
  calc compressedBitLength P s = ∑ i : Fin P.n, (9 + (s i).natAbs / 128) := rfl
    _ ≤ ∑ _i : Fin P.n, 24 := Finset.sum_le_sum fun i _ => by
      have hi := hs i
      omega
    _ = 24 * P.n := by simp [Nat.mul_comm]

/-- A reference-compressible polynomial fits within `3 * P.n` bytes. -/
theorem compressedByteLength_le_of_referenceCoefficientRange {P : VerificationParams}
    {s : IntegerPolynomial P} (hs : ReferenceCoefficientRange P s) :
    compressedByteLength P s ≤ 3 * P.n :=
  (compressedByteLength_le_iff (3 * P.n) P s).mpr
    ((compressedBitLength_le_of_referenceCoefficientRange hs).trans (by omega))

/-- Sharp byte-budget impossibility: whenever `8 * capacityBytes < 9 * P.n`, no polynomial can
satisfy `ReferenceCompressible capacityBytes P s`. -/
theorem not_referenceCompressible_of_capacity_lt {P : VerificationParams} {capacityBytes : ℕ}
    (hcap : 8 * capacityBytes < 9 * P.n) (s : IntegerPolynomial P) :
    ¬ ReferenceCompressible capacityBytes P s := by
  rw [referenceCompressible_iff_bitCapacity]
  rintro ⟨_, hbit⟩
  have hmin := compressedBitLength_ge_nine_mul P s
  omega

/-- Both Falcon-512 (`625` bytes) and Falcon-1024 (`1239` bytes) satisfy the `9 * n ≤ 8 * capacity`
compression threshold, whereas `575` and `1151` bytes are impossible. -/
theorem falcon_compressedPayloadBytes_feasible :
    9 * VerificationParams.falcon512.n ≤ 8 * falcon512CompressedPayloadBytes ∧
      8 * 575 < 9 * VerificationParams.falcon512.n ∧
      9 * VerificationParams.falcon1024.n ≤ 8 * falcon1024CompressedPayloadBytes ∧
      8 * 1151 < 9 * VerificationParams.falcon1024.n := by
  decide

/-- Squared norm of a centered residue polynomial `reconstructFirst P h c 0` is always at most
`P.n * (P.q / 2) ^ 2`. -/
theorem pairSquaredNorm_reconstructFirst_zero_le (P : VerificationParams) (h c : Polynomial P) :
    pairSquaredNorm P (reconstructFirst P h c 0) 0 ≤ P.n * (P.q / 2) ^ 2 := by
  have hsum : (∑ i : Fin P.n, (reconstructFirst P h c 0 i).natAbs ^ 2) ≤ P.n * (P.q / 2) ^ 2 := by
    calc (∑ i : Fin P.n, (reconstructFirst P h c 0 i).natAbs ^ 2)
        ≤ ∑ _i : Fin P.n, (P.q / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (ZMod.natAbs_valMinAbs_le _) 2
      _ = P.n * (P.q / 2) ^ 2 := by simp
  simpa [pairSquaredNorm] using hsum

/-- Norm-bound triviality threshold: whenever `P.n * (P.q / 2) ^ 2 ≤ P.squaredNormBound`, the
zero vector `s₂ = 0` passes `verify` for every public key `h` and every hash point `c`. -/
theorem verify_zero_eq_true_of_squaredNormBound_ge {P : VerificationParams}
    (hb : P.n * (P.q / 2) ^ 2 ≤ P.squaredNormBound) (h c : Polynomial P) :
    verify P h c 0 = true :=
  (verify_eq_true_iff P h c 0).mpr ((pairSquaredNorm_reconstructFirst_zero_le P h c).trans hb)

end VerificationRegimes

/-! ### Section 2: Concrete Bernoulli and BaseSampler sampling bounds -/

section SamplingBounds

/-- Concrete statistical-error budget `((k * δ : ℕ) : ℝ≥0) / 2 ^ 64` for `k` calls to a 64-bit
threshold Bernoulli sampler whose thresholds drift by at most `δ` ULPs. -/
@[expose] noncomputable def berExpError (k δ : ℕ) : ℝ≥0 :=
  ((k * δ : ℕ) : ℝ≥0) / 2 ^ 64

/-- Strict `< 1` regime characterization for `berExpError k δ`. -/
theorem berExpError_lt_one (k δ : ℕ) : berExpError k δ < 1 ↔ k * δ < 2 ^ 64 := by
  rw [berExpError, div_lt_one (by norm_num)]
  exact_mod_cast Iff.rfl

/-- Total-variation closeness of two 64-bit threshold coins separated by at most `δ` ULPs. -/
theorem closeTo_berExpThresholdCoin {t₁ t₂ : BerExpThreshold} {δ : ℕ}
    (hδ : Int.natAbs ((t₁.val : ℤ) - t₂.val) ≤ δ) :
    CloseTo (ProbComp.eval (berExpThresholdCoin t₁)) (ProbComp.eval (berExpThresholdCoin t₂))
      (berExpError 1 δ) := by
  rw [Game.closeTo_iff_advantage_le, ← NNReal.coe_le_coe, Game.coe_advantage,
    Game.coe_succProbability, Game.coe_succProbability,
    eval_berExpThresholdCoin_true, eval_berExpThresholdCoin_true, berExpError]
  push_cast
  rw [one_mul, ← sub_div, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 ^ 64)]
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  have habs : |(t₁.val : ℤ) - t₂.val| ≤ δ := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hδ
  exact_mod_cast habs

/-- Closeness across `k` independent threshold coin tuples when each index `i` drifts by at most
`δ` ULPs. -/
theorem closeTo_berExpLazyTuple (k δ : ℕ) (t₁ t₂ : Fin k → BerExpThreshold)
    (hδ : ∀ i, Int.natAbs (((t₁ i).val : ℤ) - (t₂ i).val) ≤ δ) :
    CloseTo
      (PMF.piFin fun i => (ProbComp.eval (berExpLazyCoin (t₁ i))).map BerExpLazyResult.accepted)
      (PMF.piFin fun i => ProbComp.eval (berExpThresholdCoin (t₂ i)))
      (berExpError k δ) := by
  have hpi := CloseTo.piFin (p := fun i =>
      (ProbComp.eval (berExpLazyCoin (t₁ i))).map BerExpLazyResult.accepted)
    (q := fun i => ProbComp.eval (berExpThresholdCoin (t₂ i)))
    (δ := (berExpError 1 δ : ℝ≥0∞)) fun i => by
      rw [eval_berExpLazyCoin_accepted]
      exact closeTo_berExpThresholdCoin (hδ i)
  have herr : (k : ℝ≥0∞) * (berExpError 1 δ : ℝ≥0∞) = (berExpError k δ : ℝ≥0∞) := by
    ennreal_to_nnreal [berExpError]
    rw [← mul_div_assoc, ← Nat.cast_mul, one_mul]
  simpa only [herr] using hpi

/-- **Concrete `k`-sample Bernoulli distinguishing bound.** Any `k`-sample distinguisher comparing
lazy byte-by-byte rejection sampling (`berExpLazyCoin`) against possibly quantized 64-bit
thresholds `t₂` within `δ` ULPs has advantage at most `berExpError k δ`, with `0` advantage at
matching thresholds (`δ = 0`). -/
theorem berExpLazy_threshold_indistinguishableWithin (k δ : ℕ)
    (t₁ t₂ : ℕ → Fin k → BerExpThreshold)
    (hδ : ∀ κ i, Int.natAbs (((t₁ κ i).val : ℤ) - (t₂ κ i).val) ≤ δ) :
    Game.IndistinguishableWithin
      (fun (D : ℕ → (Fin k → Bool) → Game) κ => (PMF.piFin fun i =>
        (ProbComp.eval (berExpLazyCoin (t₁ κ i))).map BerExpLazyResult.accepted) >>= D κ)
      (fun (D : ℕ → (Fin k → Bool) → Game) κ =>
        (PMF.piFin fun i => ProbComp.eval (berExpThresholdCoin (t₂ κ i))) >>= D κ)
      (fun _ (_ : Unit) _ => True) (fun _ _ => berExpError k δ) :=
  fun κ _ D _ => Game.advantage_bind_le_of_closeTo
    (closeTo_berExpLazyTuple k δ (t₁ κ) (t₂ κ) (hδ κ)) (D κ)

/-- Exact first-byte early-stop probability of `berExpLazyCoin`: `255 / 256` of draws finish after
reading a single random byte (`bytesRead = 1`). -/
theorem eval_berExpLazyCoin_bytesRead_eq_one (threshold : BerExpThreshold) :
    Pr[(fun r => decide (r.bytesRead = 1)) <$> berExpLazyCoin threshold] = 255 / 2 ^ 8 := by
  have hmap : (ProbComp.eval (berExpLazyCoin threshold)).map (fun r => decide (r.bytesRead = 1)) =
      ((ProbComp.eval (berExpLazyCoin threshold)).map
        (fun r => decide (1 < r.bytesRead))).map Bool.not := by
    rw [PMF.map_comp]
    refine PMF.map_congr_on_support _ _ _ fun r hr => ?_
    have hge := (mem_support_berExpLazyCoin_bytesRead hr).1
    cases eq_or_lt_of_le hge with
    | inl h => simp [← h]
    | inr h => simp [h, Nat.ne_of_gt h]
  have hgt := eval_berExpLazyCoin_bytesRead_gt_one threshold
  rw [ProbComp.eval_map] at hgt ⊢
  rw [hmap, ← Game.coe_succProbability, Game.succProbability_not, Game.coe_failProbability,
    PMF.toReal_false_eq_one_sub, hgt]
  norm_num

/-- Exact `BaseSampler` tail probability above any threshold index `i : Fin 18`:
`Pr[i < z] = baseSamplerReverseCumulativeThreshold i / 2 ^ 72`. -/
theorem eval_baseSampler_gt (i : Fin 18) :
    Pr[(fun z => decide (i.val < z.val)) <$> baseSampler] =
      (baseSamplerReverseCumulativeThreshold i : ℝ) / 2 ^ 72 := by
  rw [ProbComp.eval_map, PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum fun _ _ => by split_ifs <;> simp [PMF.apply_ne_top]]
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter]
  simp_rw [eval_baseSampler]
  rw [← Finset.sum_div, ← Nat.cast_sum, baseSampler_reverseCumulativeThreshold_eq_sum]

end SamplingBounds

/-! ### Section 3: Plain-model `[1 | h]` NTRU-SIS reductions and finite control -/

section NTRUSIS

/-- One-by-two module matrix `[1 | h]` over `ZMod P.q[X]/(X^P.n + 1)` representing Falcon's
linear verification equation `s₁ + s₂ * h = 0`. -/
@[expose] def falconVerificationModuleMatrix (P : VerificationParams) (h : Polynomial P) :
    Matrix (Fin 1) (Fin 2) (Fin P.n → ZMod P.q) :=
  Matrix.of fun _ j => ![(1 : Polynomial P).coeffs, h.coeffs] j

/-- Unstructured `P.n × (2 * P.n)` NTRU-SIS parity-check matrix for `[1 | h]`. -/
@[expose] def falconVerificationMatrix (P : VerificationParams) (h : Polynomial P) :
    Matrix (Fin P.n) (Fin (2 * P.n)) (ZMod P.q) :=
  (expandModuleMatrix (falconVerificationModuleMatrix P h)).submatrix
    (finCongr (Nat.one_mul P.n).symm) id

/-- Concatenated integer vector `(s₁, s₂) ∈ ℤ^(2 * P.n)` corresponding to a Falcon pair. -/
@[expose] def falconPairVec (P : VerificationParams) (s₁ s₂ : IntegerPolynomial P) :
    Fin (2 * P.n) → ℤ :=
  flattenPolyVec ![s₁, s₂]

/-- Multiplying `falconVerificationMatrix P h` by `(s₁, s₂)` modulo `P.q` yields the coefficients
of `reduce P s₁ + reduce P s₂ * h`. -/
theorem falconVerificationMatrix_mulVec_falconPairVec (P : VerificationParams)
    (h : Polynomial P) (s₁ s₂ : IntegerPolynomial P) :
    falconVerificationMatrix P h *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) =
      (reduce P s₁ + reduce P s₂ * h).coeffs := by
  have hcast : (Int.cast ∘ falconPairVec P s₁ s₂ : Fin (2 * P.n) → ZMod P.q) =
      flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs] := by
    funext k
    obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective k
    fin_cases j <;> simp [falconPairVec, flattenPolyVec_apply, reduce]
  have hmod : (expandModuleMatrix (falconVerificationModuleMatrix P h)) *ᵥ
        flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs] =
      flattenPolyVec (fun _ : Fin 1 => (reduce P s₁ + reduce P s₂ * h).coeffs) := by
    rw [expandModuleMatrix_mulVec]
    congr 1
    funext r
    fin_cases r
    dsimp only [moduleSISMap, innerPoly]
    rw [Fin.sum_univ_two]
    simp only [falconVerificationModuleMatrix, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Negacyclic.one_negacyclicMul,
      Negacyclic.coeffs_add, Negacyclic.coeffs_mul]
    rw [negacyclicMul_comm h.coeffs (reduce P s₂).coeffs]
  ext i
  have hi : finProdFinEquiv (0, i) = finCongr (Nat.one_mul P.n).symm i := by
    ext
    simp [finProdFinEquiv]
  rw [falconVerificationMatrix, hcast]
  have hsub : ((expandModuleMatrix (falconVerificationModuleMatrix P h)).submatrix
      (finCongr (Nat.one_mul P.n).symm) id *ᵥ
        flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs]) i =
      (expandModuleMatrix (falconVerificationModuleMatrix P h) *ᵥ
        flattenPolyVec ![(reduce P s₁).coeffs, (reduce P s₂).coeffs])
          (finCongr (Nat.one_mul P.n).symm i) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hsub, hmod, ← hi, flattenPolyVec_apply]

/-- The parity-check equation `falconVerificationMatrix P h *ᵥ (s₁, s₂) = 0` holds modulo `P.q` if
and only if `SigningRelation P h 0 s₁ s₂` holds. -/
theorem falconVerificationMatrix_mulVec_eq_zero_iff (P : VerificationParams) (h : Polynomial P)
    (s₁ s₂ : IntegerPolynomial P) :
    falconVerificationMatrix P h *ᵥ (Int.cast ∘ falconPairVec P s₁ s₂) = 0 ↔
      SigningRelation P h 0 s₁ s₂ := by
  rw [falconVerificationMatrix_mulVec_falconPairVec, SigningRelation]
  constructor
  · intro heq
    exact Negacyclic.ext (funext fun i => congrFun heq i)
  · intro heq
    rw [heq]
    rfl

/-- Sum of squares of `falconPairVec P s₁ s₂` equals `pairSquaredNorm P s₁ s₂`. -/
theorem sum_sq_falconPairVec (P : VerificationParams) (s₁ s₂ : IntegerPolynomial P) :
    (∑ k : Fin (2 * P.n), (falconPairVec P s₁ s₂ k : ℝ) ^ 2) = (pairSquaredNorm P s₁ s₂ : ℝ) := by
  have hsum : (∑ k : Fin (2 * P.n), (falconPairVec P s₁ s₂ k).natAbs ^ 2) =
      pairSquaredNorm P s₁ s₂ := by
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [falconPairVec, flattenPolyVec_apply, pairSquaredNorm]
  rw [← hsum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (falconPairVec P s₁ s₂ k) ^ 2 = ((falconPairVec P s₁ s₂ k).natAbs : ℤ) ^ 2 :=
    (Int.natAbs_sq (falconPairVec P s₁ s₂ k)).symm
  rw [← Int.cast_pow, hk, Int.cast_pow, Int.cast_natCast]

/-- Nonzero characterization of `falconPairVec`. -/
theorem falconPairVec_ne_zero_iff {P : VerificationParams} {s₁ s₂ : IntegerPolynomial P} :
    falconPairVec P s₁ s₂ ≠ 0 ↔ s₁ ≠ 0 ∨ s₂ ≠ 0 := by
  rw [falconPairVec, ne_eq, ← flattenPolyVec_zero, flattenPolyVec_injective.eq_iff]
  constructor
  · intro hne
    by_contra h
    push Not at h
    exact hne (by ext j i; fin_cases j <;> simp [h])
  · rintro (hs₁ | hs₂) heq
    · exact hs₁ (by simpa using congrFun heq 0)
    · exact hs₂ (by simpa using congrFun heq 1)

private theorem list_ofFn_falconPairVec {P : VerificationParams} (s₁ s₂ : IntegerPolynomial P) :
    List.ofFn (falconPairVec P s₁ s₂) = List.ofFn s₁ ++ List.ofFn s₂ := by
  refine List.ext_getElem (by simp [Nat.two_mul]) fun k hk _ => ?_
  simp only [List.length_ofFn] at hk
  rw [List.getElem_ofFn]
  by_cases hlt : k < P.n
  · have hfin : (⟨k, hk⟩ : Fin (2 * P.n)) = finProdFinEquiv (0, ⟨k, hlt⟩) := by
      ext; simp [finProdFinEquiv]
    rw [hfin, falconPairVec, flattenPolyVec_apply, Matrix.cons_val_zero,
      List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
  · have hge : P.n ≤ k := Nat.le_of_not_lt hlt
    have hsub : k - P.n < P.n := by omega
    have hfin : (⟨k, hk⟩ : Fin (2 * P.n)) = finProdFinEquiv (1, ⟨k - P.n, hsub⟩) := by
      ext; simp [finProdFinEquiv, hge]
    rw [hfin, falconPairVec, flattenPolyVec_apply, Matrix.cons_val_one,
      List.getElem_append_right (by simp [hge])]
    simp

/-- Reconstruction of `s₁ := reconstructFirst P h c s₂` always satisfies `SigningRelation`. -/
theorem signingRelation_reconstructFirst (P : VerificationParams) (h c : Polynomial P)
    (s₂ : IntegerPolynomial P) : SigningRelation P h c (reconstructFirst P h c s₂) s₂ := by
  rw [SigningRelation]
  ext i
  simp [reconstructFirst, reduce, SIS.intCast_comp_liftCentered, reconstructResidue]

/-- **Zero-point verification to `[1 | h]` `ℓ₂`-SIS.** Any nonzero accepted signature `s₂` at
target `0` yields an `ℓ₂`-SIS solution for `falconVerificationMatrix P h` of norm at most
`√P.squaredNormBound`. -/
theorem isEll2Solution_falconVerificationMatrix_of_verify_zero {P : VerificationParams}
    {h : Polynomial P} {s₂ : IntegerPolynomial P} (hs₂ : s₂ ≠ 0)
    (hv : verify P h 0 s₂ = true) :
    SIS.IsEll2Solution (falconVerificationMatrix P h) (Real.sqrt P.squaredNormBound)
      (falconPairVec P (reconstructFirst P h 0 s₂) s₂) := by
  have hnorm : pairSquaredNorm P (reconstructFirst P h 0 s₂) s₂ ≤ P.squaredNormBound :=
    (verify_eq_true_iff P h 0 s₂).mp hv
  refine ⟨falconPairVec_ne_zero_iff.mpr (Or.inr hs₂), ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), EuclideanSpace.norm_sq_eq]
    have hnormSq : (∑ i : Fin (2 * P.n),
        ‖(WithLp.toLp 2 fun j => (falconPairVec P (reconstructFirst P h 0 s₂) s₂ j : ℝ)).ofLp i‖ ^
          2) = (pairSquaredNorm P (reconstructFirst P h 0 s₂) s₂ : ℝ) := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        sum_sq_falconPairVec P (reconstructFirst P h 0 s₂) s₂
    rw [hnormSq, Real.sq_sqrt (Nat.cast_nonneg _)]
    exact_mod_cast hnorm
  · exact (falconVerificationMatrix_mulVec_eq_zero_iff P h _ s₂).mpr
      (signingRelation_reconstructFirst P h 0 s₂)

/-- Auxiliary quadratic bound: `(a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2)` summed coordinatewise bounds the
squared Euclidean norm of `u - v`. -/
private theorem sum_sq_sub_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    (∑ i, (u i - v i) ^ 2) ≤ 2 * (∑ i, u i ^ 2 + ∑ i, v i ^ 2) := by
  calc (∑ i, (u i - v i) ^ 2)
      ≤ ∑ i, 2 * (u i ^ 2 + v i ^ 2) :=
          Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (u i + v i)]
    _ = 2 * (∑ i, u i ^ 2 + ∑ i, v i ^ 2) := by rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-- **Shared-point collision to `[1 | h]` `ℓ₂`-SIS.** Two distinct valid signatures `s₂ ≠ s₂'` for
the same target `c` yield a nonzero `ℓ₂`-SIS solution for `falconVerificationMatrix P h` of norm at
most `2 * √P.squaredNormBound`. When `reduce P s₂ ≠ reduce P s₂'` (which holds for all centered
signatures, for reference-compressed signatures whenever `4095 ≤ P.q` by
`isCentered_of_referenceCoefficientRange`, and whenever `4 * P.squaredNormBound < P.q ^ 2`),
this difference is also nonzero modulo `P.q` (`isFalconParityEll2Solution_of_verify_collision`),
excluding trivial `q · e₀` multiples even when `P.q < 2 * √P.squaredNormBound` as in
`VerificationParams.falcon1024`. -/
theorem isEll2Solution_falconVerificationMatrix_of_verify_collision {P : VerificationParams}
    {h c : Polynomial P} {s₂ s₂' : IntegerPolynomial P} (hne : s₂ ≠ s₂')
    (hv : verify P h c s₂ = true) (hv' : verify P h c s₂' = true) :
    SIS.IsEll2Solution (falconVerificationMatrix P h) (2 * Real.sqrt P.squaredNormBound)
      (falconPairVec P (reconstructFirst P h c s₂ - reconstructFirst P h c s₂') (s₂ - s₂')) := by
  set s₁ := reconstructFirst P h c s₂
  set s₁' := reconstructFirst P h c s₂'
  have hrel : SigningRelation P h 0 (s₁ - s₁') (s₂ - s₂') := by
    have h1 := signingRelation_reconstructFirst P h c s₂
    have h2 := signingRelation_reconstructFirst P h c s₂'
    have hred₁ : reduce P (s₁ - s₁') = reduce P s₁ - reduce P s₁' := by ext i; simp [reduce]
    have hred₂ : reduce P (s₂ - s₂') = reduce P s₂ - reduce P s₂' := by ext i; simp [reduce]
    rw [SigningRelation, hred₁, hred₂]
    calc reduce P s₁ - reduce P s₁' + (reduce P s₂ - reduce P s₂') * h
        = (reduce P s₁ + reduce P s₂ * h) - (reduce P s₁' + reduce P s₂' * h) := by ring
      _ = 0 := by rw [h1, h2, sub_self]
  have hnorm₁ : pairSquaredNorm P s₁ s₂ ≤ P.squaredNormBound :=
    (verify_eq_true_iff P h c s₂).mp hv
  have hnorm₂ : pairSquaredNorm P s₁' s₂' ≤ P.squaredNormBound :=
    (verify_eq_true_iff P h c s₂').mp hv'
  have hsum : (∑ k : Fin (2 * P.n), (falconPairVec P (s₁ - s₁') (s₂ - s₂') k : ℝ) ^ 2) ≤
      (2 * Real.sqrt P.squaredNormBound) ^ 2 := by
    have hpt : ∀ k : Fin (2 * P.n), (falconPairVec P (s₁ - s₁') (s₂ - s₂') k : ℝ) =
        (falconPairVec P s₁ s₂ k : ℝ) - (falconPairVec P s₁' s₂' k : ℝ) := by
      intro k
      obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
      fin_cases j <;> simp [falconPairVec, flattenPolyVec_apply]
    have hle := sum_sq_sub_le (fun k => (falconPairVec P s₁ s₂ k : ℝ))
      (fun k => (falconPairVec P s₁' s₂' k : ℝ))
    calc (∑ k, (falconPairVec P (s₁ - s₁') (s₂ - s₂') k : ℝ) ^ 2)
        = ∑ k, ((falconPairVec P s₁ s₂ k : ℝ) - (falconPairVec P s₁' s₂' k : ℝ)) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by rw [hpt k]
      _ ≤ 2 * (∑ k, (falconPairVec P s₁ s₂ k : ℝ) ^ 2 +
            ∑ k, (falconPairVec P s₁' s₂' k : ℝ) ^ 2) := hle
      _ = 2 * ((pairSquaredNorm P s₁ s₂ : ℝ) + (pairSquaredNorm P s₁' s₂' : ℝ)) := by
          rw [sum_sq_falconPairVec, sum_sq_falconPairVec]
      _ ≤ 2 * ((P.squaredNormBound : ℝ) + (P.squaredNormBound : ℝ)) := by
          gcongr
      _ = (2 * Real.sqrt P.squaredNormBound) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          ring
  refine ⟨falconPairVec_ne_zero_iff.mpr (Or.inr (sub_ne_zero.mpr hne)), ?_, ?_⟩
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.norm_sq_eq]
    simpa only [Real.norm_eq_abs, sq_abs] using hsum
  · exact (falconVerificationMatrix_mulVec_eq_zero_iff P h _ _).mpr hrel

/-- `z` is a non-`q`-trivial `[1 | h]` NTRU-SIS solution for `falconVerificationMatrix P h` at
Euclidean bound `β` ([Falcon2020], Sections 2.2.1 and 2.3.2): `z ≢ 0 (mod P.q)`
(`(Int.cast ∘ z : Fin (2 * P.n) → ZMod P.q) ≠ 0`), `‖z‖₂ ≤ β`, and
`falconVerificationMatrix P h *ᵥ (Int.cast ∘ z) = 0`. Excluding `q`-multiples `q · ℤ^{2n}` matches
R-SIS over `Polynomial P`, coincides with `SIS.IsEll2Solution` whenever `β < P.q`
(`isFalconParityEll2Solution_iff_of_lt_q`), and prevents trivial `q · e₀` collapse when
`P.q < 2 * √P.squaredNormBound` as on `VerificationParams.falcon1024`. -/
@[expose] def IsFalconParityEll2Solution (P : VerificationParams) (h : Polynomial P) (β : ℝ)
    (z : Fin (2 * P.n) → ℤ) : Prop :=
  (Int.cast ∘ z : Fin (2 * P.n) → ZMod P.q) ≠ 0 ∧
    SIS.IsEll2Solution (falconVerificationMatrix P h) β z

/-- Increasing the Euclidean norm bound preserves `IsFalconParityEll2Solution`. -/
theorem IsFalconParityEll2Solution.mono {P : VerificationParams} {h : Polynomial P}
    {β β' : ℝ} {z : Fin (2 * P.n) → ℤ}
    (hz : IsFalconParityEll2Solution P h β z) (hβ : β ≤ β') :
    IsFalconParityEll2Solution P h β' z :=
  ⟨hz.1, hz.2.mono hβ⟩

/-- Below the modulus (`β < P.q`), `IsFalconParityEll2Solution` is equivalent to
`SIS.IsEll2Solution` because no nonzero coordinate with `|z i| < P.q` can vanish modulo `P.q`. -/
theorem isFalconParityEll2Solution_iff_of_lt_q {P : VerificationParams} {h : Polynomial P}
    {β : ℝ} (hβq : β < (P.q : ℝ)) (z : Fin (2 * P.n) → ℤ) :
    IsFalconParityEll2Solution P h β z ↔
      SIS.IsEll2Solution (falconVerificationMatrix P h) β z := by
  refine ⟨And.right, fun hz => ⟨?_, hz⟩⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin (2 * P.n), z i ≠ 0 := Function.ne_iff.mp hz.1
  have habs : ((z i).natAbs : ℝ) < (P.q : ℝ) := by
    have hcoord : ((z i).natAbs : ℝ) = ‖(z i : ℝ)‖ := by
      rw [Real.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    exact (hcoord.le.trans ((PiLp.norm_apply_le
      (WithLp.toLp 2 fun j => (z j : ℝ)) i).trans hz.2.1)).trans_lt hβq
  have hlt : (z i).natAbs < P.q := Nat.cast_lt.mp habs
  intro hzero
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (z i) P.q).mp (congrFun hzero i)
  have hmul : (z i).natAbs = P.q * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
  have hkne : k ≠ 0 := fun hk0 => hi (by simp [hk, hk0])
  have hge : P.q ≤ (z i).natAbs := by
    rw [hmul]
    exact Nat.le_mul_of_pos_right P.q (Int.natAbs_pos.mpr hkne)
  omega

/-- **Zero-point verification to non-`q`-trivial `[1 | h]` `ℓ₂`-SIS.** Whenever
`P.squaredNormBound < P.q ^ 2` (which holds for both `VerificationParams.falcon512` and
`VerificationParams.falcon1024`), any nonzero accepted signature `s₂` at target `0` yields a
non-`q`-trivial `ℓ₂`-SIS solution for `falconVerificationMatrix P h` of norm at most
`√P.squaredNormBound`. -/
theorem isFalconParityEll2Solution_of_verify_zero
    {P : VerificationParams} (hq : P.squaredNormBound < P.q ^ 2)
    {h : Polynomial P} {s₂ : IntegerPolynomial P} (hs₂ : s₂ ≠ 0)
    (hv : verify P h 0 s₂ = true) :
    IsFalconParityEll2Solution P h (Real.sqrt P.squaredNormBound)
      (falconPairVec P (reconstructFirst P h 0 s₂) s₂) := by
  have hsqrt : Real.sqrt P.squaredNormBound < (P.q : ℝ) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg P.q)]
    exact Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast hq)
  exact (isFalconParityEll2Solution_iff_of_lt_q hsqrt _).mpr
    (isEll2Solution_falconVerificationMatrix_of_verify_zero hs₂ hv)

/-- **Shared-point mod-`q`-distinct collision to non-`q`-trivial `[1 | h]` `ℓ₂`-SIS.** Any two
valid signatures `s₂, s₂'` for the same target `c` with `reduce P s₂ ≠ reduce P s₂'` yield a
non-`q`-trivial `ℓ₂`-SIS solution for `falconVerificationMatrix P h` of norm at most
`2 * √P.squaredNormBound` (without requiring `4 * P.squaredNormBound < P.q ^ 2`). -/
theorem isFalconParityEll2Solution_of_verify_collision
    {P : VerificationParams} {h c : Polynomial P} {s₂ s₂' : IntegerPolynomial P}
    (hmod : reduce P s₂ ≠ reduce P s₂')
    (hv : verify P h c s₂ = true) (hv' : verify P h c s₂' = true) :
    IsFalconParityEll2Solution P h (2 * Real.sqrt P.squaredNormBound)
      (falconPairVec P (reconstructFirst P h c s₂ - reconstructFirst P h c s₂') (s₂ - s₂')) := by
  refine ⟨fun hzero => hmod ?_,
    isEll2Solution_falconVerificationMatrix_of_verify_collision
      (fun heq => hmod (congrArg (reduce P) heq)) hv hv'⟩
  ext i
  have hi := congrFun hzero (finProdFinEquiv ((1 : Fin 2), i))
  simpa only [Function.comp_apply, falconPairVec, flattenPolyVec_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, Pi.sub_apply, Int.cast_sub, Pi.zero_apply, sub_eq_zero,
    reduce_coeffs] using hi

/-- Uniform family of Falcon parameter sets indexed by the security parameter `κ`, with positive
ring dimensions and uniform polynomial-time computable dimension and modulus. -/
structure FalconFamily where
  /-- Falcon verification parameters at security parameter `κ`. -/
  params : ℕ → VerificationParams
  /-- Ring dimension is positive at every security parameter. -/
  n_pos : ∀ κ, 0 < (params κ).n
  /-- Dimension `n κ` is computable in unary polynomial time from unary `κ`. -/
  n_poly : ComputableInPolyTime (fun κ => (params κ).n) encUnary encUnary
  /-- Modulus `q κ` is computable in binary polynomial time from unary `κ`. -/
  q_poly : ComputableInPolyTime (fun κ => (params κ).q) encUnary encNat

namespace FalconFamily

attribute [local fun_prop] FalconFamily.n_poly FalconFamily.q_poly

/-- Project a `FalconFamily` to `SISParams` with `m κ = 2 * (F.params κ).n` and unsquared ceiling
Euclidean norm bound
`β κ = if B = 0 then 0 else (B - 1).sqrt + 1` where `B = (F.params κ).squaredNormBound`
(`⌈√⌊β²⌋⌉`, the least natural number satisfying `√B ≤ (β κ : ℝ)`), reusing `SISParams.Input`,
`SISParams.encInput`, `SISParams.Solver`, and `SISParams.Solver.IsPPT`.

Note that `SISParams.β` is unsquared (`ℓ_∞` in `SIS` and `sisConcreteGame`, Euclidean `ℓ₂` in
`SISEll2`): setting `β κ = ⌈√B⌉` ensures every zero-point verified signature satisfies
`‖z‖₂ ≤ √B ≤ (F.toSISParams.β κ : ℝ)` (`isEll2Solution_toSISParams_of_verify_zero`) while
remaining strictly below `q` on standard Falcon parameters (`5834 < 12289` on Falcon-512 and
`8383 < 12289` on Falcon-1024). Signature collisions have Euclidean norm up to `2 * √B`, and
`SIS`/`SISEll2` sample uniform matrices over `ZMod q`, whereas `falconParityEll2SISGame` uses the
structured `[1 | h]` NTRU matrix `falconVerificationMatrix` with its own real norm parameter
`β : ℕ → ℝ`. -/
abbrev toSISParams (F : FalconFamily) : SISParams where
  n κ := (F.params κ).n
  m κ := 2 * (F.params κ).n
  q κ := (F.params κ).q
  β κ :=
    let B := (F.params κ).squaredNormBound
    if B = 0 then 0 else (B - 1).sqrt + 1
  hq _ := inferInstance

/-- The real Euclidean norm bound `√(F.params κ).squaredNormBound` is at most the integer ceiling
bound `(F.toSISParams.β κ : ℝ)`. -/
theorem sqrt_squaredNormBound_le_toSISParams_beta (F : FalconFamily) (κ : ℕ) :
    Real.sqrt ((F.params κ).squaredNormBound : ℝ) ≤ (F.toSISParams.β κ : ℝ) := by
  dsimp only [toSISParams]
  set B := (F.params κ).squaredNormBound
  by_cases hB : B = 0
  · simp [hB]
  · simp only [hB, ↓reduceIte]
    rw [Real.sqrt_le_iff]
    refine ⟨Nat.cast_nonneg _, ?_⟩
    have hlt : B - 1 < ((B - 1).sqrt + 1) * ((B - 1).sqrt + 1) := Nat.lt_succ_sqrt (B - 1)
    have hle : B ≤ ((B - 1).sqrt + 1) ^ 2 := by
      rw [sq]
      omega
    exact_mod_cast hle

/-- **Zero-point verification to `[1 | h]` `ℓ₂`-SIS at `F.toSISParams.β κ`.** Any nonzero accepted
signature `s₂` at target `0` yields an `ℓ₂`-SIS solution for
`falconVerificationMatrix (F.params κ) h` meeting the unsquared integer bound
`(F.toSISParams.β κ : ℝ)`. -/
theorem isEll2Solution_toSISParams_of_verify_zero
    (F : FalconFamily) (κ : ℕ) {h : Polynomial (F.params κ)}
    {s₂ : IntegerPolynomial (F.params κ)} (hs₂ : s₂ ≠ 0)
    (hv : verify (F.params κ) h 0 s₂ = true) :
    SIS.IsEll2Solution (falconVerificationMatrix (F.params κ) h) (F.toSISParams.β κ : ℝ)
      (falconPairVec (F.params κ) (reconstructFirst (F.params κ) h 0 s₂) s₂) :=
  (isEll2Solution_falconVerificationMatrix_of_verify_zero hs₂ hv).mono
    (F.sqrt_squaredNormBound_le_toSISParams_beta κ)

/-- Input `(κ, h)` to a zero-point Falcon verification adversary. -/
structure KeyInput (F : FalconFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Falcon public key polynomial `h`. -/
  key : Polynomial (F.params secParam)

/-- Word representation of `KeyInput F` using canonical modulus residues. -/
@[expose] def KeyInput.words {F : FalconFamily} (x : KeyInput F) : ℕ × List ℕ :=
  (x.secParam, polyResidues x.key.coeffs)

/-- A `KeyInput F` is determined by its word representation. -/
theorem KeyInput.words_injective {F : FalconFamily} :
    Function.Injective (KeyInput.words (F := F)) := by
  rintro ⟨κ, h⟩ ⟨κ', h'⟩ heq
  simp only [KeyInput.words, Prod.mk.injEq] at heq
  obtain ⟨rfl, hh⟩ := heq
  exact congrArg (KeyInput.mk κ) (Negacyclic.ext (funext (congrFun (polyResidues_injective hh))))

/-- Canonical bitstring encoding of `KeyInput F`: delimited unary security parameter `κ`
(`encUnary`) followed by the delimited list of binary canonical modulus residues
`polyResidues key.coeffs` (`encList encNat`, coordinate order `0, …, n - 1`). -/
@[expose] def encKeyInput (F : FalconFamily) : KeyInput F ↪ List Bool :=
  (⟨KeyInput.words, KeyInput.words_injective⟩ : KeyInput F ↪ _).trans
    (encProd encUnary (encList encNat))

/-- Input `(κ, h, c)` to a shared-point Falcon collision adversary. -/
structure ChallengeInput (F : FalconFamily) where
  /-- Security parameter. -/
  secParam : ℕ
  /-- Falcon public key polynomial `h`. -/
  key : Polynomial (F.params secParam)
  /-- Target polynomial `c`. -/
  target : Polynomial (F.params secParam)

/-- Word representation of `ChallengeInput F`. -/
@[expose] def ChallengeInput.words {F : FalconFamily} (x : ChallengeInput F) :
    ℕ × (List ℕ × List ℕ) :=
  (x.secParam, (polyResidues x.key.coeffs, polyResidues x.target.coeffs))

/-- A `ChallengeInput F` is determined by its word representation. -/
theorem ChallengeInput.words_injective {F : FalconFamily} :
    Function.Injective (ChallengeInput.words (F := F)) := by
  rintro ⟨κ, h, c⟩ ⟨κ', h', c'⟩ heq
  simp only [ChallengeInput.words, Prod.mk.injEq] at heq
  obtain ⟨rfl, hh, hc⟩ := heq
  rw [Negacyclic.ext (funext (congrFun (polyResidues_injective hh))),
    Negacyclic.ext (funext (congrFun (polyResidues_injective hc)))]

/-- Canonical bitstring encoding of `ChallengeInput F`: delimited unary security parameter `κ`
(`encUnary`) followed by delimited binary residue lists `polyResidues key.coeffs` and
`polyResidues target.coeffs` (`encProd (encList encNat) (encList encNat)`, in order `key` then
`target`). -/
@[expose] def encChallengeInput (F : FalconFamily) : ChallengeInput F ↪ List Bool :=
  (⟨ChallengeInput.words, ChallengeInput.words_injective⟩ : ChallengeInput F ↪ _).trans
    (encProd encUnary (encProd (encList encNat) (encList encNat)))

/-- Solver family producing candidate nonzero zero-hash signatures `s₂`. -/
abbrev ZeroSolver (F : FalconFamily) : Type :=
  (κ : ℕ) → Polynomial (F.params κ) → ProbComp (IntegerPolynomial (F.params κ))

/-- Solver family producing candidate distinct collisions `(s₂, s₂')`. -/
abbrev CollisionSolver (F : FalconFamily) : Type :=
  (κ : ℕ) → Polynomial (F.params κ) → Polynomial (F.params κ) →
    ProbComp (IntegerPolynomial (F.params κ) × IntegerPolynomial (F.params κ))

/-- Uniform strict-PPT admissibility for zero-hash Falcon solvers. -/
@[expose] def ZeroSolver.IsPPT {F : FalconFamily} (S : ZeroSolver F) : Prop :=
  IsPPTOn (encKeyInput F) encBits fun x => SIS.encodeVec <$> S x.secParam x.key

/-- Uniform strict-PPT admissibility for shared-point Falcon collision solvers. -/
@[expose] def CollisionSolver.IsPPT {F : FalconFamily} (S : CollisionSolver F) : Prop :=
  IsPPTOn (encChallengeInput F) (encProd encBits encBits) fun x =>
    (fun p => (SIS.encodeVec p.1, SIS.encodeVec p.2)) <$> S x.secParam x.key x.target

/-- Uniform strict-PPT admissibility for a randomized challenge sampler `target`. -/
@[expose] def TargetSampler.IsPPT (F : FalconFamily)
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))) : Prop :=
  IsPPTOn (encKeyInput F) (encList encNat) fun x =>
    (fun c => polyResidues c.coeffs) <$> target x.secParam x.key

/-- Finite-control admissibility for zero-hash Falcon solvers. -/
abbrev WithinFalconZeroControl (F : FalconFamily) (_n : ℕ) (B : ControlProfile)
    (S : ZeroSolver F) : Prop :=
  WithinControlProfile (encKeyInput F) encBits _n B fun x =>
    SIS.encodeVec <$> S x.secParam x.key

/-- Finite-control admissibility for shared-point Falcon collision solvers. -/
abbrev WithinFalconCollisionControl (F : FalconFamily) (_n : ℕ) (B : ControlProfile)
    (S : CollisionSolver F) : Prop :=
  WithinControlProfile (encChallengeInput F) (encProd encBits encBits) _n B fun x =>
    (fun p => (SIS.encodeVec p.1, SIS.encodeVec p.2)) <$> S x.secParam x.key x.target

/-- Finite-control admissibility for `[1 | h]` `ℓ₂`-SIS solvers over `F.toSISParams`. -/
abbrev WithinFalconSISControl (F : FalconFamily) (_n : ℕ) (B : ControlProfile)
    (S : F.toSISParams.Solver) : Prop :=
  WithinControlProfile F.toSISParams.encInput encBits _n B fun x =>
    SIS.encodeVec <$> S x.secParam x.matrix

/-- Concrete game for finding a nonzero accepted zero-point signature `s₂` under `setup`. -/
@[expose] noncomputable def falconVerifyZeroGame (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (S : ZeroSolver F) (κ : ℕ) : Game :=
  (setup κ).bind fun h =>
    (ProbComp.eval (S κ h)).map fun s₂ => decide (s₂ ≠ 0 ∧ verify (F.params κ) h 0 s₂ = true)

/-- Concrete game for finding two mod-`q`-distinct accepted signatures `(s₂, s₂')`
(`reduce (F.params κ) s₂ ≠ reduce (F.params κ) s₂'`, excluding uncentered `± q` wrap-around
aliases such as `6145 · e₀` vs `-6144 · e₀` on `VerificationParams.falcon1024` while coinciding
with `s₂ ≠ s₂'` on centered signatures, reference-compressed signatures for `4095 ≤ q` by
`isCentered_of_referenceCoefficientRange`, and whenever `4 * squaredNormBound < q ^ 2`) at shared
target `c` sampled from `target κ h`. -/
@[expose] noncomputable def falconVerifyCollisionGame (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    (S : CollisionSolver F) (κ : ℕ) : Game :=
  (setup κ).bind fun h =>
    ProbComp.eval do
      let c ← target κ h
      let (s₂, s₂') ← S κ h c
      pure (decide (reduce (F.params κ) s₂ ≠ reduce (F.params κ) s₂' ∧
        verify (F.params κ) h c s₂ = true ∧
        verify (F.params κ) h c s₂' = true))

/-- Concrete `[1 | h]` NTRU-SIS game for `falconVerificationMatrix (F.params κ) h` at norm
threshold `β κ`, requiring a non-`q`-trivial solution
`IsFalconParityEll2Solution (F.params κ) h (β κ) z` (`z ≢ 0 (mod q)`). -/
@[expose] noncomputable def falconParityEll2SISGame (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ)
    (S : F.toSISParams.Solver) (κ : ℕ) : Game :=
  open Classical in
  (setup κ).bind fun h =>
    (ProbComp.eval (S κ (falconVerificationMatrix (F.params κ) h))).map fun z =>
      decide (IsFalconParityEll2Solution (F.params κ) h (β κ) z)

/-- Asymptotic security against uniform strict-PPT zero-point Falcon solvers over a scaling
`FalconFamily` (requires `(F.params κ).q ^ (F.params κ).n → ∞` with negligible zero-key mass;
refuted on constant parameter families with uniform public keys by
`not_falconVerifyZeroSecure_const_uniform`, where concrete finite-control
`falconVerifyZero_control_of_ell2SIS` applies instead). -/
@[expose] def FalconVerifyZeroSecure (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) : Prop :=
  Game.Indistinguishable (falconVerifyZeroGame F setup) (fun _ _ => PMF.pure false)
    ZeroSolver.IsPPT

/-- Asymptotic security against uniform strict-PPT shared-point Falcon collision solvers over a
scaling `FalconFamily` (for fixed concrete parameter sets such as `VerificationParams.falcon512`
and `VerificationParams.falcon1024`, use concrete finite-control
`falconVerifyCollision_control_of_ell2SIS`). -/
@[expose] def FalconVerifyCollisionSecure (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))) : Prop :=
  Game.Indistinguishable (falconVerifyCollisionGame F setup target) (fun _ _ => PMF.pure false)
    CollisionSolver.IsPPT

/-- Extract column `P.n` (the first column of the `h` block) from `A` as a polynomial `h`. -/
@[expose] def extractFalconKey {P : VerificationParams}
    (A : Matrix (Fin P.n) (Fin (2 * P.n)) (ZMod P.q)) : Polynomial P :=
  Negacyclic.ofCoeffs fun i => A i ⟨P.n, by have := i.isLt; omega⟩

/-- On `falconVerificationMatrix P h`, `extractFalconKey` recovers `h` exactly. -/
@[simp] theorem extractFalconKey_falconVerificationMatrix {P : VerificationParams}
    (h : Polynomial P) : extractFalconKey (falconVerificationMatrix P h) = h := by
  ext i
  rw [extractFalconKey, Negacyclic.coeffs_ofCoeffs, falconVerificationMatrix,
    Matrix.submatrix_apply, id_eq]
  have hrow : finCongr (Nat.one_mul P.n).symm i = finProdFinEquiv (0, i) := by
    ext
    simp [finProdFinEquiv]
  have hcol : (⟨P.n, by have := i.isLt; omega⟩ : Fin (2 * P.n)) =
      finProdFinEquiv ((1 : Fin 2), (⟨0, i.pos⟩ : Fin P.n)) := by
    ext
    simp [finProdFinEquiv]
  rw [hrow, hcol, expandModuleMatrix_apply, falconVerificationModuleMatrix, Matrix.of_apply]
  simp only [Matrix.cons_val_one, rotMatrix]
  exact congrArg h.coeffs (Fin.ext (Nat.sub_zero i.val))

/-- Explicit reduction from zero-point verification to `[1 | h]` `ℓ₂`-SIS. -/
@[expose] noncomputable def falconZeroToEll2Solver (F : FalconFamily) (S : ZeroSolver F) :
    F.toSISParams.Solver := fun κ A => do
  let h := extractFalconKey A
  let s₂ ← S κ h
  pure (falconPairVec (F.params κ) (reconstructFirst (F.params κ) h 0 s₂) s₂)

/-- Explicit reduction from shared-point collision finding (sampling `c ← target κ h`) to
`[1 | h]` `ℓ₂`-SIS. -/
@[expose] noncomputable def falconCollisionToEll2Solver (F : FalconFamily)
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    (S : CollisionSolver F) : F.toSISParams.Solver := fun κ A => do
  let h := extractFalconKey A
  let c ← target κ h
  let (s₂, s₂') ← S κ h c
  pure (falconPairVec (F.params κ)
    (reconstructFirst (F.params κ) h c s₂ - reconstructFirst (F.params κ) h c s₂') (s₂ - s₂'))

/-- Game-success domination for `falconZeroToEll2Solver` when `squaredNormBound < q ^ 2` (sharp by
`not_falconVerifyZero_of_q_sq_le_bound`). -/
theorem succProbability_falconVerifyZero_le_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ) (S : ZeroSolver F) (κ : ℕ)
    (hq : (F.params κ).squaredNormBound < (F.params κ).q ^ 2)
    (hβ : Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    Game.succProbability (falconVerifyZeroGame F setup S κ) ≤
      Game.succProbability (falconParityEll2SISGame F setup β (falconZeroToEll2Solver F S) κ) := by
  classical
  refine Game.succProbability_mono <|
    PMF.bind_apply_mono_on_support (setup κ) true fun h _ => ?_
  simp only [falconZeroToEll2Solver, extractFalconKey_falconVerificationMatrix h, pmf_norm]
  exact PMF.map_true_mono _ fun s₂ _ hs => by
    simp only [decide_eq_true_eq] at hs ⊢
    exact (isFalconParityEll2Solution_of_verify_zero hq hs.1 hs.2).mono hβ

/-- Game-success domination for `falconCollisionToEll2Solver` (covering both
`VerificationParams.falcon512` and `VerificationParams.falcon1024`). -/
theorem succProbability_falconVerifyCollision_le_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    (β : ℕ → ℝ) (S : CollisionSolver F) (κ : ℕ)
    (hβ : 2 * Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    Game.succProbability (falconVerifyCollisionGame F setup target S κ) ≤
      Game.succProbability
        (falconParityEll2SISGame F setup β (falconCollisionToEll2Solver F target S) κ) := by
  classical
  refine Game.succProbability_mono <|
    PMF.bind_apply_mono_on_support (setup κ) true fun h _ => ?_
  simp only [falconCollisionToEll2Solver, extractFalconKey_falconVerificationMatrix h, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ true fun c _ =>
    PMF.bind_apply_mono_on_support _ true fun p _ => ?_
  by_cases hp : reduce (F.params κ) p.1 ≠ reduce (F.params κ) p.2 ∧
      verify (F.params κ) h c p.1 = true ∧
      verify (F.params κ) h c p.2 = true
  · have hsol :=
      (isFalconParityEll2Solution_of_verify_collision hp.1 hp.2.1 hp.2.2).mono hβ
    simp [hp, hsol]
  · simp [hp]

/-! #### Finite-control realizations and asymptotic recovery -/

private def extractKeyResidues (n : ℕ) (matBytes : List Bool) : List ℕ :=
  let rows := (Decoder.list (Decoder.list Decoder.nat)).decode matBytes
  (rows.take n).map fun row => row.getD n 0

private def liftReconstructList (n q : ℕ) (hRes cRes : List ℕ) (s₂List : List ℤ) : List ℤ :=
  let s₂Res := s₂List.map fun z => (z % (q : ℤ)).toNat
  let prod := negacyclicMulResidues n q s₂Res hRes
  let diff := subResidues q cRes prod
  diff.map (valMinAbsResidue q)

private def zeroPairBytes (n q : ℕ) (hRes : List ℕ) (s₂Bytes : List Bool) : List Bool :=
  let s₂List := (Decoder.list Decoder.intBin).decode s₂Bytes
  encList encIntBin (liftReconstructList n q hRes (List.replicate n 0) s₂List ++ s₂List)

private def zipSubInts (a b : List ℤ) : List ℤ :=
  (a.zip b).map fun p => p.1 - p.2

private def collisionPairBytes (n q : ℕ) (hRes cRes : List ℕ)
    (pairBytes : List Bool × List Bool) : List Bool :=
  let s₂List := (Decoder.list Decoder.intBin).decode pairBytes.1
  let s₂'List := (Decoder.list Decoder.intBin).decode pairBytes.2
  let s₁List := liftReconstructList n q hRes cRes s₂List
  let s₁'List := liftReconstructList n q hRes cRes s₂'List
  encList encIntBin (zipSubInts s₁List s₁'List ++ zipSubInts s₂List s₂'List)

private theorem extractKeyResidues_encodeMatrix {P : VerificationParams}
    (A : Matrix (Fin P.n) (Fin (2 * P.n)) (ZMod P.q)) :
    extractKeyResidues P.n (SIS.encodeMatrix A) =
      polyResidues (extractFalconKey A).coeffs := by
  rw [extractKeyResidues, SIS.encodeMatrix, Decoder.decode_enc]
  refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  simp only [List.length_map, List.length_take, List.length_ofFn, min_self] at hi
  have hcol : P.n < 2 * P.n := by omega
  simp [polyResidues, extractFalconKey, List.getD_eq_getElem?_getD, hcol]

private theorem liftReconstructList_eq {P : VerificationParams} (h c : Polynomial P)
    (s₂ : IntegerPolynomial P) :
    liftReconstructList P.n P.q (polyResidues h.coeffs) (polyResidues c.coeffs) (List.ofFn s₂) =
      List.ofFn (reconstructFirst P h c s₂) := by
  have hred : ((List.ofFn s₂).map fun z => (z % (P.q : ℤ)).toNat) =
      polyResidues (reduce P s₂).coeffs := by
    refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    simp only [List.length_map, List.length_ofFn] at hi
    simp only [List.getElem_map, List.getElem_ofFn, polyResidues, reduce,
      Negacyclic.coeffs_ofCoeffs, Function.comp_apply]
    exact ZMod.toNat_emod_eq_val (s₂ ⟨i, hi⟩)
  have hmul : negacyclicMulResidues P.n P.q (polyResidues (reduce P s₂).coeffs)
      (polyResidues h.coeffs) = polyResidues (reduce P s₂ * h).coeffs :=
    negacyclicMulResidues_ofFn P.q_pos (reduce P s₂).coeffs h.coeffs
  have hsub : subResidues P.q (polyResidues c.coeffs) (polyResidues (reduce P s₂ * h).coeffs) =
      polyResidues (reconstructResidue P h c s₂).coeffs :=
    subResidues_polyResidues c.coeffs (reduce P s₂ * h).coeffs
  dsimp only [liftReconstructList]
  rw [hred, hmul, hsub]
  refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
  simp only [List.length_map, polyResidues, List.length_ofFn] at hi
  simp only [List.getElem_map, List.getElem_ofFn, polyResidues, reconstructFirst, SIS.liftCentered]
  exact valMinAbsResidue_val _

private theorem zeroPairBytes_eq {P : VerificationParams} (h : Polynomial P)
    (s₂ : IntegerPolynomial P) :
    zeroPairBytes P.n P.q (polyResidues h.coeffs) (SIS.encodeVec s₂) =
      SIS.encodeVec (falconPairVec P (reconstructFirst P h 0 s₂) s₂) := by
  have hrep : List.replicate P.n 0 = polyResidues (0 : Polynomial P).coeffs := by
    refine List.ext_getElem (by simp [polyResidues]) fun i hi _ => ?_
    simp [polyResidues]
  dsimp only [zeroPairBytes]
  rw [SIS.encodeVec, Decoder.decode_enc, hrep, liftReconstructList_eq,
    ← list_ofFn_falconPairVec, SIS.encodeVec]

private theorem zipSubInts_ofFn {n : ℕ} (u v : Fin n → ℤ) :
    zipSubInts (List.ofFn u) (List.ofFn v) = List.ofFn (u - v) := by
  refine List.ext_getElem (by simp [zipSubInts]) fun i hi _ => ?_
  simp only [zipSubInts, List.length_map, List.length_zip, List.length_ofFn, min_self] at hi
  simp [zipSubInts]

private theorem collisionPairBytes_eq {P : VerificationParams} (h c : Polynomial P)
    (s₂ s₂' : IntegerPolynomial P) :
    collisionPairBytes P.n P.q (polyResidues h.coeffs) (polyResidues c.coeffs)
        (SIS.encodeVec s₂, SIS.encodeVec s₂') =
      SIS.encodeVec (falconPairVec P
        (reconstructFirst P h c s₂ - reconstructFirst P h c s₂') (s₂ - s₂')) := by
  dsimp only [collisionPairBytes]
  rw [SIS.encodeVec, SIS.encodeVec, Decoder.decode_enc, Decoder.decode_enc,
    liftReconstructList_eq, liftReconstructList_eq, zipSubInts_ofFn, zipSubInts_ofFn,
    ← list_ofFn_falconPairVec, SIS.encodeVec]

@[local fun_prop]
private theorem cpt_extractKeyResidues {α : Type} {input : α ↪ List Bool}
    {n : α → ℕ} {matBytes : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hmat : ComputableInPolyTime matBytes input encBits) :
    ComputableInPolyTime (fun x => extractKeyResidues (n x) (matBytes x)) input
      (encList encNat) := by
  have _ : ComputableInPolyTime
      (fun x => (Decoder.list (Decoder.list Decoder.nat)).decode (matBytes x))
      input (encList (encList encNat)) :=
    (Decoder.list (Decoder.list Decoder.nat)).computableInPolyTime.comp hmat
  have _ : ComputableInPolyTime (fun x => n x) input encNat :=
    ComputableInPolyTime.unary_to_binary.comp hn
  realize_ppt [extractKeyResidues]

@[local fun_prop]
private theorem cpt_zipSubInts {α : Type} {input : α ↪ List Bool}
    {a b : α → List ℤ} (ha : ComputableInPolyTime a input (encList encIntBin))
    (hb : ComputableInPolyTime b input (encList encIntBin)) :
    ComputableInPolyTime (fun x => zipSubInts (a x) (b x)) input (encList encIntBin) := by
  realize_ppt [zipSubInts]

@[local fun_prop]
private theorem cpt_liftReconstructList {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {hRes cRes : α → List ℕ} {s₂List : α → List ℤ}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime hRes input (encList encNat))
    (hc : ComputableInPolyTime cRes input (encList encNat))
    (hs : ComputableInPolyTime s₂List input (encList encIntBin)) :
    ComputableInPolyTime (fun x => liftReconstructList (n x) (q x) (hRes x) (cRes x) (s₂List x))
      input (encList encIntBin) := by
  have _ := Cslib.computableInPolyTime_negacyclicMulResidues
  realize_ppt [liftReconstructList]

@[local fun_prop]
private theorem cpt_zeroPairBytes {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {hRes : α → List ℕ} {s₂Bytes : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime hRes input (encList encNat))
    (hs : ComputableInPolyTime s₂Bytes input encBits) :
    ComputableInPolyTime (fun x => zeroPairBytes (n x) (q x) (hRes x) (s₂Bytes x))
      input encBits := by
  have _ : ComputableInPolyTime (fun x => (Decoder.list Decoder.intBin).decode (s₂Bytes x))
      input (encList encIntBin) :=
    (Decoder.list Decoder.intBin).computableInPolyTime.comp hs
  realize_ppt [zeroPairBytes]

@[local fun_prop]
private theorem cpt_collisionPairBytes {α : Type} {input : α ↪ List Bool}
    {n q : α → ℕ} {hRes cRes : α → List ℕ} {pairBytes : α → List Bool × List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hq : ComputableInPolyTime q input encNat)
    (hh : ComputableInPolyTime hRes input (encList encNat))
    (hc : ComputableInPolyTime cRes input (encList encNat))
    (hp : ComputableInPolyTime pairBytes input (encProd encBits encBits)) :
    ComputableInPolyTime (fun x => collisionPairBytes (n x) (q x) (hRes x) (cRes x) (pairBytes x))
      input encBits := by
  have _ : ComputableInPolyTime (fun x => (Decoder.list Decoder.intBin).decode (pairBytes x).1)
      input (encList encIntBin) :=
    (Decoder.list Decoder.intBin).computableInPolyTime.comp
      ((ComputableInPolyTime.fst encBits encBits).comp hp)
  have _ : ComputableInPolyTime (fun x => (Decoder.list Decoder.intBin).decode (pairBytes x).2)
      input (encList encIntBin) :=
    (Decoder.list Decoder.intBin).computableInPolyTime.comp
      ((ComputableInPolyTime.snd encBits encBits).comp hp)
  realize_ppt [collisionPairBytes]

private theorem cpt_extractKeyInput (F : FalconFamily) :
    ComputableInPolyTime
      (fun x : F.toSISParams.Input =>
        (⟨x.secParam, extractFalconKey x.matrix⟩ : KeyInput F))
      F.toSISParams.encInput (encKeyInput F) := by
  have hsec := SISParams.computableInPolyTime_secParam (P := F.toSISParams)
  have _ : ComputableInPolyTime (fun x : F.toSISParams.Input => (F.params x.secParam).n)
      F.toSISParams.encInput encUnary := F.n_poly.comp hsec
  have _ : ComputableInPolyTime (fun x : F.toSISParams.Input => SIS.encodeMatrix x.matrix)
      F.toSISParams.encInput encBits :=
    (ComputableInPolyTime.snd encUnary encBits).comp
      (ComputableInPolyTime.of_eq (f := SISParams.Input.words) fun _ => rfl)
  have hraw : ComputableInPolyTime
      (fun x : F.toSISParams.Input =>
        (x.secParam, extractKeyResidues (F.params x.secParam).n (SIS.encodeMatrix x.matrix)))
      F.toSISParams.encInput (encProd encUnary (encList encNat)) := by
    realize_ppt
  refine hraw.of_enc_eq fun x => ?_
  simp [encKeyInput, KeyInput.words, extractKeyResidues_encodeMatrix]

/-- Fixed constants `(kGlue, sGlue, c, d)` (independent of adversary profile `B` and `κ`)
transferring `WithinFalconZeroControl` to `WithinFalconSISControl` at
`wrapControlProfile kGlue sGlue c d B` (`tapes = B.tapes + kGlue`, `states = B.states + sGlue`,
`profile = wrapSteps c d B.profile`). -/
theorem exists_falconZeroToEll2_controlProfile (F : FalconFamily) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      ∀ (κ : ℕ) (B : ControlProfile) (S : ZeroSolver F),
        WithinFalconZeroControl F κ B S →
        WithinFalconSISControl F κ (wrapControlProfile kGlue sGlue c d B)
          (falconZeroToEll2Solver F S) := by
  let post : KeyInput F × List Bool → List Bool := fun p =>
    zeroPairBytes (F.params p.1.secParam).n (F.params p.1.secParam).q
      (polyResidues p.1.key.coeffs) p.2
  have hpost : ComputableInPolyTime post (encProd (encKeyInput F) encBits) encBits := by
    have hwords : ComputableInPolyTime (KeyInput.words (F := F)) (encKeyInput F)
        (encProd encUnary (encList encNat)) :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have _ : ComputableInPolyTime (fun x : KeyInput F => x.secParam) (encKeyInput F) encUnary :=
      (ComputableInPolyTime.fst _ _).comp hwords
    have _ : ComputableInPolyTime (fun x : KeyInput F => polyResidues x.key.coeffs)
        (encKeyInput F) (encList encNat) :=
      (ComputableInPolyTime.snd _ _).comp hwords
    realize_ppt [post]
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwrap⟩ :=
    exists_withinControlProfile_wrap (cpt_extractKeyInput F) hpost
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun κ B S hS => ?_⟩
  have hw := hwrap κ B (fun x : KeyInput F => SIS.encodeVec <$> S x.secParam x.key) hS
  refine hw.congr fun x => ?_
  simp [falconZeroToEll2Solver, post, zeroPairBytes_eq, ProbComp.eval_map]

/-- `falconZeroToEll2Solver` is uniform strict PPT whenever `S` is uniform strict PPT. -/
theorem isPPT_falconZeroToEll2Solver (F : FalconFamily) {S : ZeroSolver F} (hS : S.IsPPT) :
    (falconZeroToEll2Solver F S).IsPPT := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
  obtain ⟨kGlue, sGlue, c, d, _, _, hwithin⟩ := exists_falconZeroToEll2_controlProfile F
  exact isPPTOn_of_withinControlProfile (polynomiallyBounded_wrapSteps hB)
    (hwithin 0 B S (hw 0))

/-- **Concrete finite-control zero-point verification from `[1 | h]` `ℓ₂`-SIS.** Fixed constants
`(kGlue, sGlue, c, d)` transfer any `WithinFalconSISControl` upper bound `ε` on
`falconParityEll2SISGame` to `WithinFalconZeroControl` at `wrapControlProfile kGlue sGlue c d B`
whenever `squaredNormBound < q ^ 2` (satisfied by both `VerificationParams.falcon512` and
`VerificationParams.falcon1024`, and sharp by `not_falconVerifyZero_of_q_sq_le_bound`). -/
theorem falconVerifyZero_control_of_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hq : ∀ κ, (F.params κ).squaredNormBound < (F.params κ).q ^ 2)
    (hβ : ∀ κ, Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    ∃ kGlue sGlue c d : ℕ, 1 ≤ c ∧ 1 ≤ d ∧
      Game.SuccWithin (falconVerifyZeroGame F setup) (WithinFalconZeroControl F)
        (fun κ B => ε κ (wrapControlProfile kGlue sGlue c d B)) := by
  obtain ⟨kGlue, sGlue, c, d, hc, hd, hwithin⟩ := exists_falconZeroToEll2_controlProfile F
  refine ⟨kGlue, sGlue, c, d, hc, hd, fun κ B S hS => ?_⟩
  exact (succProbability_falconVerifyZero_le_ell2SIS F setup β S κ (hq κ) (hβ κ)).trans
    (hSIS κ (wrapControlProfile kGlue sGlue c d B) (falconZeroToEll2Solver F S) (hwithin κ B S hS))

/-- **Asymptotic zero-point Falcon security from finite-control `[1 | h]` `ℓ₂`-SIS.** Recovers
uniform strict-PPT `FalconVerifyZeroSecure` over a scaling `FalconFamily` whenever `ε κ B` is
negligible along every polynomially bounded step profile (for constant parameter families such as
fixed `VerificationParams.falcon512` or `VerificationParams.falcon1024` under uniform keys, `hneg`
and `FalconVerifyZeroSecure` are refuted by `not_falconVerifyZeroSecure_const_uniform`; use
`falconVerifyZero_control_of_ell2SIS` for concrete finite-control bounds). -/
theorem falconVerifyZeroSecure_of_ell2SISControlWithin (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hq : ∀ κ, (F.params κ).squaredNormBound < (F.params κ).q ^ 2)
    (hβ : ∀ κ, Real.sqrt (F.params κ).squaredNormBound ≤ β κ)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    FalconVerifyZeroSecure F setup := by
  obtain ⟨kGlue, sGlue, c, d, _, _, hzero⟩ :=
    falconVerifyZero_control_of_ell2SIS F setup β hSIS hq hβ
  refine Game.SuccWithin.indistinguishable_pure_false
    (fun r => ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    hzero ?_ ?_
  · intro S hS
    obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
    exact ⟨fun _ => B, ⟨B, hB, rfl⟩, hw⟩
  · rintro r ⟨B, hB, rfl⟩
    exact hneg (wrapControlProfile kGlue sGlue c d B) (polynomiallyBounded_wrapSteps hB)

private theorem cpt_falconCollisionPrep (F : FalconFamily) :
    ComputableInPolyTime
      (fun p : F.toSISParams.Input × List ℕ =>
        (⟨p.1.secParam, extractFalconKey p.1.matrix,
          Negacyclic.ofCoeffs fun i =>
            (p.2.getD i.val 0 : ZMod (F.params p.1.secParam).q)⟩ : ChallengeInput F))
      (encProd F.toSISParams.encInput (encList encNat)) (encChallengeInput F) := by
  have hk : ComputableInPolyTime
      (fun p : F.toSISParams.Input × List ℕ =>
        (KeyInput.mk p.1.secParam (extractFalconKey p.1.matrix)).words)
      (encProd F.toSISParams.encInput (encList encNat)) (encProd encUnary (encList encNat)) :=
    (ComputableInPolyTime.of_eq (f := KeyInput.words) fun _ => rfl).comp
      ((cpt_extractKeyInput F).comp (ComputableInPolyTime.fst _ _))
  have _ : ComputableInPolyTime (fun p : F.toSISParams.Input × List ℕ => p.1.secParam)
      (encProd F.toSISParams.encInput (encList encNat)) encUnary :=
    (ComputableInPolyTime.fst _ _).comp hk
  have _ : ComputableInPolyTime
      (fun p : F.toSISParams.Input × List ℕ => polyResidues (extractFalconKey p.1.matrix).coeffs)
      (encProd F.toSISParams.encInput (encList encNat)) (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp hk
  have _ := F.n_poly
  have _ := F.q_poly
  have _ : ComputableInPolyTime (fun p : F.toSISParams.Input × List ℕ => p.2)
      (encProd F.toSISParams.encInput (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hraw : ComputableInPolyTime
      (fun p : F.toSISParams.Input × List ℕ =>
        (p.1.secParam, (polyResidues (extractFalconKey p.1.matrix).coeffs,
          padResidues (F.params p.1.secParam).n (F.params p.1.secParam).q p.2)))
      (encProd F.toSISParams.encInput (encList encNat))
      (encProd encUnary (encProd (encList encNat) (encList encNat))) := by
    realize_ppt
  refine hraw.of_enc_eq fun p => ?_
  simp only [encChallengeInput, Function.Embedding.trans_apply, Function.Embedding.coeFn_mk,
    ChallengeInput.words]
  congr 2
  congr 1
  exact (padResidues_eq_polyResidues p.2).symm

private theorem cpt_falconCollisionPost (F : FalconFamily) :
    ComputableInPolyTime
      (fun q : ChallengeInput F × (List Bool × List Bool) =>
        collisionPairBytes (F.params q.1.secParam).n (F.params q.1.secParam).q
          (polyResidues q.1.key.coeffs) (polyResidues q.1.target.coeffs) q.2)
      (encProd (encChallengeInput F) (encProd encBits encBits)) encBits := by
  have hwords : ComputableInPolyTime (ChallengeInput.words (F := F)) (encChallengeInput F)
      (encProd encUnary (encProd (encList encNat) (encList encNat))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have _ : ComputableInPolyTime (fun x : ChallengeInput F => x.secParam)
      (encChallengeInput F) encUnary :=
    (ComputableInPolyTime.fst _ _).comp hwords
  have _ : ComputableInPolyTime (fun x : ChallengeInput F => polyResidues x.key.coeffs)
      (encChallengeInput F) (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.snd _ _).comp hwords)
  have _ : ComputableInPolyTime (fun x : ChallengeInput F => polyResidues x.target.coeffs)
      (encChallengeInput F) (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp hwords)
  realize_ppt

/-- Fixed constants `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` (independent of adversary profile `B`
and `κ`) transferring `WithinFalconCollisionControl` to `WithinFalconSISControl` at
`samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ B)` when `target` is
uniform strict PPT. -/
theorem exists_falconCollisionToEll2_controlProfile (F : FalconFamily)
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      ∀ (κ : ℕ) (B : ControlProfile) (S : CollisionSolver F),
        WithinFalconCollisionControl F κ B S →
        WithinFalconSISControl F κ
          (samplePrepareControlProfile k₁ s₁ c₁ d₁ (wrapControlProfile k₂ s₂ c₂ d₂ B))
          (falconCollisionToEll2Solver F target S) := by
  obtain ⟨k₂, s₂, c₂, d₂, hc₂, hd₂, hwrap⟩ := exists_withinControlProfile_wrap
    (ComputableInPolyTime.id' (encIn := encChallengeInput F)) (cpt_falconCollisionPost F)
  obtain ⟨k₁, s₁, c₁, d₁, hc₁, hd₁, hsp⟩ := exists_withinControlProfile_samplePrepare
    (htarget.preprocess (cpt_extractKeyInput F)) (cpt_falconCollisionPrep F)
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B S hS => ?_⟩
  have h1 := hwrap κ B
    (fun x : ChallengeInput F => (fun p => (SIS.encodeVec p.1, SIS.encodeVec p.2)) <$>
      S x.secParam x.key x.target) hS
  refine (hsp κ _ _ h1).congr fun x => ?_
  have hback : ∀ c : Polynomial (F.params x.secParam),
      (Negacyclic.ofCoeffs fun i => ((polyResidues c.coeffs).getD i.val 0 :
        ZMod (F.params x.secParam).q)) = c := fun c => by
    ext i; simp [polyResidues, List.getD_eq_getElem?_getD]
  simp only [falconCollisionToEll2Solver, pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun c _ => ?_
  rw [hback c]
  refine PMF.bind_congr_on_support _ _ _ fun p _ => ?_
  have hc : (fun i : Fin (F.params x.secParam).n =>
      ((polyResidues c.coeffs).getD i.val 0 : ZMod (F.params x.secParam).q)) = c.coeffs :=
    congrArg Negacyclic.coeffs (hback c)
  dsimp only [Function.comp_def]
  rw [hc, collisionPairBytes_eq]

/-- `falconCollisionToEll2Solver` is uniform strict PPT whenever `target` and `S` are uniform
strict PPT. -/
theorem isPPT_falconCollisionToEll2Solver (F : FalconFamily)
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) {S : CollisionSolver F} (hS : S.IsPPT) :
    (falconCollisionToEll2Solver F target S).IsPPT := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hwithin⟩ :=
    exists_falconCollisionToEll2_controlProfile F htarget
  exact isPPTOn_of_withinControlProfile
    (polynomiallyBounded_samplePrepareSteps (polynomiallyBounded_wrapSteps hB))
    (hwithin 0 B S (hw 0))

/-- **Concrete finite-control shared-point collision security from `[1 | h]` `ℓ₂`-SIS.** Fixed
constants `(k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂)` transfer any `WithinFalconSISControl` bound `ε` on
`falconParityEll2SISGame` to `WithinFalconCollisionControl`, covering both
`VerificationParams.falcon512` (`2 * √B < q`) and `VerificationParams.falcon1024`
(`q < 2 * √B < √(n * (q / 2) ^ 2 + 1)`) without `q · e₀` vacuity. -/
theorem falconVerifyCollision_control_of_ell2SIS (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hβ : ∀ κ, 2 * Real.sqrt (F.params κ).squaredNormBound ≤ β κ) :
    ∃ k₁ s₁ c₁ d₁ k₂ s₂ c₂ d₂ : ℕ, 1 ≤ c₁ ∧ 1 ≤ d₁ ∧ 1 ≤ c₂ ∧ 1 ≤ d₂ ∧
      Game.SuccWithin (falconVerifyCollisionGame F setup target)
        (WithinFalconCollisionControl F)
        (fun κ B => ε κ (samplePrepareControlProfile k₁ s₁ c₁ d₁
          (wrapControlProfile k₂ s₂ c₂ d₂ B))) := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, hwithin⟩ :=
    exists_falconCollisionToEll2_controlProfile F htarget
  refine ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, hc₁, hd₁, hc₂, hd₂, fun κ B S hS => ?_⟩
  exact (succProbability_falconVerifyCollision_le_ell2SIS F setup target β S κ (hβ κ)).trans
    (hSIS κ _ (falconCollisionToEll2Solver F target S) (hwithin κ B S hS))

/-- **Asymptotic shared-point Falcon collision security from finite-control `[1 | h]` `ℓ₂`-SIS**
over a scaling `FalconFamily` (for fixed concrete parameter sets such as
`VerificationParams.falcon512` and `VerificationParams.falcon1024`, use
`falconVerifyCollision_control_of_ell2SIS`). -/
theorem falconVerifyCollisionSecure_of_ell2SISControlWithin (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    {target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ))}
    (htarget : TargetSampler.IsPPT F target) (β : ℕ → ℝ)
    {ε : ℕ → ControlProfile → ℝ≥0}
    (hSIS : Game.SuccWithin (falconParityEll2SISGame F setup β) (WithinFalconSISControl F) ε)
    (hβ : ∀ κ, 2 * Real.sqrt (F.params κ).squaredNormBound ≤ β κ)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    FalconVerifyCollisionSecure F setup target := by
  obtain ⟨k₁, s₁, c₁, d₁, k₂, s₂, c₂, d₂, _, _, _, _, hcol⟩ :=
    falconVerifyCollision_control_of_ell2SIS F setup htarget β hSIS hβ
  refine Game.SuccWithin.indistinguishable_pure_false
    (fun r => ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧ r = fun _ => B)
    hcol ?_ ?_
  · intro S hS
    obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hS
    exact ⟨fun _ => B, ⟨B, hB, rfl⟩, hw⟩
  · rintro r ⟨B, hB, rfl⟩
    exact hneg _ (polynomiallyBounded_samplePrepareSteps (polynomiallyBounded_wrapSteps hB))

end FalconFamily

end NTRUSIS

/-! ### Section 4: Certified concrete sharpness and break witnesses -/

section SharpnessWitnesses

private theorem qBasisVec_ne_zero {q m : ℕ} (hq : q ≠ 0) (hm : 0 < m) :
    qBasisVec q m ≠ 0 := fun heq =>
  hq (by simpa [qBasisVec] using Int.natCast_eq_zero.mp (congrFun heq ⟨0, hm⟩))

private theorem sum_sq_qBasisVec {q m : ℕ} (hm : 0 < m) :
    (∑ i : Fin m, (qBasisVec q m i).natAbs ^ 2) = q ^ 2 := by
  rw [Finset.sum_eq_single ⟨0, hm⟩ (fun j _ hj => by simp [qBasisVec, Fin.ext_iff.not.mp hj])
    (by simp)]
  simp [qBasisVec]

/-- Whenever `P.q ^ 2 ≤ P.squaredNormBound`, the `q`-multiple basis vector `qBasisVec P.q P.n`
passes `verify` at target `0` for every public key `h`. -/
theorem verify_qBasisVec_eq_true {P : VerificationParams} (hqb : P.q ^ 2 ≤ P.squaredNormBound)
    (h : Polynomial P) : verify P h 0 (qBasisVec P.q P.n) = true := by
  have hred : reduce P (qBasisVec P.q P.n) = 0 := by
    ext i; simp [reduce, qBasisVec]
  have hrel : SigningRelation P h 0 0 (qBasisVec P.q P.n) := by
    rw [SigningRelation, hred]; ext i; simp [reduce]
  have hnorm : pairSquaredNorm P 0 (qBasisVec P.q P.n) ≤ P.squaredNormBound := by
    by_cases hn : 0 < P.n
    · simpa [pairSquaredNorm, sum_sq_qBasisVec hn] using hqb
    · have hzero : pairSquaredNorm P 0 (qBasisVec P.q P.n) = 0 :=
        Nat.add_eq_zero_iff.mpr
          ⟨Finset.sum_eq_zero fun (i : Fin P.n) _ => absurd i.isLt (by omega),
            Finset.sum_eq_zero fun (i : Fin P.n) _ => absurd i.isLt (by omega)⟩
      rw [hzero]; exact Nat.zero_le _
  exact verify_of_signingRelation_of_bound hrel hnorm

/-- Whenever `P.n * (P.q / 2) ^ 2 + 1 ≤ P.squaredNormBound`, `qBasisVec 1 P.n` passes
`verify` for every key `h` and hash `c`. -/
theorem verify_unitBasisVec_eq_true {P : VerificationParams}
    (hb : P.n * (P.q / 2) ^ 2 + 1 ≤ P.squaredNormBound) (h c : Polynomial P) :
    verify P h c (qBasisVec 1 P.n) = true := by
  have hfirst : (∑ i : Fin P.n, (reconstructFirst P h c (qBasisVec 1 P.n) i).natAbs ^ 2) ≤
      P.n * (P.q / 2) ^ 2 := by
    calc (∑ i : Fin P.n, (reconstructFirst P h c (qBasisVec 1 P.n) i).natAbs ^ 2)
        ≤ ∑ _i : Fin P.n, (P.q / 2) ^ 2 := Finset.sum_le_sum fun i _ =>
          Nat.pow_le_pow_left (ZMod.natAbs_valMinAbs_le _) 2
      _ = P.n * (P.q / 2) ^ 2 := by simp
  have hsec : (∑ i : Fin P.n, (qBasisVec 1 P.n i).natAbs ^ 2) ≤ 1 := by
    by_cases hn : 0 < P.n
    · simp [sum_sq_qBasisVec hn]
    · simp [Finset.sum_eq_zero fun (i : Fin P.n) _ => absurd i.isLt (by omega)]
  rw [verify_eq_true_iff, pairSquaredNorm]
  omega

/-- Uniform strict-PPT deterministic challenge sampler returning `0`. -/
@[expose] def zeroTargetSampler (F : FalconFamily) :
    (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)) :=
  fun _ _ => pure 0

/-- Uniform strict-PPT solver outputting `(q, 0, …, 0)`. -/
@[expose] def falconQBasisZeroSolver (F : FalconFamily) : F.ZeroSolver :=
  fun κ _ => pure (qBasisVec (F.params κ).q (F.params κ).n)

/-- Uniform strict-PPT solver outputting `(1, 0, …, 0)`. -/
@[expose] def falconUnitBasisZeroSolver (F : FalconFamily) : F.ZeroSolver :=
  fun κ _ => pure (qBasisVec 1 (F.params κ).n)

/-- Uniform strict-PPT collision solver outputting `(0, (1, 0, …, 0))`. -/
@[expose] def falconTrivialCollisionSolver (F : FalconFamily) : F.CollisionSolver :=
  fun κ _ _ => pure (0, qBasisVec 1 (F.params κ).n)

private theorem isPPT_qBasisZeroSolver (F : FalconFamily) {c : ℕ → ℤ}
    (hc : ComputableInPolyTime c encUnary encIntBin) :
    FalconFamily.ZeroSolver.IsPPT
      (fun κ _ => pure (fun i : Fin (F.params κ).n => if i.val = 0 then c κ else 0)) := by
  have hsec : ComputableInPolyTime (fun x : F.KeyInput => x.secParam) F.encKeyInput encUnary :=
    (ComputableInPolyTime.fst encUnary (encList encNat)).comp
      (ComputableInPolyTime.of_eq (f := FalconFamily.KeyInput.words) fun _ => rfl)
  have _ : ComputableInPolyTime (fun x : F.KeyInput => (F.params x.secParam).n)
      F.encKeyInput encUnary := F.n_poly.comp hsec
  have _ : ComputableInPolyTime (fun x : F.KeyInput => c x.secParam)
      F.encKeyInput encIntBin := hc.comp hsec
  have hlist : ComputableInPolyTime
      (fun x : F.KeyInput => (List.range (F.params x.secParam).n).map fun i =>
        if i == 0 then c x.secParam else 0)
      F.encKeyInput (encList encIntBin) := by
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : F.KeyInput => SIS.encodeVec
        (fun i : Fin (F.params x.secParam).n => if i.val = 0 then c x.secParam else 0))
      F.encKeyInput encBits := by
    refine hlist.encoding_comp.of_enc_eq fun x => congrArg (encList encIntBin) ?_
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    simp only [List.length_ofFn] at hi
    simp
  simpa [FalconFamily.ZeroSolver.IsPPT] using hcomp.isPPTOn

/-- `falconQBasisZeroSolver` is uniform strict PPT. -/
theorem isPPT_falconQBasisZeroSolver (F : FalconFamily) :
    (falconQBasisZeroSolver F).IsPPT :=
  isPPT_qBasisZeroSolver F (ComputableInPolyTime.intBin_natCast.comp F.q_poly)

/-- `falconUnitBasisZeroSolver` is uniform strict PPT. -/
theorem isPPT_falconUnitBasisZeroSolver (F : FalconFamily) :
    (falconUnitBasisZeroSolver F).IsPPT := by
  have hconst : ComputableInPolyTime (fun _ : ℕ => ((1 : ℕ) : ℤ)) encUnary encIntBin := by
    realize_ppt
  exact isPPT_qBasisZeroSolver F hconst

/-- `falconTrivialCollisionSolver` is uniform strict PPT. -/
theorem isPPT_falconTrivialCollisionSolver (F : FalconFamily) :
    (falconTrivialCollisionSolver F).IsPPT := by
  have hsec : ComputableInPolyTime (fun x : F.ChallengeInput => x.secParam)
      F.encChallengeInput encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.of_eq (f := FalconFamily.ChallengeInput.words) fun _ => rfl)
  have _ : ComputableInPolyTime (fun x : F.ChallengeInput => (F.params x.secParam).n)
      F.encChallengeInput encUnary := F.n_poly.comp hsec
  have h0 : ComputableInPolyTime
      (fun x : F.ChallengeInput => List.replicate (F.params x.secParam).n (0 : ℤ))
      F.encChallengeInput (encList encIntBin) := by
    realize_ppt
  have h1 : ComputableInPolyTime
      (fun x : F.ChallengeInput => (List.range (F.params x.secParam).n).map fun i =>
        if i == 0 then (1 : ℤ) else 0)
      F.encChallengeInput (encList encIntBin) := by
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : F.ChallengeInput =>
        (SIS.encodeVec (0 : IntegerPolynomial (F.params x.secParam)),
          SIS.encodeVec (qBasisVec 1 (F.params x.secParam).n)))
      F.encChallengeInput (encProd encBits encBits) := by
    refine (h0.encoding_comp.prod h1.encoding_comp).of_enc_eq fun x => ?_
    simp only [SIS.encodeVec]
    congr 2
    · exact congrArg (encList encIntBin) (List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.length_ofFn] at hi; simp)
    · exact congrArg (encList encIntBin) (List.ext_getElem (by simp) fun i hi _ => by
        simp only [List.length_ofFn] at hi; simp [qBasisVec])
  simpa [FalconFamily.CollisionSolver.IsPPT, falconTrivialCollisionSolver] using hcomp.isPPTOn

/-- `zeroTargetSampler` is uniform strict PPT. -/
theorem isPPT_zeroTargetSampler (F : FalconFamily) :
    FalconFamily.TargetSampler.IsPPT F (zeroTargetSampler F) := by
  have hsec : ComputableInPolyTime (fun x : F.KeyInput => x.secParam) F.encKeyInput encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      (ComputableInPolyTime.of_eq (f := FalconFamily.KeyInput.words) fun _ => rfl)
  have _ : ComputableInPolyTime (fun x : F.KeyInput => (F.params x.secParam).n)
      F.encKeyInput encUnary := F.n_poly.comp hsec
  have hrep : ComputableInPolyTime
      (fun x : F.KeyInput => List.replicate (F.params x.secParam).n 0)
      F.encKeyInput (encList encNat) := by
    realize_ppt
  have hcomp : ComputableInPolyTime
      (fun x : F.KeyInput => polyResidues (0 : Polynomial (F.params x.secParam)).coeffs)
      F.encKeyInput (encList encNat) :=
    hrep.of_enc_eq fun x => congrArg (encList encNat)
      (List.ext_getElem (by simp [polyResidues]) fun i hi _ => by
        simp only [polyResidues, List.length_ofFn] at hi; simp [polyResidues])
  simpa [FalconFamily.TargetSampler.IsPPT, zeroTargetSampler] using hcomp.isPPTOn

private theorem succProbability_falconVerifyZero_pure_eq_one {F : FalconFamily}
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (S : F.ZeroSolver) {κ : ℕ}
    {s₂ : IntegerPolynomial (F.params κ)} (hS : ∀ h, S κ h = pure s₂) (hs₂ : s₂ ≠ 0)
    (hv : ∀ h ∈ (setup κ).support, verify (F.params κ) h 0 s₂ = true) :
    Game.succProbability (F.falconVerifyZeroGame setup S κ) = 1 := by
  refine Game.succProbability_bind_eq_of_support _ fun h hh => ?_
  simp only [hS h, ProbComp.eval_pure, PMF.pure_map]
  exact Game.succProbability_eq_one_iff.mpr (by simp [hs₂, hv h hh])

/-- **Concrete `q ^ 2 ≤ B` verification break:** for every key distribution `setup`, whenever
`q ^ 2 ≤ squaredNormBound`, `falconQBasisZeroSolver` succeeds with probability `1`, refuting any
concrete `SuccWithin` bound `< 1`. -/
theorem not_falconVerifyZero_of_q_sq_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) {Resource : Type*}
    {Within : ℕ → Resource → F.ZeroSolver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hqb : (F.params κ).q ^ 2 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconQBasisZeroSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyZeroGame setup) Within ε :=
  Game.SuccWithin.not_of_lt κ r (falconQBasisZeroSolver F) hadmit <| by
    rw [succProbability_falconVerifyZero_pure_eq_one setup (falconQBasisZeroSolver F) (fun _ => rfl)
      (qBasisVec_ne_zero (NeZero.ne _) (F.n_pos κ)) fun h _ => verify_qBasisVec_eq_true hqb h]
    exact hlt

/-- **Asymptotic `q ^ 2 ≤ B` converse:** if `(F.params κ).q ^ 2 ≤ (F.params κ).squaredNormBound`
holds infinitely often, `FalconVerifyZeroSecure F setup` fails for every `setup`. -/
theorem not_falconVerifyZeroSecure_of_frequently_q_sq_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (hfreq : ∃ᶠ κ in Filter.atTop, (F.params κ).q ^ 2 ≤ (F.params κ).squaredNormBound) :
    ¬ F.FalconVerifyZeroSecure setup := by
  intro hsec
  have hev := (hsec (falconQBasisZeroSolver F) (isPPT_falconQBasisZeroSolver F) 0).eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1))
  obtain ⟨κ, hqb, hlt⟩ := (hfreq.and_eventually hev).exists
  have h1 := succProbability_falconVerifyZero_pure_eq_one setup (falconQBasisZeroSolver F)
    (fun _ => rfl) (qBasisVec_ne_zero (NeZero.ne _) (F.n_pos κ))
    fun h _ => verify_qBasisVec_eq_true hqb h
  dsimp only at hlt
  rw [pow_zero, one_mul, Game.advantage_pure_false, h1] at hlt
  exact lt_irrefl 1 hlt

/-- **Trivial `q · e₀` multiples fail `falconParityEll2SISGame`:** because
`falconParityEll2SISGame` requires `IsFalconParityEll2Solution` (`z ≢ 0 (mod q)`),
`qBasisSolver F.toSISParams` has success probability `0` for every `setup` and every `β`
(even when `q ≤ β κ`, as in `VerificationParams.falcon1024`'s `2 * √70265242 > 12289` collision
regime). -/
theorem succProbability_falconParityEll2SIS_qBasisSolver_eq_zero (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ) (κ : ℕ) :
    Game.succProbability
      (F.falconParityEll2SISGame setup β (qBasisSolver F.toSISParams) κ) = 0 := by
  classical
  have hnot (h : Polynomial (F.params κ)) :
      ¬ IsFalconParityEll2Solution (F.params κ) h (β κ)
          (qBasisVec (F.params κ).q (2 * (F.params κ).n)) :=
    fun hsol => hsol.1 (funext fun i => by simp [qBasisVec])
  have hzero : F.falconParityEll2SISGame setup β (qBasisSolver F.toSISParams) κ =
      PMF.pure false := by
    simp only [FalconFamily.falconParityEll2SISGame, qBasisSolver, qBasisFixedSolver,
      ProbComp.eval_pure, PMF.pure_map]
    rw [show (fun h : Polynomial (F.params κ) =>
        PMF.pure (decide (IsFalconParityEll2Solution (F.params κ) h (β κ)
          (qBasisVec (F.params κ).q (2 * (F.params κ).n))))) =
        fun _ => PMF.pure false from
      funext fun h => congrArg PMF.pure (decide_eq_false (hnot h)), PMF.bind_const]
  rw [hzero]
  simp [Game.succProbability]

/-- **Concrete norm-ball `[1 | h]` NTRU-SIS break (`√(n * (q / 2) ^ 2 + 1) ≤ β`):** whenever
`2 ≤ (F.params κ).q` and `Real.sqrt ((F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 : ℕ) ≤ β κ`,
the uniform strict-PPT solver `FalconFamily.falconZeroToEll2Solver F (falconUnitBasisZeroSolver F)`
outputs a non-`q`-trivial `[1 | h]` `ℓ₂`-SIS solution with probability `1` for every `setup`. -/
theorem not_falconParityEll2SIS_of_normBall_le_beta (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) (β : ℕ → ℝ) {Resource : Type*}
    {Within : ℕ → Resource → F.toSISParams.Solver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hq : 2 ≤ (F.params κ).q)
    (hβ : Real.sqrt (((F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 : ℕ) : ℝ) ≤ β κ)
    (hadmit : Within κ r
      (FalconFamily.falconZeroToEll2Solver F (falconUnitBasisZeroSolver F)))
    (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconParityEll2SISGame setup β) Within ε := by
  classical
  refine Game.SuccWithin.not_of_lt κ r
    (FalconFamily.falconZeroToEll2Solver F (falconUnitBasisZeroSolver F)) hadmit ?_
  have h1 : Game.succProbability (F.falconParityEll2SISGame setup β
      (FalconFamily.falconZeroToEll2Solver F (falconUnitBasisZeroSolver F)) κ) = 1 := by
    rw [FalconFamily.falconParityEll2SISGame]
    refine Game.succProbability_bind_eq_of_support _ fun h _ => ?_
    simp only [FalconFamily.falconZeroToEll2Solver, falconUnitBasisZeroSolver,
      FalconFamily.extractFalconKey_falconVerificationMatrix h, pmf_norm]
    refine Game.succProbability_eq_one_iff.mpr ?_
    have hmod : (Int.cast ∘ falconPairVec (F.params κ)
        (reconstructFirst (F.params κ) h 0 (qBasisVec 1 (F.params κ).n))
        (qBasisVec 1 (F.params κ).n) :
        Fin (2 * (F.params κ).n) → ZMod (F.params κ).q) ≠ 0 := fun hzero => by
      have hi := congrFun hzero (finProdFinEquiv ((1 : Fin 2), ⟨0, F.n_pos κ⟩))
      simp only [Function.comp_apply, falconPairVec, flattenPolyVec_apply,
        Matrix.cons_val_one, Matrix.cons_val_zero, qBasisVec, ↓reduceIte, Int.cast_natCast,
        Pi.zero_apply] at hi
      have hdvd := Nat.le_of_dvd Nat.one_pos
        ((ZMod.natCast_eq_zero_iff 1 (F.params κ).q).mp hi)
      omega
    have hell2 : SIS.IsEll2Solution (falconVerificationMatrix (F.params κ) h)
        (Real.sqrt (((F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 : ℕ) : ℝ))
        (falconPairVec (F.params κ)
          (reconstructFirst (F.params κ) h 0 (qBasisVec 1 (F.params κ).n))
          (qBasisVec 1 (F.params κ).n)) :=
      isEll2Solution_falconVerificationMatrix_of_verify_zero
        (P := { F.params κ with
          squaredNormBound := (F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 })
        (qBasisVec_ne_zero one_ne_zero (F.n_pos κ))
        (verify_unitBasisVec_eq_true
          (P := { F.params κ with
            squaredNormBound := (F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 }) le_rfl h 0)
    have hsol : IsFalconParityEll2Solution (F.params κ) h (β κ)
        (falconPairVec (F.params κ)
          (reconstructFirst (F.params κ) h 0 (qBasisVec 1 (F.params κ).n))
          (qBasisVec 1 (F.params κ).n)) :=
      IsFalconParityEll2Solution.mono ⟨hmod, hell2⟩ hβ
    simp [hsol]
  simpa only [h1] using hlt

/-- **Concrete norm-ball triviality break (`n * (q / 2) ^ 2 + 1 ≤ B`):** `falconUnitBasisZeroSolver`
wins `falconVerifyZeroGame` with probability `1` for every `setup`. -/
theorem not_falconVerifyZero_of_normBall_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ))) {Resource : Type*}
    {Within : ℕ → Resource → F.ZeroSolver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource)
    (hb : (F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconUnitBasisZeroSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyZeroGame setup) Within ε :=
  Game.SuccWithin.not_of_lt κ r (falconUnitBasisZeroSolver F) hadmit <| by
    rw [succProbability_falconVerifyZero_pure_eq_one setup (falconUnitBasisZeroSolver F)
      (fun _ => rfl) (qBasisVec_ne_zero one_ne_zero (F.n_pos κ))
      fun h _ => verify_unitBasisVec_eq_true hb h 0]
    exact hlt

/-- **Concrete collision norm-ball triviality break:** `falconTrivialCollisionSolver` outputs
mod-`q`-distinct valid signatures `(0, (1, 0, …, 0))` for every `(h, c)` whenever `2 ≤ q` and
`n * (q / 2) ^ 2 + 1 ≤ B`. -/
theorem not_falconVerifyCollision_of_normBall_le_bound (F : FalconFamily)
    (setup : (κ : ℕ) → PMF (Polynomial (F.params κ)))
    (target : (κ : ℕ) → Polynomial (F.params κ) → ProbComp (Polynomial (F.params κ)))
    {Resource : Type*} {Within : ℕ → Resource → F.CollisionSolver → Prop}
    {ε : ℕ → Resource → ℝ≥0} (κ : ℕ) (r : Resource) (hq : 2 ≤ (F.params κ).q)
    (hb : (F.params κ).n * ((F.params κ).q / 2) ^ 2 + 1 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconTrivialCollisionSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyCollisionGame setup target) Within ε :=
  Game.SuccWithin.not_of_lt κ r (falconTrivialCollisionSolver F) hadmit <| by
    have hmod : reduce (F.params κ) 0 ≠ reduce (F.params κ) (qBasisVec 1 (F.params κ).n) :=
      fun heq => by
        have hi := congrFun (congrArg Negacyclic.coeffs heq) ⟨0, F.n_pos κ⟩
        simp only [reduce_coeffs, Pi.zero_apply, Int.cast_zero, qBasisVec, ↓reduceIte,
          Int.cast_natCast] at hi
        have hdvd := Nat.le_of_dvd Nat.one_pos
          ((ZMod.natCast_eq_zero_iff 1 (F.params κ).q).mp hi.symm)
        omega
    have h1 : Game.succProbability
        (F.falconVerifyCollisionGame setup target (falconTrivialCollisionSolver F) κ) = 1 := by
      rw [FalconFamily.falconVerifyCollisionGame]
      refine Game.succProbability_bind_eq_of_support _ fun h _ => ?_
      simp only [falconTrivialCollisionSolver, ProbComp.eval_bind, ProbComp.eval_pure]
      exact Game.succProbability_bind_eq_of_support _ fun c _ =>
        Game.succProbability_eq_one_iff.mpr (by
          simp [hmod, verify_zero_eq_true_of_squaredNormBound_ge (by omega) h c,
            verify_unitBasisVec_eq_true hb h c])
    simpa [h1] using hlt

/-- **Degenerate zero-key setup break:** for `setup := fun _ => PMF.pure 0`, even at
`squaredNormBound = 1` (`1 ≤ squaredNormBound`), the uniform strict-PPT solver
`falconUnitBasisZeroSolver` (`isPPT_falconUnitBasisZeroSolver`) wins `falconVerifyZeroGame` with
probability `1` — showing non-degenerate key generation and `WithinFalconSISControl` hardness on
`falconParityEll2SISGame` are load-bearing. -/
theorem not_falconVerifyZero_of_zeroSetup (F : FalconFamily) {Resource : Type*}
    {Within : ℕ → Resource → F.ZeroSolver → Prop} {ε : ℕ → Resource → ℝ≥0}
    (κ : ℕ) (r : Resource) (hb : 1 ≤ (F.params κ).squaredNormBound)
    (hadmit : Within κ r (falconUnitBasisZeroSolver F)) (hlt : ε κ r < 1) :
    ¬ Game.SuccWithin (F.falconVerifyZeroGame (fun _ => PMF.pure 0)) Within ε :=
  Game.SuccWithin.not_of_lt κ r (falconUnitBasisZeroSolver F) hadmit <| by
    have hv : verify (F.params κ) 0 0 (qBasisVec 1 (F.params κ).n) = true :=
      verify_of_signingRelation_of_bound (s₁ := 0)
        (by rw [SigningRelation]; ext i; simp [reduce])
        (by simpa [pairSquaredNorm, sum_sq_qBasisVec (F.n_pos κ)] using hb)
    have h1 := succProbability_falconVerifyZero_pure_eq_one (fun _ => PMF.pure 0)
      (falconUnitBasisZeroSolver F) (fun _ => rfl) (qBasisVec_ne_zero one_ne_zero (F.n_pos κ))
      fun h hh => by
        rw [PMF.support_pure, Set.mem_singleton_iff] at hh
        exact hh ▸ hv
    simpa [h1] using hlt

/-- **Constant-parameter uniform-key asymptotic boundary:** on any constant `FalconFamily`
(`F.params _ = P`) with `0 < P.n` and `1 ≤ P.squaredNormBound` (including fixed
`VerificationParams.falcon512` and `VerificationParams.falcon1024`), `falconUnitBasisZeroSolver F`
wins `falconVerifyZeroGame` under uniform public keys whenever `h = 0` (constant probability at
least `(Fintype.card (Polynomial P) : ℝ≥0)⁻¹ > 0`), refuting asymptotic `FalconVerifyZeroSecure`
and showing why fixed concrete parameter sets use finite-control
`FalconFamily.falconVerifyZero_control_of_ell2SIS` instead. -/
theorem not_falconVerifyZeroSecure_const_uniform (P : VerificationParams) (hn : 0 < P.n)
    (hb : 1 ≤ P.squaredNormBound) :
    let F : FalconFamily :=
      { params := fun _ => P
        n_pos := fun _ => hn
        n_poly := ComputableInPolyTime.const P.n
        q_poly := ComputableInPolyTime.const P.q }
    ¬ F.FalconVerifyZeroSecure (fun _ => PMF.uniformOfFintype (Polynomial P)) := by
  intro F hsec
  have hneg := hsec (falconUnitBasisZeroSolver F) (isPPT_falconUnitBasisZeroSolver F)
  have hv0 : verify P 0 0 (qBasisVec 1 P.n) = true :=
    verify_of_signingRelation_of_bound (s₁ := 0)
      (by rw [SigningRelation]; ext i; simp [reduce])
      (by simpa [pairSquaredNorm, sum_sq_qBasisVec hn] using hb)
  have hne : qBasisVec 1 P.n ≠ 0 := qBasisVec_ne_zero one_ne_zero hn
  have hcard_pos : 0 < Fintype.card (Polynomial P) := Fintype.card_pos
  have hc_pos : (0 : ℝ≥0) < (Fintype.card (Polynomial P) : ℝ≥0)⁻¹ :=
    inv_pos.mpr (by exact_mod_cast hcard_pos)
  have hge : ∀ κ, (Fintype.card (Polynomial P) : ℝ≥0)⁻¹ ≤
      Game.advantage
        (F.falconVerifyZeroGame (fun _ => PMF.uniformOfFintype (Polynomial P))
          (falconUnitBasisZeroSolver F) κ)
        (PMF.pure false) := fun κ => by
    rw [Game.advantage_pure_false]
    have heval : ((Fintype.card (Polynomial P) : ℝ≥0∞)⁻¹) ≤
        (F.falconVerifyZeroGame (fun _ => PMF.uniformOfFintype (Polynomial P))
          (falconUnitBasisZeroSolver F) κ) true := by
      simp only [FalconFamily.falconVerifyZeroGame, falconUnitBasisZeroSolver,
        ProbComp.eval_pure, PMF.bind_apply, PMF.pure_map]
      refine le_trans ?_ (le_tsum (fun h : Polynomial P =>
        (PMF.uniformOfFintype (Polynomial P)) h *
          (PMF.pure (decide (qBasisVec 1 P.n ≠ 0 ∧ verify P h 0 (qBasisVec 1 P.n) = true))) true)
        (0 : Polynomial P))
      simp [PMF.uniformOfFintype_apply, hne, hv0]
    have hcoe : (((Fintype.card (Polynomial P) : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) =
        (Fintype.card (Polynomial P) : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.coe_natCast, ENNReal.coe_inv (by exact_mod_cast hcard_pos.ne')]
    rw [← hcoe] at heval
    exact (ENNReal.toNNReal_le_toNNReal ENNReal.coe_ne_top (PMF.apply_ne_top _ _)).mpr heval
  have hev := (hneg 0).eventually (gt_mem_nhds hc_pos)
  obtain ⟨κ, hlt⟩ := hev.exists
  dsimp only at hlt
  rw [pow_zero, one_mul] at hlt
  exact not_lt_of_ge (hge κ) hlt

end SharpnessWitnesses

end Cslib.Crypto.Falcon
