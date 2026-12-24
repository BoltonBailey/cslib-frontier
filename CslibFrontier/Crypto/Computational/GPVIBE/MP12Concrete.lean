/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Probabilistic.DiscreteGaussian1D
public import CslibFrontier.Crypto.Computational.GPVIBE.Concrete
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.MP12
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Regularity
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.SamplePre

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import CslibFrontier.Foundations.Probability.Gaussian.RegevSample
import CslibFrontier.Probability.PMF.DensityBounds
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Probability.Uniform
import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.Negligible
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Concrete MP12 Trapdoor Instantiation for `GPVIBE`

Discharges the concrete MP12 trapdoor obligations (correctness, `hpre`, `hsyn`, alongside
`MP12.lean`'s `gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform` for `hkey`), strict-PPT
coordinatewise `gpvSampleZVec` composition, and concrete / finite-control / `DecisionLWE`
IND-ID-CPA bounds for `gpvMPTrapdoorIdeal` (`#13801`, `#4088`).
The underlying Lemma 5.3 `gpvMPFullBasis` Gram–Schmidt and truncation-tail bounds live in
`CslibFrontier.Crypto.Computational.LWE.Trapdoor.MP12`, and the 1-D `ZLattice.intLatticeReal`
smoothing-parameter and mod-`q` residue-uniformity helpers live in
`CslibFrontier.Foundations.Probability.Gaussian.SmoothingParameter` and `RegevSample`.

## Scope and limitations

* `gpvMPTrapdoorIdeal` is `noncomputable` (rejection-truncated ideal `SampleD` over
  `gpvMPFullBasis` quantized by a lookup table of size `N`, requiring exponential quantization
  precision `N κ ≥ 2 ^ κ * (2 * bound κ + 1) ^ m` in the asymptotic theorem); PPT realization of
  `trapGen` / `samplePre` remains tracked in `#6861`, `#1213`, and `#640`.
* Only the reduction's simulator preimage sampler `gpvSampleZVec` carries `IsPPTOn`.
* `gpvMPTrapdoorIdeal_correct` proves correctness for stateless `gpvIBE`, whereas the IND-ID-CPA
  bounds target `gpvIBEGame` (`IBESim.lean`), whose `gpvIBEHandler` memoizes `Extract(id)` in
  `kCache`. This object mismatch remains open: `KeyGenReconciliation.lean` proves equivalence only
  for distinct-`Extract` adversaries or deterministic `samplePre`, proves the reverse client-side
  deduplication identity, and separates unrestricted `gpvIBEStatelessGame` from `gpvIBEGame`
  (including a repeated-`Extract` IND-ID-CPA break). Source-checked `CslibFrontierResults/`
  registration remains tracked in `#13801` item 3.
* Only bibliographic metadata was checked locally for `[MicciancioPeikert2012]` and
  `[GentryPeikertVaikuntanathan2008]`.
-/

public section

namespace Cslib.Crypto.GPVIBE

open Cslib Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev
open Cslib.Crypto.GPVSignature Cslib.Crypto.LWE.Trapdoor
open InnerProductSpace ProbabilityTheory Turing.MultiTapeTM Filter
open scoped BigOperators ENNReal NNReal RealInnerProductSpace _root_.Matrix Cslib.Probability.PMF

/-! ### 1. `gpvIntGaussian`, MP12 correctness, and `hpre` -/

section ConcreteTrapdoorObligations

/-- Coordinatewise i.i.d. centered discrete Gaussian on `Fin m → ℤ` of width `s`. -/
@[expose] noncomputable def gpvIntGaussian (m : ℕ) (s : ℝ) (hs : 0 < s) : PMF (Fin m → ℤ) :=
  PMF.piFin fun _ : Fin m => ZLattice.discreteGaussianInt s hs 0

/-- Explicit probability mass of `gpvIntGaussian` in terms of `gaussianWeight` and
`ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m`. -/
theorem gpvIntGaussian_apply (m : ℕ) (s : ℝ) (hs : 0 < s) (e : Fin m → ℤ) :
    gpvIntGaussian m s hs e = ENNReal.ofReal (gaussianWeight s (gpvIntToEuclid e)) /
        ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m) := by
  have hZ1 := ZLattice.gaussianMass_pos ZLattice.intLatticeReal s hs 0
  rw [gpvIntGaussian, PMF.piFin_apply]
  simp_rw [ZLattice.discreteGaussianInt_apply, ← ENNReal.ofReal_div_of_pos hZ1]
  rw [← ENNReal.ofReal_prod_of_nonneg fun _ _ => div_nonneg (gaussianWeight_pos _ _).le hZ1.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos hZ1 m), Finset.prod_div_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  congr 2
  simp only [gaussianWeight, EuclideanSpace.norm_sq_eq, gpvIntToEuclid, Real.norm_eq_abs, sq_abs,
    sub_zero, ← Real.exp_sum, Finset.mul_sum, Finset.sum_div]

private theorem mem_support_gpvIntGaussian {m : ℕ} {s : ℝ} {hs : 0 < s} (e : Fin m → ℤ) :
    e ∈ (gpvIntGaussian m s hs).support := by
  rw [PMF.mem_support_iff, gpvIntGaussian_apply, ne_eq, ENNReal.div_eq_zero_iff]
  rintro (h0 | htop)
  · exact (ENNReal.ofReal_pos.mpr (gaussianWeight_pos s _)).ne' h0
  · exact ENNReal.ofReal_ne_top htop

private noncomputable def gpvKernelFiberEquiv {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)}
    (ht : castVector w t ᵥ* A = u) :
    gpvKernelLattice A ≃ {v : Fin m → ℤ // castVector w v ᵥ* A = u} where
  toFun z := ⟨fun i => Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i, by
    obtain ⟨v, hv0, hv⟩ := (mem_gpvKernelLattice_iff A _).mp z.property
    rw [show castVector w (fun i => Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i) =
        castVector w v + castVector w t from funext fun i => by
      simp [castVector, show (z : EuclideanSpace ℝ (Fin m)) i = (v i : ℝ) from hv ▸ rfl,
        Int.floor_intCast], _root_.Matrix.add_vecMul, hv0, ht, zero_add]⟩
  invFun v := ⟨gpvIntToEuclid (v.val - t), (mem_gpvKernelLattice_iff A _).mpr ⟨v.val - t, by
    rw [show castVector w (v.val - t) = castVector w v.val - castVector w t from
      funext fun _ => Int.cast_sub _ _, _root_.Matrix.sub_vecMul, v.property, ht, sub_self], rfl⟩⟩
  left_inv z := Subtype.ext (PiLp.ext fun i => by
    obtain ⟨v, -, hv⟩ := (mem_gpvKernelLattice_iff A _).mp z.property
    change ((Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i - t i : ℤ) : ℝ) = _
    rw [add_sub_cancel_right, show (z : EuclideanSpace ℝ (Fin m)) i = (v i : ℝ) from hv ▸ rfl,
      Int.floor_intCast])
  right_inv v := Subtype.ext (funext fun i => by
    change Int.floor ((v.val i - t i : ℤ) : ℝ) + t i = v.val i
    rw [Int.floor_intCast, sub_add_cancel])

/-- Conditioning `gpvIntGaussian m s hs` on `castVector w e ᵥ* A = u` matches `gpvCosetGaussian`
whenever `castVector w t ᵥ* A = u`. -/
theorem gpvCondPre_gpvIntGaussian_eq_cosetGaussian {n m w : ℕ}
    (A : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (s : ℝ) (hs : 0 < s)
    {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)} (ht : castVector w t ᵥ* A = u) :
    gpvCondPre (gpvIntGaussian m s hs) A u = gpvCosetGaussian A s hs t := by
  have hZ1pow : 0 < ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m :=
    pow_pos (ZLattice.gaussianMass_pos ZLattice.intLatticeReal s hs 0) m
  have hu : u ∈ (gpvSyndromeDist (gpvIntGaussian m s hs) A).support := by
    rw [gpvSyndromeDist, gpvJointDist, PMF.map_comp, PMF.mem_support_map_iff]
    exact ⟨t, mem_support_gpvIntGaussian t, ht⟩
  have hsyn : gpvSyndromeDist (gpvIntGaussian m s hs) A u =
      ENNReal.ofReal (ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t)) /
        ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m) := by
    rw [gpvSyndromeDist, gpvJointDist, PMF.map_comp, PMF.map_apply]
    trans ∑' v : {v : Fin m → ℤ // castVector w v ᵥ* A = u}, gpvIntGaussian m s hs v.val
    · refine (tsum_congr fun v => ?_).trans
        (tsum_subtype {v : Fin m → ℤ | castVector w v ᵥ* A = u} (gpvIntGaussian m s hs)).symm
      by_cases h : castVector w v ᵥ* A = u
      · simp [gpvSyndromeOf, h]
      · simp [gpvSyndromeOf, h, Ne.symm h]
    rw [← (gpvKernelFiberEquiv A ht).tsum_eq]
    have hterm (z : gpvKernelLattice A) :
        gpvIntGaussian m s hs (gpvKernelFiberEquiv A ht z).val =
          ENNReal.ofReal (gaussianWeight s ((z : EuclideanSpace ℝ (Fin m)) - -gpvIntToEuclid t)) /
            ENNReal.ofReal (ZLattice.gaussianMass ZLattice.intLatticeReal s 0 ^ m) := by
      rw [gpvIntGaussian_apply]
      refine congrArg (· / _) (congrArg ENNReal.ofReal (congrArg (gaussianWeight s)
        (PiLp.ext fun i => ?_)))
      obtain ⟨v, -, hv⟩ := (mem_gpvKernelLattice_iff A _).mp z.property
      have hc : (z : EuclideanSpace ℝ (Fin m)) i = (v i : ℝ) := hv ▸ rfl
      change ((Int.floor ((z : EuclideanSpace ℝ (Fin m)) i) + t i : ℤ) : ℝ) = _
      rw [hc, Int.floor_intCast, Int.cast_add, ← hc, sub_neg_eq_add, PiLp.add_apply]
      rfl
    refine (tsum_congr hterm).trans ?_
    simp_rw [div_eq_mul_inv, ENNReal.tsum_mul_right]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (gaussianWeight_pos s _).le)
      (ZLattice.summable_gaussianWeight (gpvKernelLattice A) s hs _)]
    rfl
  refine Cslib.Probability.PMF.eq_of_le fun e => ?_
  rw [gpvCondPre, PMF.conditionalSnd_apply _ u hu]
  by_cases he : castVector w e ᵥ* A = u
  · have hj : gpvJointDist (gpvIntGaussian m s hs) A (u, e) = gpvIntGaussian m s hs e := by
      rw [gpvJointDist, PMF.map_apply]
      exact (tsum_eq_single e fun v hv => ite_eq_right fun h => hv (congrArg Prod.snd h).symm).trans
        (by simp [gpvSyndromeOf, he])
    change gpvJointDist _ _ _ / gpvSyndromeDist _ _ _ ≤ _
    rw [hj, gpvIntGaussian_apply, hsyn, gpvCosetGaussian_apply s hs t e (he.trans ht.symm)]
    have hm_pos := ZLattice.gaussianMass_pos (gpvKernelLattice A) s hs (-gpvIntToEuclid t)
    simp_rw [← ENNReal.ofReal_div_of_pos hZ1pow]
    rw [← ENNReal.ofReal_div_of_pos (div_pos hm_pos hZ1pow), ← ENNReal.ofReal_div_of_pos hm_pos]
    exact le_of_eq (congrArg ENNReal.ofReal (by field_simp [hZ1pow.ne', hm_pos.ne']))
  · rw [show gpvJointDist (gpvIntGaussian m s hs) A (u, e) = 0 by
      rw [gpvJointDist, PMF.map_apply]
      exact tsum_eq_zero_iff.mpr fun v => ite_eq_right fun h =>
        he ((congrArg (gpvSyndromeOf A) (Prod.mk.inj h).2).trans (Prod.mk.inj h).1.symm),
      ENNReal.zero_div]
    exact bot_le

/-- Explicit `CloseTo` preimage-sampling error bound for `gpvMPTrapdoorIdeal`, combining
`MP12.lean`'s quantization, off-center Gaussian tail, and `SampleD` smoothing bounds. -/
@[expose] noncomputable def gpvMPPreimageError (n mbar w bound N : ℕ) (ε : ℝ) : ℝ≥0 :=
  mp12QuantBound (mbar + n * w) bound N +
    mp12GaussianTailBound (mbar + n * w) ε +
    2 * mp12SampleDBound (mbar + n * w) ε

/-- MP12 trapdoor correctness instantiation (`gpvIBE_correct` on `gpvMPTrapdoorIdeal`). -/
theorem gpvMPTrapdoorIdeal_correct {n mbar w η_R bound N η : ℕ} (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (ID : Type) (H : ID → Fin n → ZMod (2 ^ w))
    (hw : 0 < w) (hbound : max 1 (n * w * η_R) ≤ bound)
    (hdec : 4 * ((mbar + n * w) * (bound * η) + η) < 2 ^ w) :
    (gpvIBE (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η H).Correct :=
  gpvIBE_correct (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) H hw
    (gpvMPTrapdoorIdeal_samplesShortPreimages n mbar w η_R bound N hN s hs hbound) hdec

private theorem closeTo_one {α : Type*} (P Q : PMF α) : CloseTo P Q 1 := fun S =>
  (PMF.toOuterMeasure_le_one P S).trans le_add_self

/-- Preimage closeness `hpre` for `gpvMPTrapdoorIdeal` relative to `gpvIntGaussian`, holding for
every syndrome `u : Fin n → ZMod (2 ^ w)` (no support guard required) via `MP12.lean`'s Lemma 5.3
Gram–Schmidt and truncation-tail bounds. -/
theorem gpvMPTrapdoorIdeal_hpre {n mbar w η_R bound N : ℕ} (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (hbound : max 1 (n * w * η_R) ≤ bound)
    (htail : s * Real.sqrt (mbar + n * w : ℕ) ≤ (bound : ℝ))
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : (1 + ε) ^ (mbar + n * w) < 2)
    (hsη : Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s) :
    ∀ keys ∈ (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).support,
      ∀ u : Fin n → ZMod (2 ^ w),
        CloseTo
          (ProbComp.eval ((gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).samplePre keys.2 u))
          (gpvCondPre (gpvIntGaussian (mbar + n * w) s hs) keys.1 u)
          (gpvMPPreimageError n mbar w bound N ε) := by
  rintro ⟨A, ⟨Abar, R⟩⟩ hkeys u
  rcases Nat.eq_zero_or_pos (mbar + n * w) with hm0 | hmpos
  · refine (closeTo_one _ _).mono ?_
    have h1 : (1 : ℝ≥0) ≤ gpvMPPreimageError n mbar w bound N ε := by
      rw [gpvMPPreimageError, hm0, mp12GaussianTailBound]
      norm_num
      exact le_add_self.trans le_self_add
    exact_mod_cast h1
  have hε1 : ε < 1 := by
    by_contra h
    have h1 : 1 ≤ ε := not_lt.mp h
    have h2 : (1 + ε) ^ 1 ≤ (1 + ε) ^ (mbar + n * w) := pow_le_pow_right₀ (by linarith) hmpos
    linarith
  have hsup := (mem_support_gpvMPTrapdoorIdeal_trapGen_iff n mbar w η_R bound N hN s hs A
    ⟨Abar, R⟩).mp hkeys
  have hclose := gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian_of_smoothing n mbar w η_R bound
    N hN s hs hbound hkeys u ε hε0 hε1 hsη
  dsimp only at hclose
  rw [← gpvCondPre_gpvIntGaussian_eq_cosetGaussian A s hs
    (hsup.2 ▸ gpvCastVector_mpInvertSyndrome_vecMul Abar R (mul_one _) u)] at hclose
  have htail_le := mp12TruncationTail_gpvMPFullBasis_le_of_entry_bound Abar R (mul_one _) hsup.1
    s hs (gpvMPInvertSyndrome 1 R u) bound hε0 hε2 hsη htail
  refine hclose.mono ?_
  have hnn : mp12QuantBound (mbar + n * w) bound N +
      mp12TruncationTail (gpvMPFullBasis Abar R (mul_one _)) s hs
        (gpvMPInvertSyndrome 1 R u) bound +
      mp12SampleDBound (mbar + n * w) ε ≤ gpvMPPreimageError n mbar w bound N ε := by
    rw [gpvMPPreimageError, two_mul]
    calc _ ≤ mp12QuantBound (mbar + n * w) bound N +
          (mp12GaussianTailBound (mbar + n * w) ε + mp12SampleDBound (mbar + n * w) ε) +
          mp12SampleDBound (mbar + n * w) ε := by gcongr
      _ = _ := by ring
  exact_mod_cast hnn

end ConcreteTrapdoorObligations

/-! ### 2. `hsyn` for `gpvIntGaussian`, strict-PPT `sampleZ` composition, and advantage bounds -/

section SyndromeAndSecurity

private theorem uniform_vecMul_zero_le {n m w : ℕ} (d : Fin m → ZMod (2 ^ w)) :
    ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).map (d ᵥ* ·) 0).toReal ≤
      (Fintype.card (Fin n → ZMod (2 ^ w)) : ℝ)⁻¹ + if ∀ i, 2 ∣ (d i).val then 1 else 0 := by
  by_cases h2 : ∀ i, 2 ∣ (d i).val
  · simp only [eq_true h2, ↓reduceIte]
    exact (PMF.toReal_apply_le_one _ 0).trans (le_add_of_nonneg_left (by positivity))
  · simp only [eq_false h2, ↓reduceIte, add_zero]
    obtain ⟨i₀, hi₀⟩ := not_forall.mp h2
    obtain ⟨u, hu⟩ : IsUnit (d i₀) := ZMod.natCast_zmod_val (d i₀) ▸
      ZMod.coe_unitOfCoprime (d i₀).val
        (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hi₀).symm.pow_right w) ▸ Units.isUnit _
    let f : _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)) →+ (Fin n → ZMod (2 ^ w)) :=
      ⟨⟨(d ᵥ* ·), _root_.Matrix.vecMul_zero d⟩, fun A B => _root_.Matrix.vecMul_add A B d⟩
    rw [show (d ᵥ* ·) = f from rfl, PMF.uniformOfFintype_map_addHom f fun y =>
        ⟨fun i j => if i = i₀ then (u⁻¹ : (ZMod (2 ^ w))ˣ) * y j else 0, funext fun j => by
          simp [f, _root_.Matrix.vecMul, dotProduct, ← hu, ← mul_assoc]⟩,
      PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

private theorem two_dvd_zmod_sub_iff_cast {w : ℕ} (hw : 0 < w) (a b : ZMod (2 ^ w)) :
    2 ∣ (a - b).val ↔ ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) a =
      ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) b := by
  have hcast (x : ZMod (2 ^ w)) :
      (x.val : ZMod 2) = ZMod.castHom (dvd_pow_self 2 hw.ne') (ZMod 2) x := by
    conv_rhs => rw [← ZMod.natCast_zmod_val x, map_natCast]
  rw [← ZMod.natCast_eq_zero_iff, hcast, map_sub, sub_eq_zero]

private theorem collisionProbability_piFin_zmod2_le {m : ℕ} (s : ℝ) (hs : 0 < s) {ε_even : ℝ}
    (hε0 : 0 < ε_even) (hε1 : ε_even < 1)
    (hη : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s) :
    let μ₂ : PMF (ZMod 2) := (ZLattice.discreteGaussianInt s hs 0).map Int.cast
    PMF.collisionProbability (PMF.piFin fun _ : Fin m => μ₂) ≤
      ((1 / 2 : ℝ) * (1 + (ε_even / (1 - ε_even)) ^ 2)) ^ m := by
  intro μ₂
  have hclose := ForMathlib.ZLattice.closeTo_map_intCast_discreteGaussianInt_uniform 2 s hs 0
    ε_even hε0 hε1 (by simpa only [Nat.cast_ofNat] using hη)
  have hz2 : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : (μ₂ 0).toReal + (μ₂ 1).toReal = 1 := by
    simpa [hz2, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)] using PMF.sum_toReal μ₂
  have h0 := hclose.abs_toReal_sub_le (div_nonneg hε0.le (by linarith only [hε1])) {0}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton,
    PMF.uniformOfFintype_apply, ZMod.card, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Nat.cast_ofNat, inv_eq_one_div] at h0
  have hsq : ((μ₂ 0).toReal - 1 / 2) ^ 2 ≤ (ε_even / (2 * (1 - ε_even))) ^ 2 :=
    sq_abs ((μ₂ 0).toReal - 1 / 2) ▸ pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hstep : (μ₂ 0).toReal ^ 2 + (μ₂ 1).toReal ^ 2 ≤
      (1 / 2 : ℝ) * (1 + (ε_even / (1 - ε_even)) ^ 2) := by
    rw [show (μ₂ 0).toReal ^ 2 + (μ₂ 1).toReal ^ 2 = 1 / 2 + 2 * ((μ₂ 0).toReal - 1 / 2) ^ 2 by
      nlinarith only [hsum]]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hsq (by norm_num)) _).trans_eq
      (by field_simp [(sub_pos.mpr hε1).ne'])
  rw [PMF.collisionProbability_piFin, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    PMF.collisionProbability_eq_sum, hz2, Finset.sum_pair (by decide)]
  exact pow_le_pow_left₀ (by positivity) hstep m

/-- Explicit `L₂`-to-`L₁` syndrome-uniformity closeness bound `hsyn` for `gpvIntGaussian`. -/
@[expose] noncomputable def gpvMPSyndromeError (n mbar w : ℕ) (ε_even : ℝ) : ℝ≥0 :=
  Real.toNNReal ((1 / 2 : ℝ) *
    Real.sqrt ((1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ (mbar + n * w)))

/-- Leftover-hash syndrome uniformity `hsyn` for `gpvIntGaussian (mbar + n * w) s hs`
(holds for all `w : ℕ`, including `w = 0`). -/
theorem gpvIntGaussian_hsyn {n mbar w : ℕ}
    (s : ℝ) (hs : 0 < s) {ε_even : ℝ} (hε0 : 0 < ε_even) (hε1 : ε_even < 1)
    (hη : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s) :
    CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)))).bind
        fun A => (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)))).bind
        fun A => (gpvSyndromeDist (gpvIntGaussian (mbar + n * w) s hs) A).map (A, ·))
      (gpvMPSyndromeError n mbar w ε_even) := by
  classical
  let m := mbar + n * w
  let Mat := _root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w))
  let Syn := Fin n → ZMod (2 ^ w)
  let seed := PMF.uniformOfFintype Mat
  let P := (gpvIntGaussian m s hs).map (castVector w)
  rw [show (seed.bind fun A => (gpvSyndromeDist (gpvIntGaussian m s hs) A).map (A, ·)) =
      seededHash seed P (fun A x => x ᵥ* A) by
    simp only [seededHash, gpvSyndromeDist, gpvJointDist, P, PMF.map_comp, Function.comp_def,
      gpvSyndromeOf]]
  rcases Nat.eq_zero_or_pos w with rfl | hwpos
  · have : Subsingleton (ZMod (2 ^ 0)) := pow_zero 2 ▸ inferInstance
    rw [seededHash_eq_uniform_of_subsingleton]
    exact (CloseTo.refl _).mono bot_le
  let μ₂ : PMF (ZMod 2) := (ZLattice.discreteGaussianInt s hs 0).map Int.cast
  let cast₂ := ZMod.castHom (dvd_pow_self 2 hwpos.ne') (ZMod 2)
  have hmap2 : P.map (fun x i => cast₂ (x i)) = PMF.piFin fun _ : Fin m => μ₂ :=
    (PMF.map_comp _ _ _).trans <| (PMF.piFin_map (fun _ : Fin m => ZLattice.discreteGaussianInt s
      hs 0) (fun _ z => cast₂ (Int.cast z))).symm.trans <|
      congrArg PMF.piFin (funext fun _ => congrArg (PMF.map · _) (funext (map_intCast cast₂)))
  have havg_cp : ∑ A : Mat, (seed A).toReal * PMF.collisionProbability (P.map (· ᵥ* A)) ≤
      (Fintype.card Syn : ℝ)⁻¹ + PMF.collisionProbability (PMF.piFin fun _ : Fin m => μ₂) := by
    rw [sum_mul_collisionProbability_map seed P (fun A x => x ᵥ* A)]
    refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left ((le_of_eq <| (Finset.sum_congr rfl fun A _ => by
          simp [_root_.Matrix.sub_vecMul, eq_comm (a := (0 : Syn)), sub_eq_zero]).trans
        (PMF.map_apply_toReal seed ((x - y) ᵥ* ·) 0).symm).trans
        (uniform_vecMul_zero_le (x - y))) (by positivity)).trans_eq ?_
    simp_rw [mul_add, Finset.sum_add_distrib, ← hmap2, PMF.collisionProbability_map]
    congr 1
    · simp [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, PMF.sum_toReal P, Syn, ZMod.card]
    · simp [cast₂, funext_iff, two_dvd_zmod_sub_iff_cast hwpos]
  refine closeTo_of_dist_le (ε := gpvMPSyndromeError n mbar w ε_even) ?_
  rw [gpvMPSyndromeError, Real.coe_toNNReal _ (by positivity), dist_comm,
    ← mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2), ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  refine Real.le_sqrt_of_sq_le ?_
  have hc : (Fintype.card Syn : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
  calc 4 * dist _ _ ^ 2
      ≤ Fintype.card Syn * ((Fintype.card Syn : ℝ)⁻¹ +
          PMF.collisionProbability (PMF.piFin fun _ : Fin m => μ₂)) - 1 :=
        (four_mul_dist_seededHash_uniform_sq_le seed P (fun A x => x ᵥ* A)).trans (by gcongr)
    _ ≤ (2 ^ w : ℝ) ^ n * ((1 / 2 : ℝ) * (1 + (ε_even / (1 - ε_even)) ^ 2)) ^ m := by
        rw [mul_add, mul_inv_cancel₀ hc, add_sub_cancel_left]
        simpa [Syn, ZMod.card] using mul_le_mul_of_nonneg_left
          (collisionProbability_piFin_zmod2_le s hs hε0 hε1 hη) (by positivity)
    _ = (1 / 2 : ℝ) ^ mbar * (1 + (ε_even / (1 - ε_even)) ^ 2) ^ m := by
        have h1 : (2 ^ w : ℝ) ^ n * (1 / 2 : ℝ) ^ (n * w) = 1 := by
          simp [← pow_mul, mul_comm w n]
        rw [mul_pow, show m = mbar + n * w from rfl, pow_add (1 / 2 : ℝ),
          mul_comm ((1 / 2 : ℝ) ^ mbar), mul_assoc ((1 / 2 : ℝ) ^ (n * w)),
          ← mul_assoc ((2 ^ w : ℝ) ^ n), h1, one_mul]

/-- Concrete MP12 fixed-parameter security bound instantiating `gpvIBE_advantage_le_concreteError`
on `gpvMPTrapdoorIdeal`.

Scope and limitations (`#13801`, `#6861`, `#1213`, `#640`):
* `gpvMPTrapdoorIdeal` is `noncomputable` (rejection-truncated ideal `SampleD` quantized over a
  lookup table of size `N`), and `gpvIBELWEProb` on the right-hand side is noncomputable without an
  `IsPPT` distinguisher certificate (PPT reduction steps live in
  `exists_controlProfile_gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin` and
  `gpvMPTrapdoorIdeal_negligible_of_decisionLWE`).
* Object mismatch (open): `gpvIBEGame` answers `Extract(id)` queries through `gpvIBEHandler`,
  which memoizes keys in `kCache`, whereas `gpvMPTrapdoorIdeal_correct` certifies stateless
  `gpvIBE.keyGen`; unrestricted `gpvIBEStatelessGame` is broken by repeated `Extract` queries
  (`KeyGenReconciliation.lean`), and `CslibFrontierResults/` registration remains tracked in
  `#13801` item 3. -/
theorem gpvMPTrapdoorIdeal_advantage_le_concreteError {n mbar w η_R bound N η q₁ q₂ : ℕ}
    (hN : 0 < N) (s : ℝ) (hs : 0 < s) (hηR : 1 ≤ η_R)
    (hbound : max 1 (n * w * η_R) ≤ bound)
    (htail : s * Real.sqrt (mbar + n * w : ℕ) ≤ (bound : ℝ))
    {ε ε_even : ℝ} (hε0 : 0 < ε) (hε2 : (1 + ε) ^ (mbar + n * w) < 2)
    (hεe0 : 0 < ε_even) (hεe1 : ε_even < 1)
    (hsη : Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * (n : ℝ) * (w : ℝ) * (η_R : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ s)
    (hη2 : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal ε_even ≤ s)
    {ID : Type} [DecidableEq ID] (adv : GPVIBEAdversary n (mbar + n * w) w ID)
    (hq : adv.QueryBounded q₁ q₂) :
    Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η adv false)
        (gpvIBEGame (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs) η adv true) ≤
      gpvIBEConcreteError q₁ q₂ (lhlBound n mbar w) (gpvMPPreimageError n mbar w bound N ε)
        (gpvMPSyndromeError n mbar w ε_even)
        (gpvIBELWEProb η q₁ (gpvIntGaussian (mbar + n * w) s hs) adv) :=
  gpvIBE_advantage_le_concreteError _ (gpvIntGaussian (mbar + n * w) s hs) adv hq
    (gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform n mbar w η_R bound N hN s hs hηR)
    (fun keys hkeys u _ =>
      gpvMPTrapdoorIdeal_hpre hN s hs hbound htail hε0 hε2 hsη keys hkeys u)
    (gpvIntGaussian_hsyn s hs hεe0 hεe1 hη2)

/-- Strict-PPT 1-D discrete-Gaussian coordinatewise sampler `D_prog` realizing `gpvIntGaussian`. -/
@[expose] noncomputable def gpvSampleZVec (m : ℕ) (inp : SampleZInput) : ProbComp (List ℤ) :=
  OracleComp.replicate m (sampleZ inp)

/-- Coordinatewise `CloseTo` error of `sampleZ inp` against `discreteGaussianInt`. -/
@[expose] noncomputable def gpvSampleZCoordError (inp : SampleZInput) (ε : ℝ) : ℝ≥0 :=
  Real.toNNReal ((1 - 1 / (16 * (2 * (inp.tail : ℝ) + 6))) ^ inp.maxTrials +
    (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec +
    (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)))

/-- Uniform strict-PPT certificate for `gpvSampleZVec`. -/
theorem isPPTOn_gpvSampleZVec {m : ℕ → ℕ} {inp : ℕ → SampleZInput}
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc) :
    IsPPTOn encUnary (encList encIntBin) (fun κ => gpvSampleZVec (m κ) (inp κ)) :=
  (isPPTOn_sampleZ.preprocess hinp).replicate hm

/-- Vector `CloseTo` guarantee pairing `gpvIntGaussian` with `gpvSampleZVec`. -/
theorem gpvIntGaussian_closeTo_gpvSampleZVec (m : ℕ) (inp : SampleZInput) (hcenter : inp.center = 0)
    (hsSq : 0 < inp.sSq) (hs1 : 1 ≤ Real.sqrt (inp.sSq : ℝ)) (ht : 1 ≤ inp.tail) {ε : ℝ}
    (hε : 0 < ε) (hε_le : ε ≤ 1 / 2)
    (hη : ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤ Real.sqrt (inp.sSq : ℝ))
    (hprec : 8 * (2 * inp.tail + 6) ≤ 2 ^ inp.prec) :
    CloseTo
      (gpvIntGaussian m (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq)))
      ((ProbComp.eval (gpvSampleZVec m inp)).map (gpvVecOfList m))
      ((m : ℝ≥0) * gpvSampleZCoordError inp ε) := by
  have hcoord := (closeTo_eval_sampleZ_discreteGaussian_of_smoothingParameter_le inp hsSq hs1 ht
    hε hε_le hη hprec).symm
  rw [hcenter, Rat.cast_zero] at hcoord
  have hvec : (ProbComp.eval (gpvSampleZVec m inp)).map (gpvVecOfList m) =
      PMF.piFin fun _ : Fin m => ProbComp.eval (sampleZ inp) := by
    rw [gpvSampleZVec, ProbComp.eval_replicate_iid, ← PMF.piFin_const, PMF.map_comp]
    exact (congrArg (PMF.map · _) (show gpvVecOfList m ∘ List.ofFn = id from funext fun f =>
      funext fun i => by simp [gpvVecOfList, List.getD_eq_getElem?_getD])).trans (PMF.map_id _)
  have hcoord_nn : 0 ≤ (1 - 1 / (16 * (2 * (inp.tail : ℝ) + 6))) ^ inp.maxTrials +
      (8 * (inp.tail : ℝ) + 24) / (2 : ℝ) ^ inp.prec +
      (1 + ε) / (1 - ε) * (2 * Real.exp (-Real.pi * (inp.tail : ℝ) ^ 2)) :=
    add_nonneg (add_nonneg (pow_nonneg (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by linarith only [Nat.cast_nonneg (α := ℝ) inp.tail]))) _) (by positivity))
      (mul_nonneg (div_nonneg (by linarith only [hε]) (by linarith only [hε_le])) (by positivity))
  rw [hvec, gpvIntGaussian, gpvSampleZCoordError, ENNReal.coe_natCast]
  refine (CloseTo.piFin fun _ => hcoord).mono (le_of_eq ?_)
  rw [ENNReal.ofReal_eq_coe_nnreal hcoord_nn, Real.toNNReal_of_nonneg hcoord_nn]

/-- Per-adversary existential finite-control intermediate step after
[GentryPeikertVaikuntanathan2008] / [MicciancioPeikert2012] on `gpvMPTrapdoorIdeal` and strict-PPT
`gpvSampleZVec`: NOT a concrete finite-budget bound and NOT the cited PPT IND-ID-CPA security
theorem (`#13801`, `#5285`, `#6861`, `#1213`, `#640`).

Scope and limitations:
* Post-adversary existential `B`: `B : ControlProfile` is hoisted before `∀ εLWE, hLWE →` (so `B`
  cannot depend on `εLWE`) and explicitly certified to satisfy `LWE.WithinLWEControl` for
  `gpvWordLWEDistinguisher`, but `B` is still chosen existentially after `adv` and `inp` without an
  explicit overhead map from an adversary control profile (`#5285`).
* Only the reduction's simulator preimage sampler `gpvSampleZVec` and the constructed LWE
  distinguisher carry `IsPPTOn` / `IsPPT` certificates; `gpvMPTrapdoorIdeal` itself remains
  `noncomputable` (rejection-truncated ideal `SampleD` quantized by a table of size `N`).
* Object mismatch (open): `gpvIBEGame` serves `Extract(id)` queries through `gpvIBEHandler` (which
  memoizes keys in `kCache`), whereas `gpvMPTrapdoorIdeal_correct` certifies stateless
  `gpvIBE.keyGen`; unrestricted `gpvIBEStatelessGame` is broken by repeated `Extract` queries
  (`KeyGenReconciliation.lean`), and `CslibFrontierResults/` registration remains tracked in
  `#13801` item 3. -/
theorem exists_controlProfile_gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin
    {n mbar w η η_R bound N q₁ q₂ : ℕ → ℕ}
    (hN : ∀ κ, 0 < N κ) {inp : ℕ → SampleZInput} (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc)
    (hηR : ∀ κ, 1 ≤ η_R κ) (hbound : ∀ κ, max 1 (n κ * w κ * η_R κ) ≤ bound κ)
    (htail : ∀ κ, Real.sqrt ((inp κ).sSq : ℝ) * Real.sqrt (mbar κ + n κ * w κ : ℕ) ≤
      (bound κ : ℝ))
    (hcenter : ∀ κ, (inp κ).center = 0) (hsSq : ∀ κ, 0 < (inp κ).sSq)
    (ht : ∀ κ, 1 ≤ (inp κ).tail)
    (hprec : ∀ κ, 8 * (2 * (inp κ).tail + 6) ≤ 2 ^ (inp κ).prec) {ε ε_even ε_z : ℕ → ℝ}
    (hε0 : ∀ κ, 0 < ε κ) (hε2 : ∀ κ, (1 + ε κ) ^ (mbar κ + n κ * w κ) < 2)
    (hεe0 : ∀ κ, 0 < ε_even κ) (hεe1 : ∀ κ, ε_even κ < 1)
    (hεz0 : ∀ κ, 0 < ε_z κ) (hεz_le : ∀ κ, ε_z κ ≤ 1 / 2)
    (hsη : ∀ κ, Real.sqrt 5 *
      Real.sqrt (1 + (mbar κ : ℝ) * (n κ : ℝ) * (w κ : ℝ) * (η_R κ : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal (ε κ) ≤ Real.sqrt ((inp κ).sSq : ℝ))
    (hη2 : ∀ κ, 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal (ε_even κ) ≤
      Real.sqrt ((inp κ).sSq : ℝ))
    (hηz : ∀ κ, ZLattice.smoothingParameter ZLattice.intLatticeReal (ε_z κ) ≤
      Real.sqrt ((inp κ).sSq : ℝ))
    (adv : GPVWordAdversaryFamily) (hadv : adv.IsPPT)
    (hqb : ∀ κ, (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
      (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
      (adv.atParam κ)).QueryBounded (q₁ κ) (q₂ κ)) :
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ κ, LWE.WithinLWEControl n (fun κ => mbar κ + n κ * w κ + 1) w κ B
        (gpvWordLWEDistinguisher n (fun κ => mbar κ + n κ * w κ) w
          (fun κ => gpvSampleZVec (mbar κ + n κ * w κ) (inp κ)) q₁ adv)) ∧
      ∀ {εLWE : ℕ → ControlTime.ControlProfile → NNReal},
        Game.IndistinguishableWithin (fun DLWE κ => LWE.realGame
            (PMF.uniformOfFintype (Fin (n κ) → ZMod (2 ^ w κ)))
            (PMF.pi fun _ => LWE.noiseLaw (w κ) (η κ)) (DLWE κ))
          (fun DLWE κ => LWE.randomGame (DLWE κ))
          (LWE.WithinLWEControl n (fun κ => mbar κ + n κ * w κ + 1) w) εLWE →
        ∀ κ,
          Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ)
                (N κ) (hN κ) (Real.sqrt ((inp κ).sSq : ℝ))
                (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
              (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
                (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
                (adv.atParam κ)) false)
            (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ) (N κ) (hN κ)
                (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
              (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
                (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
                (adv.atParam κ)) true) ≤
            2 * lhlBound (n κ) (mbar κ) (w κ) + 2 * ↑(q₁ κ + q₂ κ) * gpvMPPreimageError (n κ)
              (mbar κ) (w κ) (bound κ) (N κ) (ε κ) +
              2 * ↑(2 * q₁ κ + q₂ κ + 2) * gpvMPSyndromeError (n κ) (mbar κ) (w κ) (ε_even κ) +
              4 * ↑(q₁ κ + 1) * ↑(q₁ κ + q₂ κ) *
                (↑(mbar κ + n κ * w κ) * gpvSampleZCoordError (inp κ) (ε_z κ)) +
              4 * ↑(q₁ κ + 2) * εLWE κ B :=
  exists_controlProfile_gpvIBE_advantage_le_of_lweControlWithin _ _ _ adv hn (by fun_prop) hw hq₁
    (isPPTOn_gpvSampleZVec (by fun_prop) hinp) hadv hqb
    (fun κ => gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform (n κ) (mbar κ) (w κ) (η_R κ)
      (bound κ) (N κ) (hN κ) _ _ (hηR κ))
    (fun κ keys hkeys u _ => gpvMPTrapdoorIdeal_hpre (hN κ) _ _ (hbound κ) (htail κ) (hε0 κ)
      (hε2 κ) (hsη κ) keys hkeys u)
    (fun κ => gpvIntGaussian_hsyn _ _ (hεe0 κ) (hεe1 κ) (hη2 κ))
    (fun κ => gpvIntGaussian_closeTo_gpvSampleZVec (mbar κ + n κ * w κ) (inp κ)
      (hcenter κ) (hsSq κ)
      (by
        have hhalf := ForMathlib.ZLattice.half_le_smoothingParameter_intLatticeReal
          (hεe0 κ) (hεe1 κ).le
        linarith only [hhalf, hη2 κ])
      (ht κ) (hεz0 κ) (hεz_le κ) (hηz κ) (hprec κ))

private theorem smoothingParameter_intLatticeReal_sixteenth_le_three_halves :
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 3 / 2 := by
  have hexp5 : (34 : ℝ) < Real.exp (27 * Real.pi / 16) := by
    have h5 : (34 : ℝ) < (Real.exp 1) ^ 5 := lt_trans (by norm_num : (34 : ℝ) < (2.7 : ℝ) ^ 5)
      (pow_lt_pow_left₀ (by linarith only [Real.exp_one_gt_d9]) (by norm_num) (by norm_num))
    rw [← Real.exp_natCast_mul] at h5
    norm_num at h5
    exact h5.trans (Real.exp_lt_exp.mpr (by linarith only [Real.pi_gt_three]))
  have hneg : Real.exp (-3 * Real.pi * (3 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4) < 1 / 34 := by
    rw [show (-3 * Real.pi * (3 / 2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4 : ℝ) = -(27 * Real.pi / 16) by ring,
      Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp5
  refine ZLattice.smoothingParameter_le_of_dual_mass_le ZLattice.intLatticeReal (by norm_num)
    (ZLattice.gaussianMass_dual_sub_one_le_of_gap ZLattice.intLatticeReal (3 / 2) (by norm_num) 1
      one_pos (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
      (1 / 16 : ℝ) (by norm_num) ?_)
  rw [Module.finrank_self, pow_one]
  linarith only [hneg]

private theorem one_sub_div_pow_le {ε : ℝ} (hε0 : 0 ≤ ε) (m : ℕ) :
    1 - ((1 - ε) / (1 + ε)) ^ m ≤ 2 * (m : ℝ) * ε := by
  have hden : 0 < 1 + ε := by linarith only [hε0]
  have hbern := one_add_mul_le_pow
    (show (-2 : ℝ) ≤ -(2 * ε / (1 + ε)) from
      neg_le_neg ((div_le_iff₀ hden).mpr (by linarith only [hε0]))) m
  rw [show 1 + -(2 * ε / (1 + ε)) = (1 - ε) / (1 + ε) by field_simp [hden.ne']; ring,
    mul_neg] at hbern
  have hm : (m : ℝ) * (2 * ε / (1 + ε)) ≤ 2 * (m : ℝ) * ε :=
    (mul_le_mul_of_nonneg_left (div_le_self (by linarith only [hε0]) (by linarith only [hε0]))
      (Nat.cast_nonneg m)).trans_eq (by ring)
  linarith only [hbern, hm]

private theorem div_le_half_pow {a b : ℝ} {κ : ℕ} (hb : 0 < b) (h : (2 : ℝ) ^ κ * a ≤ b) :
    a / b ≤ (1 / 2 : ℝ) ^ κ :=
  (div_le_iff₀ hb).mpr <|
    (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ (1 / 2) ^ κ)).trans_eq'
    (by rw [← mul_assoc, ← mul_pow]; norm_num)

private theorem one_sub_halfPow_pos (κ : ℕ) : 0 < 1 - (1 / 2 : ℝ) ^ (κ + 1) :=
  sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero κ))

private theorem add_div_sub_halfPow_le_three (κ : ℕ) :
    (1 + (1 / 2 : ℝ) ^ (κ + 1)) / (1 - (1 / 2 : ℝ) ^ (κ + 1)) ≤ 3 := by
  have hp : (1 / 2 : ℝ) ^ (κ + 1) ≤ 1 / 2 :=
    pow_le_of_le_one (by norm_num) (by norm_num) (Nat.succ_ne_zero κ)
  exact (div_le_iff₀ (one_sub_halfPow_pos κ)).mpr (by linarith only [hp])

private theorem eventually_one_add_halfPow_pow_le_three_halves {m : ℕ → ℕ}
    (hm_poly : PolynomiallyBounded m) :
    ∀ᶠ κ in atTop, (1 + (1 / 2 : ℝ) ^ (κ + 1)) ^ m κ ≤ 3 / 2 := by
  have hneg : Negligible fun κ => (m κ : ℝ≥0) * (1 / 2 : ℝ≥0) ^ (κ + 1) := by negligible
  have hsmall : ∀ᶠ κ in atTop, ((m κ : ℝ) * (1 / 2 : ℝ) ^ (κ + 1)) ≤ 1 / 4 := by
    filter_upwards [(hneg 0).eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0) < 1 / 4))] with κ hκ
    have hκr : (m κ : ℝ) * (1 / 2 : ℝ) ^ (κ + 1) < 1 / 4 := by
      simpa only [pow_zero, one_mul, ← NNReal.coe_lt_coe, NNReal.coe_mul, NNReal.coe_natCast,
        NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using hκ
    linarith only [hκr]
  have hexp4 : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
    have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
      rw [← Real.exp_natCast_mul]
      norm_num
      linarith only [Real.exp_one_lt_d9]
    by_contra h
    exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 4)) hpow
  filter_upwards [hsmall] with κ hκ
  exact (Real.one_add_pow_le_exp (by positivity) (m κ)).trans
    ((Real.exp_le_exp.mpr hκ).trans hexp4)

/-- Asymptotic negligibility of `gpvMPPreimageError` at smoothing error `(1 / 2) ^ (κ + 1)`. -/
theorem negligible_gpvMPPreimageError {n mbar w bound N : ℕ → ℕ}
    (hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ)
    (hm_ge : ∀ᶠ κ in atTop, κ ≤ mbar κ + n κ * w κ)
    (hquant : ∀ᶠ κ in atTop, 2 ^ κ * (2 * bound κ + 1) ^ (mbar κ + n κ * w κ) ≤ N κ) :
    Negligible fun κ => gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ)
      ((1 / 2 : ℝ) ^ (κ + 1)) := by
  have hbound : ∀ᶠ κ in atTop,
      (gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ) ((1 / 2 : ℝ) ^ (κ + 1)) : ℝ) ≤
      (1 / 2 : ℝ) ^ κ + 3 * (1 / 4 : ℝ) ^ κ +
        2 * (↑(mbar κ + n κ * w κ) : ℝ) * (1 / 2 : ℝ) ^ κ := by
    filter_upwards [hquant, hm_ge, eventually_one_add_halfPow_pow_le_three_halves hm_poly] with
      κ hqκ hmκ h32
    have hNκ : 0 < N κ := lt_of_lt_of_le (by positivity) hqκ
    have ht1 : (mp12QuantBound (mbar κ + n κ * w κ) (bound κ) (N κ) : ℝ) ≤ (1 / 2 : ℝ) ^ κ := by
      rw [mp12QuantBound, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast]
      exact div_le_half_pow (Nat.cast_pos.mpr hNκ) (by exact_mod_cast hqκ)
    have ht2 : (mp12GaussianTailBound (mbar κ + n κ * w κ) ((1 / 2 : ℝ) ^ (κ + 1)) : ℝ) ≤
        3 * (1 / 4 : ℝ) ^ κ := by
      rw [coe_mp12GaussianTailBound (by positivity) (by linarith only [h32])]
      have hfrac : (1 + (1 / 2 : ℝ) ^ (κ + 1)) ^ (mbar κ + n κ * w κ) /
          (2 - (1 + (1 / 2 : ℝ) ^ (κ + 1)) ^ (mbar κ + n κ * w κ)) ≤ 3 :=
        (div_le_iff₀ (by linarith only [h32])).mpr (by linarith only [h32])
      exact mul_le_mul hfrac (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmκ)
        (by positivity) (by norm_num)
    have ht3 : (2 * mp12SampleDBound (mbar κ + n κ * w κ) ((1 / 2 : ℝ) ^ (κ + 1)) : ℝ) ≤
        2 * (↑(mbar κ + n κ * w κ) : ℝ) * (1 / 2 : ℝ) ^ κ := by
      rw [coe_mp12SampleDBound (by positivity)
        (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero κ))]
      exact (mul_le_mul_of_nonneg_left (one_sub_div_pow_le (by positivity) _)
        (by norm_num)).trans_eq (by rw [pow_succ']; ring)
    rw [gpvMPPreimageError, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat]
    linarith only [ht1, ht2, ht3]
  negligible eventually hbound

/-- Asymptotic negligibility of `gpvMPSyndromeError` at constant `ε_even = 1 / 16`. -/
theorem negligible_gpvMPSyndromeError {n mbar w : ℕ → ℕ}
    (hsyn_margin : ∀ᶠ κ in atTop, n κ * w κ ≤ mbar κ ∧ κ ≤ mbar κ) :
    Negligible fun κ => gpvMPSyndromeError (n κ) (mbar κ) (w κ) (1 / 16) := by
  have hbound : ∀ᶠ κ in atTop,
      (gpvMPSyndromeError (n κ) (mbar κ) (w κ) (1 / 16) : ℝ) ≤ (3 / 4 : ℝ) ^ κ := by
    filter_upwards [hsyn_margin] with κ ⟨hm1, hm2⟩
    rw [gpvMPSyndromeError, Real.coe_toNNReal _ (by positivity)]
    have hm := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2)
      (by omega : mbar κ + n κ * w κ ≤ 2 * mbar κ)) (by positivity : 0 ≤ (1 / 2 : ℝ) ^ mbar κ)
    rw [pow_mul, ← mul_pow] at hm
    have hpow2 : ((1 / 2 : ℝ) * (1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2) ^ 2) ^ mbar κ ≤
        ((3 / 4 : ℝ) ^ κ) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (by norm_num : (1 / 2 : ℝ) *
        (1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2) ^ 2 ≤ (3 / 4) ^ 2) _).trans
      (by
        rw [← pow_mul, mul_comm 2, pow_mul]
        exact pow_le_pow_left₀ (by positivity)
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm2) 2)
    have hsq := Real.sqrt_le_iff.mpr ⟨by positivity, hm.trans hpow2⟩
    linarith only [hsq, pow_pos (by norm_num : (0 : ℝ) < 3 / 4) κ]
  negligible eventually hbound

/-- Asymptotic negligibility of `(m κ : ℝ≥0) * gpvSampleZCoordError`. -/
theorem negligible_gpvSampleZCoordError {m : ℕ → ℕ} {inp : ℕ → SampleZInput}
    (hm_poly : PolynomiallyBounded m)
    (hz_tail : ∀ᶠ κ in atTop, κ + 1 ≤ (inp κ).tail)
    (hz_prec : ∀ᶠ κ in atTop, 2 ^ κ * (8 * (inp κ).tail + 24) ≤ 2 ^ (inp κ).prec)
    (hz_trials : ∀ᶠ κ in atTop, 16 * (2 * (inp κ).tail + 6) * κ ≤ (inp κ).maxTrials) :
    Negligible fun κ =>
      (m κ : ℝ≥0) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1)) := by
  have hbound : ∀ᶠ κ in atTop,
      ((m κ : ℝ≥0) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1)) : ℝ) ≤
      (m κ : ℝ) * ((1 / 2 : ℝ) ^ κ + (1 / 2 : ℝ) ^ κ + (1 / 2 : ℝ) ^ κ) := by
    filter_upwards [hz_tail, hz_prec, hz_trials] with κ hkt hkp hkM
    let den : ℝ := 16 * (2 * ((inp κ).tail : ℝ) + 6)
    have h16 : (16 : ℝ) ≤ den := by
      dsimp only [den]
      exact_mod_cast Nat.le_mul_of_pos_right 16 (Nat.succ_pos (2 * (inp κ).tail + 5))
    have hpos12 := one_sub_halfPow_pos κ
    have h1den : 1 / den ≤ 1 := by
      linarith only [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 16) h16]
    have ht1 : (1 - 1 / den) ^ (inp κ).maxTrials ≤ (1 / 2 : ℝ) ^ κ :=
      (Real.one_sub_pow_le_exp h1den (by
        rw [mul_one_div, le_div_iff₀ (by positivity)]
        dsimp only [den]; rw [mul_comm]; exact_mod_cast hkM)).trans (Real.exp_le_half_pow κ le_rfl)
    have ht2 : (8 * ((inp κ).tail : ℝ) + 24) / (2 : ℝ) ^ (inp κ).prec ≤ (1 / 2 : ℝ) ^ κ :=
      div_le_half_pow (by positivity) (by exact_mod_cast hkp)
    have ht3 : (1 + (1 / 2 : ℝ) ^ (κ + 1)) / (1 - (1 / 2 : ℝ) ^ (κ + 1)) *
        (2 * Real.exp (-Real.pi * ((inp κ).tail : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ κ := by
      have hk1 : (κ : ℝ) + 1 ≤ (inp κ).tail := by exact_mod_cast hkt
      have hexp : Real.exp (-Real.pi * ((inp κ).tail : ℝ) ^ 2) ≤ (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ κ :=
        (Real.exp_le_half_pow (κ + 3) (by cast_nlinarith [hk1, Real.pi_gt_three])).trans_eq (by
          rw [pow_add]
          norm_num
          ring)
      exact (mul_le_mul (add_div_sub_halfPow_le_three κ) (mul_le_mul_of_nonneg_left hexp
        (by norm_num : (0 : ℝ) ≤ 2)) (by positivity) (by norm_num)).trans
        (by linarith only [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) κ])
    rw [NNReal.coe_natCast, gpvSampleZCoordError, Real.coe_toNNReal _ (by
      have hsub : 0 ≤ 1 - 1 / den := sub_nonneg.mpr h1den
      dsimp only [den] at hsub
      positivity)]
    dsimp only [den] at ht1
    exact mul_le_mul_of_nonneg_left (by linarith only [ht1, ht2, ht3]) (Nat.cast_nonneg _)
  negligible eventually hbound

private theorem closeTo_ite_one {α : Type*} {P : Prop} [Decidable P] {μ ν : PMF α} {ε : ℝ≥0}
    (h : P → CloseTo μ ν ε) :
    CloseTo μ ν (↑(if P then ε else (1 : ℝ≥0)) : ℝ≥0∞) := by
  by_cases hP : P
  · simpa only [hP, ↓reduceIte] using h hP
  · simpa only [hP, ↓reduceIte, ENNReal.coe_one] using closeTo_one μ ν

private theorem negligible_ite_one {P : ℕ → Prop} [DecidablePred P] {f : ℕ → ℝ≥0}
    (hf : Negligible f) (hP : ∀ᶠ κ in atTop, P κ) :
    Negligible fun κ => if P κ then f κ else 1 :=
  negligible_of_eventually_le hf (hP.mono fun _ h => (ite_eq_left h).le)

private theorem bound_tail_of_width_tail {n mbar w η_R bound κ : ℕ} {sSq : ℝ}
    (hsSq : 0 ≤ sSq) (hm1 : 1 ≤ mbar + n * w) (hnw : n * w ≤ mbar)
    (hw : Real.sqrt 5 * Real.sqrt (1 + (mbar : ℝ) * n * w * η_R ^ 2) * Real.sqrt ((κ : ℝ) + 3) ≤
      Real.sqrt sSq)
    (htp : ((mbar + n * w : ℕ) : ℝ) * sSq ≤ (bound : ℝ) ^ 2) :
    max 1 (n * w * η_R) ≤ bound ∧ Real.sqrt sSq * Real.sqrt (mbar + n * w : ℕ) ≤ bound := by
  have hw_sq := pow_le_pow_left₀ (by positivity) hw 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt hsSq] at hw_sq
  have hmax_sq : ((max 1 (n * w * η_R) : ℕ) : ℝ) ^ 2 ≤ 1 + (mbar : ℝ) * n * w * η_R ^ 2 := by
    rcases max_cases 1 (n * w * η_R) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    · simpa using le_add_of_nonneg_right (a := (1 : ℝ))
        (by positivity : 0 ≤ (mbar : ℝ) * n * w * η_R ^ 2)
    · exact_mod_cast show (n * w * η_R) ^ 2 ≤ 1 + mbar * n * w * η_R ^ 2 by
        calc (n * w * η_R) ^ 2 = (n * w) * n * w * η_R ^ 2 := by ring
          _ ≤ mbar * n * w * η_R ^ 2 := by gcongr
          _ ≤ 1 + mbar * n * w * η_R ^ 2 := Nat.le_add_left _ 1
  have hs1 : 1 + (mbar : ℝ) * n * w * η_R ^ 2 ≤ (bound : ℝ) ^ 2 :=
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hm1)).trans
      ((mul_le_mul_of_nonneg_left
        ((le_mul_of_one_le_left (by positivity) (by norm_num : (1 : ℝ) ≤ 5)).trans
          ((le_mul_of_one_le_right (by positivity)
            (by linarith only [Nat.cast_nonneg (α := ℝ) κ] : (1 : ℝ) ≤ κ + 3)).trans hw_sq))
        (by positivity)).trans htp)
  refine ⟨Nat.cast_le.mp (abs_le_of_sq_le_sq' (hmax_sq.trans hs1) (Nat.cast_nonneg _)).2, ?_⟩
  rw [← Real.sqrt_mul hsSq, mul_comm]
  exact (Real.sqrt_le_sqrt htp).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))

/-- Asymptotic IND-ID-CPA security step for `gpvMPTrapdoorIdeal` and strict-PPT `gpvSampleZVec`
under `DecisionLWE`.

Scope and limitations (`#13801`, `#6861`, `#1213`, `#640`):
* Only the reduction's simulator preimage sampler `gpvSampleZVec` and the constructed LWE
  distinguisher carry `IsPPTOn` / `IsPPT` certificates; `gpvMPTrapdoorIdeal` itself remains
  `noncomputable` (rejection-truncated ideal `SampleD` quantized by a table of size `N`) and
  `hquant` requires exponential quantization precision `N κ ≥ 2 ^ κ * (2 * bound κ + 1) ^ m`.
* Object mismatch (open): `gpvIBEGame` answers `Extract(id)` queries through `gpvIBEHandler`
  (which memoizes keys in `kCache`), whereas `gpvMPTrapdoorIdeal_correct` certifies stateless
  `gpvIBE.keyGen`; unrestricted `gpvIBEStatelessGame` is broken by repeated `Extract` queries
  (`KeyGenReconciliation.lean`), and `CslibFrontierResults/` registration remains tracked in
  `#13801` item 3.
* Power-of-two centered-binomial `DecisionLWE` (`hLWE`) is assumed here (not proved); valid
  instantiations require a polynomial-modulus schedule `w κ = O(log κ)` rather than linear `w κ`. -/
theorem gpvMPTrapdoorIdeal_negligible_of_decisionLWE {n mbar w η η_R bound N : ℕ → ℕ}
    (hN : ∀ κ, 0 < N κ) {inp : ℕ → SampleZInput} (hn : ComputableInPolyTime n encUnary encUnary)
    (hmbar : ComputableInPolyTime mbar encUnary encUnary)
    (hw : ComputableInPolyTime w encUnary encUnary)
    (hinp : ComputableInPolyTime inp encUnary SampleZInput.enc)
    (hηR : ∀ κ, 1 ≤ η_R κ)
    (hcenter : ∀ κ, (inp κ).center = 0) (hsSq : ∀ κ, 0 < (inp κ).sSq)
    (hwidth_pre : ∀ κ, Real.sqrt 5 *
      Real.sqrt (1 + (mbar κ : ℝ) * (n κ : ℝ) * (w κ : ℝ) * (η_R κ : ℝ) ^ 2) *
      Real.sqrt ((κ : ℝ) + 3) ≤ Real.sqrt ((inp κ).sSq : ℝ))
    (hlhl_margin : ∀ᶠ κ in atTop, w κ * n κ + 2 * κ ≤ mbar κ)
    (hquant : ∀ᶠ κ in atTop, 2 ^ κ * (2 * bound κ + 1) ^ (mbar κ + n κ * w κ) ≤ N κ)
    (htail_pre : ∀ᶠ κ in atTop,
      ((mbar κ + n κ * w κ : ℕ) : ℝ) * (inp κ).sSq ≤ (bound κ : ℝ) ^ 2)
    (hz_tail : ∀ᶠ κ in atTop, κ + 1 ≤ (inp κ).tail)
    (hz_prec : ∀ᶠ κ in atTop, 2 ^ κ * (8 * (inp κ).tail + 24) ≤ 2 ^ (inp κ).prec)
    (hz_trials : ∀ᶠ κ in atTop, 16 * (2 * (inp κ).tail + 6) * κ ≤ (inp κ).maxTrials)
    (hLWE : DecisionLWE n (fun κ => mbar κ + n κ * w κ + 1) w (fun κ => LWE.noiseLaw (w κ) (η κ))) :
    ∀ adv : GPVWordAdversaryFamily, adv.IsPPT → Negligible fun κ =>
      Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ)
            (N κ) (hN κ) (Real.sqrt ((inp κ).sSq : ℝ))
            (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
          (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
            (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
            (adv.atParam κ)) false)
        (gpvIBEGame (gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ) (N κ) (hN κ)
            (Real.sqrt ((inp κ).sSq : ℝ)) (Real.sqrt_pos.mpr (by exact_mod_cast hsSq κ))) (η κ)
          (GPVWordAdversary.toTyped (n κ) (mbar κ + n κ * w κ) (w κ)
            (gpvEncodePre (mbar κ + n κ * w κ)) (gpvEncodeSyndrome (n κ) (w κ))
            (adv.atParam κ)) true) := by
  classical
  have hm : ComputableInPolyTime (fun κ => mbar κ + n κ * w κ) encUnary encUnary := by fun_prop
  have hm_poly : PolynomiallyBounded fun κ => mbar κ + n κ * w κ := hm.polynomiallyBounded
  let s κ := Real.sqrt ((inp κ).sSq : ℝ)
  have hfac (κ : ℕ) : Real.sqrt 5 ≤ Real.sqrt 5 *
      Real.sqrt (1 + (mbar κ : ℝ) * n κ * w κ * η_R κ ^ 2) := le_mul_of_one_le_right
    (Real.sqrt_nonneg _) (Real.one_le_sqrt.mpr (le_add_of_nonneg_right (by positivity)))
  have h3_le (κ : ℕ) : (3 : ℝ) ≤ s κ := ((Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)).symm.trans_le
    ((Real.sqrt_le_sqrt (by linarith only [Nat.cast_nonneg (α := ℝ) κ] :
      (3 : ℝ) ^ 2 ≤ 5 * ((κ : ℝ) + 3))).trans_eq (Real.sqrt_mul (by norm_num) _))).trans
    ((mul_le_mul_of_nonneg_right (hfac κ) (by positivity)).trans (hwidth_pre κ))
  have hηk (κ : ℕ) : ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ (κ + 1)) ≤
      Real.sqrt ((κ : ℝ) + 3) := (ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le
    (κ + 1)).trans_eq (congrArg Real.sqrt (by linarith only [Nat.cast_add_one (R := ℝ) κ]))
  have hsyn_margin : ∀ᶠ κ in atTop, n κ * w κ ≤ mbar κ ∧ κ ≤ mbar κ := hlhl_margin.mono fun κ h =>
    ⟨(Nat.mul_comm (n κ) (w κ)).symm ▸ le_trans (Nat.le_add_right _ _) h, by omega⟩
  let Ppre κ := max 1 (n κ * w κ * η_R κ) ≤ bound κ ∧
    (1 + (1 / 2 : ℝ) ^ (κ + 1)) ^ (mbar κ + n κ * w κ) < 2 ∧
    s κ * Real.sqrt (mbar κ + n κ * w κ : ℕ) ≤ (bound κ : ℝ)
  let ε_pre κ : ℝ≥0 := if Ppre κ then
    gpvMPPreimageError (n κ) (mbar κ) (w κ) (bound κ) (N κ) ((1 / 2 : ℝ) ^ (κ + 1)) else 1
  have hPpre : ∀ᶠ κ in atTop, Ppre κ := by
    filter_upwards [eventually_ge_atTop 1, hsyn_margin, htail_pre,
      eventually_one_add_halfPow_pow_le_three_halves hm_poly] with κ hk1 hnw htp h32
    have hbt := bound_tail_of_width_tail (Rat.cast_nonneg.mpr (hsSq κ).le) (by omega) hnw.1
      (hwidth_pre κ) htp
    exact ⟨hbt.1, by linarith only [h32], hbt.2⟩
  let Pz κ := 1 ≤ (inp κ).tail ∧ 8 * (2 * (inp κ).tail + 6) ≤ 2 ^ (inp κ).prec
  let δ_D κ : ℝ≥0 := if Pz κ then
    ↑(mbar κ + n κ * w κ) * gpvSampleZCoordError (inp κ) ((1 / 2 : ℝ) ^ (κ + 1)) else 1
  have hPz : ∀ᶠ κ in atTop, Pz κ := ((eventually_ge_atTop 1).and (hz_tail.and hz_prec)).mono
    fun κ ⟨hk1, hkt, hkp⟩ => ⟨by omega, le_trans (by omega)
      ((Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) 2)).trans hkp)⟩
  exact gpvIBE_negligible_of_decisionLWE
    (fun κ => gpvMPTrapdoorIdeal (n κ) (mbar κ) (w κ) (η_R κ) (bound κ) (N κ) (hN κ) (s κ) _)
    (fun κ => gpvIntGaussian (mbar κ + n κ * w κ) (s κ) _)
    (fun κ => gpvSampleZVec (mbar κ + n κ * w κ) (inp κ)) hn hm hw (isPPTOn_gpvSampleZVec hm hinp)
    (ε_keyGen := fun κ => lhlBound (n κ) (mbar κ) (w κ)) (ε_pre := ε_pre)
    (ε_syn := fun κ => gpvMPSyndromeError (n κ) (mbar κ) (w κ) (1 / 16)) (δ_D := δ_D)
    (fun κ => gpvMPTrapdoorIdeal_publicMatrix_closeTo_uniform _ _ _ _ _ _ (hN κ) _ _ (hηR κ))
    (fun κ keys hkeys u _ => closeTo_ite_one fun hP => gpvMPTrapdoorIdeal_hpre (hN κ) (s κ) _ hP.1
      hP.2.2 (by positivity) hP.2.1 ((mul_le_mul_of_nonneg_left (hηk κ) (by positivity)).trans
        (hwidth_pre κ)) keys hkeys u)
    (fun κ => gpvIntGaussian_hsyn (s κ) _ (by norm_num) (by norm_num)
      (by linarith only [smoothingParameter_intLatticeReal_sixteenth_le_three_halves, h3_le κ]))
    (fun κ => closeTo_ite_one fun hP => gpvIntGaussian_closeTo_gpvSampleZVec (mbar κ + n κ * w κ)
      (inp κ) (hcenter κ) (hsSq κ) ((by norm_num : (1 : ℝ) ≤ 3).trans (h3_le κ)) hP.1
      (by positivity) (pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
      ((hηk κ).trans ((le_mul_of_one_le_left (Real.sqrt_nonneg _)
        ((Real.one_le_sqrt.mpr (by norm_num)).trans (hfac κ))).trans (hwidth_pre κ))) hP.2)
    (negligible_lhlBound (by fun_prop : ComputableInPolyTime (fun κ => n κ * w κ)
      encUnary encUnary).polynomiallyBounded hlhl_margin)
    (negligible_ite_one (negligible_gpvMPPreimageError hm_poly
      (hsyn_margin.mono fun κ ⟨_, hk⟩ => hk.trans (Nat.le_add_right _ _)) hquant) hPpre)
    (negligible_gpvMPSyndromeError hsyn_margin)
    (negligible_ite_one (negligible_gpvSampleZCoordError hm_poly hz_tail hz_prec hz_trials) hPz)
    hLWE

end SyndromeAndSecurity

end Cslib.Crypto.GPVIBE
