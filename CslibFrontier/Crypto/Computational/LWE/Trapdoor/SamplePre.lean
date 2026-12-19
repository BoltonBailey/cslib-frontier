/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LatticeReduction.SampleD
public import CslibFrontier.Crypto.Computational.LWE.DualRegev
public import CslibFrontier.Crypto.Computational.LWE.Trapdoor.Basic

import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
import CslibFrontier.Foundations.Probability.Gaussian.DiscreteTail
import CslibFrontier.Probability.RejectionSampling
import CslibFrontier.Probability.StatisticalDistance.Filter
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SuppCases

/-!
# Idealized GPV `SamplePre`, Micciancio–Peikert Kernel Basis, and `DualRegev.GPVTrapdoor`

This module constructs idealized noncomputable `PMF`-level intermediate steps toward the GPV
preimage sampler (`SamplePre`, customarily attributed to [GentryPeikertVaikuntanathan2008]) on top
of `Cslib.Algorithms.LatticeReduction.sampleD`, together with the full-rank `q`-ary kernel basis
`S_A` customarily attributed to [MicciancioPeikert2012] extending
`Cslib.Crypto.LWE.Trapdoor.extendedGadgetBasis`. It places `extendedGadgetBasis` (`Fin n × Fin w`)
before the `mbar` correction columns `[I + R W; W]` (`S_A = [R S | I + R W; S | W]`): when
`R ≠ 0`, `[I; 0]` is not orthogonal to `span([R; I])`; rather, `[I + R W; W]` differs from
`[I; 0]` by `[R; I] W ∈ span([R; I])`, so its orthogonal projection onto `span([R; I])ᗮ`
coincides with that of `[I; 0]` (the Gram–Schmidt norm bound on `S_A` itself is not yet proved
here). It also proves the support guard showing untrimmed `gpvSamplePreIdeal` cannot satisfy
worst-case `DualRegev.GPVTrapdoor.SamplesShortPreimages`, and builds the idealized noncomputable
rejection-truncated `gpvSamplePreBoundedIdeal` (`PMF`) and lookup-table quantized
`gpvMPTrapdoorIdeal` (`DualRegev.GPVTrapdoor`, returning `ProbComp`, noncomputable over the bounded
box of size `(2 * bound + 1) ^ m`). Remaining PPT realization, the `S_A` Gram–Schmidt norm bound,
and source-checked `CslibFrontierResults/` registration are tracked in #6861, #1213, and #640.

## Main definitions

* `Cslib.Crypto.LWE.Trapdoor.gpvKernelLattice`: the `q`-ary kernel lattice
  `Λ_q^⊥(A) ⊂ EuclideanSpace ℝ (Fin m)` for `q = 2 ^ w`.
* `Cslib.Crypto.LWE.Trapdoor.GPVKernelBasis`: a full-rank integer basis of `gpvKernelLattice A`.
* `Cslib.Crypto.LWE.Trapdoor.gpvMPToDualRegevMatrix`,
  `Cslib.Crypto.LWE.Trapdoor.gpvMPFullBasis`, `Cslib.Crypto.LWE.Trapdoor.gpvMPInvertSyndrome`:
  `DualRegev`-oriented matrix adapter, full-rank kernel basis `S_A`, and syndrome inversion.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreIdeal`: idealized `PMF`-level `SamplePre` sampler.
* `Cslib.Crypto.LWE.Trapdoor.gpvCosetGaussian`: exact coset discrete Gaussian `D_{Λ_q^u(A), s}` on
  `t + Λ_q^⊥(A)`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreBoundedIdeal`: idealized rejection-truncated
  `gpvSamplePreIdeal` conditioned on `∀ i, (e i).natAbs ≤ bound`.
* `Cslib.Crypto.LWE.Trapdoor.GPVMPTrapdoorData`, `Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoorIdeal`:
  trapdoor record and idealized noncomputable `Cslib.Crypto.DualRegev.GPVTrapdoor` intermediate step
  backed by `sampleMatrix`/`sampleTrapdoorMatrix` and finite-table quantized
  `gpvSamplePreBoundedIdeal`.

## Main results

* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreIdeal_syndrome_eq`: every sampled preimage satisfies
  `castVector w e ᵥ* A = u`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreIdeal_closeTo_cosetGaussian`: `gpvSamplePreIdeal` is
  within `1 - ((1 - ε) / (1 + ε)) ^ m` of `D_{Λ_q^u(A), s}`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreIdeal_tail_le`: explicit Euclidean tail bound via
  `ZLattice.discreteGaussian_norm_ge_le`.
* `Cslib.Crypto.LWE.Trapdoor.gpvSamplePreIdeal_not_bounded`: guard showing untrimmed
  `gpvSamplePreIdeal` violates worst-case `|e i| ≤ bound` for `m > 0`.
* `Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoorIdeal_samplesShortPreimages`: proves
  `(gpvMPTrapdoorIdeal ...).SamplesShortPreimages bound` for `max 1 (n * w * η_R) ≤ bound`.
* `Cslib.Crypto.LWE.Trapdoor.gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian`: decomposed
  closeness bound into quantization error `(2 * bound + 1) ^ m / N`, truncation tail, and `SampleD`
  smoothing error `1 - ((1 - ε) / (1 + ε)) ^ m`.

## References

* [C. Gentry, C. Peikert, and V. Vaikuntanathan, *Trapdoors for hard lattices and new
  cryptographic constructions*][GentryPeikertVaikuntanathan2008]
* [D. Micciancio and C. Peikert, *Trapdoors for lattices: simpler, tighter, faster,
  smaller*][MicciancioPeikert2012]
-/

public section

noncomputable section

open scoped ENNReal BigOperators Matrix
open InnerProductSpace ProbabilityTheory Cslib Cslib.Algorithms.LatticeReduction
open Cslib.Probability Cslib.Crypto Cslib.Crypto.DualRegev

namespace Cslib.Crypto.LWE.Trapdoor

/-! ### Euclidean integer embedding and `q`-ary kernel lattice -/

section KernelLattice

/-- Embed an integer vector `Fin m → ℤ` into `EuclideanSpace ℝ (Fin m)`. -/
@[expose] def gpvIntToEuclid {m : ℕ} (v : Fin m → ℤ) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i => (v i : ℝ))

private def gpvEuclidToInt {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) : Fin m → ℤ :=
  fun i => Int.floor (WithLp.ofLp x i)

@[simp] private theorem gpvEuclidToInt_intToEuclid {m : ℕ} (v : Fin m → ℤ) :
    gpvEuclidToInt (gpvIntToEuclid v) = v := by
  funext i
  exact Int.floor_intCast (v i)

@[simp] private theorem gpvIntToEuclid_zero {m : ℕ} : gpvIntToEuclid (0 : Fin m → ℤ) = 0 := by
  ext i
  simp [gpvIntToEuclid]

@[simp] private theorem gpvIntToEuclid_add {m : ℕ} (u v : Fin m → ℤ) :
    gpvIntToEuclid (u + v) = gpvIntToEuclid u + gpvIntToEuclid v := by
  ext i
  simp [gpvIntToEuclid]

@[simp] private theorem gpvIntToEuclid_sub {m : ℕ} (u v : Fin m → ℤ) :
    gpvIntToEuclid (u - v) = gpvIntToEuclid u - gpvIntToEuclid v := by
  ext i
  simp [gpvIntToEuclid]

private theorem gpvIntToEuclid_zsmul {m : ℕ} (k : ℤ) (v : Fin m → ℤ) :
    gpvIntToEuclid (k • v) = k • gpvIntToEuclid v := by
  ext i
  simp [gpvIntToEuclid]

private def gpvIntToEuclidLinear (m : ℕ) : (Fin m → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin m) where
  toFun := gpvIntToEuclid
  map_add' := gpvIntToEuclid_add
  map_smul' := gpvIntToEuclid_zsmul

private theorem gpvCastVector_add {m w : ℕ} (u v : Fin m → ℤ) :
    castVector w (u + v) = castVector w u + castVector w v := by
  funext i
  simp [castVector]

private theorem gpvCastVector_neg {m w : ℕ} (v : Fin m → ℤ) :
    castVector w (-v) = -castVector w v := by
  funext i
  simp [castVector]

private theorem gpvCastVector_zsmul {m w : ℕ} (k : ℤ) (v : Fin m → ℤ) :
    castVector w (k • v) = (k : ZMod (2 ^ w)) • castVector w v := by
  funext i
  simp [castVector]

private def gpvKernelIntSubmodule {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    Submodule ℤ (Fin m → ℤ) where
  carrier := {v | castVector w v ᵥ* A = 0}
  zero_mem' := by
    have h0 : castVector w (0 : Fin m → ℤ) = 0 := funext fun _ => by simp [castVector]
    rw [Set.mem_ofPred_eq, h0, Matrix.zero_vecMul]
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, gpvCastVector_add, Matrix.add_vecMul, ha, hb, add_zero]
  smul_mem' k {a} ha := by
    rw [Set.mem_ofPred_eq, gpvCastVector_zsmul, Matrix.smul_vecMul, ha, smul_zero]

/-- The `q`-ary kernel lattice `Λ_q^⊥(A) ⊂ EuclideanSpace ℝ (Fin m)` for `q = 2 ^ w`. -/
def gpvKernelLattice {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin m)) :=
  (gpvKernelIntSubmodule A).map (gpvIntToEuclidLinear m)

/-- Membership in `gpvKernelLattice A` characterizes embedded integer kernel vectors. -/
theorem mem_gpvKernelLattice_iff {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (x : EuclideanSpace ℝ (Fin m)) :
    x ∈ gpvKernelLattice A ↔ ∃ v : Fin m → ℤ, castVector w v ᵥ* A = 0 ∧ gpvIntToEuclid v = x := by
  simp [gpvKernelLattice, gpvKernelIntSubmodule, gpvIntToEuclidLinear]

private theorem gpvIntToEuclid_euclidToInt_of_mem {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ gpvKernelLattice A) :
    gpvIntToEuclid (gpvEuclidToInt x) = x := by
  obtain ⟨v, _, rfl⟩ := (mem_gpvKernelLattice_iff A x).mp hx
  rw [gpvEuclidToInt_intToEuclid]

private theorem gpvCastVector_euclidToInt_vecMul {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} {x : EuclideanSpace ℝ (Fin m)}
    (hx : x ∈ gpvKernelLattice A) :
    castVector w (gpvEuclidToInt x) ᵥ* A = 0 := by
  obtain ⟨v, hv, rfl⟩ := (mem_gpvKernelLattice_iff A x).mp hx
  rwa [gpvEuclidToInt_intToEuclid]

private theorem gpvOne_le_norm_intToEuclid {m : ℕ} {v : Fin m → ℤ} (hv : v ≠ 0) :
    (1 : ℝ) ≤ ‖gpvIntToEuclid v‖ := by
  have hex : ∃ i, v i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  obtain ⟨i, hi⟩ := hex
  have h1 : (1 : ℝ) ≤ |(v i : ℝ)| := by exact_mod_cast Int.one_le_abs hi
  have hle : |(v i : ℝ)| ≤ ‖gpvIntToEuclid v‖ := by
    simpa only [gpvIntToEuclid, Real.norm_eq_abs] using
      PiLp.norm_apply_le (gpvIntToEuclid v) i
  exact h1.trans hle

instance {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) :
    DiscreteTopology (gpvKernelLattice A) := by
  refine discreteTopology_iff_isOpen_singleton.mpr fun x => ?_
  have hball : Metric.ball x 1 = {x} := by
    ext y
    simp only [Metric.mem_ball, Set.mem_singleton_iff]
    refine ⟨fun hlt => ?_, fun h => h ▸ by simp⟩
    by_contra hne
    have hsub : (y : EuclideanSpace ℝ (Fin m)) - (x : EuclideanSpace ℝ (Fin m)) ∈
        gpvKernelLattice A := Submodule.sub_mem _ y.property x.property
    obtain ⟨v, _, hv⟩ := (mem_gpvKernelLattice_iff A _).mp hsub
    have hvne : v ≠ 0 := fun h0 => hne (Subtype.ext (sub_eq_zero.mp (by rw [← hv, h0,
      gpvIntToEuclid_zero])))
    have h1 := gpvOne_le_norm_intToEuclid hvne
    have hdist : dist y x = ‖gpvIntToEuclid v‖ := by
      change ‖(y : EuclideanSpace ℝ (Fin m)) - (x : EuclideanSpace ℝ (Fin m))‖ = _
      rw [hv]
    linarith
  rw [← hball]
  exact Metric.isOpen_ball

/-- A full-rank integer basis of the `q`-ary kernel lattice `gpvKernelLattice A`. -/
structure GPVKernelBasis {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) where
  /-- Basis vectors in `EuclideanSpace ℝ (Fin m)`. -/
  vecs : Fin m → EuclideanSpace ℝ (Fin m)
  /-- Real linear independence of the basis vectors. -/
  linearIndependent : LinearIndependent ℝ vecs
  /-- Exact `ℤ`-span equality with `gpvKernelLattice A`. -/
  span_eq : Submodule.span ℤ (Set.range vecs) = gpvKernelLattice A

end KernelLattice

/-! ### Full-rank Micciancio–Peikert kernel basis -/

section MPBasis

private def gpvMPIndexEquiv (n mbar w : ℕ) :
    Fin (mbar + n * w) ≃ Fin mbar ⊕ (Fin n × Fin w) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)

private def gpvMPColEquiv (n mbar w : ℕ) :
    Fin (mbar + n * w) ≃ (Fin n × Fin w) ⊕ Fin mbar :=
  (finCongr (add_comm mbar (n * w))).trans
    (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))

/-- Convert a Micciancio–Peikert matrix `Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2^w))`
into `DualRegev` orientation `Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2^w))`. -/
@[expose] def gpvMPToDualRegevMatrix {n mbar w : ℕ}
    (A : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w))) :
    Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)) :=
  fun i j =>
    A j ((finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)) i)

private theorem gpvCastVector_vecMul_mpToDual {n mbar w : ℕ}
    (A : Matrix (Fin n) (Fin mbar ⊕ (Fin n × Fin w)) (ZMod (2 ^ w)))
    (x : Fin (mbar + n * w) → ℤ) :
    castVector w x ᵥ* gpvMPToDualRegevMatrix A =
      A *ᵥ (Int.cast ∘ (x ∘ (gpvMPIndexEquiv n mbar w).symm)) := by
  funext j
  change (∑ i, (castVector w x i : ZMod (2 ^ w)) * A j (gpvMPIndexEquiv n mbar w i)) = _
  simp only [Matrix.mulVec, dotProduct, castVector, Function.comp_apply]
  rw [← (gpvMPIndexEquiv n mbar w).sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [mul_comm]

private def gpvMPRightBlock {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Matrix (Fin mbar ⊕ (Fin n × Fin w)) (Fin mbar) ℤ :=
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  Matrix.fromRows (1 + R * W) W

private def gpvMPBlockBasis {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    Matrix (Fin mbar ⊕ (Fin n × Fin w)) ((Fin n × Fin w) ⊕ Fin mbar) ℤ :=
  Matrix.fromCols (extendedGadgetBasis w R) (gpvMPRightBlock Abar R Hinv)

private theorem gpvMPRightBlock_eq {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    gpvMPRightBlock Abar R Hinv =
      Matrix.fromRows (1 : Matrix (Fin mbar) (Fin mbar) ℤ) 0 +
        trapdoorTransform R * gadgetDecompMatrix w (-(Hinv * Abar)) := by
  ext r c
  cases r <;> simp [gpvMPRightBlock, trapdoorTransform, Matrix.fromRows_mul]

private theorem gpvTaggedMatrix_mul_mpRightBlock {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) :
    taggedMatrix w Abar R H * (gpvMPRightBlock Abar R Hinv).map (Int.cast : ℤ → ZMod (2 ^ w)) =
      0 := by
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  have hmul : (trapdoorTransform R * W).map (Int.cast : ℤ → ZMod (2 ^ w)) =
      (trapdoorTransform R).map Int.cast * W.map Int.cast :=
    Matrix.ext fun i j => RingHom.map_matrix_mul (trapdoorTransform R) W i j
      (Int.castRingHom _)
  have hmap : (gpvMPRightBlock Abar R Hinv).map (Int.cast : ℤ → ZMod (2 ^ w)) =
      Matrix.fromRows (1 : Matrix (Fin mbar) (Fin mbar) (ZMod (2 ^ w))) 0 +
        (trapdoorTransform R).map Int.cast * W.map Int.cast := by
    rw [gpvMPRightBlock_eq, Matrix.map_add _ Int.cast_add, Matrix.fromRows_map,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.map_zero _ Int.cast_zero, hmul]
  rw [hmap, Matrix.mul_add, ← Matrix.mul_assoc, taggedMatrix_mul_trapdoorTransform,
    Matrix.mul_assoc, gadgetMatrix_mul_gadgetDecompMatrix, taggedMatrix,
    Matrix.fromCols_mul_fromRows, Matrix.mul_one, Matrix.mul_zero, add_zero, Matrix.mul_neg,
    ← Matrix.mul_assoc H Hinv, hH, Matrix.one_mul, add_neg_cancel]

private theorem gpvMPBlockBasis_generates {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    {x : Fin mbar ⊕ (Fin n × Fin w) → ℤ}
    (hx : InKernelLattice (taggedMatrix w Abar R H) x) :
    ∃ c : (Fin n × Fin w) ⊕ Fin mbar → ℤ, gpvMPBlockBasis Abar R Hinv *ᵥ c = x := by
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  let y₁ : Fin mbar → ℤ := x ∘ Sum.inl - R *ᵥ (x ∘ Sum.inr)
  let y₂ : Fin n × Fin w → ℤ := x ∘ Sum.inr - W *ᵥ y₁
  have hsplit : x - gpvMPRightBlock Abar R Hinv *ᵥ y₁ = liftPreimage R y₂ := by
    ext k
    cases k with
    | inl j =>
      dsimp only [y₁, y₂, liftPreimage]
      rw [gpvMPRightBlock, Matrix.fromRows_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, Pi.sub_apply, Sum.elim_inl, Pi.add_apply, Pi.sub_apply,
        Function.comp_apply, Matrix.mulVec_sub]
      simp only [Sum.elim_inl, Matrix.mulVec_sub, Pi.sub_apply]
      abel
    | inr p =>
      dsimp only [gpvMPRightBlock, y₂, liftPreimage, W]
      simp [Matrix.fromRows_mulVec]
  have hright0 : taggedMatrix w Abar R H *ᵥ
      (Int.cast ∘ (gpvMPRightBlock Abar R Hinv *ᵥ y₁)) = 0 := by
    have hmapv : (Int.cast ∘ (gpvMPRightBlock Abar R Hinv *ᵥ y₁) :
        Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) =
        (gpvMPRightBlock Abar R Hinv).map Int.cast *ᵥ (Int.cast ∘ y₁) :=
      funext (RingHom.map_mulVec (Int.castRingHom _) (gpvMPRightBlock Abar R Hinv) y₁)
    rw [hmapv, Matrix.mulVec_mulVec, gpvTaggedMatrix_mul_mpRightBlock Abar R hH, Matrix.zero_mulVec]
  have hkerG : InKernelLattice (gadgetMatrix w) y₂ := by
    have hlift : H *ᵥ (gadgetMatrix w *ᵥ (Int.cast ∘ y₂)) = 0 := by
      rw [← taggedMatrix_mulVec_liftPreimage w Abar R H y₂, ← hsplit]
      have hsub : (Int.cast ∘ (x - gpvMPRightBlock Abar R Hinv *ᵥ y₁) :
          Fin mbar ⊕ (Fin n × Fin w) → ZMod (2 ^ w)) =
          (Int.cast ∘ x) - (Int.cast ∘ (gpvMPRightBlock Abar R Hinv *ᵥ y₁)) := funext fun k =>
        by simp
      rw [hsub, Matrix.mulVec_sub, hx, hright0, sub_zero]
    unfold InKernelLattice
    calc gadgetMatrix w *ᵥ (Int.cast ∘ y₂)
        = (Hinv * H) *ᵥ (gadgetMatrix w *ᵥ (Int.cast ∘ y₂)) := by
            rw [mul_eq_one_comm.mp hH, Matrix.one_mulVec]
      _ = Hinv *ᵥ (H *ᵥ (gadgetMatrix w *ᵥ (Int.cast ∘ y₂))) := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hlift, Matrix.mulVec_zero]
  obtain ⟨c₁, hc₁⟩ := gadgetBasis_generates w hkerG
  refine ⟨Sum.elim c₁ y₁, ?_⟩
  rw [gpvMPBlockBasis, Matrix.fromCols_mulVec]
  change extendedGadgetBasis w R *ᵥ c₁ + gpvMPRightBlock Abar R Hinv *ᵥ y₁ = x
  rw [extendedGadgetBasis, ← Matrix.mulVec_mulVec, hc₁, ← liftPreimage_eq_mulVec, ← hsplit,
    sub_add_cancel]

private theorem gpvMPFullBasis_linearIndependent {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) :
    LinearIndependent ℝ (fun j => gpvIntToEuclid fun i =>
      gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i) (gpvMPColEquiv n mbar w j)) := by
  let W := gadgetDecompMatrix w (-(Hinv * Abar))
  let Bsq : Matrix ((Fin n × Fin w) ⊕ Fin mbar) ((Fin n × Fin w) ⊕ Fin mbar) ℝ :=
    ((gpvMPBlockBasis Abar R Hinv).submatrix
      (Equiv.sumComm (Fin n × Fin w) (Fin mbar)) id).map Int.cast
  have hfac : Bsq =
      Matrix.fromBlocks 1 0 (R.map (Int.cast : ℤ → ℝ)) 1 *
        Matrix.fromBlocks ((gadgetBasis w).map Int.cast) (W.map Int.cast) 0 1 := by
    rw [Matrix.fromBlocks_multiply]
    ext a b
    rcases a with p | j <;> rcases b with q | k
    · simp [Bsq, gpvMPBlockBasis, extendedGadgetBasis_eq_fromRows]
    · simp [Bsq, gpvMPBlockBasis, gpvMPRightBlock, W]
    · simpa [Bsq, gpvMPBlockBasis, extendedGadgetBasis_eq_fromRows] using
        RingHom.map_matrix_mul R (gadgetBasis w) j q (Int.castRingHom ℝ)
    · by_cases hjk : j = k <;>
        simpa [Bsq, gpvMPBlockBasis, gpvMPRightBlock, W, hjk, add_comm] using
          RingHom.map_matrix_mul R W j k (Int.castRingHom ℝ)
  have hdet : Bsq.det ≠ 0 := by
    rw [hfac, Matrix.det_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fromBlocks_zero₂₁,
      Matrix.det_one, Matrix.det_one, one_mul, mul_one, one_mul,
      show (gadgetBasis w).map (Int.cast : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix (gadgetBasis w)
        from rfl,
      ← RingHom.map_det, det_gadgetBasis, Fintype.card_fin]
    simp only [map_pow, eq_intCast, Int.cast_ofNat]
    positivity
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  let u : (Fin n × Fin w) ⊕ Fin mbar → ℝ := g ∘ (gpvMPColEquiv n mbar w).symm
  have hu : Bsq *ᵥ u = 0 := by
    funext a
    let i := (gpvMPIndexEquiv n mbar w).symm (Equiv.sumComm _ _ a)
    have ha := congrArg (fun x : EuclideanSpace ℝ (Fin (mbar + n * w)) => WithLp.ofLp x i) hg
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      WithLp.ofLp_zero, Pi.zero_apply, gpvIntToEuclid] at ha
    simp only [Matrix.mulVec, dotProduct, Bsq, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
      u, Function.comp_apply, Pi.zero_apply]
    rw [← (gpvMPColEquiv n mbar w).sum_comp]
    simpa only [i, Equiv.apply_symm_apply, Equiv.symm_apply_apply, mul_comm] using ha
  have hu0 : u = 0 := by
    have hinv := Matrix.nonsing_inv_mul Bsq (isUnit_iff_ne_zero.mpr hdet)
    rw [← Matrix.one_mulVec u, ← hinv, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_zero]
  simpa [u] using congrFun hu0 (gpvMPColEquiv n mbar w j)

private theorem gpvMPFullBasis_span_eq {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) :
    Submodule.span ℤ (Set.range (fun j => gpvIntToEuclid fun i =>
      gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i) (gpvMPColEquiv n mbar w j))) =
      gpvKernelLattice (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine (mem_gpvKernelLattice_iff _ _).mpr
      ⟨fun i => gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i)
        (gpvMPColEquiv n mbar w j), ?_, rfl⟩
    rw [gpvCastVector_vecMul_mpToDual]
    have hmul : taggedMatrix w Abar R H *
        (gpvMPBlockBasis Abar R Hinv).map (Int.cast : ℤ → ZMod (2 ^ w)) = 0 := by
      rw [gpvMPBlockBasis, Matrix.fromCols_map, Matrix.mul_fromCols,
        taggedMatrix_mul_extendedGadgetBasis, gpvTaggedMatrix_mul_mpRightBlock Abar R hH]
      ext i c
      cases c <;> simp
    funext r
    have h := congrFun (congrFun hmul r) (gpvMPColEquiv n mbar w j)
    simpa only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.map_apply,
      Function.comp_apply, Equiv.apply_symm_apply, Matrix.zero_apply, Pi.zero_apply] using h
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := (mem_gpvKernelLattice_iff _ x).mp hx
    rw [gpvCastVector_vecMul_mpToDual] at hv
    obtain ⟨c, hc⟩ := gpvMPBlockBasis_generates Abar R hH hv
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c ∘ gpvMPColEquiv n mbar w, ?_⟩
    ext i
    have hi := congrFun hc (gpvMPIndexEquiv n mbar w i)
    simp only [Matrix.mulVec, dotProduct, Function.comp_apply, Equiv.symm_apply_apply] at hi
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply,
      zsmul_eq_mul, gpvIntToEuclid, Function.comp_apply]
    rw [← hi, ← (gpvMPColEquiv n mbar w).sum_comp]
    push_cast
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Full-rank `GPVKernelBasis` for the `DualRegev`-oriented Micciancio–Peikert tagged matrix
`gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)`, ordering `extendedGadgetBasis` columns
(`Fin n × Fin w`) before the `mbar` correction columns (`[I + R W; W]`). -/
def gpvMPFullBasis {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1) :
    GPVKernelBasis (gpvMPToDualRegevMatrix (taggedMatrix w Abar R H)) where
  vecs := fun j =>
    gpvIntToEuclid fun i =>
      gpvMPBlockBasis Abar R Hinv (gpvMPIndexEquiv n mbar w i) (gpvMPColEquiv n mbar w j)
  linearIndependent := gpvMPFullBasis_linearIndependent Abar R Hinv
  span_eq := gpvMPFullBasis_span_eq Abar R hH

/-- Basis-vector specification of `gpvMPFullBasis Abar R hH`: each vector is the Euclidean
embedding of the corresponding column of `[R S | I + R W; S | W]` with
`W = gadgetDecompMatrix w (-(Hinv * Abar))`. -/
theorem gpvMPFullBasis_vecs {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (j : Fin (mbar + n * w)) :
    (gpvMPFullBasis Abar R hH).vecs j =
      gpvIntToEuclid fun i =>
        (Matrix.fromCols (extendedGadgetBasis w R)
          (Matrix.fromRows (1 + R * gadgetDecompMatrix w (-(Hinv * Abar)))
            (gadgetDecompMatrix w (-(Hinv * Abar)))))
          (finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm) i)
          ((finCongr (add_comm mbar (n * w))).trans
            (finSumFinEquiv.symm.trans
              (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _))) j) := by
  unfold gpvMPFullBasis gpvMPBlockBasis gpvMPRightBlock gpvMPIndexEquiv gpvMPColEquiv
  rfl

/-- Deterministic Micciancio–Peikert syndrome inversion transported to `DualRegev` index type
`Fin (mbar + n * w)`. -/
@[expose] def gpvMPInvertSyndrome {n mbar w : ℕ}
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (u : Fin n → ZMod (2 ^ w)) : Fin (mbar + n * w) → ℤ :=
  fun i => invertSyndrome w Hinv R u
    ((finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)) i)

private theorem gpvCastVector_mpInvertSyndrome_vecMul {n mbar w : ℕ}
    (Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    {H Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))} (hH : H * Hinv = 1)
    (u : Fin n → ZMod (2 ^ w)) :
    castVector w (gpvMPInvertSyndrome Hinv R u) ᵥ*
        gpvMPToDualRegevMatrix (taggedMatrix w Abar R H) = u := by
  rw [gpvCastVector_vecMul_mpToDual]
  have hcomp : gpvMPInvertSyndrome Hinv R u ∘ (gpvMPIndexEquiv n mbar w).symm =
      invertSyndrome w Hinv R u := by
    funext k
    change
      invertSyndrome w Hinv R u (gpvMPIndexEquiv n mbar w ((gpvMPIndexEquiv n mbar w).symm k)) = _
    simp only [Equiv.apply_symm_apply]
  rw [hcomp]
  exact taggedMatrix_mulVec_invertSyndrome w Abar R hH u

private theorem gpvNatAbs_mpInvertSyndrome_le {n mbar w B_R : ℕ}
    (Hinv : Matrix (Fin n) (Fin n) (ZMod (2 ^ w)))
    (R : Matrix (Fin mbar) (Fin n × Fin w) ℤ)
    (hR : ∀ j p, (R j p).natAbs ≤ B_R)
    (u : Fin n → ZMod (2 ^ w)) (i : Fin (mbar + n * w)) :
    (gpvMPInvertSyndrome Hinv R u i).natAbs ≤ max 1 (n * w * B_R) := by
  change (invertSyndrome w Hinv R u (gpvMPIndexEquiv n mbar w i)).natAbs ≤ _
  cases hk : gpvMPIndexEquiv n mbar w i with
  | inl j =>
    have h := natAbs_invertSyndrome_inl_le w Hinv R u j B_R (fun p => hR j p)
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    exact h.trans (le_max_right _ _)
  | inr p =>
    exact (natAbs_invertSyndrome_inr_le w Hinv R u p).trans (le_max_left _ _)

end MPBasis

/-! ### `SamplePre`, coset discrete Gaussian, tails, and support guard -/

section SamplePreCore

variable {n m w : ℕ}

/-- Idealized noncomputable `PMF`-level GPV `SamplePre` step: given a basis `T` of
`gpvKernelLattice A`, width `s > 0`, and any preimage `t` of `u`, sample from noncomputable
`sampleD T.vecs T.linearIndependent s hs (-gpvIntToEuclid t)` and return `t + gpvEuclidToInt v`
(PPT realization tracked in `#6861`, `#1213`, and `#640`). -/
def gpvSamplePreIdeal {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) : PMF (Fin m → ℤ) :=
  (sampleD T.vecs T.linearIndependent s hs (-gpvIntToEuclid t)).map
    fun (v : Submodule.span ℤ (Set.range T.vecs)) => t + gpvEuclidToInt v.val

/-- Exact coset discrete Gaussian `D_{Λ_q^u(A), s}` on `t + Λ_q^⊥(A)`. -/
def gpvCosetGaussian (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) : PMF (Fin m → ℤ) :=
  (ZLattice.discreteGaussian (gpvKernelLattice A) s hs (-gpvIntToEuclid t)).map
    fun (v : gpvKernelLattice A) => t + gpvEuclidToInt v.val

/-- Pushforward characterization of `gpvCosetGaussian`: the coset discrete Gaussian on
`t + Λ_q^⊥(A)` is the image of `ZLattice.discreteGaussian (gpvKernelLattice A) s hs (-t)` under the
integer-coordinate translation `v ↦ (i ↦ t i + ⌊v i⌋)`. -/
theorem gpvCosetGaussian_eq_map_discreteGaussian (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) :
    gpvCosetGaussian A s hs t =
      (ZLattice.discreteGaussian (gpvKernelLattice A) s hs (-gpvIntToEuclid t)).map
        (fun v : gpvKernelLattice A => fun i => t i + ⌊v.val i⌋) := by
  rfl

/-- Pointwise probability mass of `gpvCosetGaussian` on any coset element `e`. -/
theorem gpvCosetGaussian_apply {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (s : ℝ) (hs : 0 < s) (t e : Fin m → ℤ) (he : castVector w e ᵥ* A = castVector w t ᵥ* A) :
    gpvCosetGaussian A s hs t e =
      ENNReal.ofReal (gaussianWeight s (gpvIntToEuclid e)) /
        ENNReal.ofReal (ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t)) := by
  classical
  have hmem : gpvIntToEuclid (e - t) ∈ gpvKernelLattice A := by
    refine (mem_gpvKernelLattice_iff A _).mpr ⟨e - t, ?_, rfl⟩
    rw [sub_eq_add_neg, gpvCastVector_add, gpvCastVector_neg, Matrix.add_vecMul, Matrix.neg_vecMul,
      he, add_neg_cancel]
  let v₀ : gpvKernelLattice A := ⟨gpvIntToEuclid (e - t), hmem⟩
  rw [gpvCosetGaussian, PMF.map_apply, tsum_eq_single v₀]
  · have hsum : t + gpvEuclidToInt v₀.val = e := by
      simp only [v₀, gpvEuclidToInt_intToEuclid, add_sub_cancel]
    rw [ite_eq_left hsum.symm, ZLattice.discreteGaussian_apply]
    have harg : v₀.val - -gpvIntToEuclid t = gpvIntToEuclid e := by simp [v₀]
    rw [harg]
  · intro v hv
    refine ite_eq_right fun hEq => hv (Subtype.ext ?_)
    have hdec : gpvEuclidToInt v.val = e - t := eq_sub_of_add_eq' hEq.symm
    rw [← gpvIntToEuclid_euclidToInt_of_mem v.property, hdec]

/-- `gpvCosetGaussian` depends only on the syndrome `castVector w t ᵥ* A`, not on the choice of
representative `t`. -/
theorem gpvCosetGaussian_eq_of_syndrome_eq {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (s : ℝ) (hs : 0 < s) {t₁ t₂ : Fin m → ℤ}
    (ht : castVector w t₁ ᵥ* A = castVector w t₂ ᵥ* A) :
    gpvCosetGaussian A s hs t₁ = gpvCosetGaussian A s hs t₂ := by
  have hdiff : gpvIntToEuclid (t₁ - t₂) ∈ gpvKernelLattice A := by
    refine (mem_gpvKernelLattice_iff A _).mpr ⟨t₁ - t₂, ?_, rfl⟩
    rw [sub_eq_add_neg, gpvCastVector_add, gpvCastVector_neg, Matrix.add_vecMul, Matrix.neg_vecMul,
      ht, add_neg_cancel]
  have hmass : ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t₁) =
      ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t₂) := by
    have hshift : -gpvIntToEuclid t₂ = -gpvIntToEuclid t₁ +
        ((⟨gpvIntToEuclid (t₁ - t₂), hdiff⟩ : gpvKernelLattice A) : EuclideanSpace ℝ (Fin m)) := by
      simp only [gpvIntToEuclid_sub]
      abel
    rw [hshift, ZLattice.gaussianMass_add]
  ext e
  by_cases he : castVector w e ᵥ* A = castVector w t₁ ᵥ* A
  · rw [gpvCosetGaussian_apply s hs t₁ e he, gpvCosetGaussian_apply s hs t₂ e (he.trans ht), hmass]
  · have hzero (t : Fin m → ℤ) (hneq : castVector w e ᵥ* A ≠ castVector w t ᵥ* A) :
        gpvCosetGaussian A s hs t e = 0 := by
      classical
      rw [gpvCosetGaussian, PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun v => ite_eq_right fun hEq => hneq ?_
      rw [hEq, gpvCastVector_add, Matrix.add_vecMul, gpvCastVector_euclidToInt_vecMul v.property,
        add_zero]
    rw [hzero t₁ he, hzero t₂ (ht ▸ he)]

/-- Idealized `PMF`-level preimage syndrome guarantee: every preimage sampled by
`gpvSamplePreIdeal` satisfies `castVector w e ᵥ* A = u` unconditionally. -/
theorem gpvSamplePreIdeal_syndrome_eq {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)}
    (ht : castVector w t ᵥ* A = u) {e : Fin m → ℤ}
    (he : e ∈ (gpvSamplePreIdeal T s hs t).support) :
    castVector w e ᵥ* A = u := by
  supp_cases he [gpvSamplePreIdeal] with ⟨v, _, rfl⟩
  have hv : v.val ∈ gpvKernelLattice A := T.span_eq ▸ v.property
  rw [gpvCastVector_add, Matrix.add_vecMul, ht, gpvCastVector_euclidToInt_vecMul hv, add_zero]

/-- Idealized `PMF`-level closeness step: `gpvSamplePreIdeal` (built over noncomputable
`sampleD`) is within statistical distance `1 - ((1 - ε) / (1 + ε)) ^ m` of the exact coset
discrete Gaussian `gpvCosetGaussian A s hs t` (PPT realization tracked in `#6861`, `#1213`,
and `#640`). -/
theorem gpvSamplePreIdeal_closeTo_cosetGaussian {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin m, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ T.vecs i‖)
    (t : Fin m → ℤ) :
    CloseTo (gpvSamplePreIdeal T s hs t) (gpvCosetGaussian A s hs t)
      (ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ m)) := by
  let : DiscreteTopology (Submodule.span ℤ (Set.range T.vecs)) :=
    ZLattice.discreteTopology_span_int T.linearIndependent
  have hD := sampleD_closeTo_discreteGaussian T.vecs T.linearIndependent s hs ε hε0 hε1 hη
    (-gpvIntToEuclid t)
  have hcast :
      (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range T.vecs)) s hs (-gpvIntToEuclid t)).map
        (fun (v : Submodule.span ℤ (Set.range T.vecs)) => t + gpvEuclidToInt v.val) =
      gpvCosetGaussian A s hs t := by
    let eSub : Submodule.span ℤ (Set.range T.vecs) ≃ gpvKernelLattice A :=
      { toFun := fun v => ⟨v.val, T.span_eq ▸ v.property⟩
        invFun := fun v => ⟨v.val, T.span_eq.symm ▸ v.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hmap :
        (ZLattice.discreteGaussian (Submodule.span ℤ (Set.range T.vecs)) s hs
          (-gpvIntToEuclid t)).map eSub =
        ZLattice.discreteGaussian (gpvKernelLattice A) s hs (-gpvIntToEuclid t) := by
      classical
      have hmass : ZLattice.gaussianMass (Submodule.span ℤ (Set.range T.vecs)) s
          (-gpvIntToEuclid t) =
          ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t) := by
        unfold ZLattice.gaussianMass
        exact eSub.tsum_eq fun z => gaussianWeight s (z.val - -gpvIntToEuclid t)
      ext z
      rw [PMF.map_apply, tsum_eq_single (eSub.symm z)]
      · simp only [Equiv.apply_symm_apply, ↓reduceIte, ZLattice.discreteGaussian_apply, hmass]
        rfl
      · intro v hv
        exact ite_eq_right fun hEq => hv (eSub.injective (by simpa using hEq.symm))
    rw [gpvCosetGaussian, ← hmap, PMF.map_comp]
    rfl
  rw [gpvSamplePreIdeal, ← hcast]
  exact hD.map _

/-- Explicit Euclidean tail bound for `gpvCosetGaussian` via
`ZLattice.discreteGaussian_norm_ge_le`. -/
theorem gpvCosetGaussian_tail_le {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (s : ℝ) (hs : 0 < s) (tw : ℝ) (hst : s < tw) (t : Fin m → ℤ) (R : ℝ) (hR : 0 ≤ R) :
    (gpvCosetGaussian A s hs t).toOuterMeasure {e : Fin m → ℤ | R ≤ ‖gpvIntToEuclid e‖} ≤
      ENNReal.ofReal (Real.exp (-Real.pi * (1 / s ^ 2 - 1 / tw ^ 2) * R ^ 2) *
        (ZLattice.gaussianMass (gpvKernelLattice A) tw (-gpvIntToEuclid t) /
          ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t))) := by
  rw [gpvCosetGaussian, PMF.toOuterMeasure_map_apply]
  have hpre : (fun (v : gpvKernelLattice A) => t + gpvEuclidToInt v.val) ⁻¹'
      {e | R ≤ ‖gpvIntToEuclid e‖} =
      {v : gpvKernelLattice A | R ≤ ‖v.val - -gpvIntToEuclid t‖} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, gpvIntToEuclid_add,
      gpvIntToEuclid_euclidToInt_of_mem v.property, sub_neg_eq_add, add_comm]
  rw [hpre]
  exact ZLattice.discreteGaussian_norm_ge_le (gpvKernelLattice A) s hs tw hst (-gpvIntToEuclid t)
    R hR

/-- Idealized `PMF`-level Euclidean tail bound for `gpvSamplePreIdeal` (combining noncomputable
`gpvSamplePreIdeal_closeTo_cosetGaussian` and `gpvCosetGaussian_tail_le`). -/
theorem gpvSamplePreIdeal_tail_le {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (tw : ℝ) (hst : s < tw)
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin m, ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ T.vecs i‖)
    (t : Fin m → ℤ) (R : ℝ) (hR : 0 ≤ R) :
    (gpvSamplePreIdeal T s hs t).toOuterMeasure {e : Fin m → ℤ | R ≤ ‖gpvIntToEuclid e‖} ≤
      ENNReal.ofReal (Real.exp (-Real.pi * (1 / s ^ 2 - 1 / tw ^ 2) * R ^ 2) *
        (ZLattice.gaussianMass (gpvKernelLattice A) tw (-gpvIntToEuclid t) /
          ZLattice.gaussianMass (gpvKernelLattice A) s (-gpvIntToEuclid t))) +
        ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ m) :=
  ((gpvSamplePreIdeal_closeTo_cosetGaussian T s hs ε hε0 hε1 hη t)
    {e | R ≤ ‖gpvIntToEuclid e‖}).trans
    (add_le_add (gpvCosetGaussian_tail_le s hs tw hst t R hR) le_rfl)

/-- Idealized support characterization: the support of untrimmed `gpvSamplePreIdeal` is the entire
coset `{e | castVector w e ᵥ* A = castVector w t ᵥ* A}`. -/
theorem gpvSamplePreIdeal_support_eq_coset {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) :
    (gpvSamplePreIdeal T s hs t).support =
      {e : Fin m → ℤ | castVector w e ᵥ* A = castVector w t ᵥ* A} := by
  ext e
  refine ⟨fun he => gpvSamplePreIdeal_syndrome_eq T s hs rfl he, fun he => ?_⟩
  have hmem : gpvIntToEuclid (e - t) ∈ Submodule.span ℤ (Set.range T.vecs) := by
    rw [T.span_eq]
    refine (mem_gpvKernelLattice_iff A _).mpr ⟨e - t, ?_, rfl⟩
    rw [sub_eq_add_neg, gpvCastVector_add, gpvCastVector_neg, Matrix.add_vecMul, Matrix.neg_vecMul,
      he, add_neg_cancel]
  refine (PMF.mem_support_map_iff _ _ _).mpr ⟨⟨gpvIntToEuclid (e - t), hmem⟩, ?_, ?_⟩
  · rw [sampleD_support]
    trivial
  · simp only [gpvEuclidToInt_intToEuclid, add_sub_cancel]

/-- Idealized support guard: for `m > 0`, untrimmed `gpvSamplePreIdeal` never satisfies a
worst-case infinity-norm bound `∀ e ∈ support, ∀ i, (e i).natAbs ≤ bound`, because its support is
the entire infinite coset `t + Λ_q^⊥(A)`. -/
theorem gpvSamplePreIdeal_not_bounded {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))} (hm : 0 < m)
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ) :
    ¬ ∀ e ∈ (gpvSamplePreIdeal T s hs t).support, ∀ i, (e i).natAbs ≤ bound := by
  intro hall
  let i₀ : Fin m := ⟨0, hm⟩
  let k : ℤ := (bound + (t i₀).natAbs + 1 : ℕ)
  let e : Fin m → ℤ := fun i => if i = i₀ then t i₀ + k * (2 ^ w : ℤ) else t i
  have hsyn : castVector w e ᵥ* A = castVector w t ᵥ* A := by
    have hcast : castVector w e = castVector w t := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        have hq : ((2 ^ w : ℤ) : ZMod (2 ^ w)) = 0 := by
          exact_mod_cast CharP.cast_eq_zero (ZMod (2 ^ w)) (2 ^ w)
        simp [castVector, e, hq]
      · simp [castVector, e, hi]
    rw [hcast]
  have hmem : e ∈ (gpvSamplePreIdeal T s hs t).support := by
    rw [gpvSamplePreIdeal_support_eq_coset]
    exact hsyn
  have hle := hall e hmem i₀
  have hqpos : (1 : ℤ) ≤ (2 ^ w : ℤ) := mod_cast Nat.one_le_two_pow
  have hgt : (bound : ℤ) < e i₀ := by
    simp only [e, ↓reduceIte]
    have ht_le : -((t i₀).natAbs : ℤ) ≤ t i₀ := by omega
    have hk : (bound : ℤ) + (t i₀).natAbs + 1 ≤ k * (2 ^ w : ℤ) := by
      have : (bound : ℤ) + (t i₀).natAbs + 1 = k := by simp [k]
      nlinarith
    linarith
  have hnat : (bound : ℤ) < ((e i₀).natAbs : ℤ) :=
    hgt.trans_le (le_trans (le_abs_self _) (Int.natCast_natAbs _).symm.le)
  omega

end SamplePreCore

/-! ### Idealized bounded `SamplePre`, quantization to `ProbComp`, and `GPVTrapdoor` -/

section BoundedAndTrapdoor

/-- Idealized noncomputable `PMF`-level step: rejection-truncated `gpvSamplePreIdeal` conditioned
on `∀ i, (e i).natAbs ≤ bound`. -/
def gpvSamplePreBoundedIdeal {n m w : ℕ} {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ)
    (ht : ∀ i, (t i).natAbs ≤ bound) : PMF (Fin m → ℤ) :=
  (gpvSamplePreIdeal T s hs t).filter {e | ∀ i, (e i).natAbs ≤ bound}
    ⟨t, ht, by rw [gpvSamplePreIdeal_support_eq_coset]; rfl⟩

/-- Idealized `PMF`-level bounded support guarantee: every output of `gpvSamplePreBoundedIdeal`
satisfies both the syndrome equation and the entrywise bound `|e i| ≤ bound`. -/
theorem gpvSamplePreBoundedIdeal_support {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) {t : Fin m → ℤ} {u : Fin n → ZMod (2 ^ w)}
    (hu : castVector w t ᵥ* A = u) (bound : ℕ) (ht : ∀ i, (t i).natAbs ≤ bound)
    {e : Fin m → ℤ} (he : e ∈ (gpvSamplePreBoundedIdeal T s hs t bound ht).support) :
    castVector w e ᵥ* A = u ∧ ∀ i, (e i).natAbs ≤ bound := by
  supp_cases he [gpvSamplePreBoundedIdeal, PMF.mem_support_filter_iff] with ⟨hbd, hsupp⟩
  exact ⟨gpvSamplePreIdeal_syndrome_eq T s hs hu hsupp, hbd⟩

/-- Idealized `PMF`-level conditioning bound: `gpvSamplePreBoundedIdeal` is within the discarded
tail probability of untrimmed `gpvSamplePreIdeal`. -/
theorem gpvSamplePreBoundedIdeal_closeTo_samplePreIdeal {n m w : ℕ}
    {A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))}
    (T : GPVKernelBasis A) (s : ℝ) (hs : 0 < s) (t : Fin m → ℤ) (bound : ℕ)
    (ht : ∀ i, (t i).natAbs ≤ bound) :
    CloseTo (gpvSamplePreIdeal T s hs t) (gpvSamplePreBoundedIdeal T s hs t bound ht)
      ((gpvSamplePreIdeal T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ) :=
  closeTo_self_filter_of_le _ _ _ le_rfl

private def gpvBoundedPreimageFinset {n m w : ℕ} (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))
    (bound : ℕ) (u : Fin n → ZMod (2 ^ w)) : Finset (Fin m → ℤ) :=
  (intBox (Fin m) bound).filter fun e => castVector w e ᵥ* A = u

@[simp] private theorem gpvMem_boundedPreimageFinset_iff {n m w : ℕ}
    (A : Matrix (Fin m) (Fin n) (ZMod (2 ^ w))) (bound : ℕ) (u : Fin n → ZMod (2 ^ w))
    (e : Fin m → ℤ) :
    e ∈ gpvBoundedPreimageFinset A bound u ↔
      (∀ i, (e i).natAbs ≤ bound) ∧ castVector w e ᵥ* A = u := by
  simp only [gpvBoundedPreimageFinset, Finset.mem_filter, mem_intBox, abs_le]
  exact and_congr_left' (forall_congr' fun _ => ⟨fun _ => by omega, fun _ => by omega⟩)

private def gpvQuantWeight {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (x₀ : α) (N : ℕ) (x : α) : ℕ :=
  ⌊(p x).toReal * N⌋₊ + if x = x₀ then N - ∑ y ∈ S, ⌊(p y).toReal * N⌋₊ else 0

private theorem gpvSum_floor_le {α : Type} (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (N : ℕ) :
    ∑ y ∈ S, ⌊(p y).toReal * N⌋₊ ≤ N := by
  have hsum_real : ∑ y ∈ S, (p y).toReal = 1 := by
    have htsum : ∑' y : α, (p y).toReal = 1 := by
      have hcoe := p.tsum_coe
      ennreal_to_real at hcoe
      exact hcoe
    rw [← htsum, tsum_eq_sum]
    intro y hy
    have h0 : p y = 0 := (p.apply_eq_zero_iff y).mpr fun hsupp => hy (hp hsupp)
    simp [h0]
  have hreal : (∑ y ∈ S, (⌊(p y).toReal * N⌋₊ : ℝ)) ≤ N := by
    calc ∑ y ∈ S, (⌊(p y).toReal * N⌋₊ : ℝ)
        ≤ ∑ y ∈ S, (p y).toReal * N :=
          Finset.sum_le_sum fun y _ =>
            Nat.floor_le (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg N))
      _ = (∑ y ∈ S, (p y).toReal) * N := (Finset.sum_mul _ _ _).symm
      _ = N := by rw [hsum_real, one_mul]
  exact_mod_cast hreal

private theorem gpvSum_quantWeight {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) :
    ∑ y ∈ S, gpvQuantWeight S p x₀ N y = N := by
  have hle := gpvSum_floor_le S p hp N
  simp only [gpvQuantWeight, Finset.sum_add_distrib, Finset.sum_ite_eq', hx₀, ↓reduceIte]
  omega

private def gpvQuantTable {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (x₀ : α) (N : ℕ) : List α :=
  S.toList.flatMap fun x => List.replicate (gpvQuantWeight S p x₀ N x) x

private theorem gpvQuantTable_length {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) :
    (gpvQuantTable S p x₀ N).length = N := by
  rw [gpvQuantTable, List.length_flatMap]
  simp only [List.length_replicate]
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  exact gpvSum_quantWeight S p hp x₀ hx₀ N

private theorem gpvQuantTable_count {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (x₀ : α) (N : ℕ) (x : α) :
    (gpvQuantTable S p x₀ N).count x = if x ∈ S then gpvQuantWeight S p x₀ N x else 0 := by
  rw [gpvQuantTable, List.count_flatMap]
  have hmap : S.toList.map (List.count x ∘ fun y => List.replicate (gpvQuantWeight S p x₀ N y) y) =
      S.toList.map (fun y => if y = x then gpvQuantWeight S p x₀ N y else 0) := by
    refine List.map_congr_left fun y _ => ?_
    dsimp only [Function.comp_def]
    by_cases h : y = x <;> simp [List.count_replicate, h]
  rw [hmap, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  change (∑ y ∈ S, if y = x then gpvQuantWeight S p x₀ N y else 0) = _
  simp

private theorem gpvCard_filter_getElem {α : Type} [DecidableEq α] (l : List α) (x : α) :
    (Finset.univ.filter fun i : Fin l.length => x = l[i.val]).card = l.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [Finset.card_filter]
    change (∑ i : Fin (t.length + 1), if x = (a :: t)[i.val] then 1 else 0) = _
    rw [Fin.sum_univ_succ, List.count_cons, ← ih, Finset.card_filter]
    by_cases h : a = x
    · subst h
      simp
      omega
    · simp [h, Ne.symm h]

private def gpvQuantizePMF {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) :
    ProbComp α :=
  (fun i : Fin (N - 1 + 1) =>
    (gpvQuantTable S p x₀ N)[i.val]'(by
      rw [gpvQuantTable_length S p hp x₀ hx₀ N]
      omega)) <$> ProbComp.unifFin (N - 1)

private theorem gpvEval_quantizePMF_apply {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) (x : α) :
    ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x =
      (if x ∈ S then (gpvQuantWeight S p x₀ N x : ℝ≥0∞) else 0) / (N : ℝ≥0∞) := by
  classical
  let tbl := gpvQuantTable S p x₀ N
  have hlen : tbl.length = N := gpvQuantTable_length S p hp x₀ hx₀ N
  rw [gpvQuantizePMF, ProbComp.eval_map, ProbComp.eval_unifFin, PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.sub_add_cancel hN]
  have hsum : (∑ i : Fin tbl.length, if x = tbl[i.val] then (N : ℝ≥0∞)⁻¹ else 0) =
      (tbl.count x : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, gpvCard_filter_getElem]
  have hfin : (∑ i : Fin (N - 1 + 1),
      if x = tbl[i.val]'(by omega) then (N : ℝ≥0∞)⁻¹ else 0) =
      (tbl.count x : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹ := by
    rw [← hsum]
    refine Fintype.sum_equiv (finCongr (by omega)) _ _ fun i => rfl
  rw [hfin, div_eq_mul_inv, gpvQuantTable_count]
  split_ifs <;> simp

private theorem gpvSupport_quantizePMF_subset {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) :
    (ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN)).support ⊆ (S : Set α) := by
  intro x hx
  by_contra hnot
  have h0 : ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x = 0 := by
    rw [gpvEval_quantizePMF_apply, ite_eq_right (show x ∉ S from hnot), ENNReal.zero_div]
  exact ((PMF.mem_support_iff _ _).mp hx) h0

private theorem gpvCloseTo_quantizePMF {α : Type} [DecidableEq α] (S : Finset α) (p : PMF α)
    (hp : p.support ⊆ (S : Set α)) (x₀ : α) (hx₀ : x₀ ∈ S) (N : ℕ) (hN : 0 < N) :
    CloseTo p (ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN))
      (ENNReal.ofReal ((S.card : ℝ) / (N : ℝ))) := by
  rw [closeTo_iff_tsum_tsub_le]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hterm (x : α) :
      p x - ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x ≤
        if x ∈ S then ENNReal.ofReal (1 / (N : ℝ)) else 0 := by
    by_cases hx : x ∈ S
    · rw [ite_eq_left hx, gpvEval_quantizePMF_apply, ite_eq_left hx]
      have hfl : (p x).toReal * N - 1 ≤ (gpvQuantWeight S p x₀ N x : ℝ) := by
        have h1 := Nat.lt_floor_add_one ((p x).toReal * N)
        have h2 : ⌊(p x).toReal * N⌋₊ ≤ gpvQuantWeight S p x₀ N x := Nat.le_add_right _ _
        cast_linarith
      have hdiv : (p x).toReal - (gpvQuantWeight S p x₀ N x : ℝ) / N ≤ 1 / N := by
        rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hNpos]
        linarith
      have hqeq : (gpvQuantWeight S p x₀ N x : ℝ≥0∞) / (N : ℝ≥0∞) =
          ENNReal.ofReal ((gpvQuantWeight S p x₀ N x : ℝ) / N) := by
        rw [ENNReal.ofReal_div_of_pos hNpos, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
      rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), hqeq,
        ← ENNReal.ofReal_sub _ (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
      exact ENNReal.ofReal_le_ofReal hdiv
    · rw [ite_eq_right hx]
      have h0 : p x = 0 := (p.apply_eq_zero_iff x).mpr fun hsupp => hx (hp hsupp)
      simp [h0]
  calc ∑' x, (p x - ProbComp.eval (gpvQuantizePMF S p hp x₀ hx₀ N hN) x)
      ≤ ∑' x, (if x ∈ S then ENNReal.ofReal (1 / (N : ℝ)) else 0) := tsum_le_tsum hterm
    _ = ∑ x ∈ S, ENNReal.ofReal (1 / (N : ℝ)) := by
        rw [tsum_eq_sum (s := S) (fun x hx => ite_eq_right hx)]
        exact Finset.sum_congr rfl fun x hx => ite_eq_left hx
    _ = ENNReal.ofReal ((S.card : ℝ) / (N : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_one_div]

/-- Trapdoor data `(Abar, R)` for the idealized Micciancio–Peikert `DualRegev.GPVTrapdoor`
(`gpvMPTrapdoorIdeal`). -/
@[ext]
structure GPVMPTrapdoorData (n mbar w : ℕ) where
  /-- Left parity-check matrix block `Abar ∈ ℤ_{2^w}^{n × mbar}`. -/
  Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))
  /-- Short `G`-trapdoor matrix `R ∈ ℤ^{mbar × (n × w)}`. -/
  R : Matrix (Fin mbar) (Fin n × Fin w) ℤ

/-- Idealized noncomputable `DualRegev.GPVTrapdoor` intermediate step backed by `sampleMatrix`,
`sampleTrapdoorMatrix`, `gpvMPFullBasis`, rejection-truncated `gpvSamplePreBoundedIdeal`, and a
noncomputable finite-table `ProbComp` quantizer over the bounded box `(2 * bound + 1) ^ m` at
precision `N > 0` (PPT realization and the MP12 Gram–Schmidt norm bound remain tracked in `#6861`,
`#1213`, and `#640`). -/
def gpvMPTrapdoorIdeal (n mbar w η_R bound N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) :
    DualRegev.GPVTrapdoor n (mbar + n * w) w (GPVMPTrapdoorData n mbar w) where
  trapGen := do
    let Abar ← LWE.sampleMatrix n mbar w
    let R ← sampleTrapdoorMatrix mbar n w η_R
    return (gpvMPToDualRegevMatrix (untaggedMatrix w Abar R), ⟨Abar, R⟩)
  samplePre := fun ⟨Abar, R⟩ u =>
    let A := gpvMPToDualRegevMatrix (untaggedMatrix w Abar R)
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
    if ht : ∀ i, (t i).natAbs ≤ bound then
      let T := gpvMPFullBasis Abar R (mul_one _)
      let p := gpvSamplePreBoundedIdeal T s hs t bound ht
      let S := gpvBoundedPreimageFinset A bound u
      have hu : castVector w t ᵥ* A = u :=
        gpvCastVector_mpInvertSyndrome_vecMul Abar R (mul_one _) u
      gpvQuantizePMF S p
        (fun e he => (gpvMem_boundedPreimageFinset_iff A bound u e).mpr
          (And.symm (gpvSamplePreBoundedIdeal_support T s hs hu bound ht he)))
        t ((gpvMem_boundedPreimageFinset_iff A bound u t).mpr ⟨ht, hu⟩) N hN
    else
      pure t

/-- Key-generation specification of `gpvMPTrapdoorIdeal`: `(gpvMPTrapdoorIdeal ...).trapGen`
samples `Abar` uniformly and `R` from `sampleTrapdoorMatrix`, returning
`(gpvMPToDualRegevMatrix (untaggedMatrix w Abar R), ⟨Abar, R⟩)`. -/
theorem gpvMPTrapdoorIdeal_trapGen (n mbar w η_R bound N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) :
    (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen = do
      let Abar ← LWE.sampleMatrix n mbar w
      let R ← sampleTrapdoorMatrix mbar n w η_R
      return (gpvMPToDualRegevMatrix (untaggedMatrix w Abar R), ⟨Abar, R⟩) := by
  unfold gpvMPTrapdoorIdeal
  rfl

/-- Support characterization of `(gpvMPTrapdoorIdeal ...).trapGen`: `(A, dat)` is supported iff
every entry of `dat.R` has magnitude at most `η_R` and
`A = gpvMPToDualRegevMatrix (untaggedMatrix w dat.Abar dat.R)`. -/
theorem mem_support_gpvMPTrapdoorIdeal_trapGen_iff (n mbar w η_R bound N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : 0 < s)
    (A : Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w)))
    (dat : GPVMPTrapdoorData n mbar w) :
    (A, dat) ∈
        (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).support ↔
      (∀ j p, (dat.R j p).natAbs ≤ η_R) ∧
        A = gpvMPToDualRegevMatrix (untaggedMatrix w dat.Abar dat.R) := by
  rcases dat with ⟨Abar₀, R₀⟩
  simp only [gpvMPTrapdoorIdeal_trapGen, ProbComp.eval_bind, ProbComp.eval_pure,
    LWE.eval_sampleMatrix, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff,
    Cslib.Probability.PMF.mem_support_uniformOfFintype, true_and,
    mem_support_sampleTrapdoorMatrix_iff, Prod.mk.injEq, GPVMPTrapdoorData.mk.injEq]
  exact ⟨fun ⟨Abar, R, hR, hA, hAbar, hR_eq⟩ => by
      subst hAbar hR_eq
      exact ⟨hR, hA⟩,
    fun ⟨hR, hA⟩ => ⟨Abar₀, R₀, hR, hA, rfl, rfl⟩⟩

/-- Idealized `DualRegev.GPVTrapdoor.SamplesShortPreimages` support guarantee: whenever
`max 1 (n * w * η_R) ≤ bound`, the noncomputable finite-table quantized sampler
`gpvMPTrapdoorIdeal` outputs preimages satisfying `castVector w e ᵥ* A = u` and
`∀ i, (e i).natAbs ≤ bound`. -/
theorem gpvMPTrapdoorIdeal_samplesShortPreimages (n mbar w η_R bound N : ℕ) (hN : 0 < N)
    (s : ℝ) (hs : 0 < s) (hbound : max 1 (n * w * η_R) ≤ bound) :
    (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).SamplesShortPreimages bound := by
  intro keys hkeys u e he
  supp_cases hkeys [gpvMPTrapdoorIdeal, LWE.eval_sampleMatrix, mem_support_sampleTrapdoorMatrix_iff]
    with ⟨Abar, R, hR, rfl⟩
  have ht : ∀ i, (gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u i).natAbs ≤
      bound := fun i => (gpvNatAbs_mpInvertSyndrome_le 1 R hR u i).trans hbound
  dsimp only [gpvMPTrapdoorIdeal] at he
  rw [dite_eq_left ht] at he
  have hmem := gpvSupport_quantizePMF_subset _ _ _ _ _ N hN he
  exact And.symm ((gpvMem_boundedPreimageFinset_iff _ bound u e).mp hmem)

/-- Idealized `PMF`-level closeness step: `(gpvMPTrapdoorIdeal ...).samplePre` is within
quantization error `(2 * bound + 1) ^ m / N`, truncation tail of `gpvSamplePreIdeal`, and `SampleD`
smoothing error `1 - ((1 - ε) / (1 + ε)) ^ m` of the exact coset discrete Gaussian
`gpvCosetGaussian` (PPT realization and MP12 Gram–Schmidt norm bound remain tracked in `#6861`,
`#1213`, and `#640`). -/
theorem gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian (n mbar w η_R bound N : ℕ)
    (hN : 0 < N) (s : ℝ) (hs : 0 < s) (hbound : max 1 (n * w * η_R) ≤ bound)
    {A : Matrix (Fin (mbar + n * w)) (Fin n) (ZMod (2 ^ w))}
    {Abar : Matrix (Fin n) (Fin mbar) (ZMod (2 ^ w))}
    {R : Matrix (Fin mbar) (Fin n × Fin w) ℤ}
    (hkeys : (A, ⟨Abar, R⟩) ∈
      (ProbComp.eval (gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).trapGen).support)
    (u : Fin n → ZMod (2 ^ w)) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hη : ∀ i : Fin (mbar + n * w), ZLattice.smoothingParameter ZLattice.intLatticeReal ε ≤
      s / ‖gramSchmidt ℝ (gpvMPFullBasis Abar R (mul_one _)).vecs i‖) :
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u
    let T := gpvMPFullBasis Abar R (mul_one _)
    CloseTo
      (ProbComp.eval ((gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).samplePre ⟨Abar, R⟩ u))
      (gpvCosetGaussian A s hs t)
      (ENNReal.ofReal (((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) / (N : ℝ)) +
        (gpvSamplePreIdeal T s hs t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ bound}ᶜ +
        ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ (mbar + n * w))) := by
  supp_cases hkeys [gpvMPTrapdoorIdeal, LWE.eval_sampleMatrix, mem_support_sampleTrapdoorMatrix_iff]
    with ⟨Abar', R', hR, hA, hdat⟩
  obtain ⟨hAbar, hR_eq⟩ := GPVMPTrapdoorData.mk.inj hdat
  subst hA
  subst hAbar
  subst hR_eq
  intro t T
  have ht : ∀ i, (gpvMPInvertSyndrome (1 : Matrix (Fin n) (Fin n) (ZMod (2 ^ w))) R u i).natAbs ≤
      bound := fun i => (gpvNatAbs_mpInvertSyndrome_le 1 R hR u i).trans hbound
  have hcard : ((gpvBoundedPreimageFinset
      (gpvMPToDualRegevMatrix (untaggedMatrix w Abar R)) bound u).card : ℝ) ≤
      ((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq
      ((card_intBox bound).trans (by simp only [Fintype.card_fin]))
  have hquant : CloseTo
      (ProbComp.eval ((gpvMPTrapdoorIdeal n mbar w η_R bound N hN s hs).samplePre ⟨Abar, R⟩ u))
      (gpvSamplePreBoundedIdeal T s hs t bound ht)
      (ENNReal.ofReal (((2 * bound + 1 : ℕ) ^ (mbar + n * w) : ℝ) / (N : ℝ))) := by
    dsimp only [gpvMPTrapdoorIdeal]
    rw [dite_eq_left ht]
    refine (gpvCloseTo_quantizePMF _ _ _ _ _ N hN).symm.mono ?_
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg N))
  have hfilt := (gpvSamplePreBoundedIdeal_closeTo_samplePreIdeal T s hs t bound ht).symm
  have hcos : CloseTo (gpvSamplePreIdeal T s hs t)
      (gpvCosetGaussian (gpvMPToDualRegevMatrix (untaggedMatrix w Abar R)) s hs t)
      (ENNReal.ofReal (1 - ((1 - ε) / (1 + ε)) ^ (mbar + n * w))) :=
    gpvSamplePreIdeal_closeTo_cosetGaussian T s hs ε hε0 hε1 hη t
  game_trans [gpvSamplePreBoundedIdeal T s hs t bound ht, gpvSamplePreIdeal T s hs t]
    using [hquant, hfilt, hcos]

end BoundedAndTrapdoor

end Cslib.Crypto.LWE.Trapdoor
