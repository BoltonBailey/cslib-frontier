/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Quantum.GentleShadowTomography
import CslibFrontier.Foundations.Quantum.ClassicalShadows
import CslibFrontier.Foundations.Quantum.ClassicalShadows.Stabilizer
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure

/-!
# Classical Shadows Sharpness Boundary Witness

Concrete boundary witness for `CslibFrontier.Foundations.Quantum.ClassicalShadows`:
`O₂ = I⊗Z + Z⊗I + 4(Z⊗Z)` on `|00⟩` attains variance `164 > 162 = 3² · 2⁻² tr(O₂²)`, showing
the `4^k` local shadow-norm factor cannot be sharpened to `3^k` for general `k`-local observables,
while satisfying `localShadow_var_le_hs` (`164 ≤ 288`) and `localShadow_var_le_min_opNorm_sq`.
-/

set_option autoImplicit false
set_option linter.privateModule false

namespace Cslib.Quantum.ClassicalShadowsTest

open Cslib.Quantum Cslib.Probability

private theorem trace_pauliWordMatrix_fin2 (w : Fin 2 → Option PauliBasis) :
    (pauliWordMatrix w).trace = if w = fun _ => none then (2 : ℂ) ^ 2 else 0 := by
  have h := trace_pauliWordMatrix_mul w (fun _ => none)
  have hone : pauliWordMatrix (fun _ : Fin 2 => (none : Option PauliBasis)) = 1 := by
    rw [pauliWordMatrix_def]
    simp only [pauliOpMatrix_none]
    exact qubitTensor_one
  rw [hone, Matrix.mul_one, Fintype.card_fin] at h
  exact h


private def wZI : Fin 2 → Option PauliBasis := ![some .Z, none]
private def wIZ : Fin 2 → Option PauliBasis := ![none, some .Z]
private def wZZ : Fin 2 → Option PauliBasis := ![some .Z, some .Z]

private theorem pauliWeight_fin2 (p0 p1 : Option PauliBasis) :
    pauliWeight ![p0, p1] = (if p0.isSome then 1 else 0) + (if p1.isSome then 1 else 0) := by
  have hfilt :
      pauliSupport ![p0, p1] = Finset.univ.filter fun i : Fin 2 => (![p0, p1] i).isSome := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_pauliSupport]
  rw [pauliWeight_def, hfilt, Finset.card_eq_sum_ones, Finset.sum_filter, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private noncomputable def ket00Density : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pureState (ket (fun _ : Fin 2 => false))

private theorem isDensityMatrix_ket00Density : IsDensityMatrix ket00Density :=
  isDensityMatrix_pureState (norm_ket (fun _ : Fin 2 => false))

private theorem ket00Density_apply (x y : Fin 2 → Bool) :
    ket00Density x y = if x = (fun _ => false) ∧ y = (fun _ => false) then 1 else 0 := by
  rw [ket00Density, pureState_apply, ket_apply, ket_apply]
  by_cases hx : x = fun _ => false <;> by_cases hy : y = fun _ => false
  · rw [ite_eq_left hx, ite_eq_left hy, ite_eq_left ⟨hx, hy⟩, star_one, mul_one]
  · rw [ite_eq_left hx, ite_eq_right hy, ite_eq_right (fun h => hy h.right), star_zero, mul_zero]
  · rw [ite_eq_right hx, ite_eq_left hy, ite_eq_right (fun h => hx h.left), zero_mul]
  · rw [ite_eq_right hx, ite_eq_right hy, ite_eq_right (fun h => hx h.left), zero_mul]

private theorem trace_mul_ket00Density (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) :
    (A * ket00Density).trace = A (fun _ => false) (fun _ => false) := by
  let c : ℂ := A (fun _ => false) (fun _ => false)
  change (A * ket00Density).trace = c
  rw [Matrix.trace]
  have hdiag : ∀ x : Fin 2 → Bool,
      (A * ket00Density).diag x = if x = fun _ => false then c else 0 := by
    intro x
    simp only [Matrix.diag, Matrix.mul_apply, ket00Density_apply]
    by_cases hx : x = fun _ => false
    · subst hx
      rw [ite_eq_left rfl, Finset.sum_eq_single (fun _ => false)]
      · simp only [and_self, ↓reduceIte, mul_one, c]
      · intro y _ hy
        rw [ite_eq_right (fun h => hy h.left), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [ite_eq_right hx]
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [ite_eq_right (fun h => hx h.right), mul_zero]
  simp_rw [hdiag]
  exact (Finset.sum_eq_single_of_mem
    (f := fun x : Fin 2 → Bool => if x = fun _ => false then c else 0)
    (fun _ => false) (Finset.mem_univ _) fun x _ hx => ite_eq_right hx).trans (ite_eq_left rfl)

private noncomputable def obsSharp2 : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ :=
  pauliWordMatrix wIZ + pauliWordMatrix wZI + (4 : ℂ) • pauliWordMatrix wZZ

private theorem isHermitian_obsSharp2 : obsSharp2.IsHermitian := by
  rw [obsSharp2, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_smul, (isHermitian_pauliWordMatrix wIZ).eq,
    (isHermitian_pauliWordMatrix wZI).eq, (isHermitian_pauliWordMatrix wZZ).eq]
  simp only [star_ofNat]

private theorem isKLocal_fin2 (A : Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ) : IsKLocal 2 A := by
  rw [isKLocal_iff]
  refine ⟨Finset.univ, by rw [Finset.card_univ, Fintype.card_fin], ?_⟩
  rw [isSupportedOn_iff]
  intro w ⟨i, hi, _⟩
  exact absurd (Finset.mem_univ i) hi

private theorem trace_obsSharp2 : obsSharp2.trace = 0 := by
  rw [obsSharp2, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul,
    trace_pauliWordMatrix_fin2, trace_pauliWordMatrix_fin2, trace_pauliWordMatrix_fin2]
  have h1 : wIZ ≠ fun _ => none := fun h => by
    have := congr_fun h 1; simp only [wIZ, Matrix.cons_val_one] at this; cases this
  have h2 : wZI ≠ fun _ => none := fun h => by
    have := congr_fun h 0; simp only [wZI, Matrix.cons_val_zero] at this; cases this
  have h3 : wZZ ≠ fun _ => none := fun h => by
    have := congr_fun h 0; simp only [wZZ, Matrix.cons_val_zero] at this; cases this
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
  simp only [smul_zero, add_zero]

private theorem tracelessPart_obsSharp2 : tracelessPart obsSharp2 = obsSharp2 := by
  rw [tracelessPart_eq, trace_obsSharp2, mul_zero, zero_smul, sub_zero]

private theorem trace_sq_obsSharp2 : (obsSharp2 * obsSharp2).trace = 72 := by
  have h12 : wIZ ≠ wZI := fun h => by
    have := congr_fun h 0; simp only [wIZ, wZI, Matrix.cons_val_zero] at this; cases this
  have h13 : wIZ ≠ wZZ := fun h => by
    have := congr_fun h 0; simp only [wIZ, wZZ, Matrix.cons_val_zero] at this; cases this
  have h23 : wZI ≠ wZZ := fun h => by
    have := congr_fun h 1; simp only [wZI, wZZ, Matrix.cons_val_one] at this; cases this
  have hexp : obsSharp2 * obsSharp2 =
      pauliWordMatrix wIZ * pauliWordMatrix wIZ +
      pauliWordMatrix wIZ * pauliWordMatrix wZI +
      (4 : ℂ) • (pauliWordMatrix wIZ * pauliWordMatrix wZZ) +
      pauliWordMatrix wZI * pauliWordMatrix wIZ +
      pauliWordMatrix wZI * pauliWordMatrix wZI +
      (4 : ℂ) • (pauliWordMatrix wZI * pauliWordMatrix wZZ) +
      (4 : ℂ) • (pauliWordMatrix wZZ * pauliWordMatrix wIZ) +
      (4 : ℂ) • (pauliWordMatrix wZZ * pauliWordMatrix wZI) +
      (4 : ℂ) • (4 : ℂ) • (pauliWordMatrix wZZ * pauliWordMatrix wZZ) := by
    rw [obsSharp2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add]
    abel
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_smul, trace_pauliWordMatrix_mul,
    ite_eq_right h12, ite_eq_right h12.symm, ite_eq_right h13, ite_eq_right h13.symm,
    ite_eq_right h23, ite_eq_right h23.symm, ↓reduceIte, Fintype.card_fin, smul_eq_mul]
  norm_num

private theorem shadowEstimator_obsSharp2 (o : ShadowOutcome (Fin 2)) :
    shadowEstimator obsSharp2 o =
      pauliShadowEstimator wIZ o + pauliShadowEstimator wZI o +
        4 * pauliShadowEstimator wZZ o := by
  rw [shadowEstimator_def, obsSharp2, Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    Complex.add_re, Complex.add_re]
  have h4 : ((4 : ℂ) * (pauliWordMatrix wZZ * shadowSnapshot o).trace).re =
      4 * (pauliWordMatrix wZZ * shadowSnapshot o).trace.re := by
    have : (4 : ℂ) = ((4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  rw [h4, ← shadowEstimator_def, ← shadowEstimator_def, ← shadowEstimator_def,
    shadowEstimator_pauliWordMatrix_eq, shadowEstimator_pauliWordMatrix_eq,
    shadowEstimator_pauliWordMatrix_eq]

private theorem expect_obsSharp2_ket00 :
    PMF.expect (shadowPMF ket00Density isDensityMatrix_ket00Density) (shadowEstimator obsSharp2) =
      6 := by
  rw [expect_shadowEstimator, trace_mul_ket00Density]
  simp only [obsSharp2, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    pauliWordMatrix_def, qubitTensor_apply, Fin.prod_univ_two, wIZ, wZI, wZZ,
    Matrix.cons_val_zero, Matrix.cons_val_one, pauliOpMatrix_none,
    pauliOpMatrix_some, pauliBasisMatrix_Z, Matrix.one_apply, pauliZ_apply, ↓reduceIte]
  norm_num

private theorem shadowPMF_ket00_ZZ (s : Fin 2 → Bool) :
    (shadowPMF ket00Density isDensityMatrix_ket00Density ⟨fun _ => .Z, s⟩).toReal =
      if s = fun _ => false then (9 : ℝ)⁻¹ else 0 := by
  rw [shadowPMF_toReal, pauliShadowPOVM_effect, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    trace_mul_ket00Density, qubitTensor_apply, Fin.prod_univ_two, Fintype.card_fin]
  have hcast : (((3 : ℂ) ^ 2)⁻¹) = ((((9 : ℝ)⁻¹ : ℝ) : ℂ)) := by norm_num
  rw [hcast, Complex.re_ofReal_mul]
  simp only [pureState_pauliEigenvec, pauliBasisMatrix_Z, Matrix.smul_apply, Matrix.add_apply,
    Matrix.one_apply, pauliZ_apply, smul_eq_mul, ↓reduceIte]
  by_cases hs : s = fun _ => false
  · subst hs
    rw [ite_eq_left rfl]
    norm_num
  · rw [ite_eq_right hs]
    have hex : s 0 = true ∨ s 1 = true := by
      by_contra h
      push Not at h
      refine hs (funext fun i => ?_)
      fin_cases i
      · exact Bool.eq_false_iff.mpr h.left
      · exact Bool.eq_false_iff.mpr h.right
    rcases hex with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num

private theorem pmfExpect_ket00_cross (g : ShadowOutcome (Fin 2) → ℝ)
    (hsupp : ∀ b s, b ≠ (fun _ => .Z) → g ⟨b, s⟩ = 0) :
    PMF.expect (shadowPMF ket00Density isDensityMatrix_ket00Density) g =
      (9 : ℝ)⁻¹ * g ⟨fun _ => .Z, fun _ => false⟩ := by
  rw [PMF.expect,
    Fintype.sum_equiv (ShadowOutcome.equivProd (Fin 2))
      (fun x => (shadowPMF ket00Density isDensityMatrix_ket00Density x).toReal * g x)
      (fun p => (shadowPMF ket00Density isDensityMatrix_ket00Density ⟨p.1, p.2⟩).toReal *
        g ⟨p.1, p.2⟩)
      (fun _ => by simp),
    Fintype.sum_prod_type, Finset.sum_eq_single (fun _ : Fin 2 => PauliBasis.Z)]
  · rw [Finset.sum_eq_single (fun _ : Fin 2 => false)]
    · rw [shadowPMF_ket00_ZZ, ite_eq_left rfl]
    · intro s _ hs
      rw [shadowPMF_ket00_ZZ, ite_eq_right hs, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hsupp b s hb, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem pauliShadowEstimator_wIZ_ZZ_false :
    pauliShadowEstimator wIZ ⟨fun _ => .Z, fun _ => false⟩ = 3 := by
  rw [pauliShadowEstimator_eq_ite]
  have hmatch : ∀ i : Fin 2, wIZ i = none ∨ wIZ i = some PauliBasis.Z := fun i => by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rw [ite_eq_left hmatch, wIZ, pauliWeight_fin2]
  have hprod : ∏ i ∈ pauliSupport ![none, some PauliBasis.Z], (if false then (-1 : ℝ) else 1) =
      1 := Finset.prod_eq_one fun _ _ => rfl
  rw [hprod]
  norm_num

private theorem pauliShadowEstimator_wZI_ZZ_false :
    pauliShadowEstimator wZI ⟨fun _ => .Z, fun _ => false⟩ = 3 := by
  rw [pauliShadowEstimator_eq_ite]
  have hmatch : ∀ i : Fin 2, wZI i = none ∨ wZI i = some PauliBasis.Z := fun i => by
    fin_cases i
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [ite_eq_left hmatch, wZI, pauliWeight_fin2]
  have hprod : ∏ i ∈ pauliSupport ![some PauliBasis.Z, none], (if false then (-1 : ℝ) else 1) =
      1 := Finset.prod_eq_one fun _ _ => rfl
  rw [hprod]
  norm_num

private theorem pauliShadowEstimator_wZZ_ZZ_false :
    pauliShadowEstimator wZZ ⟨fun _ => .Z, fun _ => false⟩ = 9 := by
  rw [pauliShadowEstimator_eq_ite]
  have hmatch : ∀ i : Fin 2, wZZ i = none ∨ wZZ i = some PauliBasis.Z := fun i => by
    fin_cases i <;> exact Or.inr rfl
  rw [ite_eq_left hmatch, wZZ, pauliWeight_fin2]
  have hprod :
      ∏ i ∈ pauliSupport ![some PauliBasis.Z, some PauliBasis.Z], (if false then (-1 : ℝ) else 1) =
        1 := Finset.prod_eq_one fun _ _ => rfl
  rw [hprod]
  norm_num

private theorem pauliShadowEstimator_mul_eq_zero_of_ne_ZZ
    (w1 w2 : Fin 2 → Option PauliBasis)
    (hZ0 : w1 0 = some .Z ∨ w2 0 = some .Z) (hZ1 : w1 1 = some .Z ∨ w2 1 = some .Z)
    (b : Fin 2 → PauliBasis) (s : Fin 2 → Bool) (hb : b ≠ fun _ => .Z) :
    pauliShadowEstimator w1 ⟨b, s⟩ * pauliShadowEstimator w2 ⟨b, s⟩ = 0 := by
  have hzero : ∀ w i, w i = some .Z → b i ≠ .Z → pauliShadowEstimator w ⟨b, s⟩ = 0 := by
    intro w i hwi hbi
    rw [pauliShadowEstimator_eq_ite]
    refine ite_eq_right fun h => ?_
    rcases h i with hnone | hsome
    · rw [hwi] at hnone; cases hnone
    · rw [hwi] at hsome; exact hbi (Option.some.inj hsome).symm
  have hex : b 0 ≠ .Z ∨ b 1 ≠ .Z := by
    by_contra h
    push Not at h
    refine hb (funext fun i => ?_)
    fin_cases i
    · exact h.left
    · exact h.right
  rcases hex with hb0 | hb1
  · rcases hZ0 with h1 | h2
    · rw [hzero w1 0 h1 hb0, zero_mul]
    · rw [hzero w2 0 h2 hb0, mul_zero]
  · rcases hZ1 with h1 | h2
    · rw [hzero w1 1 h1 hb1, zero_mul]
    · rw [hzero w2 1 h2 hb1, mul_zero]

private theorem test_obsSharp2_ket00_sharpness_witness :
    let p := shadowPMF ket00Density isDensityMatrix_ket00Density
    PMF.expect p (shadowEstimator obsSharp2) = 6 ∧
      PMF.expect p (fun o => (shadowEstimator obsSharp2 o) ^ 2) = 200 ∧
      PMF.variance p (shadowEstimator obsSharp2) = 164 ∧
      (3 : ℝ) ^ 2 * ((obsSharp2 * obsSharp2).trace.re / (2 : ℝ) ^ 2) <
        PMF.variance p (shadowEstimator obsSharp2) ∧
      PMF.variance p (shadowEstimator obsSharp2) ≤
        (4 : ℝ) ^ 2 * ((2 : ℝ) ^ Fintype.card (Fin 2))⁻¹ *
          (tracelessPart obsSharp2 * tracelessPart obsSharp2).trace.re ∧
      (4 : ℝ) ^ 2 * ((2 : ℝ) ^ Fintype.card (Fin 2))⁻¹ *
          (tracelessPart obsSharp2 * tracelessPart obsSharp2).trace.re = 288 ∧
      PMF.variance p (shadowEstimator obsSharp2) ≤
        (4 : ℝ) ^ 2 *
          min (‖Matrix.toEuclideanCLM (𝕜 := ℂ) (tracelessPart obsSharp2)‖ ^ 2)
            (‖Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2‖ ^ 2) := by
  let p := shadowPMF ket00Density isDensityMatrix_ket00Density
  have hIZ2 : PMF.expect p (fun o => (pauliShadowEstimator wIZ o) ^ 2) = 3 := by
    rw [pauliShadow_secondMoment_eq, wIZ, pauliWeight_fin2]; norm_num
  have hZI2 : PMF.expect p (fun o => (pauliShadowEstimator wZI o) ^ 2) = 3 := by
    rw [pauliShadow_secondMoment_eq, wZI, pauliWeight_fin2]; norm_num
  have hZZ2 : PMF.expect p (fun o => (pauliShadowEstimator wZZ o) ^ 2) = 9 := by
    rw [pauliShadow_secondMoment_eq, wZZ, pauliWeight_fin2]; norm_num
  have hIZ_ZI : PMF.expect p (fun o => pauliShadowEstimator wIZ o * pauliShadowEstimator wZI o) =
      1 := by
    rw [pmfExpect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wIZ wZI (Or.inr rfl) (Or.inl rfl) b s hb]
    rw [pauliShadowEstimator_wIZ_ZZ_false, pauliShadowEstimator_wZI_ZZ_false]
    norm_num
  have hIZ_ZZ : PMF.expect p (fun o => pauliShadowEstimator wIZ o * pauliShadowEstimator wZZ o) =
      3 := by
    rw [pmfExpect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wIZ wZZ (Or.inr rfl) (Or.inl rfl) b s hb]
    rw [pauliShadowEstimator_wIZ_ZZ_false, pauliShadowEstimator_wZZ_ZZ_false]
    norm_num
  have hZI_ZZ : PMF.expect p (fun o => pauliShadowEstimator wZI o * pauliShadowEstimator wZZ o) =
      3 := by
    rw [pmfExpect_ket00_cross _ fun b s hb =>
      pauliShadowEstimator_mul_eq_zero_of_ne_ZZ wZI wZZ (Or.inl rfl) (Or.inr rfl) b s hb]
    rw [pauliShadowEstimator_wZI_ZZ_false, pauliShadowEstimator_wZZ_ZZ_false]
    norm_num
  have hsq : PMF.expect p (fun o => (shadowEstimator obsSharp2 o) ^ 2) = 200 := by
    have hpoint : ∀ o, (p o).toReal * (shadowEstimator obsSharp2 o) ^ 2 =
        (p o).toReal * (pauliShadowEstimator wIZ o) ^ 2 +
        (p o).toReal * (pauliShadowEstimator wZI o) ^ 2 +
        16 * ((p o).toReal * (pauliShadowEstimator wZZ o) ^ 2) +
        2 * ((p o).toReal * (pauliShadowEstimator wIZ o * pauliShadowEstimator wZI o)) +
        8 * ((p o).toReal * (pauliShadowEstimator wIZ o * pauliShadowEstimator wZZ o)) +
        8 * ((p o).toReal * (pauliShadowEstimator wZI o * pauliShadowEstimator wZZ o)) := by
      intro o
      rw [shadowEstimator_obsSharp2]
      ring
    rw [PMF.expect]
    simp_rw [hpoint, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [PMF.expect] at hIZ2 hZI2 hZZ2 hIZ_ZI hIZ_ZZ hZI_ZZ
    linarith
  have hvar : PMF.variance p (shadowEstimator obsSharp2) = 164 := by
    rw [PMF.variance_eq_expect_sq_sub_sq, hsq, expect_obsSharp2_ket00]
    norm_num
  refine ⟨expect_obsSharp2_ket00, hsq, hvar, ?_,
    localShadow_var_le_hs ket00Density isDensityMatrix_ket00Density obsSharp2
      isHermitian_obsSharp2 (isKLocal_fin2 obsSharp2), ?_,
    localShadow_var_le_min_opNorm_sq ket00Density isDensityMatrix_ket00Density obsSharp2
      isHermitian_obsSharp2 (isKLocal_fin2 obsSharp2)⟩
  · rw [hvar, trace_sq_obsSharp2]
    norm_num
  · rw [tracelessPart_obsSharp2, trace_sq_obsSharp2, Fintype.card_fin]
    norm_num

/-- Same oblivious `(r, K)` / `(r, Kloc)` schedules (`shadowMedianRounds` and `shadowBatchSize`)
apply simultaneously across distinct quantum states (`ket00Density` and `ket11`) and distinct
observable lists for both `pauliShadow_sampleComplexity` and `localShadow_sampleComplexity`. -/
private theorem test_oblivious_shadow_schedule :
    let r := shadowMedianRounds 2 (1 / 10)
    let K := shadowBatchSize ((3 : ℝ) ^ 2) (1 / 2)
    let ket11 := pureState (ket (fun _ : Fin 2 => true))
    let hket11 : IsDensityMatrix ket11 := isDensityMatrix_pureState (norm_ket _)
    let w1 : Fin 2 → (Fin 2 → Option PauliBasis) := ![wIZ, wZI]
    let w2 : Fin 2 → (Fin 2 → Option PauliBasis) := ![wZZ, wIZ]
    let o1 : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := ![obsSharp2, obsSharp2]
    let o2 : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := ![pauliWordMatrix wZZ, obsSharp2]
    let B := max 1 (max ‖Matrix.toEuclideanCLM (𝕜 := ℂ) obsSharp2‖
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (pauliWordMatrix wZZ)‖)
    let Kloc := shadowBatchSize ((4 : ℝ) ^ 2 * B ^ 2) (1 / 2)
    1 ≤ r ∧ 1 ≤ K ∧ 1 ≤ Kloc ∧
      ((medianOfMeansPMF (shadowPMF ket00Density isDensityMatrix_ket00Density) r K).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (pauliShadowEstimator (w1 m)) ω -
            (pauliWordMatrix (w1 m) * ket00Density).trace.re|}).toReal ≤ 1 / 10 ∧
      ((medianOfMeansPMF (shadowPMF ket11 hket11) r K).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (pauliShadowEstimator (w2 m)) ω -
            (pauliWordMatrix (w2 m) * ket11).trace.re|}).toReal ≤ 1 / 10 ∧
      (2 * r * K : ℝ) ≤ 84 * (3 : ℝ) ^ 2 * Real.log ((2 : ℝ) / (1 / 10)) / (1 / 2) ^ 2 ∧
      ((medianOfMeansPMF (shadowPMF ket00Density isDensityMatrix_ket00Density) r
          Kloc).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (shadowEstimator (o1 m)) ω -
            (o1 m * ket00Density).trace.re|}).toReal ≤ 1 / 10 ∧
      ((medianOfMeansPMF (shadowPMF ket11 hket11) r Kloc).toOuterMeasure
        {ω | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (shadowEstimator (o2 m)) ω -
            (o2 m * ket11).trace.re|}).toReal ≤ 1 / 10 ∧
      (2 * r * Kloc : ℝ) ≤
        84 * ((4 : ℝ) ^ 2 * B ^ 2) * Real.log ((2 : ℝ) / (1 / 10)) / (1 / 2) ^ 2 := by
  intro r K ket11 hket11 w1 w2 o1 o2 B Kloc
  have hw1 : ∀ m : Fin 2, pauliWeight (w1 m) ≤ 2 := fun m => by
    fin_cases m <;> simp [w1, wIZ, wZI, pauliWeight_fin2]
  have hw2 : ∀ m : Fin 2, pauliWeight (w2 m) ≤ 2 := fun m => by
    fin_cases m <;> simp [w2, wZZ, wIZ, pauliWeight_fin2]
  have hp1 := pauliShadow_sampleComplexity ket00Density isDensityMatrix_ket00Density w1 hw1
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hp2 := pauliShadow_sampleComplexity ket11 hket11 w2 hw2
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hB1 : ∀ m : Fin 2, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (o1 m)‖ ≤ B := fun m => by
    fin_cases m <;> exact (le_max_left _ _).trans (le_max_right _ _)
  have hB2 : ∀ m : Fin 2, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (o2 m)‖ ≤ B := fun m => by
    fin_cases m
    · exact (le_max_right _ _).trans (le_max_right _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)
  have hl1 := localShadow_sampleComplexity ket00Density isDensityMatrix_ket00Density o1
    (fun m => by fin_cases m <;> exact isHermitian_obsSharp2) (fun m => isKLocal_fin2 _)
    hB1 (by norm_num : (0 : ℝ) < 1 / 2) (le_trans (by norm_num) (le_max_left _ _))
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  have hl2 := localShadow_sampleComplexity ket11 hket11 o2
    (fun m => by
      fin_cases m
      · exact isHermitian_pauliWordMatrix wZZ
      · exact isHermitian_obsSharp2)
    (fun m => isKLocal_fin2 _)
    hB2 (by norm_num : (0 : ℝ) < 1 / 2) (le_trans (by norm_num) (le_max_left _ _))
    (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num)
  exact ⟨one_le_shadowMedianRounds _ _, one_le_shadowBatchSize _ _, one_le_shadowBatchSize _ _,
    hp1.1, hp2.1, hp1.2, hl1.1, hl2.1, hl1.2⟩

/-! ### General Unitary Ensemble, Stabilizer 3-Design, and Gentle Tomography Witnesses -/

section ExtensionsTests

open scoped MatrixOrder ComplexOrder

private theorem test_general_shadowEnsemble_and_pauli_bridge :
    pauliMeasurementUnitary .X ∈ Matrix.unitaryGroup Bool ℂ ∧
      pauliMeasurementUnitary .Z ∈ Matrix.unitaryGroup Bool ℂ ∧
      pauliMeasurementUnitary .X ≠ pauliMeasurementUnitary .Z ∧
      (pauliShadowEnsemble (Fin 2)).IsTomographicallyComplete ∧
      (pauliShadowEnsemble (Fin 2)).shadowNormSq (pauliShadowInvLinear (Fin 2))
        (tracelessPart (pauliWordMatrix wIZ)) ≤ 3 ∧
      2 ≤ pauliSixStateDesign.shadowNormSq (tracelessPart (pauliBasisMatrix .Z)) ∧
      pauliSixStateDesign.shadowNormSq (tracelessPart (pauliBasisMatrix .Z)) ≤ 6 := by
  have hneq : pauliMeasurementUnitary .X ≠ pauliMeasurementUnitary .Z := by
    intro hXZ
    have hconj : pureState (pauliEigenvec .X false) = pureState (pauliEigenvec .Z false) := by
      rw [← pauliMeasurementUnitary_conj_single .X false, hXZ,
        pauliMeasurementUnitary_conj_single .Z false]
    have hEntry := congrFun (congrFun hconj false) true
    simp only [pureState_pauliEigenvec, pauliBasisMatrix_X, pauliBasisMatrix_Z, ↓reduceIte,
      Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, pauliX_apply, pauliZ_apply,
      smul_eq_mul, Bool.false_eq_true] at hEntry
    norm_num at hEntry
  have hnorm_pauli :
      (pauliShadowEnsemble (Fin 2)).shadowNormSq (pauliShadowInvLinear (Fin 2))
        (tracelessPart (pauliWordMatrix wIZ)) ≤ 3 := by
    have h := pauliShadowEnsemble_shadowNormSq_pauliWord_le wIZ (k := 1)
      (by simp [wIZ, pauliWeight_fin2])
    simpa only [pow_one] using h
  have htp : tracelessPart (pauliBasisMatrix .Z) = pauliBasisMatrix .Z := by
    rw [tracelessPart_eq, trace_pauliBasisMatrix, mul_zero, zero_smul, sub_zero]
  have htr : (tracelessPart (pauliBasisMatrix .Z) * tracelessPart (pauliBasisMatrix .Z)).trace.re =
      2 := by
    rw [htp, trace_pauliBasisMatrix_mul]
    simp
  have hlow := pauliSixStateDesign.trace_sq_tracelessPart_le_shadowNormSq
    (pauliBasisMatrix_isHermitian .Z)
  have hhigh := pauliSixStateDesign.shadowNormSq_tracelessPart_le
    (pauliBasisMatrix_isHermitian .Z)
  rw [htr] at hlow hhigh
  exact ⟨pauliMeasurementUnitary_mem .X, pauliMeasurementUnitary_mem .Z, hneq,
    pauliShadowEnsemble_isTomographicallyComplete (Fin 2), hnorm_pauli, hlow, by linarith⟩

private theorem test_stabilizer_shadow_witness :
    let o : Fin 2 → Matrix (Fin 2 → Bool) (Fin 2 → Bool) ℂ := ![pauliWordMatrix wIZ, obsSharp2]
    let r := shadowMedianRounds 2 (1 / 10)
    let K := shadowBatchSize (3 * 72) (1 / 2)
    (stabilizerStatesProjective3Design 2).shadowNormSq (tracelessPart obsSharp2) ≤ 216 ∧
      (∑ L : UnitStabilizerLabel 2,
          (stabilizerStatesProjective3Design 2).toPOVM.densityProb ket00Density L *
            ((obsSharp2 * (stabilizerStatesProjective3Design 2).snapshot L).trace.re -
              (obsSharp2 * ket00Density).trace.re) ^ 2) ≤ 216 ∧
      ((medianOfMeansPMF ((stabilizerStatesProjective3Design 2).toPOVM.measureDensity
          ket00Density isDensityMatrix_ket00Density) r K).toOuterMeasure
        {x | ∃ m : Fin 2,
          (1 / 2 : ℝ) < |medianOfMeans (fun L =>
              (o m * (stabilizerStatesProjective3Design 2).snapshot L).trace.re) x -
            (o m * ket00Density).trace.re|}).toReal ≤ 1 / 10 ∧
      (2 * r * K : ℝ) ≤ 252 * 72 * Real.log ((2 : ℝ) / (1 / 10)) / (1 / 2) ^ 2 := by
  intro o r K
  have hsn : (stabilizerStatesProjective3Design 2).shadowNormSq
      (tracelessPart obsSharp2) ≤ 216 := by
    have h := stabilizerShadow_shadowNormSq_le 2 isHermitian_obsSharp2
    have htr : (tracelessPart obsSharp2 * tracelessPart obsSharp2).trace.re = 72 := by
      rw [tracelessPart_obsSharp2, trace_sq_obsSharp2]
      norm_num
    linarith
  have hvar := stabilizerShadow_var_le 2 isDensityMatrix_ket00Density isHermitian_obsSharp2
  have htr : (tracelessPart obsSharp2 * tracelessPart obsSharp2).trace.re = 72 := by
    rw [tracelessPart_obsSharp2, trace_sq_obsSharp2]
    norm_num
  have hB : ∀ m : Fin 2, (tracelessPart (o m) * tracelessPart (o m)).trace.re ≤ 72 := fun m => by
    fin_cases m <;> dsimp [o]
    · have hw : tracelessPart (pauliWordMatrix wIZ) = pauliWordMatrix wIZ := by
        rw [tracelessPart_eq, trace_pauliWordMatrix_fin2, ite_eq_right (fun h => by
          have := congr_fun h 1; simp [wIZ] at this)]
        simp
      rw [hw, trace_pauliWordMatrix_mul, ite_eq_left rfl, Fintype.card_fin]
      norm_num
    · rw [htr]
  have hO : ∀ m : Fin 2, (o m).IsHermitian := fun m => by
    fin_cases m
    · exact isHermitian_pauliWordMatrix wIZ
    · exact isHermitian_obsSharp2
  have hsc := stabilizerShadow_sampleComplexity 2 ket00Density isDensityMatrix_ket00Density o hO hB
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num) (by norm_num)
  exact ⟨hsn, by linarith, hsc.1, hsc.2⟩

private theorem convex_effect_isEffect {Λ : Matrix Bool Bool ℂ}
    (hΛ : Λ.PosSemidef ∧ (1 - Λ).PosSemidef) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (c • Λ + (1 - c) • (1 : Matrix Bool Bool ℂ)).PosSemidef ∧
      (1 - (c • Λ + (1 - c) • (1 : Matrix Bool Bool ℂ))).PosSemidef := by
  refine ⟨(hΛ.1.smul hc0).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hc1)), ?_⟩
  have h1 : 1 - (c • Λ + (1 - c) • (1 : Matrix Bool Bool ℂ)) = c • (1 - Λ) := by
    ext a b
    simp [Matrix.sub_apply, Matrix.one_apply, Complex.real_smul]
    split_ifs <;> ring
  rw [h1]
  exact hΛ.2.smul hc0

private theorem test_sequential_gentle_measurement_boundaries :
    let e0 := pureState (pauliEigenvec .Z false)
    let e1 := pureState (pauliEigenvec .Z true)
    let eP := pureState (pauliEigenvec .X false)
    let Λ₁ := (1 / 20 : ℝ) • e0 + (19 / 20 : ℝ) • (1 : Matrix Bool Bool ℂ)
    let Λ₂ := (1 / 20 : ℝ) • eP + (19 / 20 : ℝ) • (1 : Matrix Bool Bool ℂ)
    seqAcceptProb [e1, e0] e0 = 0 ∧
      Λ₁ * Λ₂ ≠ Λ₂ * Λ₁ ∧
      0 < seqAcceptProb [Λ₁, Λ₂] e0 ∧
      IsDensityMatrix (postMeasureSeq [Λ₁, Λ₂] e0) ∧
      traceDistance e0 (postMeasureSeq [Λ₁, Λ₂] e0) ≤ 4 * Real.sqrt (1 / 20) ∧
      (2 : ℝ)⁻¹ * seqAcceptProb [Λ₁, Λ₂] e0 ≤
        seqAcceptProb [Λ₁, Λ₂] ((2 : ℂ)⁻¹ • (1 : Matrix Bool Bool ℂ)) := by
  intro e0 e1 eP Λ₁ Λ₂
  have he0 : IsDensityMatrix e0 := isDensityMatrix_pureState (norm_pauliEigenvec .Z false)
  have he1 : IsDensityMatrix e1 := isDensityMatrix_pureState (norm_pauliEigenvec .Z true)
  have heP : IsDensityMatrix eP := isDensityMatrix_pureState (norm_pauliEigenvec .X false)
  have he0_eff : e0.PosSemidef ∧ (1 - e0).PosSemidef :=
    ⟨he0.posSemidef, isDensityMatrix_posSemidef_one_sub he0⟩
  have he1_eff : e1.PosSemidef ∧ (1 - e1).PosSemidef :=
    ⟨he1.posSemidef, isDensityMatrix_posSemidef_one_sub he1⟩
  have heP_eff : eP.PosSemidef ∧ (1 - eP).PosSemidef :=
    ⟨heP.posSemidef, isDensityMatrix_posSemidef_one_sub heP⟩
  have h19 : (19 / 20 : ℝ) = 1 - 1 / 20 := by norm_num
  have hΛ₁ : Λ₁.PosSemidef ∧ (1 - Λ₁).PosSemidef := by
    change ((1 / 20 : ℝ) • e0 + (19 / 20 : ℝ) • (1 : Matrix Bool Bool ℂ)).PosSemidef ∧
      (1 - ((1 / 20 : ℝ) • e0 + (19 / 20 : ℝ) • (1 : Matrix Bool Bool ℂ))).PosSemidef
    rw [h19]
    exact convex_effect_isEffect he0_eff (by norm_num) (by norm_num)
  have hΛ₂ : Λ₂.PosSemidef ∧ (1 - Λ₂).PosSemidef := by
    change ((1 / 20 : ℝ) • eP + (19 / 20 : ℝ) • (1 : Matrix Bool Bool ℂ)).PosSemidef ∧
      (1 - ((1 / 20 : ℝ) • eP + (19 / 20 : ℝ) • (1 : Matrix Bool Bool ℂ))).PosSemidef
    rw [h19]
    exact convex_effect_isEffect heP_eff (by norm_num) (by norm_num)
  have hzero : seqAcceptProb [e1, e0] e0 = 0 := by
    rw [seqAcceptProb_cons he0.posSemidef he1.posSemidef]
    have htr0 : (e1 * e0).trace.re = 0 := by
      simp [e0, e1, pureState_pauliEigenvec, pauliBasisMatrix_Z, Matrix.trace, Matrix.mul_apply]
    rw [htr0, zero_mul]
  have hnc : Λ₁ * Λ₂ ≠ Λ₂ * Λ₁ := by
    intro h
    have hEntry := congrFun (congrFun h false) true
    simp only [Λ₁, Λ₂, e0, eP, pureState_pauliEigenvec, pauliBasisMatrix_Z, pauliBasisMatrix_X,
      Matrix.mul_apply, Fintype.sum_bool, Matrix.add_apply, Matrix.smul_apply,
      Complex.real_smul] at hEntry
    norm_num [pauliZ_apply, pauliX_apply] at hEntry
  have htr1 : 1 - (1 / 40 : ℝ) ≤ (Λ₁ * e0).trace.re := by
    have : (Λ₁ * e0).trace.re = 1 := by
      simp [Λ₁, e0, pureState_pauliEigenvec, pauliBasisMatrix_Z, Matrix.trace, Matrix.mul_apply,
        Complex.real_smul]
      norm_num
    linarith
  have htr2 : 1 - (1 / 40 : ℝ) ≤ (Λ₂ * e0).trace.re := by
    have : (Λ₂ * e0).trace.re = 39 / 40 := by
      simp [Λ₂, e0, eP, pureState_pauliEigenvec, pauliBasisMatrix_Z, pauliBasisMatrix_X,
        Matrix.trace, Matrix.mul_apply, Complex.real_smul]
      norm_num
    linarith
  have hg := traceDistance_postMeasureSeq_le_of_uniform_gentle he0 [Λ₁, Λ₂]
    (fun Λ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption)
    (fun Λ h => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> assumption)
    (by norm_num : 4 * (([Λ₁, Λ₂] : List _).length : ℝ) * (1 / 40) < 1)
  have hinv := seqAcceptProb_invCard_smul_one_ge he0 [Λ₁, Λ₂]
  rw [Fintype.card_bool, Nat.cast_ofNat] at hinv
  have htd := hg.2.2.2
  rw [show (([Λ₁, Λ₂] : List _).length : ℝ) * (1 / 40) = 1 / 20 by norm_num] at htd
  exact ⟨hzero, hnc, hg.1, hg.2.1, htd, hinv⟩

private theorem test_aaronson_promise_and_postselect_witness :
    let e0 := pureState (pauliEigenvec .Z false)
    let e1 := pureState (pauliEigenvec .Z true)
    let k := aaronsonShadowCopies 2 (1 / 2) (1 / 2)
    let A (m : Fin 2) := thresholdEffect k (![e0, e1] m) fun b =>
      (1 - (1 / 2 : ℝ) / 2) * k ≤ ((Finset.univ.filter fun t => b t = true).card : ℝ)
    let Λs := List.ofFn fun m : Fin 2 =>
      if (1 : ℝ) ≤ (![e0, e1] m * e0).trace.re then A m else 1 - A m
    1 - (1 / 2 : ℝ) ≤ seqAcceptProb Λs (productDensity fun _ => e0) ∧
      (k : ℝ) ≤ 12 * Real.log ((2 : ℝ) / (1 / 2)) / (1 / 2) ^ 2 ∧
      traceDistance (productDensity fun _ => e0)
          (postMeasureSeq Λs (productDensity fun _ => e0)) ≤
        2 * (1 / 2 : ℝ) / Real.sqrt 2 ∧
      (([(e0, true)] : List (Matrix Bool Bool ℂ × Bool)).length : ℝ) ≤
        5 * ((128 : ℝ) * Real.log 2 + Real.log 2) / 1 := by
  intro e0 e1 k A Λs
  have he0 : IsDensityMatrix e0 := isDensityMatrix_pureState (norm_pauliEigenvec .Z false)
  have he1 : IsDensityMatrix e1 := isDensityMatrix_pureState (norm_pauliEigenvec .Z true)
  have hE : ∀ m : Fin 2, (![e0, e1] m).PosSemidef ∧ (1 - ![e0, e1] m).PosSemidef := fun m => by
    fin_cases m
    · exact ⟨he0.posSemidef, isDensityMatrix_posSemidef_one_sub he0⟩
    · exact ⟨he1.posSemidef, isDensityMatrix_posSemidef_one_sub he1⟩
  have hprom : ∀ m : Fin 2, (1 : ℝ) ≤ (![e0, e1] m * e0).trace.re ∨
      (![e0, e1] m * e0).trace.re ≤ 1 - (1 / 2 : ℝ) := fun m => by
    fin_cases m <;> dsimp
    · left
      have : (e0 * e0).trace.re = 1 := by
        simp [e0, pureState_pauliEigenvec, pauliBasisMatrix_Z, Matrix.trace, Matrix.mul_apply]
        norm_num
      linarith
    · right
      have : (e1 * e0).trace.re = 0 := by
        simp [e0, e1, pureState_pauliEigenvec, pauliBasisMatrix_Z, Matrix.trace, Matrix.mul_apply]
      linarith
  have hp := aaronson_gentleShadowTomography_promise e0 he0 (M := 2)
    ![e0, e1] hE (fun _ => 1) (ε := 1 / 2) (δ := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hprom
  have hm : IsAaronsonMistakeSeq 128 (1 : ℝ) e0 [(e0, true)]
      ((Fintype.card (Fin 128 → Bool) : ℂ)⁻¹ •
        (1 : Matrix (Fin 128 → Bool) (Fin 128 → Bool) ℂ)) := by
    refine ⟨?_, trivial⟩
    have havg : avgMarginalAccept 128 e0 ((Fintype.card (Fin 128 → Bool) : ℂ)⁻¹ •
        (1 : Matrix (Fin 128 → Bool) (Fin 128 → Bool) ℂ)) = 1 / 2 := by
      rw [avgMarginalAccept_invCard_smul_one (by norm_num) e0, he0.trace_eq_one,
        Fintype.card_bool]
      norm_num
    simp only [↓reduceIte, havg]
    have htr : (e0 * e0).trace.re = 1 := by
      simp [e0, pureState_pauliEigenvec, pauliBasisMatrix_Z, Matrix.trace, Matrix.mul_apply]
      norm_num
    linarith
  refine ⟨hp.1, hp.2.1, hp.2.2 (by norm_num), ?_⟩
  have hps := aaronson_postSelectShadowTomography_rounds_le he0 (q := 128) (by norm_num)
    [(e0, true)] (fun p h => by
      cases List.mem_singleton.mp h
      exact ⟨he0.posSemidef, isDensityMatrix_posSemidef_one_sub he0⟩)
    (ε := 1) (by norm_num) le_rfl hm ?_
  · simpa using hps
  · simp only [List.length_singleton, Nat.cast_one, mul_one, one_pow]
    have hexp16 : (16 : ℝ) ≤ Real.exp 16 := by linarith [Real.add_one_le_exp (16 : ℝ)]
    rw [show -(↑(128 : ℕ) : ℝ) / 8 = -(16 : ℝ) by norm_num, Real.exp_neg]
    calc (16 : ℝ) * (Real.exp 16)⁻¹ ≤ 16 * (16 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hexp16) (by norm_num)
      _ = 1 := by norm_num

end ExtensionsTests

end Cslib.Quantum.ClassicalShadowsTest
