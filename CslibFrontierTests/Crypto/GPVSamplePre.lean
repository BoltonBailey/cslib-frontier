/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Crypto.Computational.GPVIBE.KeyGenReconciliation
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import CslibFrontier.Foundations.Data.Nat.Log
import CslibFrontier.Foundations.Probability.Gaussian.CenteredTail
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Checked witnesses for Micciancio–Peikert `SamplePre`

Exercises:
* Asymmetric non-zero matrix (`n = 1`, `mbar = 2`, `w = 2`) witness for `gpvMPToDualRegevMatrix`
  and `gpvMPInvertSyndrome`;
* Non-vacuous `gpvSamplePreIdeal_closeTo_cosetGaussian` (`< 1 / 4`) and closed non-vacuous
  `gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian` witness (`n = 1`, `mbar = 1`, `w = 2`,
  `Abar = 0`, `R = 0`, `u = 0`, `s = 6`, `bound = 15`, `N = 1000000`, `ε = 1 / 16`, discharging
  `hkeys` via `mem_support_gpvMPTrapdoorIdeal_trapGen_iff` and `hη` via `gpvMPFullBasis_vecs`,
  bounding the full three-term error strictly below `7 / 10 < 1`);
* Jointly valid concrete fixed-parameter witness (`n = 1`, `mbar = 30`, `w = 20`, `η_R = 1`,
  `η = 1`, `s = 220`, `bound = 1760`, `N = 100 * (2 * 1760 + 1) ^ 50`, `ε = (1 / 2) ^ 14`,
  `ID = Fin 2`) certifying `gpvMPTrapdoorIdeal_correct` at nonzero noise alongside `< 1` bounds on
  the full non-LWE sum `gpvIBEConcreteError 1 1 ... 0 < 1` (at `q₁ + q₂ = 2 ≥ 1`) and
  `50 * gpvSampleZCoordError < 1`, plus `gpvMPTrapdoorIdeal_advantage_le_concreteError`;
* Jointly valid growing-`(n κ, w κ)` polynomial-modulus asymptotic witnesses (`n κ = 1 + κ`,
  `w κ = 21 + 7 * Nat.clog 2 (κ + 1)`, so `q κ = 2 ^ w κ = Θ((1 + κ) ^ 7)` and
  `q κ / η κ = Θ((1 + κ) ^ 6)` with `η κ = κ + 1`, arbitrary `ID : Type`) certifying
  `gpvMPTrapdoorIdeal_correct` at every `κ` alongside both
  `exists_controlProfile_gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin` and
  `gpvMPTrapdoorIdeal_negligible_of_decisionLWE` (note power-of-two centered-binomial
  `DecisionLWE` is assumed, not proved), plus negative boundary witnesses (`w = 0`, `η = 0`);
* Concrete `KeyGenReconciliation` positive distinct-`Extract` equivalence,
  deterministic-`samplePre`, `gpvDedupExtractAdv` deduplicated-adversary-only corollary
  (`gpvMPTrapdoorIdeal_stateless_dedupExtractAdv_advantage_le_concreteError`, NOT unrestricted
  stateless IND-ID-CPA security), negative repeated-`Extract` IND-ID-CPA attack witness
  (`advantage_gpvIBEStatelessGame_repeatExtractAttack_ge` vs.
  `advantage_gpvIBEStatelessGame_dedupExtractAdv_repeatExtractAttack_eq_zero`), and jointly
  decryptable `η = 1` `gpvMPTrapdoorIdeal_stateless_ne_memoized` 2-query separation witness
  (`n = 1`, `mbar = 30`, `w = 20`, `η_R = 1`, `s = 220`, `bound = 1760`,
  `N = 100 * (2 * 1760 + 1) ^ 50`, `ε = (1 / 2) ^ 14`).
-/

set_option linter.privateModule false

open Cslib Cslib.Algorithms.LatticeReduction Cslib.Crypto Cslib.Crypto.LWE.Trapdoor
open Cslib.Probability
open scoped _root_.Matrix

section

/-- Asymmetric non-zero matrix witness (`n = 1`, `mbar = 2`, `w = 2`): verifies
`gpvMPToDualRegevMatrix` column-to-row orientation (`4 × 1`) and `gpvMPInvertSyndrome`. -/
example :
    let Abar : Matrix (Fin 1) (Fin 2) (ZMod (2 ^ 2)) := Matrix.of ![![1, 3]]
    let R : Matrix (Fin 2) (Fin 1 × Fin 2) ℤ := fun j p =>
      if j.val = 0 ∧ p.2.val = 0 then 1 else if j.val = 1 ∧ p.2.val = 1 then -1 else 0
    let A := gpvMPToDualRegevMatrix (untaggedMatrix 2 Abar R)
    let u : Fin 1 → ZMod (2 ^ 2) := ![3]
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
    A 0 0 = 1 ∧ A 1 0 = 3 ∧ DualRegev.castVector 2 t ᵥ* A = u ∧ ∀ i, (t i).natAbs ≤ 2 := by
  intro Abar R A u t
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [A, gpvMPToDualRegevMatrix, untaggedMatrix, taggedMatrix, Abar]
    decide
  · simp only [A, gpvMPToDualRegevMatrix, untaggedMatrix, taggedMatrix, Abar]
    decide
  · funext j
    fin_cases j
    simp only [A, t, Abar, R, u, DualRegev.castVector, gpvMPToDualRegevMatrix, gpvMPInvertSyndrome,
      untaggedMatrix, taggedMatrix, taggedRightBlock, invertSyndrome, Matrix.vecMul, dotProduct]
    decide
  · intro i
    fin_cases i <;>
      simp only [t, R, u, gpvMPInvertSyndrome, invertSyndrome] <;> decide

/-- Non-vacuous `gpvSamplePreIdeal_closeTo_cosetGaussian` witness with instantiated basis and
smoothing width on `ℤ² ⊂ ℝ²` (`q = 4`, `A = 0`, `ε = 1 / 16`, total distance `< 1 / 4 < 1`). -/
example :
    let A : Matrix (Fin 2) (Fin 1) (ZMod (2 ^ 2)) := 0
    let vecs : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun j => EuclideanSpace.single j (1 : ℝ)
    have hli : LinearIndependent ℝ vecs := by
      rw [Fintype.linearIndependent_iff]
      intro g hg j
      have h := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x j) hg
      fin_cases j <;> simpa [vecs] using h
    have hspan : Submodule.span ℤ (Set.range vecs) = gpvKernelLattice A := by
      ext x
      rw [mem_gpvKernelLattice_iff, Submodule.mem_span_range_iff_exists_fun]
      refine ⟨fun ⟨c, hc⟩ => ⟨c, by simp [A], ?_⟩, fun ⟨v, _, hv⟩ => ⟨v, ?_⟩⟩
      · rw [← hc]
        ext i
        fin_cases i <;> simp [vecs, gpvIntToEuclid, Fin.sum_univ_two]
      · rw [← hv]
        ext i
        fin_cases i <;> simp [vecs, gpvIntToEuclid, Fin.sum_univ_two]
    let T : GPVKernelBasis A := ⟨vecs, hli, hspan⟩
    let s : ℝ := max 1 (ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16))
    have hs : 0 < s := by positivity
    CloseTo (gpvSamplePreIdeal T s hs 0) (gpvCosetGaussian A s hs 0)
      (ENNReal.ofReal (1 / 4)) := by
  intro A vecs hli hspan T s hs
  have hη : ∀ i : Fin 2, ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤
      s / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ := fun i => by
    have hnorm : ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ ≤ 1 := by
      refine (InnerProductSpace.norm_gramSchmidt_le ℝ T.vecs i).trans ?_
      simp [T, vecs]
    have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
      norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i T.linearIndependent)
    calc ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤ s := le_max_right _ _
      _ = s / 1 := (div_one s).symm
      _ ≤ s / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
          div_le_div_of_nonneg_left hs.le hpos hnorm
  refine (gpvSamplePreIdeal_closeTo_cosetGaussian T s hs (1 / 16) (by norm_num) (by norm_num) hη
    0).mono (ENNReal.ofReal_le_ofReal ?_)
  norm_num

private theorem eta_sixteenth_le_two :
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤ 2 := by
  apply ZLattice.smoothingParameter_le_of_dual_mass_le ZLattice.intLatticeReal (by norm_num)
  apply ZLattice.gaussianMass_dual_sub_one_le_of_gap ZLattice.intLatticeReal 2 (by norm_num) 1
    (by norm_num) (fun _ hw => ZLattice.one_le_norm_of_mem_dualSubmodule_intLatticeReal hw)
    (1 / 16) (by norm_num)
  rw [Module.finrank_self, pow_one]
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp9 : (34 : ℝ) < Real.exp (3 * Real.pi) := by
    have hpi : (9 : ℝ) < 3 * Real.pi := by linarith [Real.pi_gt_three]
    calc (34 : ℝ) < (2.7 : ℝ) ^ 9 := by norm_num
      _ < (Real.exp 1) ^ 9 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp 9 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < Real.exp (3 * Real.pi) := Real.exp_lt_exp.mpr hpi
  have hneg : Real.exp (-3 * Real.pi * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4) < 1 / 34 := by
    rw [show (-3 * Real.pi * (2 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / 4 : ℝ) = -(3 * Real.pi) by ring,
      Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp9
  linarith

private theorem gpvZeroVecs_norm_le_three (j : Fin (1 + 1 * 2)) :
    ‖(gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs j‖ ≤ 3 := by
  let W := gadgetDecompMatrix 2 (-(1 * (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))))
  have hext : extendedGadgetBasis 2 (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) =
      Matrix.fromRows 0 (gadgetBasis 2) := by
    rw [extendedGadgetBasis_eq_fromRows, Matrix.zero_mul]
  let eR : Fin (1 + 1 * 2) ≃ Fin 1 ⊕ (Fin 1 × Fin 2) :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm)
  let eC : Fin (1 + 1 * 2) ≃ (Fin 1 × Fin 2) ⊕ Fin 1 :=
    (finCongr (add_comm 1 (1 * 2))).trans
      (finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)))
  have hsq : ‖(gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs j‖ ^ 2 ≤ (9 : ℝ) := by
    rw [gpvMPFullBasis_vecs, Matrix.zero_mul, add_zero, hext, PiLp.norm_sq_eq_of_L2]
    simp only [gpvIntToEuclid, Real.norm_eq_abs, sq_abs]
    change (∑ i : Fin (1 + 1 * 2),
      ((Matrix.fromCols (Matrix.fromRows (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (gadgetBasis 2))
        (Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℤ) W) (eR i) (eC j) : ℤ) : ℝ) ^ 2) ≤ 9
    rw [Fintype.sum_equiv eR _ (fun r =>
      ((Matrix.fromCols (Matrix.fromRows (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (gadgetBasis 2))
        (Matrix.fromRows (1 : Matrix (Fin 1) (Fin 1) ℤ) W) r (eC j) : ℤ) : ℝ) ^ 2)
      (fun _ => rfl), Fintype.sum_sum_type]
    cases hc : eC j with
    | inl p =>
      simp only [Matrix.fromCols_apply_inl, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.zero_apply, Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero, zero_add]
      exact (show (∑ q : Fin 1 × Fin 2, ((gadgetBasis 2 q p : ℤ) : ℝ) ^ 2) ≤ 5 from by
        exact_mod_cast sum_sq_gadgetBasis_col_le_five 2 p).trans (by norm_num)
    | inr k =>
      simp only [Matrix.fromCols_apply_inr, Matrix.fromRows_apply_inl,
        Matrix.fromRows_apply_inr, Matrix.one_apply]
      rw [Fin.sum_univ_one, Fin.eq_zero k]
      have hW_sq : ∑ q : Fin 1 × Fin 2, ((W q 0 : ℤ) : ℝ) ^ 2 ≤ 2 := by
        have hterm (q : Fin 1 × Fin 2) : ((W q 0 : ℤ) : ℝ) ^ 2 ≤ 1 := by
          have habs : |(W q 0 : ℝ)| ≤ 1 := by
            rw [← Int.cast_abs, Int.abs_eq_natAbs]
            exact_mod_cast natAbs_gadgetDecompMatrix_le_one 2 _ q 0
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) habs
        calc ∑ q : Fin 1 × Fin 2, ((W q 0 : ℤ) : ℝ) ^ 2
            ≤ ∑ _q : Fin 1 × Fin 2, (1 : ℝ) := Finset.sum_le_sum fun q _ => hterm q
          _ = 2 := by norm_num
      linarith [show ((if (0 : Fin 1) = 0 then (1 : ℤ) else 0 : ℤ) : ℝ) ^ 2 = 1 by norm_num]
  nlinarith [norm_nonneg ((gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
    (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs j)]

private theorem gpvZero_hη (i : Fin (1 + 1 * 2)) :
    ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤
      (6 : ℝ) / ‖InnerProductSpace.gramSchmidt ℝ (gpvMPFullBasis
        (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
        (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)).vecs i‖ := by
  let T := gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
    (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)
  have hnorm : ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ ≤ 3 :=
    (InnerProductSpace.norm_gramSchmidt_le ℝ T.vecs i).trans (gpvZeroVecs_norm_le_three i)
  have hpos : 0 < ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
    norm_pos_iff.mpr (InnerProductSpace.gramSchmidt_ne_zero i T.linearIndependent)
  calc ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16) ≤ 2 := eta_sixteenth_le_two
    _ = 6 / 3 := by norm_num
    _ ≤ 6 / ‖InnerProductSpace.gramSchmidt ℝ T.vecs i‖ :=
        div_le_div_of_nonneg_left (by norm_num) hpos hnorm

private theorem gpvZero_tail_exp_le :
    let A := gpvMPToDualRegevMatrix (taggedMatrix 2 (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) 1)
    Real.exp (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2) *
      (ZLattice.gaussianMass (gpvKernelLattice A) 12 0 /
        ZLattice.gaussianMass (gpvKernelLattice A) 6 0) ≤ 1 / 1000 := by
  intro A
  let T := gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
    (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)
  have hspan_top : Submodule.span ℝ (Set.range T.vecs) = ⊤ :=
    T.linearIndependent.span_eq_top_of_card_eq_finrank
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  let b : Module.Basis (Fin (1 + 1 * 2)) ℝ (EuclideanSpace ℝ (Fin (1 + 1 * 2))) :=
    Module.Basis.mk T.linearIndependent hspan_top.ge
  have hZLat : IsZLattice ℝ (gpvKernelLattice A) := by
    refine ⟨?_⟩
    have htop := ZSpan.span_top b
    simpa only [b, Module.Basis.coe_mk, T.span_eq] using htop
  have hmass_ratio :
      ZLattice.gaussianMass (gpvKernelLattice A) 12 0 /
        ZLattice.gaussianMass (gpvKernelLattice A) 6 0 ≤ 8 := by
    have hm := ZLattice.gaussianMass_zero_div_le (gpvKernelLattice A) 6 (by norm_num) 12
      (by norm_num)
    rw [finrank_euclideanSpace_fin] at hm
    norm_num at hm
    exact hm
  have he1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp16 : (8000 : ℝ) < Real.exp (16 * Real.pi / 3) := by
    have hpi : (16 : ℝ) < 16 * Real.pi / 3 := by linarith [Real.pi_gt_three]
    calc (8000 : ℝ) < (2.7 : ℝ) ^ 16 := by norm_num
      _ < (Real.exp 1) ^ 16 := pow_lt_pow_left₀ he1 (by norm_num) (by norm_num)
      _ = Real.exp 16 := by rw [← Real.exp_natCast_mul]; norm_num
      _ < Real.exp (16 * Real.pi / 3) := Real.exp_lt_exp.mpr hpi
  have hexp_neg :
      Real.exp (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2) <
        1 / 8000 := by
    rw [show (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2 : ℝ) =
        -(16 * Real.pi / 3) by ring, Real.exp_neg, inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hexp16
  have hnonneg :
      0 ≤ Real.exp (-Real.pi * (1 / (6 : ℝ) ^ 2 - 1 / (12 : ℝ) ^ 2) * (16 : ℝ) ^ 2) :=
    (Real.exp_pos _).le
  have hm1 := mul_le_mul_of_nonneg_left hmass_ratio hnonneg
  linarith [mul_le_mul_of_nonneg_right hexp_neg.le (by norm_num : (0 : ℝ) ≤ 8)]

private theorem gpvZero_tail_le :
    let T := gpvMPFullBasis (0 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) (mul_one _)
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)))
      (0 : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ) 0
    (gpvSamplePreIdeal T 6 (by norm_num) t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ 15}ᶜ ≤
      ENNReal.ofReal (1 / 1000) +
        ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2)) := by
  intro T t
  have ht0 : t = 0 := by
    funext i
    dsimp only [t]
    rw [gpvMPInvertSyndrome, invertSyndrome, liftPreimage]
    cases finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv.symm) i <;>
      simp [gadgetDecomp, Homomorphic.GSW.bitDecomp]
  have hzero : gpvIntToEuclid (0 : Fin (1 + 1 * 2) → ℤ) = 0 := by
    ext i
    simp [gpvIntToEuclid]
  have hsub : {e : Fin (1 + 1 * 2) → ℤ | ∀ i, (e i).natAbs ≤ 15}ᶜ ⊆
      {e : Fin (1 + 1 * 2) → ℤ | (16 : ℝ) ≤ ‖gpvIntToEuclid e‖} := by
    intro e he
    change ¬ ∀ i, (e i).natAbs ≤ 15 at he
    push Not at he
    obtain ⟨i, hi⟩ := he
    have h1 : (16 : ℝ) ≤ |(e i : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast (by omega : 16 ≤ (e i).natAbs)
    have h2 : |(e i : ℝ)| ≤ ‖gpvIntToEuclid e‖ := by
      simpa only [gpvIntToEuclid, Real.norm_eq_abs] using PiLp.norm_apply_le (gpvIntToEuclid e) i
    exact h1.trans h2
  rw [ht0]
  refine ((gpvSamplePreIdeal T 6 (by norm_num) 0).toOuterMeasure.mono hsub).trans ?_
  refine (gpvSamplePreIdeal_tail_le T 6 (by norm_num) 12 (by norm_num) (1 / 16)
    (by norm_num) (by norm_num) gpvZero_hη 0 16 (by norm_num)).trans ?_
  rw [hzero, neg_zero]
  exact add_le_add (ENNReal.ofReal_le_ofReal gpvZero_tail_exp_le) le_rfl

/-- Closed non-vacuous closeness witness for `(gpvMPTrapdoorIdeal ...).samplePre` against
`gpvCosetGaussian` (`n = 1`, `mbar = 1`, `w = 2`, `Abar = 0`, `R = 0`, `u = 0`, `s = 6`,
`bound = 15`, `N = 1000000`, `ε = 1 / 16`): discharges `hkeys` via
`mem_support_gpvMPTrapdoorIdeal_trapGen_iff`, discharges `hη` via `gpvMPFullBasis_vecs`, and
bounds the entire three-term error strictly below `7 / 10 < 1`. -/
example :
    let Abar : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2)) := 0
    let R : Matrix (Fin 1) (Fin 1 × Fin 2) ℤ := 0
    let A := gpvMPToDualRegevMatrix (untaggedMatrix 2 Abar R)
    let u : Fin 1 → ZMod (2 ^ 2) := 0
    let t := gpvMPInvertSyndrome (1 : Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 2))) R u
    let T := gpvMPFullBasis Abar R (mul_one _)
    let err :=
      ENNReal.ofReal (((2 * 15 + 1 : ℕ) ^ (1 + 1 * 2) : ℝ) / (1000000 : ℝ)) +
        (gpvSamplePreIdeal T 6 (by norm_num) t).toOuterMeasure {e | ∀ i, (e i).natAbs ≤ 15}ᶜ +
        ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2))
    CloseTo (ProbComp.eval ((gpvMPTrapdoorIdeal 1 1 2 1 15 1000000 (by decide) 6
        (by norm_num)).samplePre ⟨Abar, R⟩ u))
      (gpvCosetGaussian A 6 (by norm_num) t) err ∧
      err ≤ ENNReal.ofReal (7 / 10) ∧ (7 / 10 : ℝ) < 1 := by
  intro Abar R A u t T err
  have hkeys : (A, ⟨Abar, R⟩) ∈ (ProbComp.eval
      (gpvMPTrapdoorIdeal 1 1 2 1 15 1000000 (by decide) 6 (by norm_num)).trapGen).support :=
    (mem_support_gpvMPTrapdoorIdeal_trapGen_iff 1 1 2 1 15 1000000 (by decide) 6 (by norm_num) A
      ⟨Abar, R⟩).mpr ⟨fun _ _ => by simp [R], rfl⟩
  have hclose := gpvMPTrapdoorIdeal_samplePre_closeTo_cosetGaussian 1 1 2 1 15 1000000 (by decide)
    6 (by norm_num) (by decide) hkeys u (1 / 16) (by norm_num) (by norm_num) gpvZero_hη
  refine ⟨hclose, ?_, by norm_num⟩
  have herr : err ≤
      ENNReal.ofReal (((2 * 15 + 1 : ℕ) ^ (1 + 1 * 2) : ℝ) / (1000000 : ℝ)) +
        (ENNReal.ofReal (1 / 1000) +
          ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2))) +
        ENNReal.ofReal (1 - ((1 - (1 / 16 : ℝ)) / (1 + (1 / 16 : ℝ))) ^ (1 + 1 * 2)) :=
    add_le_add (add_le_add le_rfl gpvZero_tail_le) le_rfl
  refine herr.trans ?_
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

end

section MP12ConcreteTests

open Cslib.Crypto.GPVIBE Cslib.Crypto.GPVSignature DualRegev InnerProductSpace
open Turing.MultiTapeTM Filter
open scoped ENNReal NNReal

private theorem exp_quarter_le_three_halves : Real.exp (1 / 4 : ℝ) ≤ 3 / 2 := by
  have hpow : Real.exp (1 / 4 : ℝ) ^ 4 < (3 / 2 : ℝ) ^ 4 := by
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith only [Real.exp_one_lt_d9]
  by_contra h
  exact (not_lt_of_ge (pow_le_pow_left₀ (by norm_num) (le_of_not_ge h) 4)) hpow

private theorem concrete_one_add_pow_le_three_halves :
    (1 + (1 / 2 : ℝ) ^ 14) ^ (30 + 1 * 20) ≤ 3 / 2 :=
  (Real.one_add_pow_le_exp (by norm_num) (30 + 1 * 20)).trans
    ((Real.exp_le_exp.mpr (by norm_num)).trans exp_quarter_le_three_halves)

private theorem concrete_preimageError_lt_fortieth :
    gpvMPPreimageError 1 30 20 1760 (100 * (2 * 1760 + 1) ^ 50) ((1 / 2 : ℝ) ^ 14) < 1 / 40 := by
  rw [← NNReal.coe_lt_coe, gpvMPPreimageError, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul,
    NNReal.coe_ofNat, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  have hq : (mp12QuantBound (30 + 1 * 20) 1760 (100 * (2 * 1760 + 1) ^ 50) : ℝ) = 1 / 100 := by
    rw [mp12QuantBound, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast, NNReal.coe_natCast,
      Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (100 : ℝ), div_mul_eq_div_div,
      div_self (by positivity), one_div]
  have hg : (mp12GaussianTailBound (30 + 1 * 20) ((1 / 2 : ℝ) ^ 14) : ℝ) ≤ 1 / 1000 := by
    have h32 := concrete_one_add_pow_le_three_halves
    rw [coe_mp12GaussianTailBound (by positivity) (by linarith only [h32])]
    have hfrac : (1 + (1 / 2 : ℝ) ^ 14) ^ (30 + 1 * 20) /
        (2 - (1 + (1 / 2 : ℝ) ^ 14) ^ (30 + 1 * 20)) ≤ 3 :=
      (div_le_iff₀ (by linarith only [h32])).mpr (by linarith only [h32])
    exact (mul_le_mul hfrac (by norm_num : (1 / 4 : ℝ) ^ (30 + 1 * 20) ≤ 1 / 3000)
      (by positivity) (by norm_num)).trans (by norm_num)
  have hsm : (2 * mp12SampleDBound (30 + 1 * 20) ((1 / 2 : ℝ) ^ 14) : ℝ) ≤ 1 / 80 := by
    rw [coe_mp12SampleDBound (by positivity) (by norm_num)]
    have hstep : (1 - (1 / 2 : ℝ) ^ 14) / (1 + (1 / 2 : ℝ) ^ 14) ≥ 1 - 1 / 8192 := by norm_num
    have hbern : 1 - (50 : ℕ) * (1 / 8192 : ℝ) ≤ (1 - 1 / 8192 : ℝ) ^ 50 := by
      simpa only [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ -(1 / 8192)) 50
    have hpow := hbern.trans (pow_le_pow_left₀ (by norm_num) hstep 50)
    norm_num at hpow ⊢
  linarith only [hq, hg, hsm]

private theorem concrete_syndromeError_lt_hundredth :
    gpvMPSyndromeError 1 30 20 (1 / 16) < 1 / 100 := by
  rw [gpvMPSyndromeError, Real.toNNReal_lt_iff_lt_coe (by positivity), NNReal.coe_div,
    NNReal.coe_one, NNReal.coe_ofNat]
  have hle : (1 / 2 : ℝ) ^ 30 * (1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2) ^ (30 + 1 * 20) ≤
      ((3 / 4 : ℝ) ^ 14) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀
      (by norm_num : (1 : ℝ) ≤ 1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2)
      (by norm_num : 30 + 1 * 20 ≤ 2 * 30)) (by positivity : (0 : ℝ) ≤ (1 / 2) ^ 30)
    rw [pow_mul, ← mul_pow] at h1
    refine h1.trans ((pow_le_pow_left₀ (by positivity) (by norm_num : (1 / 2 : ℝ) *
      (1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2) ^ 2 ≤ (3 / 4) ^ 2) 30).trans ?_)
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by norm_num)
  have hsq : Real.sqrt ((1 / 2 : ℝ) ^ 30 *
      (1 + ((1 / 16 : ℝ) / (1 - 1 / 16)) ^ 2) ^ (30 + 1 * 20)) ≤ (3 / 4 : ℝ) ^ 14 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hle⟩
  have hnum : (1 / 2 : ℝ) * (3 / 4 : ℝ) ^ 14 < 1 / 100 := by norm_num
  linarith only [hsq, hnum]

private theorem concrete_sampleZError_lt_one :
    let inp : SampleZInput :=
      { sSq := 48400, center := 0, tail := 5, prec := 18, maxTrials := 2560 }
    (50 : ℝ≥0) * gpvSampleZCoordError inp ((1 / 2 : ℝ) ^ 14) < 1 := by
  intro inp
  apply NNReal.coe_lt_coe.mp
  rw [NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one, gpvSampleZCoordError,
    Real.coe_toNNReal _ (by dsimp only [inp]; norm_num; positivity)]
  have ht1 : (1 - 1 / (16 * (2 * ((inp.tail : ℕ) : ℝ) + 6))) ^ inp.maxTrials ≤ 1 / 1024 :=
    ((Real.one_sub_pow_le_exp (by dsimp only [inp]; norm_num)
      (by dsimp only [inp]; norm_num : (10 : ℝ) ≤ _)).trans
      (Real.exp_le_half_pow 10 le_rfl)).trans (by norm_num)
  have ht2 : (8 * ((inp.tail : ℕ) : ℝ) + 24) / (2 : ℝ) ^ inp.prec ≤ 1 / 1024 := by
    dsimp only [inp]; norm_num
  have ht3 : (1 + (1 / 2 : ℝ) ^ 14) / (1 - (1 / 2 : ℝ) ^ 14) *
      (2 * Real.exp (-Real.pi * ((inp.tail : ℕ) : ℝ) ^ 2)) ≤ 1 / 1024 := by
    have hexp : Real.exp (-Real.pi * ((inp.tail : ℕ) : ℝ) ^ 2) ≤ (1 / 2 : ℝ) ^ 14 :=
      Real.exp_le_half_pow 14 (by dsimp only [inp]; push_cast; nlinarith [Real.pi_gt_three])
    dsimp only [inp] at hexp ⊢
    norm_num at hexp ⊢
    linarith only [hexp]
  exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add ht1 ht2) ht3) (by norm_num)).trans_lt
    (by norm_num)

/-- Jointly valid fixed-parameter witness (`n = 1`, `mbar = 30`, `w = 20`, `η_R = 1`, `η = 1 ≥ 1`,
`s = 220`, `bound = 1760`, `N = 100 * (2 * 1760 + 1) ^ 50`, `ε = (1 / 2) ^ 14`, `ID = Fin 2`):
simultaneously certifies zero-error `gpvMPTrapdoorIdeal_correct` at nonzero LWE noise `η = 1`,
a non-vacuous `< 1` bound on the full non-LWE sum `gpvIBEConcreteError 1 1 ... 0` (at
`q₁ + q₂ = 2 ≥ 1`) and on `50 * gpvSampleZCoordError`, `gpvSampleZVec` closeness, and
`gpvMPTrapdoorIdeal_advantage_le_concreteError`. -/
example {q₁ q₂ : ℕ} (adv : GPVIBEAdversary 1 (30 + 1 * 20) 20 (Fin 2))
    (hq : adv.QueryBounded q₁ q₂) :
    let N := 100 * (2 * 1760 + 1) ^ 50
    let hN : 0 < N := by positivity
    let T := gpvMPTrapdoorIdeal 1 30 20 1 1760 N hN 220 (by norm_num)
    let inp : SampleZInput :=
      { sSq := 48400, center := 0, tail := 5, prec := 18, maxTrials := 2560 }
    (gpvIBE T 1 (fun _ : Fin 2 => 0)).Correct ∧
      gpvIBEConcreteError 1 1 (lhlBound 1 30 20)
        (gpvMPPreimageError 1 30 20 1760 N ((1 / 2 : ℝ) ^ 14))
        (gpvMPSyndromeError 1 30 20 (1 / 16)) 0 < 1 ∧
      (50 : ℝ≥0) * gpvSampleZCoordError inp ((1 / 2 : ℝ) ^ 14) < 1 ∧
      CloseTo (gpvIntGaussian 50 (Real.sqrt (inp.sSq : ℝ)) (Real.sqrt_pos.mpr (by norm_num)))
        ((ProbComp.eval (gpvSampleZVec 50 inp)).map (gpvVecOfList 50))
        ((50 : ℝ≥0) * gpvSampleZCoordError inp ((1 / 2 : ℝ) ^ 14)) ∧
      Game.advantage (gpvIBEGame T 1 adv false) (gpvIBEGame T 1 adv true) ≤
        gpvIBEConcreteError q₁ q₂ (lhlBound 1 30 20)
          (gpvMPPreimageError 1 30 20 1760 N ((1 / 2 : ℝ) ^ 14))
          (gpvMPSyndromeError 1 30 20 (1 / 16))
          (gpvIBELWEProb 1 q₁ (gpvIntGaussian (30 + 1 * 20) 220 (by norm_num)) adv) := by
  intro N hN T inp
  have hη14 : ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 14) ≤ 4 :=
    (Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 14).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hsη : Real.sqrt 5 * Real.sqrt (1 + (30 : ℝ) * (1 : ℝ) * (20 : ℝ) * (1 : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 14) ≤ 220 := by
    have h55 : Real.sqrt 5 * Real.sqrt (1 + (30 : ℝ) * (1 : ℝ) * (20 : ℝ) * (1 : ℝ) ^ 2) ≤ 55 := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul h55 hη14 (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans
      (by norm_num)
  have htail : (220 : ℝ) * Real.sqrt (30 + 1 * 20 : ℕ) ≤ (1760 : ℝ) := by
    have h8 : Real.sqrt (30 + 1 * 20 : ℕ) ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [h8]
  have hη2 : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 220 :=
    (mul_le_mul_of_nonneg_left eta_sixteenth_le_two (by norm_num)).trans (by norm_num)
  have hlhl : lhlBound 1 30 20 = 5 / 16 := by
    rw [lhlBound, show (2 : ℝ≥0) ^ (20 * 1) / (2 : ℝ≥0) ^ 30 = (1 / 32 : ℝ≥0) ^ 2 by norm_num,
      NNReal.sqrt_sq]
    norm_num
  have hnonlwe : gpvIBEConcreteError 1 1 (lhlBound 1 30 20)
      (gpvMPPreimageError 1 30 20 1760 N ((1 / 2 : ℝ) ^ 14))
      (gpvMPSyndromeError 1 30 20 (1 / 16)) 0 < 1 := by
    rw [gpvIBEConcreteError, hlhl, ← NNReal.coe_lt_coe]
    have hp : (gpvMPPreimageError 1 30 20 1760 N ((1 / 2 : ℝ) ^ 14) : ℝ) < 1 / 40 := by
      exact_mod_cast concrete_preimageError_lt_fortieth
    have hs : (gpvMPSyndromeError 1 30 20 (1 / 16) : ℝ) < 1 / 100 := by
      exact_mod_cast concrete_syndromeError_lt_hundredth
    push_cast
    linarith only [hp, hs]
  have hsq220 : Real.sqrt (inp.sSq : ℝ) = 220 := by
    rw [show (inp.sSq : ℝ) = 220 ^ 2 by norm_num [inp], Real.sqrt_sq (by norm_num)]
  refine ⟨gpvMPTrapdoorIdeal_correct hN 220 (by norm_num) (Fin 2) _ (by norm_num)
      (by norm_num) (by norm_num),
    hnonlwe, concrete_sampleZError_lt_one,
    gpvIntGaussian_closeTo_gpvSampleZVec 50 inp rfl (by norm_num [inp])
      (hsq220 ▸ by norm_num) (by norm_num [inp]) (by positivity) (by norm_num)
      (hsq220 ▸ hη14.trans (by norm_num)) (by norm_num [inp]),
    gpvMPTrapdoorIdeal_advantage_le_concreteError hN 220 (by norm_num) (by norm_num) (by norm_num)
      htail (by positivity) (by linarith only [concrete_one_add_pow_le_three_halves])
      (by norm_num) (by norm_num) (by simpa using hsη) hη2 adv hq⟩

private def mpSchedN (κ : ℕ) : ℕ := 1 + κ
/-- Polynomial-modulus bit-width schedule `w κ = 21 + 7 * ⌈log₂ (κ + 1)⌉`: yields modulus
`q κ = 2 ^ w κ = Θ((κ + 1) ^ 7)` and noise ratio `q κ / η κ = Θ((κ + 1) ^ 6)` for `η κ = κ + 1`
(polynomial in `n κ = κ + 1`, avoiding LLL-broken exponential-modulus regimes). -/
private def mpSchedW (κ : ℕ) : ℕ := 21 + 7 * Nat.clog 2 (κ + 1)
private def mpSchedMbar (κ : ℕ) : ℕ := mpSchedN κ * mpSchedW κ + 2 * κ
private def mpSchedM (κ : ℕ) : ℕ := mpSchedMbar κ + mpSchedN κ * mpSchedW κ
private def mpSchedSSqNat (κ : ℕ) : ℕ :=
  5 * (1 + mpSchedMbar κ * mpSchedN κ * mpSchedW κ) * (2 * κ + 12)
private def mpSchedBound (κ : ℕ) : ℕ := 11 * (κ + 1) ^ 2 * (mpSchedW κ + 2) ^ 2
private def mpSchedNQuant (κ : ℕ) : ℕ :=
  2 ^ κ * (2 * mpSchedBound κ + 1) ^ mpSchedM κ
private def mpSchedInp (κ : ℕ) : SampleZInput :=
  { sSq := (mpSchedSSqNat κ : ℚ), center := 0, tail := κ + 1, prec := 2 * κ + 8,
    maxTrials := 16 * (2 * (κ + 1) + 6) * κ }

private theorem mpSchedW_polyTime : ComputableInPolyTime mpSchedW encUnary encUnary := by
  unfold mpSchedW
  fun_prop

private theorem mpSchedModulus_ge (κ : ℕ) : 2 ^ 21 * (κ + 1) ^ 7 ≤ 2 ^ mpSchedW κ := by
  calc 2 ^ 21 * (κ + 1) ^ 7
      ≤ 2 ^ 21 * (2 ^ Nat.clog 2 (κ + 1)) ^ 7 :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two (κ + 1)) 7)
    _ = 2 ^ mpSchedW κ := by simp [mpSchedW, pow_add, pow_mul, Nat.mul_comm]

private theorem mpSchedModulus_le (κ : ℕ) : 2 ^ mpSchedW κ ≤ 2 ^ 28 * (κ + 1) ^ 7 := by
  calc 2 ^ mpSchedW κ = 2 ^ 21 * (2 ^ Nat.clog 2 (κ + 1)) ^ 7 := by
        simp [mpSchedW, pow_add, pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ 21 * (2 * (κ + 1)) ^ 7 :=
        Nat.mul_le_mul_left _
          (Nat.pow_le_pow_left (Nat.pow_clog_le_mul Nat.one_lt_two (Nat.succ_ne_zero _)) 7)
    _ = 2 ^ 28 * (κ + 1) ^ 7 := by ring

private theorem mpSchedNQuant_pos (κ : ℕ) : 0 < mpSchedNQuant κ :=
  mul_pos (pow_pos (by norm_num) _) (pow_pos (Nat.succ_pos _) _)

private theorem mpSchedSSq_pos (κ : ℕ) : 0 < (mpSchedInp κ).sSq := by
  dsimp only [mpSchedInp, mpSchedSSqNat]
  exact_mod_cast (by positivity : 0 < 5 * (1 + mpSchedMbar κ * mpSchedN κ * mpSchedW κ) *
    (2 * κ + 12))

private theorem mpSchedSSq_real_pos (κ : ℕ) : 0 < ((mpSchedInp κ).sSq : ℝ) :=
  Rat.cast_pos.mpr (mpSchedSSq_pos κ)

private theorem mpSched_bound_ge (κ : ℕ) :
    max 1 (mpSchedN κ * mpSchedW κ * 1) ≤ mpSchedBound κ := by
  have h1 : 1 ≤ mpSchedBound κ := Nat.succ_le_of_lt (by dsimp only [mpSchedBound]; positivity)
  have h2 : mpSchedN κ * mpSchedW κ * 1 ≤ mpSchedBound κ := by
    dsimp only [mpSchedN, mpSchedBound]
    calc (1 + κ) * mpSchedW κ * 1 = (κ + 1) * mpSchedW κ := by ring
      _ ≤ (κ + 1) ^ 2 * (mpSchedW κ + 2) ^ 2 :=
          Nat.mul_le_mul (Nat.le_self_pow (by norm_num) _)
            (le_trans (Nat.le_add_right _ 2) (Nat.le_self_pow (by norm_num) _))
      _ ≤ 11 * ((κ + 1) ^ 2 * (mpSchedW κ + 2) ^ 2) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ = 11 * (κ + 1) ^ 2 * (mpSchedW κ + 2) ^ 2 := by ring
  exact max_le h1 h2

private theorem mpSched_hwidth_gen (κ : ℕ) :
    Real.sqrt 5 * Real.sqrt (1 + (mpSchedMbar κ : ℝ) * (mpSchedN κ : ℝ) * (mpSchedW κ : ℝ) *
        ((1 : ℕ) : ℝ) ^ 2) *
      Real.sqrt ((2 * κ + 12 : ℕ) : ℝ) ≤ Real.sqrt ((mpSchedInp κ).sSq : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (le_of_eq ?_)
  dsimp only [mpSchedInp, mpSchedSSqNat]
  push_cast
  ring

private theorem mpSched_htail_sq (κ : ℕ) :
    ((mpSchedM κ : ℕ) : ℝ) * ((mpSchedInp κ).sSq : ℝ) ≤ (mpSchedBound κ : ℝ) ^ 2 := by
  have hnat : mpSchedM κ * mpSchedSSqNat κ ≤ mpSchedBound κ ^ 2 := by
    set k := κ + 1
    set w := mpSchedW κ
    have hn : mpSchedN κ = k := by dsimp only [mpSchedN, k]; omega
    have hmbar : mpSchedMbar κ ≤ k * (w + 2) := by
      dsimp only [mpSchedMbar, w, k]; rw [hn]; dsimp only [k]; nlinarith
    have hm : mpSchedM κ ≤ 2 * k * (w + 2) := by
      dsimp only [mpSchedM]; rw [hn]
      change mpSchedMbar κ + k * w ≤ 2 * k * (w + 2)
      nlinarith
    have hinner : 1 + mpSchedMbar κ * mpSchedN κ * mpSchedW κ ≤ k ^ 2 * (w + 2) ^ 2 := by
      rw [hn]
      have h1 : mpSchedMbar κ * k * w ≤ k * (w + 2) * k * w :=
        Nat.mul_le_mul_right w (Nat.mul_le_mul_right k hmbar)
      have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow 2 k (by omega)
      nlinarith
    have h5 : 5 * (2 * κ + 12) ≤ 60 * k := by dsimp only [k]; omega
    have hsSq : mpSchedSSqNat κ ≤ 60 * k ^ 3 * (w + 2) ^ 2 := by
      dsimp only [mpSchedSSqNat]
      calc 5 * (1 + mpSchedMbar κ * mpSchedN κ * mpSchedW κ) * (2 * κ + 12)
          = (1 + mpSchedMbar κ * mpSchedN κ * mpSchedW κ) * (5 * (2 * κ + 12)) := by ring
        _ ≤ (k ^ 2 * (w + 2) ^ 2) * (60 * k) := Nat.mul_le_mul hinner h5
        _ = 60 * k ^ 3 * (w + 2) ^ 2 := by ring
    calc mpSchedM κ * mpSchedSSqNat κ
        ≤ (2 * k * (w + 2)) * (60 * k ^ 3 * (w + 2) ^ 2) := Nat.mul_le_mul hm hsSq
      _ = 120 * k ^ 4 * (w + 2) ^ 3 := by ring
      _ ≤ 121 * k ^ 4 * (w + 2) ^ 4 := by
          have hpow : (w + 2) ^ 3 ≤ (w + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
          calc 120 * k ^ 4 * (w + 2) ^ 3
              ≤ 121 * k ^ 4 * (w + 2) ^ 3 := by gcongr; norm_num
            _ ≤ 121 * k ^ 4 * (w + 2) ^ 4 := Nat.mul_le_mul_left _ hpow
      _ = mpSchedBound κ ^ 2 := by dsimp only [mpSchedBound, k, w]; ring
  dsimp only [mpSchedInp]
  exact_mod_cast hnat

private theorem mpSched_htail (κ : ℕ) :
    Real.sqrt ((mpSchedInp κ).sSq : ℝ) * Real.sqrt (mpSchedM κ : ℕ) ≤ (mpSchedBound κ : ℝ) := by
  rw [← Real.sqrt_mul (mpSchedSSq_real_pos κ).le, mul_comm]
  exact (Real.sqrt_le_sqrt (mpSched_htail_sq κ)).trans_eq (Real.sqrt_sq (Nat.cast_nonneg _))

private theorem mpSched_hε2 (κ : ℕ) :
    (1 + (1 / 2 : ℝ) ^ (2 * κ + 10)) ^ mpSchedM κ < 2 := by
  have hm_le : mpSchedM κ ≤ 2 ^ (2 * κ + 8) := by
    have h1 : 1 + κ ≤ 2 ^ κ := by
      have := Nat.lt_two_pow_self (n := κ)
      omega
    have hclog : Nat.clog 2 (κ + 1) ≤ κ := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := κ))
    have hw : mpSchedW κ ≤ 21 * 2 ^ κ := by dsimp only [mpSchedW]; omega
    have hprod : (1 + κ) * mpSchedW κ ≤ 21 * 2 ^ (2 * κ) := by
      calc (1 + κ) * mpSchedW κ ≤ 2 ^ κ * (21 * 2 ^ κ) := Nat.mul_le_mul h1 hw
        _ = 21 * (2 ^ κ * 2 ^ κ) := by ring
        _ = 21 * 2 ^ (2 * κ) := by rw [← pow_add, two_mul]
    have h2k : 2 * κ ≤ 2 * 2 ^ (2 * κ) := by
      have := Nat.lt_two_pow_self (n := 2 * κ)
      omega
    dsimp only [mpSchedM, mpSchedMbar, mpSchedN]
    rw [pow_add]
    norm_num
    nlinarith
  have hmul : (mpSchedM κ : ℝ) * (1 / 2 : ℝ) ^ (2 * κ + 10) ≤ 1 / 4 := by
    have hmr : (mpSchedM κ : ℝ) ≤ (2 : ℝ) ^ (2 * κ + 8) := by exact_mod_cast hm_le
    refine (mul_le_mul_of_nonneg_right hmr (by positivity)).trans_eq ?_
    rw [show 2 * κ + 10 = (2 * κ + 8) + 2 by omega, pow_add (1 / 2 : ℝ), ← mul_assoc, ← mul_pow]
    norm_num
  exact ((Real.one_add_pow_le_exp (by positivity) (mpSchedM κ)).trans
    ((Real.exp_le_exp.mpr hmul).trans exp_quarter_le_three_halves)).trans_lt (by norm_num)

private theorem mpSched_hprec_pow (κ : ℕ) :
    2 ^ κ * (8 * (mpSchedInp κ).tail + 24) ≤ 2 ^ (mpSchedInp κ).prec := by
  dsimp only [mpSchedInp]
  have hk : κ < 2 ^ κ := Nat.lt_two_pow_self
  exact (Nat.mul_le_mul_left _ (by omega : 8 * (κ + 1) + 24 ≤ 256 * 2 ^ κ)).trans_eq (by
    rw [show 2 * κ + 8 = κ + (8 + κ) by omega, pow_add, pow_add]; norm_num)

private theorem mpSched_hprec (κ : ℕ) :
    8 * (2 * (mpSchedInp κ).tail + 6) ≤ 2 ^ (mpSchedInp κ).prec := by
  have h := mpSched_hprec_pow κ
  dsimp only [mpSchedInp] at h ⊢
  cases κ with
  | zero => omega
  | succ k =>
      have h2 : 2 ≤ 2 ^ (k + 1) := by
        rw [pow_succ]; linarith [Nat.one_le_pow k 2 (by norm_num)]
      have hmul : 2 * (8 * (k + 1 + 1) + 24) ≤ 2 ^ (k + 1) * (8 * (k + 1 + 1) + 24) :=
        Nat.mul_le_mul_right _ h2
      omega

private theorem mpSched_inp_polyTime :
    ComputableInPolyTime mpSchedInp encUnary SampleZInput.enc := by
  have _ : ComputableInPolyTime mpSchedW encUnary encUnary := mpSchedW_polyTime
  have hsSq : ComputableInPolyTime mpSchedSSqNat encUnary encNat :=
    ComputableInPolyTime.unary_to_binary.comp (by
      unfold mpSchedMbar mpSchedN; fun_prop)
  exact SampleZInput.enc_mk_polyTime (ComputableInPolyTime.rat_natCast.comp hsSq)
    (ComputableInPolyTime.const 0) (by fun_prop) (by fun_prop) (by fun_prop)

private theorem mpSched_correct (κ : ℕ) (ID : Type)
    (H : ID → Fin (mpSchedN κ) → ZMod (2 ^ mpSchedW κ)) :
    (gpvIBE (gpvMPTrapdoorIdeal (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) 1 (mpSchedBound κ)
      (mpSchedNQuant κ) (mpSchedNQuant_pos κ) (Real.sqrt ((mpSchedInp κ).sSq : ℝ))
      (Real.sqrt_pos.mpr (mpSchedSSq_real_pos κ))) (κ + 1) H).Correct := by
  refine gpvMPTrapdoorIdeal_correct (mpSchedNQuant_pos κ) _ _ ID H
    (by dsimp only [mpSchedW]; omega) (mpSched_bound_ge κ) ?_
  set k := κ + 1
  set w := mpSchedW κ
  have hclog : Nat.clog 2 k ≤ κ := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := κ))
  have hw_le : w + 2 ≤ 23 * k := by dsimp only [w, mpSchedW, k] at *; omega
  have hm_le : mpSchedM κ ≤ 2 * k * (w + 2) := by
    dsimp only [mpSchedM, mpSchedMbar, mpSchedN, k, w]; nlinarith
  have hterm : 4 * (mpSchedM κ * (mpSchedBound κ * k) + k) ≤ 4 * 23 ^ 4 * k ^ 7 := by
    have h1 : mpSchedM κ * (mpSchedBound κ * k) ≤ 22 * k ^ 4 * (w + 2) ^ 3 := by
      calc mpSchedM κ * (mpSchedBound κ * k)
          ≤ (2 * k * (w + 2)) * (11 * k ^ 2 * (w + 2) ^ 2 * k) :=
            Nat.mul_le_mul_right _ hm_le
        _ = 22 * k ^ 4 * (w + 2) ^ 3 := by ring
    have hk_le : k ≤ k ^ 4 * (w + 2) ^ 3 := by
      have hk1 : 1 ≤ k ^ 3 := Nat.one_le_pow 3 k (by omega)
      have hw1 : 1 ≤ (w + 2) ^ 3 := Nat.one_le_pow 3 (w + 2) (by omega)
      calc k = k * 1 * 1 := by ring
        _ ≤ k * k ^ 3 * (w + 2) ^ 3 := Nat.mul_le_mul (Nat.mul_le_mul_left k hk1) hw1
        _ = k ^ 4 * (w + 2) ^ 3 := by ring
    have hw3 : (w + 2) ^ 3 ≤ (23 * k) ^ 3 := Nat.pow_le_pow_left hw_le 3
    calc 4 * (mpSchedM κ * (mpSchedBound κ * k) + k)
        ≤ 4 * (22 * k ^ 4 * (w + 2) ^ 3 + k ^ 4 * (w + 2) ^ 3) := by omega
      _ = 4 * 23 * k ^ 4 * (w + 2) ^ 3 := by ring
      _ ≤ 4 * 23 * k ^ 4 * (23 * k) ^ 3 := Nat.mul_le_mul_left _ hw3
      _ = 4 * 23 ^ 4 * k ^ 7 := by ring
  have hpos : 0 < k ^ 7 := by positivity
  exact (hterm.trans_lt (by nlinarith : 4 * 23 ^ 4 * k ^ 7 < 2 ^ 21 * k ^ 7)).trans_le
    (mpSchedModulus_ge κ)

/-- Polynomial-modulus witness for `mpSched*`: certifies `2 ^ 21 * (κ + 1) ^ 7 ≤ q κ ≤ 2 ^ 28 *
(κ + 1) ^ 7` and `q κ / η κ ≤ 2 ^ 28 * (κ + 1) ^ 6` (with `η κ = κ + 1 = n κ`), so `q = poly(κ)`
and `q / η = poly(n)`. -/
example :
    (∀ κ, 2 ^ 21 * (κ + 1) ^ 7 ≤ 2 ^ mpSchedW κ ∧ 2 ^ mpSchedW κ ≤ 2 ^ 28 * (κ + 1) ^ 7) ∧
      (∀ κ, 2 ^ mpSchedW κ / (κ + 1) ≤ 2 ^ 28 * (κ + 1) ^ 6) ∧
      PolynomiallyBounded fun κ => 2 ^ mpSchedW κ :=
  ⟨fun κ => ⟨mpSchedModulus_ge κ, mpSchedModulus_le κ⟩,
    fun κ => Nat.div_le_of_le_mul ((mpSchedModulus_le κ).trans_eq (by ring)),
    (by
      have hmod : (fun κ => 2 ^ mpSchedW κ) = fun κ => 2 ^ 21 * 128 ^ Nat.clog 2 (κ + 1) :=
        funext fun _ => by norm_num [mpSchedW, pow_add, pow_mul]
      have := ComputableInPolyTime.unary_pow_clog_const (input := encUnary)
        (size := fun κ => κ + 1) (by fun_prop) 128 2
      rw [hmod]
      fun_prop :
        ComputableInPolyTime (fun κ => 2 ^ mpSchedW κ) encUnary encUnary).polynomiallyBounded⟩

/-- Growing-`(n κ, w κ)` polynomial-modulus (`w κ = 21 + 7 * Nat.clog 2 (κ + 1)`,
`q = Θ(n ^ 7)`, `q / η = Θ(n ^ 6)`) per-adversary existential finite-control witness on `mpSched*`
with nonzero noise `η κ = κ + 1 ≥ 1` and arbitrary `ID : Type`: certifies zero-error
`gpvMPTrapdoorIdeal_correct` at every `κ` alongside
`exists_controlProfile_gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin` (with `B` hoisted
before `∀ εLWE` and certified in `WithinLWEControl`). Note power-of-two centered-binomial
`DecisionLWE` / `IndistinguishableWithin` is assumed when instantiating `εLWE`, not proved. -/
example {q₁ q₂ : ℕ → ℕ}
    (hq₁ : ComputableInPolyTime q₁ encUnary encUnary)
    (adv : GPVWordAdversaryFamily) (hadv : adv.IsPPT)
    (hqb : ∀ κ, (GPVWordAdversary.toTyped (mpSchedN κ) (mpSchedM κ) (mpSchedW κ)
      (gpvEncodePre (mpSchedM κ)) (gpvEncodeSyndrome (mpSchedN κ) (mpSchedW κ))
      (adv.atParam κ)).QueryBounded (q₁ κ) (q₂ κ)) :
    (∀ κ (ID : Type) (H : ID → Fin (mpSchedN κ) → ZMod (2 ^ mpSchedW κ)),
      (gpvIBE (gpvMPTrapdoorIdeal (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) 1 (mpSchedBound κ)
        (mpSchedNQuant κ) (mpSchedNQuant_pos κ) (Real.sqrt ((mpSchedInp κ).sSq : ℝ))
        (Real.sqrt_pos.mpr (mpSchedSSq_real_pos κ))) (κ + 1) H).Correct) ∧
    ∃ B : ControlTime.ControlProfile, PolynomiallyBounded B.profile ∧
      (∀ κ, LWE.WithinLWEControl mpSchedN (fun κ => mpSchedM κ + 1) mpSchedW κ B
        (gpvWordLWEDistinguisher mpSchedN mpSchedM mpSchedW
          (fun κ => gpvSampleZVec (mpSchedM κ) (mpSchedInp κ)) q₁ adv)) ∧
      ∀ {εLWE : ℕ → ControlTime.ControlProfile → NNReal},
        Game.IndistinguishableWithin (fun DLWE κ => LWE.realGame
            (PMF.uniformOfFintype (Fin (mpSchedN κ) → ZMod (2 ^ mpSchedW κ)))
            (PMF.pi fun _ => LWE.noiseLaw (mpSchedW κ) (κ + 1)) (DLWE κ))
          (fun DLWE κ => LWE.randomGame (DLWE κ))
          (LWE.WithinLWEControl mpSchedN (fun κ => mpSchedM κ + 1) mpSchedW) εLWE →
        ∀ κ,
          Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ)
                1 (mpSchedBound κ) (mpSchedNQuant κ) (mpSchedNQuant_pos κ)
                (Real.sqrt ((mpSchedInp κ).sSq : ℝ))
                (Real.sqrt_pos.mpr (mpSchedSSq_real_pos κ))) (κ + 1)
              (GPVWordAdversary.toTyped (mpSchedN κ) (mpSchedM κ) (mpSchedW κ)
                (gpvEncodePre (mpSchedM κ)) (gpvEncodeSyndrome (mpSchedN κ) (mpSchedW κ))
                (adv.atParam κ)) false)
            (gpvIBEGame (gpvMPTrapdoorIdeal (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) 1
                (mpSchedBound κ) (mpSchedNQuant κ) (mpSchedNQuant_pos κ)
                (Real.sqrt ((mpSchedInp κ).sSq : ℝ))
                (Real.sqrt_pos.mpr (mpSchedSSq_real_pos κ))) (κ + 1)
              (GPVWordAdversary.toTyped (mpSchedN κ) (mpSchedM κ) (mpSchedW κ)
                (gpvEncodePre (mpSchedM κ)) (gpvEncodeSyndrome (mpSchedN κ) (mpSchedW κ))
                (adv.atParam κ)) true) ≤
            2 * lhlBound (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) +
              2 * ↑(q₁ κ + q₂ κ) * gpvMPPreimageError (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ)
                (mpSchedBound κ) (mpSchedNQuant κ) ((1 / 2 : ℝ) ^ (2 * κ + 10)) +
              2 * ↑(2 * q₁ κ + q₂ κ + 2) *
                gpvMPSyndromeError (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) (1 / 16) +
              4 * ↑(q₁ κ + 1) * ↑(q₁ κ + q₂ κ) *
                (↑(mpSchedM κ) * gpvSampleZCoordError (mpSchedInp κ) ((1 / 2 : ℝ) ^ (κ + 1))) +
              4 * ↑(q₁ κ + 2) * εLWE κ B := by
  refine ⟨mpSched_correct, exists_controlProfile_gpvMPTrapdoorIdeal_advantage_le_of_lweControlWithin
    mpSchedNQuant_pos (by unfold mpSchedN; fun_prop)
    (by unfold mpSchedMbar mpSchedN mpSchedW; fun_prop)
    mpSchedW_polyTime hq₁ mpSched_inp_polyTime (fun _ => le_rfl) mpSched_bound_ge
    mpSched_htail (fun _ => rfl) mpSchedSSq_pos (fun _ => by dsimp only [mpSchedInp]; omega)
    mpSched_hprec (fun _ => by positivity) mpSched_hε2 (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by positivity) (fun κ => pow_le_of_le_one (by norm_num) (by norm_num) (by omega))
    (fun κ => (mul_le_mul_of_nonneg_left
      ((ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le (2 * κ + 10)).trans_eq
        (congrArg Real.sqrt (by push_cast; ring))) (by positivity)).trans (mpSched_hwidth_gen κ))
    (fun κ => ((mul_le_mul_of_nonneg_left eta_sixteenth_le_two (by norm_num)).trans
      (by norm_num : (2 : ℝ) * 2 ≤ 4)).trans (by
      refine (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)).symm.trans_le (Real.sqrt_le_sqrt ?_)
      dsimp only [mpSchedInp, mpSchedSSqNat]
      exact_mod_cast (show 4 ^ 2 ≤
          5 * (1 + mpSchedMbar κ * mpSchedN κ * mpSchedW κ) * (2 * κ + 12) from
        calc 4 ^ 2 ≤ 5 * 1 * 12 := by norm_num
          _ ≤ 5 * (1 + mpSchedMbar κ * mpSchedN κ * mpSchedW κ) * (2 * κ + 12) := by
              gcongr <;> omega)))
    (fun κ => (Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le (κ + 1)).trans
      (by
        have hfac : (1 : ℝ) ≤ Real.sqrt 5 *
            Real.sqrt (1 + (mpSchedMbar κ : ℝ) * (mpSchedN κ : ℝ) * (mpSchedW κ : ℝ) *
              ((1 : ℕ) : ℝ) ^ 2) :=
          one_le_mul_of_one_le_of_one_le (Real.one_le_sqrt.mpr (by norm_num))
            (Real.one_le_sqrt.mpr (by linarith only [show 0 ≤ (mpSchedMbar κ : ℝ) *
              (mpSchedN κ : ℝ) * (mpSchedW κ : ℝ) * ((1 : ℕ) : ℝ) ^ 2 by positivity]))
        have hrad : Real.sqrt (((κ + 1 : ℕ) : ℝ) + 2) ≤ Real.sqrt ((2 * κ + 12 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        exact (hrad.trans ((mul_le_mul_of_nonneg_right hfac (Real.sqrt_nonneg _)).trans_eq'
          (one_mul _))).trans (mpSched_hwidth_gen κ)))
    adv hadv hqb⟩

/-- Growing-`(n κ, w κ)` polynomial-modulus (`w κ = 21 + 7 * Nat.clog 2 (κ + 1)`, `q = Θ(n ^ 7)`,
`q / η = Θ(n ^ 6)`, `σ = Ω(√n)`) asymptotic `DecisionLWE` IND-ID-CPA witness on `mpSched*` with
nonzero noise `η κ = κ + 1 ≥ 1` and arbitrary `ID : Type` (instantiating in particular at
`List Bool` matching `GPVWordAdversary.toTyped`): simultaneously certifies zero-error
`gpvMPTrapdoorIdeal_correct` at every `κ` alongside `gpvMPTrapdoorIdeal_negligible_of_decisionLWE`.
Note power-of-two centered-binomial `DecisionLWE` (`hLWE`) is assumed here, not proved. -/
example (hLWE : DecisionLWE mpSchedN (fun κ => mpSchedM κ + 1) mpSchedW
      (fun κ => LWE.noiseLaw (mpSchedW κ) (κ + 1))) :
    (∀ κ (ID : Type) (H : ID → Fin (mpSchedN κ) → ZMod (2 ^ mpSchedW κ)),
      (gpvIBE (gpvMPTrapdoorIdeal (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) 1 (mpSchedBound κ)
        (mpSchedNQuant κ) (mpSchedNQuant_pos κ) (Real.sqrt ((mpSchedInp κ).sSq : ℝ))
        (Real.sqrt_pos.mpr (mpSchedSSq_real_pos κ))) (κ + 1) H).Correct) ∧
    ∀ adv : GPVWordAdversaryFamily, adv.IsPPT → Negligible fun κ =>
      Game.advantage (gpvIBEGame (gpvMPTrapdoorIdeal (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) 1
            (mpSchedBound κ) (mpSchedNQuant κ) (mpSchedNQuant_pos κ)
            (Real.sqrt ((mpSchedInp κ).sSq : ℝ))
            (Real.sqrt_pos.mpr (mpSchedSSq_real_pos κ))) (κ + 1)
          (GPVWordAdversary.toTyped (mpSchedN κ) (mpSchedM κ) (mpSchedW κ)
            (gpvEncodePre (mpSchedM κ)) (gpvEncodeSyndrome (mpSchedN κ) (mpSchedW κ))
            (adv.atParam κ)) false)
        (gpvIBEGame (gpvMPTrapdoorIdeal (mpSchedN κ) (mpSchedMbar κ) (mpSchedW κ) 1
            (mpSchedBound κ) (mpSchedNQuant κ) (mpSchedNQuant_pos κ)
            (Real.sqrt ((mpSchedInp κ).sSq : ℝ))
            (Real.sqrt_pos.mpr (mpSchedSSq_real_pos κ))) (κ + 1)
          (GPVWordAdversary.toTyped (mpSchedN κ) (mpSchedM κ) (mpSchedW κ)
            (gpvEncodePre (mpSchedM κ)) (gpvEncodeSyndrome (mpSchedN κ) (mpSchedW κ))
            (adv.atParam κ)) true) := by
  have _ : ComputableInPolyTime mpSchedW encUnary encUnary := mpSchedW_polyTime
  exact ⟨mpSched_correct, gpvMPTrapdoorIdeal_negligible_of_decisionLWE mpSchedNQuant_pos
    (by unfold mpSchedN; fun_prop) (by unfold mpSchedMbar mpSchedN; fun_prop)
    mpSchedW_polyTime mpSched_inp_polyTime (fun _ => le_rfl)
    (fun _ => rfl) mpSchedSSq_pos
    (fun κ => (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by push_cast; linarith : (κ : ℝ) + 3 ≤ ((2 * κ + 12 : ℕ) : ℝ)))
      (by positivity)).trans (mpSched_hwidth_gen κ))
    (Filter.Eventually.of_forall fun κ => by dsimp only [mpSchedMbar]; rw [mul_comm])
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall mpSched_htail_sq)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall mpSched_hprec_pow)
    (Filter.Eventually.of_forall fun _ => le_rfl) hLWE⟩

/-- Negative boundary witnesses for `MP12Concrete`: `w = 0` breaks `gpvIBE.Correct` on
`gpvMPTrapdoorIdeal`, and noiseless `η = 0` refutes `DecisionLWE` along `mpSchedW` at `n = 1`. -/
example :
    ¬ (gpvIBE (gpvMPTrapdoorIdeal 1 1 0 1 1 1 Nat.one_pos 1 Real.zero_lt_one) 1
        (fun _ : Fin 2 => 0)).Correct ∧
      ¬ DecisionLWE (fun _ => 1) (fun κ => mpSchedM κ + 1) mpSchedW
        (fun κ => LWE.noiseLaw (mpSchedW κ) 0) :=
  ⟨not_gpvIBE_correct_w_zero _ _,
    Cslib.Crypto.not_decisionLWE_of_noiseless (n := fun _ => 1) (m := mpSchedM) (w := mpSchedW)
      (η := fun _ => 0)
      (Filter.Frequently.of_forall fun κ => ⟨rfl, by dsimp only [mpSchedW]; omega, rfl⟩)⟩

end MP12ConcreteTests

section KeyGenReconciliationTests

open Cslib.Crypto.GPVIBE Cslib.Crypto.GPVSignature DualRegev
open Turing.MultiTapeTM
open scoped ENNReal NNReal _root_.Matrix

private example {n m w η : ℕ} {Trapdoor : Type} (T : GPVTrapdoor n m w Trapdoor)
    (H : Fin 2 → Fin n → ZMod (2 ^ w)) (tr : Trapdoor) :
    (gpvIBEStatelessHandler (PMF.pure (H 0)) (fun u => ProbComp.eval (T.samplePre tr u))
        (Sum.inl (0 : Fin 2)) ⟨[], []⟩).map Prod.fst =
      ProbComp.eval ((gpvIBE T η H).keyGen tr (0 : Fin 2)) ∧
    (gpvIBEStatelessHandler (PMF.pure (H 0)) (fun u => ProbComp.eval (T.samplePre tr u))
        (Sum.inl (0 : Fin 2)) ⟨[(0, H 0)], []⟩).map Prod.fst =
      ProbComp.eval ((gpvIBE T η H).keyGen tr (0 : Fin 2)) :=
  ⟨gpvIBEStatelessHandler_inl_eq_gpvIBE_keyGen (η := η) T H tr 0 ⟨[], []⟩ (fun _ h => by cases h),
    gpvIBEStatelessHandler_inl_eq_gpvIBE_keyGen (η := η) T H tr 0 ⟨[(0, H 0)], []⟩
      (fun _ h => by simpa [eq_comm] using h)⟩

private example (η : ℕ) (bit : Bool) :
    let T : GPVTrapdoor 1 1 1 Unit :=
      { trapGen := pure (0, ())
        samplePre := fun _ _ => pure 0 }
    let adv : GPVIBEAdversary 1 1 1 (Fin 2) :=
      { choose := fun _ => do
          let e ← ProbOracleComp.query (spec := GPVIBEOracleSpec 1 1 1 (Fin 2)) (.inl 0)
          return ⟨1, false, true, [decide (e 0 = 0)]⟩
        guess := fun st _ => return match st with | b :: _ => b | [] => false }
    gpvIBEStatelessGame T η adv bit = gpvIBEGame T η adv bit ∧
      (∀ (A : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1)))
        (hDist : PMF (Fin 1 → ZMod (2 ^ 1))),
        gpvIBEStatelessGameCore η A hDist (fun _ => PMF.pure 0) adv bit =
          gpvIBEGameCore η A hDist (fun _ => PMF.pure 0) adv bit) ∧
      ∀ A : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1)),
        let kSampler : (Fin 1 → ZMod (2 ^ 1)) → PMF (Fin 1 → ℤ) := fun u =>
          if u = 0 then PMF.pure 0
          else (PMF.uniformOfFintype Bool).map fun b _ => if b then 1 else 0
        gpvIBEStatelessGameCore η A (PMF.pure 0) kSampler adv bit =
          gpvIBEGameCore η A (PMF.pure 0) kSampler adv bit := by
  intro T adv
  refine ⟨gpvIBEStatelessGame_eq_of_deterministic T adv bit (fun _ _ _ u => ⟨0, by simp [T]⟩),
    fun A hDist =>
      gpvIBEStatelessGameCore_eq_of_deterministic A hDist _ (fun u _ => ⟨0, rfl⟩) adv bit,
    fun A => gpvIBEStatelessGameCore_eq_of_deterministic A _ _ (fun u hu => ⟨0, ?_⟩) adv bit⟩
  rw [PMF.mem_support_pure_iff] at hu
  simp [hu]

private example {n m w η q₁ q₂ : ℕ} {Trapdoor ID : Type} [DecidableEq ID]
    (T : GPVTrapdoor n m w Trapdoor) (tr₀ : Trapdoor) (D : PMF (Fin m → ℤ))
    (encID : ID ↪ List Bool) (adv : GPVIBEAdversary n m w ID) (hq : adv.QueryBounded q₁ q₂)
    (bit : Bool)
    (h1 : ∀ A id, OracleComp.IsCostBounded (gpvExtractIndicator id) (adv.choose A) 1)
    (h2 : ∀ A tr ch st₁,
      (ch, st₁) ∈ (ProbOracleComp.runWith (gpvIBEHandler
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w)))
        (fun u => ProbComp.eval (T.samplePre tr u))) (adv.choose A) ⟨[], []⟩).support →
      ∀ ct id, OracleComp.IsCostBounded (gpvExtractIndicator id) (adv.guess ch.state ct)
        (if (st₁.kCache.lookup id).isSome then 0 else 1))
    {ε_keyGen ε_pre ε_syn : ℝ≥0}
    (hkey : CloseTo ((ProbComp.eval T.trapGen).map Prod.fst)
      (PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))) ε_keyGen)
    (hpre : ∀ keys ∈ (ProbComp.eval T.trapGen).support,
      ∀ u ∈ (gpvSyndromeDist D keys.1).support,
        CloseTo (ProbComp.eval (T.samplePre keys.2 u)) (gpvCondPre D keys.1 u) ε_pre)
    (hsyn : CloseTo
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))).map (A, ·))
      ((PMF.uniformOfFintype (_root_.Matrix (Fin m) (Fin n) (ZMod (2 ^ w)))).bind fun A =>
        (gpvSyndromeDist D A).map (A, ·)) ε_syn) :
    let hDist := PMF.uniformOfFintype (Fin n → ZMod (2 ^ w))
    ProbOracleComp.runWith (gpvIBEStatelessHandler hDist
        (fun u => ProbComp.eval (T.samplePre tr₀ u)))
        (adv.choose 0) ⟨[], []⟩ =
      ProbOracleComp.runWith (gpvIBEHandler hDist
          (fun u => ProbComp.eval (T.samplePre tr₀ u)))
          (adv.choose 0) ⟨[], []⟩ ∧
      gpvIBEStatelessGame T η adv bit = gpvIBEGame T η adv bit ∧
      (gpvDedupExtractAdv encID adv).QueryBounded q₁ q₂ ∧
      gpvIBEGame T η (gpvDedupExtractAdv encID adv) bit =
        gpvIBEGame T η adv bit ∧
      gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) bit =
        gpvIBEGame T η adv bit ∧
      Game.advantage
          (gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) false)
          (gpvIBEStatelessGame T η (gpvDedupExtractAdv encID adv) true) ≤
        gpvIBEConcreteError q₁ q₂ ε_keyGen ε_pre ε_syn (gpvIBELWEProb η q₁ D adv) :=
  ⟨gpvIBEStateless_runWith_eq_memoized _ _ (adv.choose 0) ⟨[], []⟩ (h1 0),
    gpvIBEStatelessGame_eq_gpvIBEGame_of_distinctExtract T adv bit h1 h2,
    gpvDedupExtractAdv_queryBounded encID hq,
    gpvIBEGame_gpvDedupExtractAdv_eq T encID adv bit,
    gpvIBEStatelessGame_dedupExtractAdv_eq_gpvIBEGame T encID adv bit,
    gpvIBEStatelessGame_dedupExtractAdv_advantage_le_concreteError T D encID
      adv hq hkey hpre hsyn⟩

private example {q₁ q₂ : ℕ} (adv : GPVIBEAdversary 1 (30 + 1 * 20) 20 (List Bool))
    (hq : adv.QueryBounded q₁ q₂) :
    let N := 100 * (2 * 1760 + 1) ^ 50
    let hN : 0 < N := by positivity
    let T := gpvMPTrapdoorIdeal 1 30 20 1 1760 N hN 220 (by norm_num)
    Game.advantage
        (gpvIBEStatelessGame T 1 (gpvDedupExtractAdv Cslib.Encoding.encBits adv) false)
        (gpvIBEStatelessGame T 1 (gpvDedupExtractAdv Cslib.Encoding.encBits adv) true) ≤
      gpvIBEConcreteError q₁ q₂ (lhlBound 1 30 20)
        (gpvMPPreimageError 1 30 20 1760 N ((1 / 2 : ℝ) ^ 14))
        (gpvMPSyndromeError 1 30 20 (1 / 16))
        (gpvIBELWEProb 1 q₁ (gpvIntGaussian (30 + 1 * 20) 220 (by norm_num)) adv) := by
  intro N hN T
  have hη14 : ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 14) ≤ 4 :=
    (Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 14).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hsη : Real.sqrt 5 * Real.sqrt (1 + ((30 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
      ((20 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 14) ≤ 220 := by
    have h55 : Real.sqrt 5 * Real.sqrt (1 + ((30 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
        ((20 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) ≤ 55 := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul h55 hη14 (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans
      (by norm_num)
  have htail : (220 : ℝ) * Real.sqrt (30 + 1 * 20 : ℕ) ≤ (1760 : ℝ) := by
    have h8 : Real.sqrt (30 + 1 * 20 : ℕ) ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [h8]
  have hη2 : 2 * ZLattice.smoothingParameter ZLattice.intLatticeReal (1 / 16 : ℝ) ≤ 220 :=
    (mul_le_mul_of_nonneg_left eta_sixteenth_le_two (by norm_num)).trans (by norm_num)
  exact gpvMPTrapdoorIdeal_stateless_dedupExtractAdv_advantage_le_concreteError hN 220 (by norm_num)
    le_rfl (by norm_num) htail (by positivity)
    (lt_of_le_of_lt concrete_one_add_pow_le_three_halves (by norm_num))
    (by norm_num) (by norm_num) hsη hη2 Cslib.Encoding.encBits adv hq

private example (η : ℕ) (bit : Bool) :
    let kSampler : (Fin 1 → ZMod (2 ^ 1)) → PMF (Fin 1 → ℤ) :=
      fun _ => (PMF.uniformOfFintype Bool).map fun b _ => if b then 1 else 0
    let A₀ : _root_.Matrix (Fin 1) (Fin 1) (ZMod (2 ^ 1)) := 0
    (gpvRepeatExtractSepAdv (n := 1) (m := 1) (w := 1)).QueryBounded 2 0 ∧
      gpvIBEStatelessGameCore η A₀ (PMF.uniformOfFintype _) kSampler
          gpvRepeatExtractSepAdv bit ≠
        gpvIBEGameCore η A₀ (PMF.uniformOfFintype _) kSampler gpvRepeatExtractSepAdv bit := by
  intro kSampler A₀
  refine ⟨gpvRepeatExtractSepAdv_queryBounded,
    (gpvIBEStatelessGameCore_repeatSep_ne_memoized A₀ (PMF.uniformOfFintype _) kSampler bit ?_).2.2⟩
  refine ⟨0, (PMF.mem_support_iff _ _).mpr (by simp), fun _ => 0, ?_,
    fun _ => 1, ?_, fun h => by
      have := congrFun h 0
      norm_num at this⟩
  · exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨false, (PMF.mem_support_iff _ _).mpr (by simp), rfl⟩
  · exact (PMF.mem_support_map_iff _ _ _).mpr
      ⟨true, (PMF.mem_support_iff _ _).mpr (by simp), rfl⟩

/-- Negative repeated-`Extract` IND-ID-CPA witness: on zero-error correct `η = 1`
`gpvRepeatExtractAttackTrapdoor`, `gpvRepeatExtractAttackAdv` achieves advantage `≥ 1 / 64 > 0` in
unrestricted `gpvIBEStatelessGame`, while `gpvDedupExtractAdv` drops its advantage to `0`. -/
private example (encID : Fin 2 ↪ List Bool) :
    (gpvIBE gpvRepeatExtractAttackTrapdoor 1 (fun _ : Fin 2 => 0)).Correct ∧
      gpvRepeatExtractAttackAdv.QueryBounded 4 0 ∧
      (1 / 64 : ℝ≥0) ≤
        Game.advantage
          (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1 gpvRepeatExtractAttackAdv false)
          (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1 gpvRepeatExtractAttackAdv true) ∧
      Game.advantage
        (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1
          (gpvDedupExtractAdv encID gpvRepeatExtractAttackAdv) false)
        (gpvIBEStatelessGame gpvRepeatExtractAttackTrapdoor 1
          (gpvDedupExtractAdv encID gpvRepeatExtractAttackAdv) true) = 0 :=
  ⟨gpvRepeatExtractAttackTrapdoor_correct (Fin 2) _, gpvRepeatExtractAttackAdv_queryBounded,
    advantage_gpvIBEStatelessGame_repeatExtractAttack_ge,
    advantage_gpvIBEStatelessGame_dedupExtractAdv_repeatExtractAttack_eq_zero encID⟩

/-- Jointly decryptable `η = 1` separation witness (`n = 1`, `mbar = 30`, `w = 20`, `s = 220`,
`bound = 1760`, `N = 100 * (2 * 1760 + 1) ^ 50`, `ε = (1 / 2) ^ 14`): simultaneously certifies
zero-error `gpvMPTrapdoorIdeal_correct` alongside `gpvMPTrapdoorIdeal_stateless_ne_memoized`. -/
private example (bit : Bool) :
    let N := 100 * (2 * 1760 + 1) ^ 50
    let hN : 0 < N := by positivity
    let T := gpvMPTrapdoorIdeal 1 30 20 1 1760 N hN 220 (by norm_num)
    (gpvIBE T 1 (fun _ : Fin 2 => 0)).Correct ∧
      gpvIBEStatelessGame T 1 gpvRepeatExtractSepAdv bit ≠
        gpvIBEGame T 1 gpvRepeatExtractSepAdv bit := by
  intro N hN T
  have hη14 : ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 14) ≤ 4 :=
    (Cslib.ForMathlib.ZLattice.smoothingParameter_intLatticeReal_halfPow_le 14).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  have hsη : Real.sqrt 5 * Real.sqrt (1 + ((30 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
      ((20 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) *
      ZLattice.smoothingParameter ZLattice.intLatticeReal ((1 / 2 : ℝ) ^ 14) ≤ 220 := by
    have h55 : Real.sqrt 5 * Real.sqrt (1 + ((30 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) *
        ((20 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) ^ 2) ≤ 55 := by
      rw [← Real.sqrt_mul (by norm_num)]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    exact (mul_le_mul h55 hη14 (ZLattice.smoothingParameter_nonneg _ _) (by norm_num)).trans
      (by norm_num)
  have htail : (220 : ℝ) * Real.sqrt (30 + 1 * 20 : ℕ) ≤ (1760 : ℝ) := by
    have h8 : Real.sqrt (30 + 1 * 20 : ℕ) ≤ 8 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith only [h8]
  have herr_lhs : (gpvMPPreimageError 1 30 20 1760 N ((1 / 2 : ℝ) ^ 14) : ℝ) < 1 / 40 := by
    exact_mod_cast concrete_preimageError_lt_fortieth
  have herr_rhs :
      (1 / 40 : ℝ) < 1 - 1 / (1 + Real.exp (-Real.pi * (30 + 1 * 20 : ℝ) / 220 ^ 2)) := by
    have hexp : 1 / 2 ≤ Real.exp (-Real.pi * (30 + 1 * 20 : ℝ) / 220 ^ 2) :=
      (by linarith only [Real.pi_lt_four] :
          (1 / 2 : ℝ) ≤ -Real.pi * (30 + 1 * 20 : ℝ) / 220 ^ 2 + 1).trans (Real.add_one_le_exp _)
    have hdiv : 1 / (1 + Real.exp (-Real.pi * (30 + 1 * 20 : ℝ) / 220 ^ 2)) ≤ 2 / 3 :=
      (div_le_iff₀ (by positivity)).mpr (by linarith only [hexp])
    linarith only [hdiv]
  exact ⟨gpvMPTrapdoorIdeal_correct hN 220 (by norm_num) (Fin 2) _ (by norm_num) (by norm_num)
      (by norm_num),
    gpvMPTrapdoorIdeal_stateless_ne_memoized hN (by decide) 220 (by norm_num) (by norm_num) htail
      (by positivity) (lt_of_le_of_lt concrete_one_add_pow_le_three_halves (by norm_num)) hsη
      (by simpa [Nat.cast_add, Nat.cast_mul] using herr_lhs.trans herr_rhs) bit⟩

end KeyGenReconciliationTests
