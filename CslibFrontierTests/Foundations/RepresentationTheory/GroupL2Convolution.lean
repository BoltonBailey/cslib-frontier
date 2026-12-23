/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.GroupTheory.SL2F4Gowers
import CslibFrontier.Foundations.RepresentationTheory.FiniteGroupPeterWeyl
import CslibFrontier.Foundations.RepresentationTheory.GroupL2Convolution
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option linter.privateModule false

/-!
# Concrete client tests for finite-group `L²(G)` convolution and Plancherel

Strict `module` client checks (using plain `import`, never `import all`) covering:
* concrete `decide` checks on `Multiplicative (ZMod 2)` over `ℤ` and concrete rational evaluations
  on non-Abelian `D₃ = DihedralGroup 3 ≅ S₃` over `ℚ` (non-commutativity, associativity,
  `*`-anti-homomorphism, convolution powers, and left/right adjointness);
* concrete `UnitaryFourierSystem` on `D₁ = DihedralGroup 1 ≅ C₂` over `ℚ` (Peter–Weyl inversion,
  Plancherel inner products `convInner` and `l2Inner`, and Frobenius adjointness);
* explicit real orthogonal `UnitaryFourierSystem` on `S₃` (`1² + 1² + 2² = 6`) via the `3 × 2`
  Helmert isometry, exercising Peter–Weyl inversion, real Parseval, and Gowers flattening;
* boundary `|G| = 1` (`Unit`) witness;
* concrete non-orthogonal representation on `Equiv.Perm (Fin 2)` unitarized via
  `Cslib.unitarizeMatrixRep`;
* unconditional complex `Cslib.exists_unitaryFourierSystem_complex` on `S₃` and coprime
  positive-characteristic `Cslib.RepresentationTheory.PeterWeyl.plancherel_split` over
  `AlgebraicClosure (ZMod 5)`;
* `EuclideanSpace` regular `*`-representation, `LinearMap.adjoint`, symmetry, and Young `L¹`-`L²`;
* non-vacuous `GF4.SL2` (`|SL₂(𝔽₄)| = 60`) witnesses for
  `Cslib.GF4.sl2GF4UnitaryFourierSystem` and `Cslib.GF4.gowers_conv_l2_sq_le_sl2GF4`.
-/

namespace Cslib.GroupL2Convolution.Tests

open Matrix Finset
open scoped BigOperators InnerProductSpace

/-! ### 1. Pure `decide` checks and non-Abelian `D₃ = DihedralGroup 3 ≅ S₃` over `ℚ` -/

private def z2F : Multiplicative (ZMod 2) → ℤ := fun g => if g = 1 then 3 else -5
private def z2H : Multiplicative (ZMod 2) → ℤ := fun g => if g = 1 then 2 else 7

-- Kernel-reducible `decide` witness on `Multiplicative (ZMod 2)` over `ℤ`.
example :
    groupConv z2F z2H 1 = -29 ∧
    groupConv z2F z2H (Multiplicative.ofAdd 1) = 11 ∧
    convStar (groupConv z2F z2H) (Multiplicative.ofAdd 1) =
      groupConv (convStar z2H) (convStar z2F) (Multiplicative.ofAdd 1) ∧
    convInner (groupConv z2F z2H) z2F = convInner z2H (groupConv (convStar z2F) z2F) ∧
    convInner (groupConv z2F z2H) z2F = convInner z2F (groupConv z2F (convStar z2H)) := by
  decide

private theorem sum_dihedral3 {K : Type*} [AddCommMonoid K] (f : DihedralGroup 3 → K) :
    ∑ g : DihedralGroup 3, f g =
      f (.r 0) + f (.r 1) + f (.r 2) + f (.sr 0) + f (.sr 1) + f (.sr 2) := by
  rw [Fintype.sum_equiv DihedralGroup.equivSum _ (fun s => f (DihedralGroup.equivSum.symm s))
    (fun g => by simp only [Equiv.symm_apply_apply]), Fintype.sum_sum_type]
  change (∑ i : Fin 3, f (.r i)) + (∑ i : Fin 3, f (.sr i)) = _
  simp only [Fin.sum_univ_three, add_assoc]; rfl

private theorem sum_dihedral1 {K : Type*} [AddCommMonoid K] (f : DihedralGroup 1 → K) :
    ∑ g : DihedralGroup 1, f g = f (.r 0) + f (.sr 0) := by
  rw [Fintype.sum_equiv DihedralGroup.equivSum _ (fun s => f (DihedralGroup.equivSum.symm s))
    (fun g => by simp only [Equiv.symm_apply_apply]), Fintype.sum_sum_type]
  change (∑ i : Fin 1, f (.r i)) + (∑ i : Fin 1, f (.sr i)) = _
  simp only [Fin.sum_univ_one]; rfl

private def d3R1 : DihedralGroup 3 := DihedralGroup.r 1
private def d3SR0 : DihedralGroup 3 := DihedralGroup.sr 0

private def d3F : DihedralGroup 3 → ℤ :=
  fun g => if g = d3R1 then 1 else if g = d3SR0 then 2 else 0

private def d3H : DihedralGroup 3 → ℤ :=
  fun g => if g = d3SR0 then 3 else if g = 1 then -1 else 0

private def d3K : DihedralGroup 3 → ℤ :=
  fun g => if g = d3R1 * d3SR0 then 5 else if g = d3R1 then -2 else 1

-- Concrete non-commutativity, convolution *-algebra laws, and left/right adjointness on D₃ over ℤ.
example :
    groupConv d3F d3H ≠ groupConv d3H d3F ∧
    groupConv d3F d3H (d3R1 * d3SR0) = 3 ∧
    groupConv d3H d3F (d3R1 * d3SR0) = 0 ∧
    groupConv (groupConv d3F d3H) d3K (1 : DihedralGroup 3) =
      groupConv d3F (groupConv d3H d3K) 1 ∧
    convStar (groupConv d3F d3H) (d3SR0 * d3R1) =
      groupConv (convStar d3H) (convStar d3F) (d3SR0 * d3R1) ∧
    convInner (groupConv d3F d3H) d3K = convInner d3H (groupConv (convStar d3F) d3K) ∧
    convInner (groupConv d3F d3H) d3K = convInner d3F (groupConv d3K (convStar d3H)) ∧
    star (convInner d3F d3H) = convInner d3H d3F ∧
    convInner (fun x => d3F (d3R1 * x)) (fun x => d3H (d3R1 * x)) = convInner d3F d3H ∧
    convInner (fun x => d3F (x * d3SR0)) (fun x => d3H (x * d3SR0)) = convInner d3F d3H ∧
    groupConv (convPow d3F 1) (convPow d3F 2) 1 = convPow d3F 3 1 ∧
    convStar (convPow d3F 2) d3R1 = convPow (convStar d3F) 2 d3R1 := by
  have hfh : groupConv d3F d3H (d3R1 * d3SR0) = 3 := by
    simp only [groupConv, sum_dihedral3, d3F, d3H, d3R1, d3SR0]
    decide
  have hhf : groupConv d3H d3F (d3R1 * d3SR0) = 0 := by
    simp only [groupConv, sum_dihedral3, d3F, d3H, d3R1, d3SR0]
    decide
  have hne : groupConv d3F d3H ≠ groupConv d3H d3F := fun heq => by
    have h := congrFun heq (d3R1 * d3SR0)
    rw [hfh, hhf] at h
    norm_num at h
  exact ⟨hne, hfh, hhf, congrFun (MatrixFourier.groupConv_assoc d3F d3H d3K) 1,
    congrFun (convStar_groupConv d3F d3H) (d3SR0 * d3R1),
    convInner_groupConv_left d3F d3H d3K, convInner_groupConv_right d3F d3H d3K,
    convInner_conj_symm d3F d3H, convInner_mulLeft d3R1 d3F d3H, convInner_mulRight d3SR0 d3F d3H,
    congrFun (convPow_add d3F 1 2) 1, congrFun (convStar_convPow d3F 2) d3R1⟩

-- Exact point-mass multiplication on D₃: δ_{r₁} * δ_{sr₀} = δ_{r₁·sr₀} ≠ δ_{sr₀·r₁}.
example :
    groupConv (Pi.single d3R1 (1 : ℚ)) (Pi.single d3SR0 (1 : ℚ)) (d3R1 * d3SR0) = 1 ∧
    groupConv (Pi.single d3R1 (1 : ℚ)) (Pi.single d3SR0 (1 : ℚ)) (d3SR0 * d3R1) = 0 := by
  rw [MatrixFourier.groupConv_single_mul_single, one_mul]
  decide

/-! ### 2. Concrete `UnitaryFourierSystem` on `DihedralGroup 1 ≅ C₂` over `ℚ` -/

private def d1SignMat : DihedralGroup 1 →* Matrix (Fin 1) (Fin 1) ℚ where
  toFun
    | DihedralGroup.r _ => Matrix.of fun _ _ => 1
    | DihedralGroup.sr _ => Matrix.of fun _ _ => -1
  map_one' := by
    ext i j; fin_cases i; fin_cases j; rfl
  map_mul' g h := by
    ext i j; fin_cases i; fin_cases j
    cases g <;> cases h <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one] <;>
      norm_num

private def d1SystemQ : UnitaryFourierSystem (DihedralGroup 1) ℚ (Fin 2) (fun _ => 1) where
  rep
    | 0 => 1
    | 1 => d1SignMat
  weight _ := 1
  unitary i g := by
    match i with
    | 0 =>
      ext a b; fin_cases a; fin_cases b
      simp only [one_apply, Matrix.conjTranspose_one, Matrix.one_mul]
    | 1 =>
      ext a b; fin_cases a; fin_cases b
      cases g <;>
        simp only [d1SignMat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
          star_trivial] <;>
        norm_num
  regularChar_one := by
    rw [Fin.sum_univ_two]
    have hcard : (Fintype.card (DihedralGroup 1) : ℚ) = 2 := by
      rw [DihedralGroup.card]; norm_num
    rw [hcard]
    simp only [one_apply, d1SignMat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace,
      Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_one]
    change (1 : ℚ) * 1 + 1 * 1 = 2
    norm_num
  regularChar_ne_one g hg := by
    rw [Fin.sum_univ_two]
    cases g with
    | r i =>
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact absurd rfl hg
    | sr i =>
      simp only [one_apply, d1SignMat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace,
        Matrix.diag_apply, Matrix.one_apply_eq, Matrix.of_apply, Fin.sum_univ_one]
      norm_num

private def d1F : DihedralGroup 1 → ℚ := fun g => if g = 1 then 3 else -5
private def d1H : DihedralGroup 1 → ℚ := fun g => if g = 1 then 2 else 7

example :
    (Fintype.card (DihedralGroup 1) : ℚ) * d1F (DihedralGroup.sr 0) =
      ∑ i : Fin 2, d1SystemQ.weight i *
        (fourierMat (d1SystemQ.rep i) d1F * (d1SystemQ.rep i (DihedralGroup.sr 0))ᴴ).trace ∧
    (Fintype.card (DihedralGroup 1) : ℚ) * convInner d1F d1H = -58 ∧
    l2Inner d1F d1H = -29 / 2 ∧
    l2Inner (groupConv d1F d1H) d1F = l2Inner d1H (groupConv (convStar d1F) d1F) ∧
    l2Inner (groupConv d1F d1H) d1F = l2Inner d1F (groupConv d1F (convStar d1H)) ∧
    fourierMat d1SignMat (convStar d1F) = (fourierMat d1SignMat d1F)ᴴ ∧
    frobInner (fourierMat d1SignMat d1F * fourierMat d1SignMat d1H)
      (fourierMat d1SignMat d1F) =
      frobInner (fourierMat d1SignMat d1H)
        ((fourierMat d1SignMat d1F)ᴴ * fourierMat d1SignMat d1F) ∧
    frobInner (fourierMat d1SignMat d1F * fourierMat d1SignMat d1H)
      (fourierMat d1SignMat d1F) =
      frobInner (fourierMat d1SignMat d1F)
        (fourierMat d1SignMat d1F * (fourierMat d1SignMat d1H)ᴴ) ∧
    (Fintype.card (DihedralGroup 1) : ℚ) *
      ∑ x : DihedralGroup 1, ∑ y : DihedralGroup 1, star (d1F x) * star (d1H y) * d1F (x * y) =
      ∑ i : Fin 2, d1SystemQ.weight i *
        frobInner (fourierMat (d1SystemQ.rep i) d1F * fourierMat (d1SystemQ.rep i) d1H)
          (fourierMat (d1SystemQ.rep i) d1F) := by
  have hinv := d1SystemQ.peterWeyl_inversion d1F (DihedralGroup.sr 0)
  have hpl := d1SystemQ.plancherel_convInner d1F d1H
  have hcard : (Fintype.card (DihedralGroup 1) : ℚ) = 2 := by
    rw [DihedralGroup.card]; norm_num
  have hne2 : (Fintype.card (DihedralGroup 1) : ℚ) ≠ 0 := by rw [hcard]; norm_num
  have hl2 := d1SystemQ.plancherel_l2Inner hne2 d1F d1H
  have hstar := fourierMat_convStar d1SignMat (d1SystemQ.unitary 1) d1F
  have hfrob := frobInner_mul_left (fourierMat d1SignMat d1F) (fourierMat d1SignMat d1H)
    (fourierMat d1SignMat d1F)
  have hfrobR := frobInner_mul_right (fourierMat d1SignMat d1F) (fourierMat d1SignMat d1H)
    (fourierMat d1SignMat d1F)
  have htriple := d1SystemQ.plancherel_triple_conv d1F d1H d1F
  have hrhs : (∑ i : Fin 2, d1SystemQ.weight i *
      frobInner (fourierMat (d1SystemQ.rep i) d1F) (fourierMat (d1SystemQ.rep i) d1H)) = -58 := by
    rw [Fin.sum_univ_two]
    simp only [d1SystemQ, frobInner, fourierMat, sum_dihedral1, d1F, d1H, d1SignMat,
      MonoidHom.coe_mk, OneHom.coe_mk, one_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul, star_trivial]
    have h1 : (DihedralGroup.r (0 : ZMod 1)) = 1 := rfl
    have hsr : DihedralGroup.sr (0 : ZMod 1) ≠ 1 := by decide
    simp only [h1, hsr, ↓reduceIte]
    norm_num
  refine ⟨hinv, ?_, ?_, l2Inner_groupConv_left d1F d1H d1F, l2Inner_groupConv_right d1F d1H d1F,
    hstar, hfrob, hfrobR, htriple⟩
  · rw [hpl, hrhs]
  · rw [hl2, hcard, hrhs]; norm_num

/-! ### 3. Explicit real orthogonal `UnitaryFourierSystem` on `S₃` (`1² + 1² + 2² = 6`) -/

private def s3Swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def s3Swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

private noncomputable def helmert3 : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => (Real.sqrt 2)⁻¹
    | 0, 1 => (Real.sqrt 6)⁻¹
    | 1, 0 => -(Real.sqrt 2)⁻¹
    | 1, 1 => (Real.sqrt 6)⁻¹
    | 2, 0 => 0
    | 2, 1 => -2 * (Real.sqrt 6)⁻¹

private theorem helmert3_transpose_mul : helmert3ᵀ * helmert3 = 1 := by
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hs6 : ((Real.sqrt 6)⁻¹) ^ 2 = (6 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [helmert3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.one_apply, Fin.sum_univ_three] <;>
    norm_num <;>
    nlinarith [hs2, hs6]

private theorem helmert3_mul_transpose :
    helmert3 * helmert3ᵀ =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) - ((3 : ℝ)⁻¹ • Matrix.of fun _ _ => 1) := by
  have hs2 : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  have hs6 : ((Real.sqrt 6)⁻¹) ^ 2 = (6 : ℝ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [helmert3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Fin.sum_univ_two] <;>
    norm_num <;>
    nlinarith [hs2, hs6]

private def permMat3 (σ : Equiv.Perm (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i = σ j then 1 else 0

private theorem permMat3_one : permMat3 1 = 1 := by
  ext i j
  simp only [permMat3, Matrix.of_apply, Equiv.Perm.one_apply, Matrix.one_apply]
  by_cases h : i = j <;> simp only [h, ↓reduceIte]

private theorem permMat3_mul (σ τ : Equiv.Perm (Fin 3)) :
    permMat3 (σ * τ) = permMat3 σ * permMat3 τ := by
  ext i j
  simp only [permMat3, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ j)]
  · simp only [↓reduceIte, mul_one]
    by_cases h : i = σ (τ j) <;> simp only [h, ↓reduceIte]
  · intro k _ hk
    simp only [hk, ↓reduceIte, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_univ (τ j)) hnot

private theorem permMat3_orth (σ : Equiv.Perm (Fin 3)) : (permMat3 σ)ᵀ * permMat3 σ = 1 := by
  ext i j
  simp only [permMat3, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (σ i)]
  · simp only [↓reduceIte, one_mul, EmbeddingLike.apply_eq_iff_eq]
  · intro k _ hk
    simp only [hk, ↓reduceIte, zero_mul]
  · intro hnot
    exact absurd (Finset.mem_univ (σ i)) hnot

private theorem allOnes3_mul_permMat3_mul_helmert3 (σ : Equiv.Perm (Fin 3)) :
    (Matrix.of fun (_ _ : Fin 3) => (1 : ℝ)) * permMat3 σ * helmert3 = 0 := by
  have hcol : (Matrix.of fun (_ _ : Fin 3) => (1 : ℝ)) * helmert3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [helmert3, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply,
        Fin.sum_univ_three] <;>
      ring
  have hJp : (Matrix.of fun (_ _ : Fin 3) => (1 : ℝ)) * permMat3 σ =
      Matrix.of fun _ _ => (1 : ℝ) := by
    ext i j
    simp only [permMat3, Matrix.mul_apply, Matrix.of_apply, one_mul]
    rw [Finset.sum_eq_single (σ j)]
    · simp only [↓reduceIte]
    · intro k _ hk; simp only [hk, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_univ (σ j)) hnot
  rw [hJp, hcol]

private noncomputable def s3StdRep2 : Equiv.Perm (Fin 3) →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun σ := helmert3ᵀ * permMat3 σ * helmert3
  map_one' := by rw [permMat3_one, Matrix.mul_one, helmert3_transpose_mul]
  map_mul' σ τ := by
    have hsplit : helmert3 * helmert3ᵀ + ((3 : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ)) = 1 := by
      rw [helmert3_mul_transpose, sub_add_cancel]
    calc helmert3ᵀ * permMat3 (σ * τ) * helmert3
        = helmert3ᵀ * permMat3 σ * ((1 : Matrix (Fin 3) (Fin 3) ℝ) * (permMat3 τ * helmert3)) := by
            rw [permMat3_mul, Matrix.one_mul]; simp only [Matrix.mul_assoc]
      _ = helmert3ᵀ * permMat3 σ *
            ((helmert3 * helmert3ᵀ + ((3 : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ))) *
              (permMat3 τ * helmert3)) := by rw [hsplit]
      _ = (helmert3ᵀ * permMat3 σ * helmert3) * (helmert3ᵀ * permMat3 τ * helmert3) +
            (3 : ℝ)⁻¹ • (helmert3ᵀ * permMat3 σ *
              ((Matrix.of fun _ _ => (1 : ℝ)) * permMat3 τ * helmert3)) := by
            simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
              Matrix.mul_assoc]
      _ = (helmert3ᵀ * permMat3 σ * helmert3) * (helmert3ᵀ * permMat3 τ * helmert3) := by
            rw [allOnes3_mul_permMat3_mul_helmert3, Matrix.mul_zero, smul_zero, add_zero]

private theorem s3StdRep2_orth (σ : Equiv.Perm (Fin 3)) :
    (s3StdRep2 σ)ᴴ * s3StdRep2 σ = 1 := by
  have hsplit : helmert3 * helmert3ᵀ + ((3 : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ)) = 1 := by
    rw [helmert3_mul_transpose, sub_add_cancel]
  change (helmert3ᵀ * permMat3 σ * helmert3)ᵀ * (helmert3ᵀ * permMat3 σ * helmert3) = 1
  calc (helmert3ᵀ * permMat3 σ * helmert3)ᵀ * (helmert3ᵀ * permMat3 σ * helmert3)
      = helmert3ᵀ * (permMat3 σ)ᵀ * ((helmert3 * helmert3ᵀ) * (permMat3 σ * helmert3)) := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = helmert3ᵀ * (permMat3 σ)ᵀ *
          ((helmert3 * helmert3ᵀ + ((3 : ℝ)⁻¹ • Matrix.of fun _ _ => (1 : ℝ))) *
            (permMat3 σ * helmert3)) := by
          simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.mul_assoc]
          have h0 := allOnes3_mul_permMat3_mul_helmert3 σ
          rw [Matrix.mul_assoc] at h0
          rw [h0, Matrix.mul_zero, Matrix.mul_zero, smul_zero, add_zero]
    _ = helmert3ᵀ * ((permMat3 σ)ᵀ * permMat3 σ) * helmert3 := by
          rw [hsplit, Matrix.one_mul]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [permMat3_orth, Matrix.mul_one, helmert3_transpose_mul]

private theorem trace_s3StdRep2 (σ : Equiv.Perm (Fin 3)) :
    (s3StdRep2 σ).trace = (permMat3 σ).trace - 1 := by
  change (helmert3ᵀ * permMat3 σ * helmert3).trace = (permMat3 σ).trace - 1
  rw [Matrix.trace_mul_cycle, helmert3_mul_transpose, Matrix.sub_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have htrJ : ((Matrix.of fun (_ _ : Fin 3) => (1 : ℝ)) * permMat3 σ).trace = 3 := by
    simp only [permMat3, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
      one_mul]
    have hcol : ∀ i : Fin 3, (∑ x : Fin 3, if x = σ i then (1 : ℝ) else 0) = 1 := fun i => by
      rw [Finset.sum_eq_single (σ i)]
      · simp only [↓reduceIte]
      · intro x _ hx; simp only [hx, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_univ (σ i)) hnot
    simp_rw [hcol]
    norm_num
  rw [htrJ]
  ring

private def s3SignRepR : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℝ where
  toFun g := Matrix.of fun _ _ => ((Equiv.Perm.sign g : ℤ) : ℝ)
  map_one' := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.of_apply, map_one, Units.val_one, Int.cast_one, Matrix.one_apply_eq]
  map_mul' g h := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one, map_mul, Units.val_mul,
      Int.cast_mul]

private def s3Dim : Fin 3 → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 2

private noncomputable def s3Rep :
    ∀ i : Fin 3, Equiv.Perm (Fin 3) →* Matrix (Fin (s3Dim i)) (Fin (s3Dim i)) ℝ
  | 0 => 1
  | 1 => s3SignRepR
  | 2 => s3StdRep2

private noncomputable def s3RealSystem :
    UnitaryFourierSystem (Equiv.Perm (Fin 3)) ℝ (Fin 3) s3Dim where
  rep := s3Rep
  weight i := (s3Dim i : ℝ)
  unitary i g := by
    match i with
    | 0 =>
      change (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1
      rw [Matrix.transpose_one, Matrix.one_mul]
    | 1 =>
      change (s3SignRepR g)ᵀ * s3SignRepR g = 1
      ext a b
      fin_cases a; fin_cases b
      simp only [s3SignRepR, Matrix.mul_apply, Matrix.transpose_apply, MonoidHom.coe_mk,
        OneHom.coe_mk, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq]
      rcases Int.units_eq_one_or (Equiv.Perm.sign g) with hs | hs <;> simp [hs]
    | 2 => exact s3StdRep2_orth g
  regularChar_one := by
    have htr0 : (s3Rep 0 1).trace = 1 := by
      change ((1 : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℝ) 1).trace = 1
      rw [map_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
    have htr1 : (s3Rep 1 1).trace = 1 := by
      change (s3SignRepR 1).trace = 1
      rw [map_one, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
    have htr2 : (s3Rep 2 1).trace = 2 := by
      change (s3StdRep2 1).trace = 2
      rw [map_one, Matrix.trace_one, Fintype.card_fin]; norm_num
    have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]; norm_num
    rw [Fin.sum_univ_three, htr0, htr1, htr2, hcard]
    simp only [s3Dim]
    norm_num
  regularChar_ne_one g hg := by
    have htr0 : (s3Rep 0 g).trace = 1 := by
      change ((1 : Equiv.Perm (Fin 3) →* Matrix (Fin 1) (Fin 1) ℝ) g).trace = 1
      rw [one_apply, Matrix.trace_one, Fintype.card_fin, Nat.cast_one]
    have htr1 : (s3Rep 1 g).trace = ((Equiv.Perm.sign g : ℤ) : ℝ) := by
      change (s3SignRepR g).trace = _
      simp only [s3SignRepR, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace, Matrix.diag_apply,
        Matrix.of_apply, Fin.sum_univ_one]
    have htr2 : (s3Rep 2 g).trace = (permMat3 g).trace - 1 := trace_s3StdRep2 g
    rw [Fin.sum_univ_three, htr0, htr1, htr2]
    simp only [s3Dim, Nat.cast_one, Nat.cast_ofNat]
    have hfix : (permMat3 g).trace =
        ((Finset.univ.filter fun i : Fin 3 => i = g i).card : ℝ) := by
      simp only [permMat3, Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Finset.sum_boole]
    rw [hfix]
    have hdec : ((Equiv.Perm.sign g : ℤ) = -1 ∧
          (Finset.univ.filter fun i : Fin 3 => i = g i).card = 1) ∨
        ((Equiv.Perm.sign g : ℤ) = 1 ∧
          (Finset.univ.filter fun i : Fin 3 => i = g i).card = 0) := by
      clear htr0 htr1 htr2 hfix
      revert g hg
      decide
    rcases hdec with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · simp only [hs, ht]; norm_num
    · simp only [hs, ht]; norm_num

-- Non-vacuous real Parseval and Plancherel Gowers flattening on S₃ (d_min = 1).
example :
    let f : Equiv.Perm (Fin 3) → ℝ := Pi.single 1 1 - Pi.single s3Swap01 1
    let h : Equiv.Perm (Fin 3) → ℝ := Pi.single 1 1 + Pi.single s3Swap12 1
    (∑ g : Equiv.Perm (Fin 3), f g = 0) ∧
    (∑ i : Fin 3, s3RealSystem.weight i * frobNormSq (fourierMat (s3RealSystem.rep i) f) = 12) ∧
    (1 * ∑ x : Equiv.Perm (Fin 3), groupConv f h x ^ 2 ≤
      6 * (∑ x : Equiv.Perm (Fin 3), f x ^ 2) * (∑ x : Equiv.Perm (Fin 3), h x ^ 2)) := by
  intro f h
  have hne01 : (1 : Equiv.Perm (Fin 3)) ≠ s3Swap01 := by decide
  have hf_sum : ∑ g : Equiv.Perm (Fin 3), f g = 0 := by
    simp only [f, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, sub_self]
  have hsingle_sq : ∀ a : Equiv.Perm (Fin 3),
      ∑ g : Equiv.Perm (Fin 3), (Pi.single (M := fun _ => ℝ) a 1 g) ^ 2 = 1 := fun a => by
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, one_pow]
    · intro x _ hx; simp only [Pi.single_eq_of_ne hx, zero_pow (by norm_num : 2 ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  have hcross : ∑ g : Equiv.Perm (Fin 3),
      Pi.single (M := fun _ => ℝ) (1 : Equiv.Perm (Fin 3)) 1 g *
        Pi.single (M := fun _ => ℝ) s3Swap01 1 g = 0 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne01, mul_zero]
    · intro x _ hx; simp only [Pi.single_eq_of_ne hx, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  have hf_sq : ∑ g : Equiv.Perm (Fin 3), f g ^ 2 = 2 := by
    have hexp : ∀ g : Equiv.Perm (Fin 3), f g ^ 2 =
        (Pi.single (M := fun _ => ℝ) (1 : Equiv.Perm (Fin 3)) 1 g) ^ 2 +
        (Pi.single (M := fun _ => ℝ) s3Swap01 1 g) ^ 2 -
        2 * (Pi.single (M := fun _ => ℝ) (1 : Equiv.Perm (Fin 3)) 1 g *
          Pi.single (M := fun _ => ℝ) s3Swap01 1 g) :=
      fun _ => by simp only [f, Pi.sub_apply]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsingle_sq 1, hsingle_sq s3Swap01, hcross]
    norm_num
  have hcard : (Fintype.card (Equiv.Perm (Fin 3)) : ℝ) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  have hparseval := s3RealSystem.parseval_real f
  have hflat := plancherel_conv_l2_sq_le_of_orthSystem (D := 1) s3RealSystem 0 (fun _ => rfl)
    (by change (0 : ℝ) ≤ (s3Dim 0 : ℝ); norm_num [s3Dim]) (by norm_num)
    (fun i hi => by
      match i with
      | 0 => exact absurd rfl hi
      | 1 => change (1 : ℝ) ≤ (s3Dim 1 : ℝ); norm_num [s3Dim]
      | 2 => change (1 : ℝ) ≤ (s3Dim 2 : ℝ); norm_num [s3Dim])
    hf_sum h
  refine ⟨hf_sum, ?_, ?_⟩
  · rw [← hparseval, hcard, hf_sq]; norm_num
  · rwa [hcard] at hflat

/-! ### 4. Boundary `|G| = 1` (`Unit`) witness -/

private def unitSystemR : UnitaryFourierSystem Unit ℝ (Fin 1) (fun _ => 1) where
  rep _ := 1
  weight _ := 1
  unitary _ _ := by
    change (1 : Matrix (Fin 1) (Fin 1) ℝ)ᵀ * 1 = 1
    rw [Matrix.transpose_one, Matrix.one_mul]
  regularChar_one := by
    simp only [Fin.sum_univ_one, one_apply, Matrix.trace_one, Fintype.card_fin,
      Fintype.card_unit, Nat.cast_one, mul_one]
  regularChar_ne_one g hg := absurd (Subsingleton.elim g 1) hg

example :
    let f : Unit → ℝ := fun _ => 3
    let h : Unit → ℝ := fun _ => 5
    (Fintype.card Unit : ℝ) * convInner f h = 15 ∧
    ∑ i : Fin 1, unitSystemR.weight i * frobNormSq (fourierMat (unitSystemR.rep i) f) = 9 ∧
    LinearMap.adjoint (groupConvLeftLin f) = groupConvLeftLin (convStar f) ∧
    ∑ x : Unit, ‖groupConv f h x‖ ^ 2 ≤ (∑ y : Unit, ‖f y‖) ^ 2 * ∑ z : Unit, ‖h z‖ ^ 2 := by
  intro f h
  refine ⟨?_, ?_, adjoint_groupConvLeftLin f, sum_norm_groupConv_sq_le f h⟩
  · simp only [Fintype.card_unit, Nat.cast_one, one_mul, convInner, Finset.univ_unique,
      Finset.sum_singleton, star_trivial, f, h]
    norm_num
  · rw [← unitSystemR.parseval_real f]
    simp only [Fintype.card_unit, Nat.cast_one, one_mul, Finset.univ_unique, Finset.sum_singleton,
      f]
    norm_num

/-! ### 5. Concrete non-orthogonal representation unitarized by `unitarizeMatrixRep` -/

private def nonOrthMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j =>
    match i, j with
    | 0, 0 => 1
    | 0, 1 => -2
    | 1, 0 => 0
    | 1, 1 => -1

private def nonOrthS2Rep : Equiv.Perm (Fin 2) →* Matrix (Fin 2) (Fin 2) ℝ where
  toFun g := if g = 1 then 1 else nonOrthMat
  map_one' := by simp only [↓reduceIte]
  map_mul' g h := by
    have hsq : nonOrthMat * nonOrthMat = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [nonOrthMat, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply,
          Fin.sum_univ_two] <;> norm_num
    by_cases hg : g = 1 <;> by_cases hh : h = 1
    · subst hg; subst hh; simp only [mul_one, ↓reduceIte]
    · subst hg; simp only [one_mul, hh, ↓reduceIte]
    · subst hh; simp only [mul_one, hg, ↓reduceIte]
    · have hgh : g * h = 1 := by revert g h hg hh; decide
      simp only [hg, hh, hgh, ↓reduceIte, hsq]

-- `nonOrthS2Rep` is genuinely non-orthogonal at `swap 0 1`, while `unitarizeMatrixRep` is
-- orthogonal and preserves the trace `0`.
example :
    (nonOrthS2Rep (Equiv.swap 0 1))ᴴ * nonOrthS2Rep (Equiv.swap 0 1) ≠ 1 ∧
    (unitarizeMatrixRep nonOrthS2Rep (Equiv.swap 0 1))ᴴ *
      unitarizeMatrixRep nonOrthS2Rep (Equiv.swap 0 1) = 1 ∧
    (unitarizeMatrixRep nonOrthS2Rep (Equiv.swap 0 1)).trace = 0 := by
  have hne : Equiv.swap (0 : Fin 2) 1 ≠ 1 := by decide
  refine ⟨?_, unitarizeMatrixRep_unitary nonOrthS2Rep (Equiv.swap 0 1), ?_⟩
  · intro heq
    have h11 := congrFun (congrFun heq 1) 1
    simp only [nonOrthS2Rep, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte, nonOrthMat,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply,
      Fin.sum_univ_two, Fin.isValue, star_trivial] at h11
    norm_num at h11
  · rw [trace_unitarizeMatrixRep]
    simp only [nonOrthS2Rep, MonoidHom.coe_mk, OneHom.coe_mk, hne, ↓reduceIte, nonOrthMat,
      Matrix.trace, Matrix.diag_apply, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue]
    norm_num

/-! ### 6. Unconditional complex Plancherel (`ℂ`) and positive-char algebraic Plancherel -/

-- All conjuncts of `exists_unitaryFourierSystem_complex` on `S₃` over `ℂ`, plus complex Parseval
-- and `fourierMat_convStar` on a nontrivial complex-valued function.
example :
    ∃ (r : ℕ) (d : Fin r → ℕ) (S : UnitaryFourierSystem (Equiv.Perm (Fin 3)) ℂ (Fin r) d),
      (∀ i : Fin r, S.weight i = (d i : ℂ)) ∧
      (∀ i : Fin r, 1 ≤ d i) ∧
      (∑ i : Fin r, d i ^ 2 = 6) ∧
      (let f : Equiv.Perm (Fin 3) → ℂ := fun g => if g = 1 then Complex.I else 0
       (∑ i : Fin r, (d i : ℝ) *
          ∑ a : Fin (d i), ∑ b : Fin (d i), ‖fourierMat (S.rep i) f a b‖ ^ 2 = 6) ∧
       (∀ i : Fin r, fourierMat (S.rep i) (convStar f) = (fourierMat (S.rep i) f)ᴴ)) := by
  obtain ⟨r, d, S, hw, hd, hsq⟩ := exists_unitaryFourierSystem_complex (Equiv.Perm (Fin 3))
  have hcardN : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  let f : Equiv.Perm (Fin 3) → ℂ := fun g => if g = 1 then Complex.I else 0
  have hwR : ∀ i : Fin r, (RCLike.re (S.weight i) : ℂ) = S.weight i := fun i => by
    rw [hw i]; simp only [RCLike.re_to_complex, Complex.natCast_re, Complex.ofReal_natCast]
  have hp := S.parseval hwR f
  have hre : ∀ i : Fin r, RCLike.re (S.weight i) = (d i : ℝ) := fun i => by
    rw [hw i]; simp only [RCLike.re_to_complex, Complex.natCast_re]
  simp_rw [hre] at hp
  have hf_norm : ∑ g : Equiv.Perm (Fin 3), ‖f g‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · simp only [f, ↓reduceIte, Complex.norm_I, one_pow]
    · intro x _ hx; simp only [f, hx, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  refine ⟨r, d, S, hw, hd, by rwa [hcardN] at hsq, ?_, fun i => fourierMat_convStar (S.rep i)
    (S.unitary i) f⟩
  rw [← hp, hcardN, hf_norm]
  norm_num

-- Complex `plancherel_conv_l2_sq_le` witness over `ℂ` on `DihedralGroup 1` with purely imaginary
-- mean-zero `f` (`f 1 = I`, `f (sr 0) = -I`, `∑ f = 0`, `∑ ‖f‖² = 2`).
example :
    let f : DihedralGroup 1 → ℂ := fun g => if g = 1 then Complex.I else -Complex.I
    let h : DihedralGroup 1 → ℂ := fun g => if g = 1 then 1 + Complex.I else 2
    (∑ g : DihedralGroup 1, f g = 0) ∧
    (1 * ∑ x : DihedralGroup 1, ‖groupConv f h x‖ ^ 2 ≤
      2 * (∑ x : DihedralGroup 1, ‖f x‖ ^ 2) * (∑ x : DihedralGroup 1, ‖h x‖ ^ 2)) := by
  intro f h
  let signC : DihedralGroup 1 →* Matrix (Fin 1) (Fin 1) ℂ :=
    { toFun := fun g => match g with
        | DihedralGroup.r _ => Matrix.of fun _ _ => 1
        | DihedralGroup.sr _ => Matrix.of fun _ _ => -1
      map_one' := by ext a b; fin_cases a; fin_cases b; rfl
      map_mul' := fun g₁ g₂ => by
        ext a b; fin_cases a; fin_cases b
        cases g₁ <;> cases g₂ <;>
          simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
            DihedralGroup.sr_mul_sr, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_one] <;>
          norm_num }
  let S : UnitaryFourierSystem (DihedralGroup 1) ℂ (Fin 2) (fun _ => 1) :=
    { rep := fun i => match i with | 0 => 1 | 1 => signC
      weight := fun _ => 1
      unitary := fun i g => by
        match i with
        | 0 =>
          ext a b; fin_cases a; fin_cases b
          simp only [one_apply, Matrix.conjTranspose_one, Matrix.one_mul]
        | 1 =>
          ext a b; fin_cases a; fin_cases b
          cases g <;>
            simp only [signC, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.of_apply, Fin.sum_univ_one, Matrix.one_apply_eq,
              star_one, star_neg] <;>
            norm_num
      regularChar_one := by
        rw [Fin.sum_univ_two]
        have hcardC : (Fintype.card (DihedralGroup 1) : ℂ) = 2 := by
          rw [DihedralGroup.card]; norm_num
        rw [hcardC]
        simp only [one_apply, signC, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace,
          Matrix.diag_apply, Matrix.one_apply_eq, Fin.sum_univ_one]
        change (1 : ℂ) * 1 + 1 * 1 = 2
        norm_num
      regularChar_ne_one := fun g hg => by
        rw [Fin.sum_univ_two]
        cases g with
        | r i =>
          have hi : i = 0 := Subsingleton.elim i 0
          subst hi
          exact absurd rfl hg
        | sr i =>
          simp only [one_apply, signC, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace,
            Matrix.diag_apply, Matrix.one_apply_eq, Matrix.of_apply, Fin.sum_univ_one]
          norm_num }
  have h1 : (DihedralGroup.r (0 : ZMod 1)) = 1 := rfl
  have hsr : DihedralGroup.sr (0 : ZMod 1) ≠ 1 := by decide
  have hf_sum : ∑ g : DihedralGroup 1, f g = 0 := by
    rw [sum_dihedral1]
    simp only [f, h1, hsr, ↓reduceIte, add_neg_cancel]
  have hcard : (Fintype.card (DihedralGroup 1) : ℝ) = 2 := by
    rw [DihedralGroup.card]; norm_num
  have hflat := plancherel_conv_l2_sq_le (D := 1) S
    (fun _ => by simp only [S, RCLike.re_to_complex, Complex.one_re, RCLike.ofReal_one])
    0 (fun _ => rfl)
    (by simp only [S, RCLike.re_to_complex, Complex.one_re, zero_le_one])
    (by norm_num)
    (fun _ _ => by simp only [S, RCLike.re_to_complex, Complex.one_re, le_refl])
    hf_sum h
  exact ⟨hf_sum, by rwa [hcard] at hflat⟩

-- Coprime positive-characteristic algebraic Plancherel (`AlgebraicClosure (ZMod 5)`, `5 ∤ 6`).
example :
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    let K := AlgebraicClosure (ZMod 5)
    let δ : Equiv.Perm (Fin 3) → K := Pi.single 1 1
    ∃ (r : ℕ) (d : Fin r → ℕ)
      (S : Cslib.RepresentationTheory.CharactersAndMackey.CompleteIrrepSystem K
        (Equiv.Perm (Fin 3)) r d),
      (∑ i : Fin r, (d i : K) *
        (fourierMat (MatrixFourier.matrixRepStd (S.rep i)) δ *
          fourierMat (MatrixFourier.matrixRepStd (S.rep i)) (fun g => δ g⁻¹)).trace) = (6 : K) := by
  intro _ K δ
  have h5_ne : (6 : ZMod 5) ≠ 0 := by decide
  have hcardK : (Fintype.card (Equiv.Perm (Fin 3)) : K) ≠ 0 := by
    have h6 : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Fintype.card_perm, Fintype.card_fin]; norm_num
    rw [h6]
    intro h0
    have hmap : algebraMap (ZMod 5) K (6 : ZMod 5) = 0 := by rw [map_ofNat]; exact h0
    exact h5_ne ((map_eq_zero_iff (algebraMap (ZMod 5) K) (algebraMap (ZMod 5) K).injective).mp
      hmap)
  obtain ⟨r, d, ⟨S⟩⟩ :=
    Cslib.RepresentationTheory.CharactersAndMackey.exists_completeIrrepSystem
      (K := K) (G := Equiv.Perm (Fin 3)) hcardK
  refine ⟨r, d, S, ?_⟩
  have hsplit : ∀ i : Fin r, Module.finrank K ((S.rep i).IntertwiningMap (S.rep i)) = 1 :=
    fun i => by
      have := S.irred i
      exact Representation.IsIrreducible.finrank_intertwiningMap_self (S.rep i)
  have hpl := congrArg ((Fintype.card (Equiv.Perm (Fin 3)) : K) * ·)
    (Cslib.RepresentationTheory.PeterWeyl.plancherel_split hcardK S hsplit δ δ)
  rw [mul_inv_cancel_left₀ hcardK] at hpl
  rw [← hpl]
  have hcard6 : (Fintype.card (Equiv.Perm (Fin 3)) : K) = 6 := by
    rw [Fintype.card_perm, Fintype.card_fin]; norm_num
  rw [hcard6]
  have hsum : (∑ g : Equiv.Perm (Fin 3), δ g * δ g) = 1 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 3))]
    · simp only [δ, Pi.single_eq_same, mul_one]
    · intro x _ hx; simp only [δ, Pi.single_eq_of_ne hx, zero_mul]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hsum, mul_one]

/-! ### 7. `EuclideanSpace` regular `*`-representation, symmetry, and Young `L¹`-`L²` -/

example :
    let f : Equiv.Perm (Fin 3) → ℂ :=
      fun g => if g = s3Swap01 then (2 : ℂ) else if g = 1 then (1 : ℂ) else 0
    convStar f = f ∧
    (groupConvLeftLin f).IsSymmetric ∧
    groupConvLeftLin (groupConv f f) = (groupConvLeftLin f).comp (groupConvLeftLin f) ∧
    groupConvRightLin (groupConv f f) = (groupConvRightLin f).comp (groupConvRightLin f) ∧
    LinearMap.adjoint (groupConvRightLin f) = groupConvRightLin (convStar f) ∧
    l2Inner f f = (Fintype.card (Equiv.Perm (Fin 3)) : ℂ)⁻¹ *
      ⟪WithLp.toLp 2 f, WithLp.toLp 2 f⟫_ℂ ∧
    ∑ x : Equiv.Perm (Fin 3), ‖groupConv f f x‖ ^ 2 ≤
      (∑ y : Equiv.Perm (Fin 3), ‖f y‖) ^ 2 * ∑ z : Equiv.Perm (Fin 3), ‖f z‖ ^ 2 := by
  intro f
  have hstar : convStar f = f := by
    funext g
    have hinv01 : g⁻¹ = s3Swap01 ↔ g = s3Swap01 := by revert g; decide
    have hinv1 : g⁻¹ = 1 ↔ g = 1 := inv_eq_one
    simp only [convStar, f, hinv01, hinv1]
    split_ifs <;> simp only [star_ofNat, star_one, star_zero]
  exact ⟨hstar, isSymmetric_groupConvLeftLin_of_convStar hstar, groupConvLeftLin_mul f f,
    groupConvRightLin_mul f f, adjoint_groupConvRightLin f, l2Inner_eq_card_inv_inner f f,
    sum_norm_groupConv_sq_le f f⟩

/-! ### 8. `SL₂(𝔽₄) ≅ A₅` non-vacuous witnesses -/

-- Explicit non-zero mean-zero witness `f = δ₁ - δ_{T₀}` and `h = δ₁ + δ_σ` on `GF4.SL2` (`|G|=60`):
-- verifies `sl2GF4UnitaryFourierSystem.parseval_real` (`∑ d_i ‖f̂(ρ_i)‖_F² = 120`) and
-- `gowers_conv_l2_sq_le_sl2GF4` (`3 * ∑ (f * h)² ≤ 240`).
example :
    let f : GF4.SL2 → ℝ := Pi.single 1 1 - Pi.single GF4.involutionT0 1
    let h : GF4.SL2 → ℝ := Pi.single 1 1 + Pi.single GF4.sigmaSL2 1
    (∑ g : GF4.SL2, f g = 0) ∧
    (∑ g : GF4.SL2, f g ^ 2 = 2) ∧
    (∑ i : Fin 5, GF4.sl2GF4UnitaryFourierSystem.weight i *
      frobNormSq (fourierMat (GF4.sl2GF4UnitaryFourierSystem.rep i) f) = 120) ∧
    (3 * ∑ x : GF4.SL2, groupConv f h x ^ 2 ≤ 240) := by
  intro f h
  have hneT0 : (1 : GF4.SL2) ≠ GF4.involutionT0 := by
    intro heq
    have h01 := congrFun (congrFun (congrArg Subtype.val heq) 0) 1
    change (0 : GF4) = 1 at h01
    exact absurd h01 (by decide)
  have hneSig : (1 : GF4.SL2) ≠ GF4.sigmaSL2 := by
    intro heq
    have h01 := congrFun (congrFun (congrArg Subtype.val heq) 0) 1
    change (0 : GF4) = 1 at h01
    exact absurd h01 (by decide)
  have hf_sum : ∑ g : GF4.SL2, f g = 0 := by
    simp only [f, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single', Finset.mem_univ,
      ↓reduceIte, sub_self]
  have hsingle_sq : ∀ a : GF4.SL2,
      ∑ g : GF4.SL2, (Pi.single (M := fun _ => ℝ) a 1 g) ^ 2 = 1 := fun a => by
    rw [Finset.sum_eq_single a]
    · simp only [Pi.single_eq_same, one_pow]
    · intro x _ hx; simp only [Pi.single_eq_of_ne hx, zero_pow (by norm_num : 2 ≠ 0)]
    · intro hnot; exact absurd (Finset.mem_univ a) hnot
  have hsingle_cross : ∀ {a b : GF4.SL2}, a ≠ b →
      ∑ g : GF4.SL2, Pi.single (M := fun _ => ℝ) a 1 g * Pi.single (M := fun _ => ℝ) b 1 g = 0 :=
    fun {a _} hab => by
      rw [Finset.sum_eq_single a]
      · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hab, mul_zero]
      · intro x _ hx; simp only [Pi.single_eq_of_ne hx, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ a) hnot
  have hf_sq : ∑ g : GF4.SL2, f g ^ 2 = 2 := by
    have hexp : ∀ g : GF4.SL2, f g ^ 2 =
        (Pi.single (M := fun _ => ℝ) (1 : GF4.SL2) 1 g) ^ 2 +
        (Pi.single (M := fun _ => ℝ) GF4.involutionT0 1 g) ^ 2 -
        2 * (Pi.single (M := fun _ => ℝ) (1 : GF4.SL2) 1 g *
          Pi.single (M := fun _ => ℝ) GF4.involutionT0 1 g) :=
      fun _ => by simp only [f, Pi.sub_apply]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsingle_sq 1, hsingle_sq GF4.involutionT0, hsingle_cross hneT0]
    norm_num
  have hh_sq : ∑ g : GF4.SL2, h g ^ 2 = 2 := by
    have hexp : ∀ g : GF4.SL2, h g ^ 2 =
        (Pi.single (M := fun _ => ℝ) (1 : GF4.SL2) 1 g) ^ 2 +
        (Pi.single (M := fun _ => ℝ) GF4.sigmaSL2 1 g) ^ 2 +
        2 * (Pi.single (M := fun _ => ℝ) (1 : GF4.SL2) 1 g *
          Pi.single (M := fun _ => ℝ) GF4.sigmaSL2 1 g) :=
      fun _ => by simp only [h, Pi.add_apply]; ring
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsingle_sq 1, hsingle_sq GF4.sigmaSL2, hsingle_cross hneSig]
    norm_num
  have hcard : (Fintype.card GF4.SL2 : ℝ) = 60 := by rw [GF4.card_SL2]; norm_num
  have hparseval := GF4.sl2GF4UnitaryFourierSystem.parseval_real f
  have hgowers := GF4.gowers_conv_l2_sq_le_sl2GF4 hf_sum h
  refine ⟨hf_sum, hf_sq, ?_, ?_⟩
  · rw [← hparseval, hcard, hf_sq]; norm_num
  · rw [hf_sq, hh_sq] at hgowers; linarith

end Cslib.GroupL2Convolution.Tests
