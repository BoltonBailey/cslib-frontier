/-
Copyright (c) 2026 Abdulrahman Diaa, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/LinearAlgebra/Matrix/Determinant/JacobiMinors.lean`)

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Sort
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Order.Hom.PowersetCard

import CslibFrontier.Foundations.Data.Finset.OrderGlue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Jacobi Complementary-Minor, Sylvester, and Dodgson Condensation Steps

Unregistered foundational algebraic (`Real`-free and `Complex`-free) step infrastructure for
Jacobi's complementary-minor identities, adjugate minor formulas, Sylvester's determinant identity,
the general Desnanot–Jacobi identity, and Dodgson condensation over arbitrary commutative rings
and fields (after [HornJohnson2013] and [BrualdiSchneider1983]). Evaluating potential downstream
consumers (`CslibFrontier/Foundations/LinearAlgebra/Matrix/ChebotarevDFT/PositiveChar.lean`,
`CslibFrontier/Foundations/LinearAlgebra/Matrix/CrossInterpolation.lean`,
`CslibFrontier/Foundations/LinearAlgebra/Matrix/TotalPositivity/Fekete.lean`
`fekete_three_term_det`), primary-source locator verification, and `CslibFrontierResults/`
registration are tracked in `#17970`.

## Main definitions

* `Cslib.ForMathlib.Matrix.sylvesterMinorMatrix`: for a block matrix
  `M : Matrix (α ⊕ β) (α ⊕ β) R`, the `β × β` matrix of bordered `(α ⊕ Unit)` minors around
  `M.toBlocks₁₁` (with Schur-complement identity
  `Cslib.ForMathlib.Matrix.sylvesterMinorMatrix_eq_det_smul_schurComplement`).

## Main results

All theorems below are unregistered foundational steps toward `#17970` (not yet registered
cited results; after [HornJohnson2013] and [BrualdiSchneider1983]):

* `Cslib.ForMathlib.Matrix.det_toBlocks₁₁_mul_det_of_mul_eq_smul`: block Jacobi complementary-minor
  step for scalar-product pairs `B * C = d • 1`.
* `Cslib.ForMathlib.Matrix.det_submatrix_mul_eq_smul_compl`,
  `Cslib.ForMathlib.Matrix.det_submatrix_adjugate`: `Equiv`-partitioned Jacobi complementary-minor
  steps on arbitrary finite index types without order hypotheses.
* `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv_mul_det`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_adjugate`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv_fin`,
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_adjugate_fin`: ordered `Finset` Jacobi
  complementary-minor steps with `Set.powersetCard.sign` and index-sum signs.
* `Cslib.ForMathlib.Matrix.det_sylvesterMinorMatrix`,
  `Cslib.ForMathlib.Matrix.det_sylvesterMinorMatrix_fin_two`: foundational Sylvester determinant
  steps over arbitrary commutative rings.
* `Cslib.ForMathlib.Matrix.desnanot_jacobi_succAbove`,
  `Cslib.ForMathlib.Matrix.dodgson_condensation`: foundational Desnanot–Jacobi step for any two
  deleted rows and columns and rectangular Dodgson single-step contiguous-minor condensation step.

## References

* [R. A. Horn and C. R. Johnson, *Matrix Analysis*][HornJohnson2013]
* [R. A. Brualdi and H. Schneider, *Determinantal identities: Gauss, Schur, Cauchy, Sylvester,
  Kronecker, Jacobi, Binet, Laplace, Muir, and Cayley*][BrualdiSchneider1983]
-/

assert_not_exists Real
assert_not_exists Complex

public section

open Equiv Equiv.Perm Finset _root_.Matrix
open scoped BigOperators

namespace Cslib.ForMathlib.Matrix

/-! ### 1. Block Jacobi complementary-minor steps -/

section BlockJacobi

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): block Jacobi complementary-minor step for a
scalar-product pair `B * C = d • 1`, giving
`(toBlocks₁₁ B).det * C.det = d ^ Fintype.card α * (toBlocks₂₂ C).det`. -/
theorem det_toBlocks₁₁_mul_det_of_mul_eq_smul {B C : Matrix (α ⊕ β) (α ⊕ β) R} {d : R}
    (hBC : B * C = d • 1) :
    (Matrix.toBlocks₁₁ B).det * C.det =
      d ^ Fintype.card α * (Matrix.toBlocks₂₂ C).det := by
  let B₁₁ := Matrix.toBlocks₁₁ B
  let B₁₂ := Matrix.toBlocks₁₂ B
  let C₁₁ := Matrix.toBlocks₁₁ C
  let C₁₂ := Matrix.toBlocks₁₂ C
  let C₂₁ := Matrix.toBlocks₂₁ C
  let C₂₂ := Matrix.toBlocks₂₂ C
  have hmul :
      Matrix.fromBlocks B₁₁ B₁₂ 0 (1 : Matrix β β R) * C =
        Matrix.fromBlocks (d • (1 : Matrix α α R)) 0 C₂₁ C₂₂ := by
    have hBC' :
        Matrix.fromBlocks B₁₁ B₁₂ (Matrix.toBlocks₂₁ B) (Matrix.toBlocks₂₂ B) *
          Matrix.fromBlocks C₁₁ C₁₂ C₂₁ C₂₂ =
        Matrix.fromBlocks (d • (1 : Matrix α α R)) 0 0 (d • (1 : Matrix β β R)) := by
      rw [Matrix.fromBlocks_toBlocks B, Matrix.fromBlocks_toBlocks C, hBC,
        ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul, smul_zero, smul_zero]
    rw [Matrix.fromBlocks_multiply] at hBC'
    rcases Matrix.fromBlocks_inj.mp hBC' with ⟨h11, h12, _, _⟩
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks C]
    rw [Matrix.fromBlocks_multiply, h11, h12]
    simp [C₂₁, C₂₂]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  exact hdet

end BlockJacobi

/-! ### 2. `Equiv`-partitioned Jacobi complementary-minor steps -/

section EquivJacobi

variable {ι α β R : Type*} [Fintype ι] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq α] [DecidableEq β] [CommRing R]

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): `Equiv`-partitioned Jacobi complementary-minor
step for `B * A = d • 1` on an arbitrary finite index type `ι`. -/
theorem det_submatrix_mul_eq_smul_compl (e₁ e₂ : α ⊕ β ≃ ι) {B A : Matrix ι ι R} {d : R}
    (hBA : B * A = d • 1) :
    (B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det =
      (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * d ^ Fintype.card α *
        (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
  have hmul : B.submatrix e₁ e₂ * A.submatrix e₂ e₁ = d • 1 := by
    rw [← Matrix.submatrix_mul _ _ _ _ _ e₂.bijective, hBA, Matrix.submatrix_smul]
    exact congrArg (fun X : Matrix (α ⊕ β) (α ⊕ β) R => d • X) (Matrix.submatrix_one_equiv e₁)
  have hblock := det_toBlocks₁₁_mul_det_of_mul_eq_smul hmul
  have hreidx := Matrix.det_reindex e₂.symm e₁.symm A
  rw [Matrix.reindex_apply, Equiv.symm_symm, Equiv.symm_symm,
    show e₁.symm.trans e₂ = (e₂.symm.trans e₁).symm from rfl,
    Equiv.Perm.sign_symm] at hreidx
  rw [hreidx] at hblock
  have hs : ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) *
      ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hmul_s := congrArg (fun x => ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) * x) hblock
  calc
    (B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det =
        (((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) *
          ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R)) *
          ((B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * A.det) := by rw [hs, one_mul]
    _ = ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) : R) *
          ((Matrix.toBlocks₁₁ (B.submatrix e₁ e₂)).det *
            ((Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * A.det)) := by
        change _ = _ * ((B.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det * (_ * A.det))
        ring
    _ = (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * d ^ Fintype.card α *
          (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
        rw [hmul_s]
        change _ * (d ^ Fintype.card α * (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det) = _
        ring

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): `Equiv`-partitioned Jacobi complementary-minor
step for the adjugate matrix over any commutative ring when `α` is nonempty. -/
theorem det_submatrix_adjugate [Nonempty α] (e₁ e₂ : α ⊕ β ≃ ι) (A : Matrix ι ι R) :
    (A.adjugate.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det =
      (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * A.det ^ (Fintype.card α - 1) *
        (A.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
  let U : Matrix ι ι (MvPolynomial (ι × ι) ℤ) := Matrix.mvPolynomialX ι ι ℤ
  have hU :
      (U.adjugate.submatrix (e₁ ∘ Sum.inl) (e₂ ∘ Sum.inl)).det =
        (Equiv.Perm.sign (e₂.symm.trans e₁) : ℤ) * U.det ^ (Fintype.card α - 1) *
          (U.submatrix (e₂ ∘ Sum.inr) (e₁ ∘ Sum.inr)).det := by
    have hmul := det_submatrix_mul_eq_smul_compl e₁ e₂ (Matrix.adjugate_mul U)
    have hcard : Fintype.card α - 1 + 1 = Fintype.card α :=
      Nat.sub_add_cancel Fintype.card_pos
    apply mul_right_cancel₀ (Matrix.det_mvPolynomialX_ne_zero ι ℤ)
    have hpow : U.det ^ Fintype.card α = U.det ^ (Fintype.card α - 1) * U.det := by
      conv_lhs => rw [← hcard, pow_succ]
    rw [hmul, hpow]
    ring
  let φ : MvPolynomial (ι × ι) ℤ →ₐ[ℤ] R := MvPolynomial.aeval fun p : ι × ι => A p.1 p.2
  have hφ := congrArg φ.toRingHom hU
  have hUA : U.map φ.toRingHom = A := Matrix.mvPolynomialX_mapMatrix_aeval ℤ A
  have hUadj : U.adjugate.map φ.toRingHom = A.adjugate :=
    (AlgHom.map_adjugate (R := ℤ) φ U).trans (congrArg Matrix.adjugate hUA)
  rw [map_mul, map_mul, map_pow, map_intCast, RingHom.map_det_submatrix,
    RingHom.map_det_submatrix, RingHom.map_det, RingHom.mapMatrix_apply, hUA, hUadj] at hφ
  exact hφ

end EquivJacobi

/-! ### 3. Ordered `Finset` Jacobi complementary-minor steps -/

section FinsetJacobi

private def shuffleEquiv {ι : Type*} [Fintype ι] [LinearOrder ι] (S : Finset ι) :
    Fin S.card ⊕ Fin Sᶜ.card ≃ ι :=
  (Equiv.sumCongr (S.orderIsoOfFin rfl).toEquiv
    ((Sᶜ.orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_compl))).trans
    (Equiv.sumCompl (· ∈ S))

private theorem card_lt_compl_orderEmbOfFin {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset ι) (a : Fin S.card) :
    (Finset.univ.filter fun b : Fin Sᶜ.card =>
        Sᶜ.orderEmbOfFin rfl b < S.orderEmbOfFin rfl a).card + a.val =
      (Finset.univ.filter (· < S.orderEmbOfFin rfl a)).card := by
  let x := S.orderEmbOfFin rfl a
  have hSc : (Finset.univ.filter fun b : Fin Sᶜ.card => Sᶜ.orderEmbOfFin rfl b < x).card =
      ((Finset.univ.filter (· < x)).filter (· ∉ S)).card := by
    rw [← Finset.card_map (Sᶜ.orderEmbOfFin rfl).toEmbedding]
    change (Finset.map (Sᶜ.orderEmbOfFin rfl).toEmbedding
        (Finset.univ.filter ((· < x) ∘ (Sᶜ.orderEmbOfFin rfl).toEmbedding))).card = _
    rw [← Finset.filter_map, Finset.map_orderEmbOfFin_univ]
    exact congrArg Finset.card (Finset.ext fun y => by simp [Finset.mem_compl, and_comm])
  have hS : ((Finset.univ.filter (· < x)).filter (· ∈ S)).card = a.val := by
    rw [← Cslib.ForMathlib.Finset.card_filter_lt_orderEmbOfFin S rfl a]
    exact congrArg Finset.card (Finset.ext fun y => by simp [x, and_comm])
  rw [hSc, ← hS, add_comm]
  exact (Finset.univ.filter (· < x)).card_filter_add_card_filter_not (· ∈ S)

private theorem permOfDisjoint_compl_apply {ι : Type*} [Fintype ι] [LinearOrder ι]
    (S : Finset ι) {k m : ℕ} (hSk : S.card = k) (hSm : Sᶜ.card = m)
    (hkm : k + m = Fintype.card ι) (x : Fin (k + m)) :
    let eU := (Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ
    (eU (finCongr hkm
      (Set.powersetCard.permOfDisjoint (s := ⟨S, hSk⟩) (t := ⟨Sᶜ, hSm⟩)
        disjoint_compl_right x)) : ι) =
      Sum.elim (S.orderEmbOfFin hSk) (Sᶜ.orderEmbOfFin hSm) (finSumFinEquiv.symm x) := by
  intro eU
  let u : Set.powersetCard ι (k + m) :=
    Set.powersetCard.disjUnion (s := ⟨S, hSk⟩) (t := ⟨Sᶜ, hSm⟩) disjoint_compl_right
  have hcast : ∀ y : Fin (k + m),
      ((Set.powersetCard.orderIsoOfFin u y : u.val) : ι) = eU (finCongr hkm y) := by
    have hf : (fun y => (Set.powersetCard.orderIsoOfFin u y : ι)) =
        (Finset.univ : Finset ι).orderEmbOfFin hkm.symm :=
      Finset.orderEmbOfFin_unique hkm.symm (fun _ => Finset.mem_univ _)
        fun _ _ hab => (Set.powersetCard.orderIsoOfFin u).strictMono hab
    have hg : (fun y => (eU (finCongr hkm y) : ι)) =
        (Finset.univ : Finset ι).orderEmbOfFin hkm.symm :=
      Finset.orderEmbOfFin_unique hkm.symm (fun _ => Finset.mem_univ _)
        fun _ _ hab => eU.strictMono (Fin.lt_def.mpr hab)
    exact congrFun (hf.trans hg.symm)
  rw [← hcast]
  dsimp only [Set.powersetCard.permOfDisjoint, Equiv.trans_apply]
  change ((Set.powersetCard.orderIsoOfFin u
    ((Set.powersetCard.orderIsoOfFin u).symm _)).val : ι) = _
  rw [OrderIso.apply_symm_apply]
  rcases finSumFinEquiv.symm x with a | b <;> rfl

private theorem powersetCard_sign_eq_neg_one_pow {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
    (s : Set.powersetCard ι k) :
    Set.powersetCard.sign s =
      (-1 : ℤˣ) ^ ((∑ i ∈ s.val, (Finset.univ.filter (· < i)).card) + ∑ a : Fin k, a.val) := by
  rcases s with ⟨S, rfl⟩
  let σ := Set.powersetCard.permOfDisjoint (s := ⟨S, rfl⟩) (t := ⟨Sᶜ, rfl⟩) disjoint_compl_right
  have hkm : S.card + Sᶜ.card = Fintype.card ι := Finset.card_add_card_compl S
  let f (x : Fin (S.card + Sᶜ.card)) : ι :=
    ((Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ) (finCongr hkm (σ x))
  have hf (x y : Fin (S.card + Sᶜ.card)) : σ x < σ y ↔ f x < f y := by simp [f, finCongr_apply]
  have hfL (a : Fin S.card) : f (Fin.castAdd Sᶜ.card a) = S.orderEmbOfFin rfl a := by
    simpa [f, σ] using permOfDisjoint_compl_apply S rfl rfl hkm (Fin.castAdd Sᶜ.card a)
  have hfR (b : Fin Sᶜ.card) : f (Fin.natAdd S.card b) = Sᶜ.orderEmbOfFin rfl b := by
    simpa [f, σ] using permOfDisjoint_compl_apply S rfl rfl hkm (Fin.natAdd S.card b)
  rw [Set.powersetCard.sign_eq_permOfDisjoint_sign hkm ⟨S, rfl⟩ ⟨Sᶜ, rfl⟩ disjoint_compl_right,
    Equiv.Perm.sign_eq_prod_prod_Ioi, Fin.prod_univ_add]
  have hright : ∏ b : Fin Sᶜ.card, ∏ y ∈ Finset.Ioi (Fin.natAdd S.card b),
      (if σ (Fin.natAdd S.card b) < σ y then (1 : ℤˣ) else -1) = 1 :=
    Finset.prod_eq_one fun b _ => Finset.prod_eq_one fun y hy => by
      have hlt : S.card + b.val < y.val := Fin.lt_def.mp (Finset.mem_Ioi.mp hy)
      rw [show y = Fin.natAdd S.card ⟨y.val - S.card, by omega⟩ from
        Fin.ext (Nat.add_sub_cancel' (by omega)).symm]
      simp_rw [hf, hfR]
      exact ite_eq_left_iff.mpr fun h =>
        absurd ((Sᶜ.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr (by omega))) h
  have hrow (a : Fin S.card) :
      (∏ y ∈ Finset.Ioi (Fin.castAdd Sᶜ.card a),
        if σ (Fin.castAdd Sᶜ.card a) < σ y then (1 : ℤˣ) else -1) =
        (-1 : ℤˣ) ^ ((Finset.univ.filter (· < S.orderEmbOfFin rfl a)).card + a.val) := by
    rw [show Finset.Ioi (Fin.castAdd Sᶜ.card a) = Finset.univ.filter (Fin.castAdd Sᶜ.card a < ·)
        from Finset.ext fun _ => by simp, Finset.prod_filter, Fin.prod_univ_add]
    have hAA : ∏ a' : Fin S.card, (if Fin.castAdd Sᶜ.card a < Fin.castAdd Sᶜ.card a' then
        if σ (Fin.castAdd Sᶜ.card a) < σ (Fin.castAdd Sᶜ.card a') then (1 : ℤˣ) else -1
      else 1) = 1 := Finset.prod_eq_one fun a' _ => by
      simp_rw [hf, hfL]
      split_ifs with h₁ h₂ <;> first | rfl | exact absurd ((S.orderEmbOfFin rfl).strictMono h₁) h₂
    have hAB (b : Fin Sᶜ.card) : (if Fin.castAdd Sᶜ.card a < Fin.natAdd S.card b then
        if σ (Fin.castAdd Sᶜ.card a) < σ (Fin.natAdd S.card b) then (1 : ℤˣ) else -1
      else 1) = if Sᶜ.orderEmbOfFin rfl b < S.orderEmbOfFin rfl a then (-1 : ℤˣ) else 1 := by
      have hcn : Fin.castAdd Sᶜ.card a < Fin.natAdd S.card b :=
        Fin.lt_def.mpr (Nat.lt_of_lt_of_le a.isLt (Nat.le_add_right _ _))
      have hne : S.orderEmbOfFin rfl a ≠ Sᶜ.orderEmbOfFin rfl b := fun h =>
        Finset.disjoint_left.mp disjoint_compl_right
          (Finset.orderEmbOfFin_mem S rfl a) (h ▸ Finset.orderEmbOfFin_mem Sᶜ rfl b)
      simp_rw [ite_eq_left_iff.mpr fun h => absurd hcn h, hf, hfL, hfR]
      rcases hne.lt_or_gt with h | h <;> simp [h, not_lt_of_gt h]
    rw [hAA, one_mul]
    simp_rw [hAB, Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, mul_one]
    rw [← card_lt_compl_orderEmbOfFin S a, add_assoc, ← two_mul, pow_add, pow_mul]
    simp
  rw [hright, mul_one, Finset.prod_congr rfl fun a _ => hrow a,
    Finset.prod_pow_eq_pow_sum, Finset.sum_add_distrib]
  congr 2
  rw [← Finset.sum_coe_sort S fun i => (Finset.univ.filter (· < i)).card,
    ← Equiv.sum_comp (S.orderIsoOfFin rfl).toEquiv]
  rfl

private theorem powersetCard_sign_fin {n k : ℕ} (s : Set.powersetCard (Fin n) k) :
    Set.powersetCard.sign s = (-1 : ℤˣ) ^ ((∑ i ∈ s.val, i.val) + ∑ a : Fin k, a.val) := by
  rw [powersetCard_sign_eq_neg_one_pow]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show Finset.univ.filter (· < i) = Finset.Iio i from by ext j; simp, Fin.card_Iio]

private theorem sign_shuffleEquiv_trans {ι : Type*} [Fintype ι] [LinearOrder ι]
    (I J : Finset ι) (hIJ : I.card = J.card) :
    let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
    let eI := shuffleEquiv I
    let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
    Equiv.Perm.sign (eJ.symm.trans eI) =
      Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ := by
  intro hIJc eI eJ
  have hkm : I.card + Iᶜ.card = Fintype.card ι := Finset.card_add_card_compl I
  let eU : Fin (Fintype.card ι) ≃ ι :=
    ((Finset.univ : Finset ι).orderIsoOfFin Finset.card_univ).toEquiv.trans
      (Equiv.subtypeUnivEquiv Finset.mem_univ)
  let σI := Set.powersetCard.permOfDisjoint (s := ⟨I, rfl⟩) (t := ⟨Iᶜ, rfl⟩) disjoint_compl_right
  let σJ := Set.powersetCard.permOfDisjoint
    (s := ⟨J, hIJ.symm⟩) (t := ⟨Jᶜ, hIJc.symm⟩) disjoint_compl_right
  let E : Fin (I.card + Iᶜ.card) ≃ ι := (finCongr hkm).trans eU
  have heI : ∀ x, eI x = E (σI (finSumFinEquiv x)) := fun x => by
    have h := (permOfDisjoint_compl_apply I rfl rfl hkm (finSumFinEquiv x)).symm
    rw [Equiv.symm_apply_apply] at h
    rcases x with a | b <;> exact h
  have heJ : ∀ x, eJ x = E (σJ (finSumFinEquiv x)) := fun x => by
    have h := (permOfDisjoint_compl_apply J hIJ.symm hIJc.symm hkm (finSumFinEquiv x)).symm
    rw [Equiv.symm_apply_apply] at h
    rcases x with a | b
    · have hcast : J.orderEmbOfFin rfl (finCongr hIJ a) = J.orderEmbOfFin hIJ.symm a :=
        Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
      exact hcast.trans h
    · have hcast : Jᶜ.orderEmbOfFin rfl (finCongr hIJc b) = Jᶜ.orderEmbOfFin hIJc.symm b :=
        Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
      exact hcast.trans h
  have hconj : eJ.symm.trans eI = (E.symm.trans (σI * σJ⁻¹)).trans E := by
    apply Equiv.ext
    intro y
    obtain ⟨x, rfl⟩ := eJ.surjective y
    rw [Equiv.trans_apply, eJ.symm_apply_apply, heI, heJ]
    simp [Equiv.Perm.mul_apply]
  rw [hconj, Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv,
    Set.powersetCard.sign_eq_permOfDisjoint_sign hkm ⟨I, rfl⟩ ⟨Iᶜ, rfl⟩ disjoint_compl_right,
    Set.powersetCard.sign_eq_permOfDisjoint_sign hkm ⟨J, hIJ.symm⟩ ⟨Jᶜ, hIJc.symm⟩
      disjoint_compl_right]

private theorem powersetCard_sign_mul_fin {n : ℕ} (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) =
      (-1 : ℤ) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) := by
  rw [powersetCard_sign_fin, powersetCard_sign_fin, ← pow_add]
  have hexp :
      ((∑ i ∈ I, i.val) + ∑ a : Fin I.card, a.val) +
          ((∑ j ∈ J, j.val) + ∑ a : Fin I.card, a.val) =
        (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) + 2 * ∑ a : Fin I.card, a.val := by
    omega
  rw [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, hexp, pow_add, pow_mul]
  simp

private theorem det_submatrix_shuffle_inl_inr {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] (M : Matrix ι ι R) (I J : Finset ι) (hIJ : I.card = J.card) :
    let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
    let eI := shuffleEquiv I
    let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
    (M.submatrix (eI ∘ Sum.inl) (eJ ∘ Sum.inl)).det =
        (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det ∧
      (M.submatrix (eJ ∘ Sum.inr) (eI ∘ Sum.inr)).det =
        (M.submatrix (Jᶜ.orderEmbOfFin rfl) (Iᶜ.orderEmbOfFin hIJc)).det := by
  intro hIJc eI eJ
  constructor
  · apply congrArg Matrix.det
    ext a b
    have hb : J.orderEmbOfFin rfl (finCongr hIJ b) = J.orderEmbOfFin hIJ.symm b :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    exact congrArg₂ M rfl hb
  · rw [← Matrix.det_submatrix_equiv_self (finCongr hIJc).symm]
    apply congrArg Matrix.det
    ext a b
    have hb : Iᶜ.orderEmbOfFin rfl ((finCongr hIJc).symm b) = Iᶜ.orderEmbOfFin hIJc b :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    exact congrArg₂ M rfl hb

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): ordered `Finset` Jacobi complementary-minor step for
`A⁻¹` over a commutative ring with unit determinant (`ι` arbitrary finite linear order). -/
theorem det_submatrix_orderEmbOfFin_inv_mul_det {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] {A : Matrix ι ι R} (hA : IsUnit A.det) (I J : Finset ι)
    (hIJ : I.card = J.card) :
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det * A.det =
      ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
  let eI := shuffleEquiv I
  let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
  have h := det_submatrix_mul_eq_smul_compl eI eJ (d := (1 : R))
    (by rw [one_smul]; exact Matrix.nonsing_inv_mul A hA)
  rw [one_pow, mul_one, sign_shuffleEquiv_trans I J hIJ,
    (det_submatrix_shuffle_inl_inr A⁻¹ I J hIJ).1,
    (det_submatrix_shuffle_inl_inr A I J hIJ).2] at h
  exact h

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): ordered `Finset` Jacobi complementary-minor step for
`A⁻¹` over a field (`ι` arbitrary finite linear order). -/
theorem det_submatrix_orderEmbOfFin_inv {ι K : Type*} [Fintype ι] [LinearOrder ι] [Field K]
    {A : Matrix ι ι K} (hA : A.det ≠ 0) (I J : Finset ι) (hIJ : I.card = J.card) :
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) *
        A.det⁻¹ *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have h := det_submatrix_orderEmbOfFin_inv_mul_det (isUnit_iff_ne_zero.mpr hA) I J hIJ
  calc
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
        ((A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det * A.det) *
          A.det⁻¹ := by
      rw [mul_assoc, mul_inv_cancel₀ hA, mul_one]
    _ = _ := by rw [h]; ring

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): ordered `Finset` Jacobi complementary-minor step for
`A.adjugate` over any commutative ring when `I` is nonempty (`ι` arbitrary finite linear
order). -/
theorem det_submatrix_orderEmbOfFin_adjugate {ι R : Type*} [Fintype ι] [LinearOrder ι]
    [CommRing R] (A : Matrix ι ι R) (I J : Finset ι) (hI : I.Nonempty)
    (hIJ : I.card = J.card) :
    (A.adjugate.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      ((Set.powersetCard.sign ⟨I, rfl⟩ * Set.powersetCard.sign ⟨J, hIJ.symm⟩ : ℤˣ) : ℤ) *
        A.det ^ (I.card - 1) *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have hne : Nonempty (Fin I.card) := Fin.pos_iff_nonempty.mp (Finset.card_pos.mpr hI)
  let hIJc : Iᶜ.card = Jᶜ.card := by rw [Finset.card_compl, Finset.card_compl, hIJ]
  let eI := shuffleEquiv I
  let eJ := (Equiv.sumCongr (finCongr hIJ) (finCongr hIJc)).trans (shuffleEquiv J)
  have h := det_submatrix_adjugate eI eJ A
  rw [sign_shuffleEquiv_trans I J hIJ, (det_submatrix_shuffle_inl_inr A.adjugate I J hIJ).1,
    (det_submatrix_shuffle_inl_inr A I J hIJ).2, Fintype.card_fin] at h
  exact h

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): ordered `Finset (Fin n)` Jacobi complementary-minor
step for `A⁻¹` over a field with explicit index-sum sign
`(-1) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val)`. -/
theorem det_submatrix_orderEmbOfFin_inv_fin {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hA : A.det ≠ 0) (I J : Finset (Fin n))
    (hIJ : I.card = J.card) :
    (A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      (-1 : K) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) * A.det⁻¹ *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have h := det_submatrix_orderEmbOfFin_inv hA I J hIJ
  rwa [powersetCard_sign_mul_fin I J hIJ, Int.cast_pow, Int.cast_neg, Int.cast_one] at h

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): ordered `Finset (Fin n)` Jacobi complementary-minor
step for `A.adjugate` over any commutative ring when `I` is nonempty with explicit index-sum
sign `(-1) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val)`. -/
theorem det_submatrix_orderEmbOfFin_adjugate_fin {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (I J : Finset (Fin n)) (hI : I.Nonempty)
    (hIJ : I.card = J.card) :
    (A.adjugate.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det =
      (-1 : R) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) * A.det ^ (I.card - 1) *
        (A.submatrix (Jᶜ.orderEmbOfFin rfl)
          (Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Finset.card_compl, hIJ]))).det := by
  have h := det_submatrix_orderEmbOfFin_adjugate A I J hI hIJ
  rwa [powersetCard_sign_mul_fin I J hIJ, Int.cast_pow, Int.cast_neg, Int.cast_one] at h

end FinsetJacobi

/-! ### 4. Sylvester's determinant identity, Desnanot–Jacobi, and Dodgson condensation -/

section SylvesterDef

variable {α β R : Type*} [Fintype α] [DecidableEq α] [CommRing R]

/-- The `β × β` matrix of `(α ⊕ Unit)` bordered minors of `M : Matrix (α ⊕ β) (α ⊕ β) R` around
its top-left block `M.toBlocks₁₁`. -/
def sylvesterMinorMatrix (M : Matrix (α ⊕ β) (α ⊕ β) R) : Matrix β β R :=
  Matrix.of fun i j =>
    (Matrix.fromBlocks M.toBlocks₁₁
      (Matrix.of fun a (_ : Unit) => M.toBlocks₁₂ a j)
      (Matrix.of fun (_ : Unit) b => M.toBlocks₂₁ i b)
      (Matrix.of fun (_ : Unit) (_ : Unit) => M.toBlocks₂₂ i j)).det

/-- Entrywise specification of `sylvesterMinorMatrix`. -/
theorem sylvesterMinorMatrix_apply (M : Matrix (α ⊕ β) (α ⊕ β) R) (i j : β) :
    sylvesterMinorMatrix M i j =
      (Matrix.fromBlocks M.toBlocks₁₁
        (Matrix.of fun a (_ : Unit) => M.toBlocks₁₂ a j)
        (Matrix.of fun (_ : Unit) b => M.toBlocks₂₁ i b)
        (Matrix.of fun (_ : Unit) (_ : Unit) => M.toBlocks₂₂ i j)).det := by
  unfold sylvesterMinorMatrix
  rfl

/-- `sylvesterMinorMatrix` evaluated on an explicit `Matrix.fromBlocks` block matrix. -/
theorem sylvesterMinorMatrix_fromBlocks (A₁₁ : Matrix α α R) (A₁₂ : Matrix α β R)
    (A₂₁ : Matrix β α R) (A₂₂ : Matrix β β R) (i j : β) :
    sylvesterMinorMatrix (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) i j =
      (Matrix.fromBlocks A₁₁
        (Matrix.of fun a (_ : Unit) => A₁₂ a j)
        (Matrix.of fun (_ : Unit) b => A₂₁ i b)
        (Matrix.of fun (_ : Unit) (_ : Unit) => A₂₂ i j)).det := by
  unfold sylvesterMinorMatrix
  rfl

/-- Ring homomorphisms commute with `sylvesterMinorMatrix`. -/
theorem map_sylvesterMinorMatrix {S : Type*} [CommRing S] (f : R →+* S)
    (M : Matrix (α ⊕ β) (α ⊕ β) R) :
    (sylvesterMinorMatrix M).map f = sylvesterMinorMatrix (M.map f) := by
  ext i j
  simp only [Matrix.map_apply, sylvesterMinorMatrix_apply, RingHom.map_det]
  congr 1
  ext (a | ⟨⟩) (b | ⟨⟩) <;> rfl

/-- Transposition commutes with `sylvesterMinorMatrix`. -/
theorem sylvesterMinorMatrix_transpose (M : Matrix (α ⊕ β) (α ⊕ β) R) :
    (sylvesterMinorMatrix M)ᵀ = sylvesterMinorMatrix Mᵀ := by
  ext i j
  simp only [Matrix.transpose_apply, sylvesterMinorMatrix_apply]
  rw [← Matrix.det_transpose]
  congr 1
  ext (a | ⟨⟩) (b | ⟨⟩) <;> rfl

/-- Over any commutative ring with `IsUnit M.toBlocks₁₁.det`, `sylvesterMinorMatrix M` equals
`M.toBlocks₁₁.det` times the Schur complement of `M.toBlocks₁₁` in `M`. -/
theorem sylvesterMinorMatrix_eq_det_smul_schurComplement (M : Matrix (α ⊕ β) (α ⊕ β) R)
    (h11 : IsUnit M.toBlocks₁₁.det) :
    sylvesterMinorMatrix M =
      M.toBlocks₁₁.det • (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) := by
  let _ : Invertible M.toBlocks₁₁ := Matrix.invertibleOfIsUnitDet M.toBlocks₁₁ h11
  ext i j
  rw [sylvesterMinorMatrix_apply, Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_unique (n := Unit), Matrix.smul_apply, smul_eq_mul]
  congr 1

end SylvesterDef

section SylvesterAndDodgson

variable {α β R : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [CommRing R]

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): Sylvester's determinant identity over any
commutative ring when `β` is nonempty,
`(sylvesterMinorMatrix M).det = M.toBlocks₁₁.det ^ (Fintype.card β - 1) * M.det`. -/
theorem det_sylvesterMinorMatrix [Nonempty β] (M : Matrix (α ⊕ β) (α ⊕ β) R) :
    (sylvesterMinorMatrix M).det = M.toBlocks₁₁.det ^ (Fintype.card β - 1) * M.det := by
  let U : Matrix (α ⊕ β) (α ⊕ β) (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ) :=
    Matrix.mvPolynomialX (α ⊕ β) (α ⊕ β) ℤ
  have h11 : (Matrix.toBlocks₁₁ U).det ≠ 0 := fun h0 => one_ne_zero (α := ℤ) <| by
    let ev := MvPolynomial.eval fun p : (α ⊕ β) × (α ⊕ β) => if p.1 = p.2 then (1 : ℤ) else 0
    have h1 := congrArg ev h0
    rw [map_zero, RingHom.map_det, show ev.mapMatrix (Matrix.toBlocks₁₁ U) = 1 from by
        ext a b
        change ev (U (Sum.inl a) (Sum.inl b)) = _
        simp [ev, U, Matrix.one_apply],
      Matrix.det_one] at h1
    exact h1
  let ιP := algebraMap (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)
    (FractionRing (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ))
  have h11F : IsUnit (Matrix.toBlocks₁₁ (U.map ιP)).det := by
    rw [show Matrix.toBlocks₁₁ (U.map ιP) = ιP.mapMatrix (Matrix.toBlocks₁₁ U) from rfl,
      ← RingHom.map_det]
    exact IsUnit.mk0 _ fun h0 =>
      h11 (IsFractionRing.injective (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)
        (FractionRing (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)) (h0.trans (map_zero ιP).symm))
  have hUF : (sylvesterMinorMatrix (U.map ιP)).det =
      (Matrix.toBlocks₁₁ (U.map ιP)).det ^ (Fintype.card β - 1) * (U.map ιP).det := by
    let _ : Invertible (Matrix.toBlocks₁₁ (U.map ιP)) := Matrix.invertibleOfIsUnitDet _ h11F
    have hschur := sylvesterMinorMatrix_eq_det_smul_schurComplement (U.map ιP) h11F
    have hdetM : (U.map ιP).det = (Matrix.toBlocks₁₁ (U.map ιP)).det *
        (Matrix.toBlocks₂₂ (U.map ιP) - Matrix.toBlocks₂₁ (U.map ιP) *
          (Matrix.toBlocks₁₁ (U.map ιP))⁻¹ * Matrix.toBlocks₁₂ (U.map ιP)).det := by
      conv_lhs => rw [← Matrix.fromBlocks_toBlocks (U.map ιP)]
      rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]
    have hpow : (Matrix.toBlocks₁₁ (U.map ιP)).det ^ Fintype.card β =
        (Matrix.toBlocks₁₁ (U.map ιP)).det ^ (Fintype.card β - 1) *
          (Matrix.toBlocks₁₁ (U.map ιP)).det := by
      conv_lhs => rw [← Nat.sub_add_cancel (Fintype.card_pos (α := β)), pow_succ]
    rw [hschur, Matrix.det_smul, hpow, mul_assoc, ← hdetM]
  have hU : (sylvesterMinorMatrix U).det =
      (Matrix.toBlocks₁₁ U).det ^ (Fintype.card β - 1) * U.det := by
    apply IsFractionRing.injective (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ)
      (FractionRing (MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ))
    rw [RingHom.map_det, show ιP.mapMatrix (sylvesterMinorMatrix U) =
        sylvesterMinorMatrix (U.map ιP) from by
      rw [RingHom.mapMatrix_apply, map_sylvesterMinorMatrix],
      map_mul, map_pow, RingHom.map_det, RingHom.map_det]
    exact hUF
  let φ : MvPolynomial ((α ⊕ β) × (α ⊕ β)) ℤ →ₐ[ℤ] R :=
    MvPolynomial.aeval fun p : (α ⊕ β) × (α ⊕ β) => M p.1 p.2
  have hφ := congrArg φ hU
  have hUM : φ.mapMatrix U = M := Matrix.mvPolynomialX_mapMatrix_aeval ℤ M
  have hUsylv : φ.mapMatrix (sylvesterMinorMatrix U) = sylvesterMinorMatrix M := by
    rw [← hUM]
    exact map_sylvesterMinorMatrix φ.toRingHom U
  rw [AlgHom.map_det, hUsylv, map_mul, map_pow, AlgHom.map_det, AlgHom.map_det,
    show φ.mapMatrix (Matrix.toBlocks₁₁ U) = Matrix.toBlocks₁₁ M from by
      rw [← hUM]
      rfl,
    hUM] at hφ
  exact hφ

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; after
[HornJohnson2013] and [BrualdiSchneider1983]): 2×2 Sylvester / Desnanot–Jacobi block step over
any commutative ring, without invertibility assumptions on the pivot block `A`. -/
theorem det_sylvesterMinorMatrix_fin_two (A : Matrix α α R) (b₀ b₁ c₀ c₁ : α → R)
    (d₀₀ d₀₁ d₁₀ d₁₁ : R) :
    A.det *
        (Matrix.fromBlocks A
          (Matrix.of fun i (j : Fin 2) => if j = 0 then b₀ i else b₁ i)
          (Matrix.of fun (i : Fin 2) j => if i = 0 then c₀ j else c₁ j)
          !![d₀₀, d₀₁; d₁₀, d₁₁]).det =
      (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₀ i)
          (Matrix.of fun (_ : Unit) j => c₀ j) (Matrix.of fun _ _ => d₀₀)).det *
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₁ i)
          (Matrix.of fun (_ : Unit) j => c₁ j) (Matrix.of fun _ _ => d₁₁)).det -
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₁ i)
          (Matrix.of fun (_ : Unit) j => c₀ j) (Matrix.of fun _ _ => d₀₁)).det *
        (Matrix.fromBlocks A (Matrix.of fun i (_ : Unit) => b₀ i)
          (Matrix.of fun (_ : Unit) j => c₁ j) (Matrix.of fun _ _ => d₁₀)).det := by
  have h := det_sylvesterMinorMatrix (Matrix.fromBlocks A
    (Matrix.of fun i (j : Fin 2) => if j = 0 then b₀ i else b₁ i)
    (Matrix.of fun (i : Fin 2) j => if i = 0 then c₀ j else c₁ j)
    !![d₀₀, d₀₁; d₁₀, d₁₁])
  rw [Fintype.card_fin, Matrix.toBlocks_fromBlocks₁₁, Matrix.det_fin_two] at h
  simpa [sylvesterMinorMatrix_fromBlocks] using h.symm

private theorem orderEmbOfFin_pair {n : ℕ} {a b : Fin n} (hab : a < b)
    (hcard : ({a, b} : Finset (Fin n)).card = 2) :
    (({a, b} : Finset (Fin n)).orderEmbOfFin hcard : Fin 2 → Fin n) =
      fun t : Fin 2 => if t = 0 then a else b := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun t => ?_) (fun u v huv => ?_)
  · fin_cases t <;> simp
  · fin_cases u <;> fin_cases v <;> simp_all

private theorem orderEmbOfFin_compl_pair {n : ℕ} {a b : Fin (n + 2)} (hab : a < b)
    (hcard : (({a, b} : Finset (Fin (n + 2)))ᶜ).card = n) :
    ((({a, b} : Finset (Fin (n + 2)))ᶜ).orderEmbOfFin hcard : Fin n → Fin (n + 2)) =
      b.succAbove ∘ (a.castPred (Fin.ne_last_of_lt hab)).succAbove := by
  symm
  refine Finset.orderEmbOfFin_unique hcard (fun x => ?_)
    ((Fin.strictMono_succAbove b).comp (Fin.strictMono_succAbove _))
  rw [Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, Fin.succAbove_ne b _⟩
  let a' := a.castPred (Fin.ne_last_of_lt hab)
  have ha : a = b.succAbove a' :=
    (Fin.succAbove_of_castSucc_lt b a' (by rw [Fin.castSucc_castPred]; exact hab)).symm
  intro heq
  conv_rhs at heq => rw [ha]
  exact Fin.succAbove_ne a' x (Fin.succAbove_right_injective heq)

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result; step
after the Desnanot–Jacobi identity): deleting any two rows `i₀ < i₁` and any two columns
`j₀ < j₁` of an `(n + 2) × (n + 2)` matrix over an arbitrary commutative ring. -/
theorem desnanot_jacobi_succAbove {n : ℕ} (A : Matrix (Fin (n + 2)) (Fin (n + 2)) R)
    {i₀ i₁ j₀ j₁ : Fin (n + 2)} (hi : i₀ < i₁) (hj : j₀ < j₁) :
    A.det *
        (A.submatrix (i₁.succAbove ∘ (i₀.castPred (Fin.ne_last_of_lt hi)).succAbove)
          (j₁.succAbove ∘ (j₀.castPred (Fin.ne_last_of_lt hj)).succAbove)).det =
      (A.submatrix i₀.succAbove j₀.succAbove).det *
          (A.submatrix i₁.succAbove j₁.succAbove).det -
        (A.submatrix i₀.succAbove j₁.succAbove).det *
          (A.submatrix i₁.succAbove j₀.succAbove).det := by
  let I : Finset (Fin (n + 2)) := {i₀, i₁}
  let J : Finset (Fin (n + 2)) := {j₀, j₁}
  have hIcard : I.card = 2 := Finset.card_pair hi.ne
  have hJcard : J.card = 2 := Finset.card_pair hj.ne
  have hJI : J.card = I.card := hJcard.trans hIcard.symm
  have hIc_card : Iᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hIcard, Nat.add_sub_cancel]
  have hJc_card : Jᶜ.card = n := by
    rw [Finset.card_compl, Fintype.card_fin, hJcard, Nat.add_sub_cancel]
  have hjac := det_submatrix_orderEmbOfFin_adjugate_fin A J I ⟨j₀, Finset.mem_insert_self _ _⟩ hJI
  have hpair (a b : Fin (n + 2)) (hab : a < b) (h2 : ({a, b} : Finset (Fin (n + 2))).card = 2)
      {k : ℕ} (hk : ({a, b} : Finset (Fin (n + 2))).card = k) (t : Fin 2) :
      ({a, b} : Finset (Fin (n + 2))).orderEmbOfFin hk (finCongr (h2.symm.trans hk) t) =
        if t = 0 then a else b := by
    have hcast : ({a, b} : Finset (Fin (n + 2))).orderEmbOfFin hk (finCongr (h2.symm.trans hk) t) =
        ({a, b} : Finset (Fin (n + 2))).orderEmbOfFin h2 t :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    rw [hcast]
    exact congrFun (orderEmbOfFin_pair hab h2) t
  have hLHS :
      (A.adjugate.submatrix (J.orderEmbOfFin rfl) (I.orderEmbOfFin hJI.symm)).det =
        (-1 : R) ^ (i₀.val + i₁.val + j₀.val + j₁.val) *
          ((A.submatrix i₀.succAbove j₀.succAbove).det *
              (A.submatrix i₁.succAbove j₁.succAbove).det -
            (A.submatrix i₀.succAbove j₁.succAbove).det *
              (A.submatrix i₁.succAbove j₀.succAbove).det) := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr hJcard).symm, Matrix.det_fin_two]
    have hJt (t : Fin 2) : J.orderEmbOfFin rfl ((finCongr hJcard).symm t) =
        if t = 0 then j₀ else j₁ := by
      rw [finCongr_symm]
      exact hpair j₀ j₁ hj hJcard rfl t
    have hIt (t : Fin 2) : I.orderEmbOfFin hJI.symm ((finCongr hJcard).symm t) =
        if t = 0 then i₀ else i₁ := by
      rw [finCongr_symm]
      exact hpair i₀ i₁ hi hIcard hJI.symm t
    simp only [Matrix.submatrix_apply, hJt, hIt, Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte]
    ring
  have hRHS :
      (A.submatrix (Iᶜ.orderEmbOfFin rfl) (Jᶜ.orderEmbOfFin (by rw [hIc_card, hJc_card]))).det =
        (A.submatrix (i₁.succAbove ∘ (i₀.castPred (Fin.ne_last_of_lt hi)).succAbove)
          (j₁.succAbove ∘ (j₀.castPred (Fin.ne_last_of_lt hj)).succAbove)).det := by
    rw [← Matrix.det_submatrix_equiv_self (finCongr hIc_card).symm]
    apply congrArg Matrix.det
    ext a b
    have ha : Iᶜ.orderEmbOfFin rfl ((finCongr hIc_card).symm a) = Iᶜ.orderEmbOfFin hIc_card a :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have hb : Jᶜ.orderEmbOfFin (by rw [hIc_card, hJc_card]) ((finCongr hIc_card).symm b) =
        Jᶜ.orderEmbOfFin hJc_card b :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    exact congrArg₂ A (ha.trans (congrFun (orderEmbOfFin_compl_pair hi hIc_card) a))
      (hb.trans (congrFun (orderEmbOfFin_compl_pair hj hJc_card) b))
  rw [Finset.sum_pair hj.ne, Finset.sum_pair hi.ne,
    show j₀.val + j₁.val + (i₀.val + i₁.val) = i₀.val + i₁.val + j₀.val + j₁.val by omega,
    hLHS, hRHS, hJcard] at hjac
  have hmul := congrArg (fun x => (-1 : R) ^ (i₀.val + i₁.val + j₀.val + j₁.val) * x) hjac
  simpa [← mul_assoc, ← mul_pow, show (-1 : R) * -1 = 1 by ring] using hmul.symm

/-- Unregistered foundational step toward `#17970` (not yet the registered cited result;
single-step identity after Dodgson's condensation): for any rectangular `m × n` matrix `A` over a
commutative ring and any in-bounds `(k + 2) × (k + 2)` contiguous block at `(i, j)`, the
`(k + 2) × (k + 2)` minor times the interior `k × k` minor equals the `2 × 2` determinant of the
four `(k + 1) × (k + 1)` corner minors (not the iterative condensation algorithm). -/
theorem dodgson_condensation {m n k i j : ℕ} (hi : i + (k + 2) ≤ m) (hj : j + (k + 2) ≤ n)
    (A : Matrix (Fin m) (Fin n) R) :
    (A.submatrix (fun r : Fin (k + 2) => (⟨i + r.val, by omega⟩ : Fin m))
        (fun c : Fin (k + 2) => (⟨j + c.val, by omega⟩ : Fin n))).det *
      (A.submatrix (fun r : Fin k => (⟨i + 1 + r.val, by omega⟩ : Fin m))
        (fun c : Fin k => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det =
      (A.submatrix (fun r : Fin (k + 1) => (⟨i + r.val, by omega⟩ : Fin m))
        (fun c : Fin (k + 1) => (⟨j + c.val, by omega⟩ : Fin n))).det *
          (A.submatrix (fun r : Fin (k + 1) => (⟨i + 1 + r.val, by omega⟩ : Fin m))
            (fun c : Fin (k + 1) => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det -
        (A.submatrix (fun r : Fin (k + 1) => (⟨i + r.val, by omega⟩ : Fin m))
          (fun c : Fin (k + 1) => (⟨j + 1 + c.val, by omega⟩ : Fin n))).det *
          (A.submatrix (fun r : Fin (k + 1) => (⟨i + 1 + r.val, by omega⟩ : Fin m))
            (fun c : Fin (k + 1) => (⟨j + c.val, by omega⟩ : Fin n))).det := by
  let row : Fin (k + 2) → Fin m := fun r => ⟨i + r.val, by omega⟩
  let col : Fin (k + 2) → Fin n := fun c => ⟨j + c.val, by omega⟩
  have hlt : (0 : Fin (k + 2)) < Fin.last (k + 1) := Fin.last_pos
  have h := desnanot_jacobi_succAbove (A.submatrix row col) hlt hlt
  have hshift : ∀ {p q : ℕ} (hp : p + (k + 2) ≤ q) (f : Fin (k + 2) → Fin q)
      (_ : f = fun r : Fin (k + 2) => ⟨p + r.val, by omega⟩),
      f ∘ (0 : Fin (k + 2)).succAbove = (fun r : Fin (k + 1) => ⟨p + 1 + r.val, by omega⟩) ∧
      f ∘ (Fin.last (k + 1)).succAbove = (fun r : Fin (k + 1) => ⟨p + r.val, by omega⟩) ∧
      f ∘ (Fin.last (k + 1)).succAbove ∘
          ((0 : Fin (k + 2)).castPred (Fin.ne_last_of_lt hlt)).succAbove =
        (fun r : Fin k => ⟨p + 1 + r.val, by omega⟩) := by
    intro p q hp f hf
    subst hf
    refine ⟨funext fun r => Fin.ext ?_, funext fun r => Fin.ext ?_, funext fun r => Fin.ext ?_⟩
    · simp [Fin.succAbove_zero]
      omega
    · simp [Fin.succAbove_last]
    · simp [Fin.succAbove_last, Fin.succAbove_zero]
      omega
  obtain ⟨hr0, hrL, hrm⟩ := hshift hi row rfl
  obtain ⟨hc0, hcL, hcm⟩ := hshift hj col rfl
  simp only [Matrix.submatrix_submatrix, hr0, hrL, hrm, hc0, hcL, hcm] at h
  rw [h]
  ring

end SylvesterAndDodgson

end Cslib.ForMathlib.Matrix
