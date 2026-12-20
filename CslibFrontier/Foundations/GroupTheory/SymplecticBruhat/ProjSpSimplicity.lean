/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticBasic

import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.IwasawaPSL
import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.Sp4ZMod2
import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.SymplecticGroup
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.Tactic.LinearCombination

/-!
# All-Field Simplicity Dichotomy for `PSp_{2m}(K)` and Finite-Field Orders

Jordan–Dickson–Dieudonné complete all-field simplicity and perfectness dichotomy for the
projective symplectic groups `ProjSp m K` (`2 ≤ m`), finite-field order relations, and simplicity
and order `1,451,520` of `PSp_6(𝔽_2) ≃* Sp_6(𝔽_2)`.

## Main definitions

* `ProjSp`: projective symplectic group `PSp_{2m}(K) := SympMatGroup m K ⧸ Z(SympMatGroup m K)`.

## Main results

* `sympMatGroup_commutator_eq_top_iff`: for `2 ≤ m`, `Sp_{2m}(K)` is perfect if and only if
  `(m, |K|) ≠ (2, 2)`.
* `projSp_isSimpleGroup_iff`: for `2 ≤ m`, `PSp_{2m}(K)` is simple if and only if
  `(m, |K|) ≠ (2, 2)`.
* `projSp_finite_card`: finite-field Lagrange order relation
  `Nat.card (ProjSp m F) * Nat.gcd 2 (Fintype.card F - 1) = Fintype.card (SympMatGroup m F)`.
* `projSp_three_zmod2_isSimpleGroup`, `projSp_three_zmod2_card`: simplicity and order
  `1,451,520` of `PSp_6(𝔽_2)`.

## Implementation notes

Perfectness of `Sp_{2m}(K)` outside `(2, 𝔽_2)` uses commutators between block-diagonal elements
`sympBlockDiag` and Siegel transvection matrices `sympBlockSiegel` to realize `sympTransvec e₀ c`
as a commutator (or product of two commutators when `char K = 2, |K| = 2, m ≥ 3`). Simplicity of
`PSp_{2m}(K)` then follows from `iwasawa_primitive_simplicity` applied to the faithful action on
projective space `ℙ K (Fin (2 * m) → K)`, where the stabilizer of `[e₀]` has exactly two nontrivial
suborbits (orthogonal and non-orthogonal lines) and is therefore maximal. In the exceptional case
`m = 2, |K| = 2`, `ProjSp 2 K ≃* Sp_4(𝔽_2) ≃* S_6` is neither simple nor perfect.

## References

* L. E. Dickson, *Linear Groups with an Exposition of the Galois Field Theory*, Teubner (1901).
* K. Iwasawa, *Über die Einfachheit der speziellen projektiven Gruppen*, Proc. Imp. Acad. Tokyo
  (1941).
* J. Dieudonné, *Sur les groupes classiques*, Hermann (1948).
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

open scoped BigOperators LinearAlgebra.Projectivization Matrix Pointwise

universe u

/-- Projective symplectic group `PSp_{2m}(K) := Sp_{2m}(K) ⧸ Z(Sp_{2m}(K))`. -/
abbrev ProjSp (m : ℕ) (K : Type u) [CommRing K] : Type u :=
  SympMatGroup m K ⧸ Subgroup.center (SympMatGroup m K)

section SiegelBlocks

variable {m : ℕ} {K : Type u} [CommRing K]

/-- Block-diagonal symplectic matrix `diag(A, (A⁻¹)ᵀ)` in Darboux coordinates. -/
private def sympBlockDiag (A : Matrix.GeneralLinearGroup (Fin m) K) : SympMatGroup m K :=
  ⟨{ val := (Matrix.fromBlocks A.val 0 0 A.inv.transpose).submatrix
       (darbouxEquiv m).symm (darbouxEquiv m).symm
     inv := (Matrix.fromBlocks A.inv 0 0 A.val.transpose).submatrix
       (darbouxEquiv m).symm (darbouxEquiv m).symm
     val_inv := by
       rw [reindex_blockDiag_mul, A.val_inv, ← Matrix.transpose_mul, A.val_inv,
         Matrix.transpose_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]
     inv_val := by
       rw [reindex_blockDiag_mul, A.inv_val, ← Matrix.transpose_mul, A.inv_val,
         Matrix.transpose_one, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv] },
   (mem_sympMatGroup_iff _).mpr (by
     change IsSympMatrix ((Matrix.fromBlocks A.val 0 0 A.inv.transpose).submatrix
       (darbouxEquiv m).symm (darbouxEquiv m).symm)
     rw [isSympMatrix_iff_mem_symplecticGroup]
     simp [SymplecticGroup.fromBlocks_mem_iff, ← Matrix.transpose_mul])⟩

/-- Upper-triangular Siegel matrix `[[1, S], [0, 1]]` in Darboux coordinates. -/
private def sympBlockSiegelMat (S : Matrix (Fin m) (Fin m) K) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) K :=
  (Matrix.fromBlocks 1 S 0 1).submatrix (darbouxEquiv m).symm (darbouxEquiv m).symm

private lemma sympBlockSiegelMat_mul (S₁ S₂ : Matrix (Fin m) (Fin m) K) :
    sympBlockSiegelMat S₁ * sympBlockSiegelMat S₂ = sympBlockSiegelMat (S₁ + S₂) := by
  simp [sympBlockSiegelMat, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    add_comm S₂ S₁]

private lemma sympBlockSiegelMat_zero :
    sympBlockSiegelMat (0 : Matrix (Fin m) (Fin m) K) = 1 := by
  simp only [sympBlockSiegelMat, Matrix.fromBlocks_one, Matrix.submatrix_one_equiv]

private def sympBlockSiegel (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S) :
    SympMatGroup m K :=
  ⟨{ val := sympBlockSiegelMat S
     inv := sympBlockSiegelMat (-S)
     val_inv := by rw [sympBlockSiegelMat_mul, add_neg_cancel, sympBlockSiegelMat_zero]
     inv_val := by rw [sympBlockSiegelMat_mul, neg_add_cancel, sympBlockSiegelMat_zero] },
   (mem_sympMatGroup_iff _).mpr (by
     change IsSympMatrix (sympBlockSiegelMat S)
     rw [isSympMatrix_iff_mem_symplecticGroup]
     simp [sympBlockSiegelMat, SymplecticGroup.fromBlocks_mem_iff, hS])⟩

private lemma sympBlockSiegel_mul (S₁ S₂ : Matrix (Fin m) (Fin m) K)
    (h₁ : S₁.transpose = S₁) (h₂ : S₂.transpose = S₂) :
    sympBlockSiegel S₁ h₁ * sympBlockSiegel S₂ h₂ =
      sympBlockSiegel (S₁ + S₂) (by rw [Matrix.transpose_add, h₁, h₂]) :=
  Subtype.ext (Units.ext (sympBlockSiegelMat_mul S₁ S₂))

private lemma sympBlockDiag_conj_siegel (A : Matrix.GeneralLinearGroup (Fin m) K)
    (S : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S) :
    sympBlockDiag A * sympBlockSiegel S hS * (sympBlockDiag A)⁻¹ * (sympBlockSiegel S hS)⁻¹ =
      sympBlockSiegel (A.val * S * A.val.transpose - S)
        (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hS, Matrix.mul_assoc]) := by
  apply Subtype.ext
  apply Units.ext
  change (Matrix.fromBlocks A.val 0 0 A.inv.transpose).submatrix
      (darbouxEquiv m).symm (darbouxEquiv m).symm *
    sympBlockSiegelMat S *
    (Matrix.fromBlocks A.inv 0 0 A.val.transpose).submatrix
      (darbouxEquiv m).symm (darbouxEquiv m).symm *
    sympBlockSiegelMat (-S) = sympBlockSiegelMat (A.val * S * A.val.transpose - S)
  simp [sympBlockSiegelMat, Matrix.submatrix_mul_equiv, Matrix.fromBlocks_multiply,
    ← Matrix.transpose_mul, sub_eq_add_neg, add_comm (-S)]

private lemma sympTransvec_e0_eq_siegel (hm : 1 ≤ m) (c : K) :
    sympTransvec (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K)) c =
      sympBlockSiegel (Matrix.single (⟨0, by omega⟩ : Fin m) ⟨0, by omega⟩ (-c))
        (Matrix.transpose_single _ _ _) := by
  apply Subtype.ext
  apply Units.ext
  rw [sympTransvec_val]
  apply (Matrix.reindex (darbouxEquiv m).symm (darbouxEquiv m).symm).injective
  have he0 : darbouxEquiv m (Sum.inl ⟨0, hm⟩) = ⟨0, by omega⟩ := darbouxEquiv_inl ⟨0, hm⟩
  have hf0 : darbouxEquiv m (Sum.inr ⟨0, hm⟩) = ⟨m, by omega⟩ := darbouxEquiv_inr ⟨0, hm⟩
  have hJe0 : darbouxSympForm m K *ᵥ Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K) =
      -Pi.single ⟨m, by omega⟩ 1 := by
    funext b
    rw [darbouxSympForm_mulVec_apply, Pi.neg_apply]
    split_ifs <;> simp only [Pi.single_apply, Fin.ext_iff] <;> grind
  change (sympTransvecMat (Pi.single ⟨0, by omega⟩ 1) c).submatrix (darbouxEquiv m)
      (darbouxEquiv m) =
    (sympBlockSiegelMat (Matrix.single ⟨0, hm⟩ ⟨0, hm⟩ (-c))).submatrix (darbouxEquiv m)
      (darbouxEquiv m)
  simp only [sympBlockSiegelMat, sympTransvecMat, hJe0, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id]
  ext (i | i) (j | j)
  · simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Matrix.one_apply, Pi.single_apply]
  · by_cases hi : i = ⟨0, hm⟩ <;> by_cases hj : j = ⟨0, hm⟩ <;>
      simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Pi.single_apply, hi, hj, eq_comm]
  · simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Pi.single_apply]
  · simp [-darbouxEquiv_inl, -darbouxEquiv_inr, ← he0, ← hf0, Matrix.one_apply, Pi.single_apply]

end SiegelBlocks

section Perfectness

variable {K : Type u} [Field K]

/-- Every symplectic group `Sp_{2m}(K)` with `2 ≤ m` and `(m, |K|) ≠ (2, 2)` is perfect. -/
private lemma sympMatGroup_perfect_of_cond {m : ℕ} (hm : 2 ≤ m)
    (hcond : m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) :
    (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
      Subgroup (SympMatGroup m K)) = ⊤ := by
  set D := (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
    Subgroup (SympMatGroup m K))
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
  have hcomm_of_eq : ∀ (A : Matrix.GeneralLinearGroup (Fin m) K)
      (S T : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S) (hT : T.transpose = T),
      A.val * S * A.val.transpose - S = T → sympBlockSiegel T hT ∈ D := by
    intro A S T hS hT hcalc
    have hmem : sympBlockSiegel (A.val * S * A.val.transpose - S)
        (by rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hS, Matrix.mul_assoc]) ∈ D := by
      rw [← sympBlockDiag_conj_siegel A S hS]
      exact Subgroup.commutator_mem_commutator trivial trivial
    convert hmem using 1
    refine Subtype.ext (Units.ext ?_)
    change sympBlockSiegelMat _ = sympBlockSiegelMat _
    rw [hcalc]
  have htransvec_of_eq : ∀ {i j : Fin m} (_ : i ≠ j)
      (S T : Matrix (Fin m) (Fin m) K) (hS : S.transpose = S) (hT : T.transpose = T),
      Matrix.single i j (1 : K) * S + S * Matrix.single j i 1 +
        Matrix.single i j 1 * S * Matrix.single j i 1 = T → sympBlockSiegel T hT ∈ D := by
    intro i j hij S T hS hT hcalc
    refine hcomm_of_eq (Matrix.SpecialLinearGroup.toGL (.transvection hij 1)) S T hS hT ?_
    rw [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.SpecialLinearGroup.transvection_coe,
      Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_single, ← hcalc]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
    abel
  have hpair_sym : ∀ (i j : Fin m) (x : K),
      (Matrix.single i j x + Matrix.single j i x).transpose =
        Matrix.single i j x + Matrix.single j i x := fun i j x => by
    rw [Matrix.transpose_add, Matrix.transpose_single, Matrix.transpose_single, add_comm]
  -- Show that every transvection along `e₀` lies in the derived subgroup `D`.
  have he0_in : ∀ c : K, sympTransvec e0 c ∈ D := by
    intro c
    rw [sympTransvec_e0_eq_siegel (by omega)]
    by_cases h2 : (2 : K) ≠ 0
    · -- Case 1: `char K ≠ 2`, using a `2 × 2` transvection `A` and symmetric `S`.
      let t : K := (-c) * (2 : K)⁻¹
      refine htransvec_of_eq h01
        (Matrix.single i0 i1 t + Matrix.single i1 i0 t) _ (hpair_sym i0 i1 t) _ ?_
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.single_mul_single_same,
        Matrix.single_mul_single_of_ne _ _ _ _ h01,
        Matrix.single_mul_single_of_ne _ _ _ _ h01.symm,
        one_mul, mul_one, zero_add, add_zero, ← Matrix.single_add]
      congr 1
      have : t + t = (-c) * ((2 : K) * (2 : K)⁻¹) := by ring
      rw [this, mul_inv_cancel₀ h2, mul_one]
    · push Not at h2
      have hchar2 : ∀ x : K, x + x = 0 := fun x => by linear_combination x * h2
      by_cases hex_a : ∃ a : K, a ≠ 0 ∧ a ≠ 1
      · -- Case 2: `char K = 2` and `|K| > 2`, using diagonal scaling by `a ∉ {0, 1}`.
        obtain ⟨a, ha0, ha1⟩ := hex_a
        have ha2 : a * a - 1 ≠ 0 := fun h0 => by
          have hfac : (a - 1) * (a - 1) = 0 := by linear_combination h0 - a * h2 + h2
          exact ha1 (sub_eq_zero.mp ((mul_eq_zero.mp hfac).elim id id))
        let A : Matrix.GeneralLinearGroup (Fin m) K :=
          Matrix.GeneralLinearGroup.diagonal fun k => if k = i0 then Units.mk0 a ha0 else 1
        refine hcomm_of_eq A (Matrix.single i0 i0 ((-c) * (a * a - 1)⁻¹)) _
          (Matrix.transpose_single _ _ _) _ ?_
        have hAval : A.val = Matrix.diagonal fun k => if k = i0 then a else 1 := by
          ext r s
          simp only [A, Matrix.GeneralLinearGroup.coe_diagonal_apply, Matrix.diagonal_apply]
          split_ifs <;> simp
        rw [hAval, Matrix.diagonal_transpose]
        ext r s
        simp only [Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply]
        by_cases hr : r = i0 <;> by_cases hs : s = i0
        · subst hr hs
          simp only [↓reduceIte, and_self, i0]
          have : a * ((-c) * (a * a - 1)⁻¹) * a - (-c) * (a * a - 1)⁻¹ =
              (-c) * ((a * a - 1) * (a * a - 1)⁻¹) := by ring
          rw [this, mul_inv_cancel₀ ha2, mul_one]
        · simp [hr, Ne.symm hs, i0]
        · simp [hs, Ne.symm hr, i0]
        · simp [Ne.symm hr, Ne.symm hs, i0]
      · -- Case 3: `|K| = 2` and `m ≥ 3`, cancelling off-diagonal terms via two commutators.
        have hm3 : 3 ≤ m := by
          by_contra hlt
          exact hex_a (hcond (by omega))
        let i2 : Fin m := ⟨2, by omega⟩
        have h02 : i0 ≠ i2 := Fin.ne_of_val_ne (show 0 ≠ 2 by omega)
        have h12 : i1 ≠ i2 := Fin.ne_of_val_ne (show 1 ≠ 2 by omega)
        have h1_in : sympBlockSiegel (Matrix.single i0 i1 c + Matrix.single i1 i0 c)
            (hpair_sym i0 i1 c) ∈ D := by
          refine htransvec_of_eq h02
            (Matrix.single i1 i2 c + Matrix.single i2 i1 c) _ (hpair_sym i1 i2 c) _ ?_
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.single_mul_single_same,
            Matrix.single_mul_single_of_ne _ _ _ _ h12,
            Matrix.single_mul_single_of_ne _ _ _ _ h12.symm,
            one_mul, mul_one, zero_add, add_zero]
        have h2_in : sympBlockSiegel
            (Matrix.single i0 i0 c + (Matrix.single i0 i1 c + Matrix.single i1 i0 c))
            (by rw [Matrix.transpose_add, Matrix.transpose_single, hpair_sym]) ∈ D := by
          refine htransvec_of_eq h01 (Matrix.single i1 i1 c) _ (Matrix.transpose_single _ _ _) _ ?_
          simp only [Matrix.single_mul_single_same, one_mul, mul_one, add_comm]
        have hprod := D.mul_mem h2_in h1_in
        rw [sympBlockSiegel_mul] at hprod
        convert hprod using 1
        refine Subtype.ext (Units.ext (congrArg sympBlockSiegelMat ?_))
        ext r s
        have hneg : -c = c := eq_of_sub_eq_zero (by linear_combination -hchar2 c)
        simp only [Matrix.add_apply, Matrix.single_apply, hneg]
        rw [add_assoc, hchar2, add_zero]
  -- Conjugate `sympTransvec e₀ c ∈ D` to every nonzero vector `u` and apply transvection
  -- generation.
  rw [eq_top_iff, ← sympMatGroup_eq_closure_transvec m K, Subgroup.closure_le]
  rintro _ ⟨u, c, rfl⟩
  by_cases hu : u = 0
  · subst hu
    rw [sympTransvec_zero_vec]
    exact D.one_mem
  · obtain ⟨g, hg⟩ := sympMatGroup_transitive_nonzero m K e0 u
      (Pi.single_ne_zero_iff.mpr one_ne_zero) hu
    rw [← hg, ← sympTransvec_conj]
    exact (Subgroup.commutator_normal ⊤ ⊤).conj_mem _ (he0_in c) g

end Perfectness

section ExceptionalField

private lemma zmod2_ringEquiv_of_two_elems {K : Type u} [Field K]
    (h2 : ∀ a : K, a = 0 ∨ a = 1) : Nonempty (ZMod 2 ≃+* K) := by
  let _ : DecidableEq K := Classical.decEq K
  have h11 : (1 : K) + 1 = 0 :=
    (h2 (1 + 1)).resolve_right fun h1 =>
      one_ne_zero (add_left_cancel (h1.trans (add_zero (1 : K)).symm))
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h11z : (1 : ZMod 2) + 1 = 0 := by decide
  let f : ZMod 2 → K := fun x => if x = 0 then 0 else 1
  let g : K → ZMod 2 := fun a => if a = 0 then 0 else 1
  refine ⟨⟨⟨f, g, fun x => ?_, fun a => ?_⟩, fun x y => ?_, fun x y => ?_⟩⟩
  · rcases hz2 x with rfl | rfl <;> simp [f, g, h10]
  · rcases h2 a with rfl | rfl <;> simp [g, f, h10]
  · rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;> simp [f, h10]
  · rcases hz2 x with rfl | rfl <;> rcases hz2 y with rfl | rfl <;> simp [f, h10, h11z, h11]

private def sympMatGroupMapHom (m : ℕ) {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    SympMatGroup m R →* SympMatGroup m S where
  toFun g :=
    ⟨Matrix.GeneralLinearGroup.map f g.val,
     (mem_sympMatGroup_iff _).mpr (by
       change (g.val.val.map f).transpose * darbouxSympForm m S * g.val.val.map f =
         darbouxSympForm m S
       have hJ : (darbouxSympForm m R).map f = darbouxSympForm m S := by
         ext i j
         simp only [Matrix.map_apply, darbouxSympForm, Matrix.of_apply]
         split_ifs <;> simp
       rw [← hJ, ← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
         sympMatGroup_isSymp g])⟩
  map_one' := Subtype.ext (map_one (Matrix.GeneralLinearGroup.map f))
  map_mul' a b := Subtype.ext (map_mul (Matrix.GeneralLinearGroup.map f) a.val b.val)

private def sympMatGroupMapRingEquiv (m : ℕ) {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) : SympMatGroup m R ≃* SympMatGroup m S where
  toFun := sympMatGroupMapHom m e.toRingHom
  invFun := sympMatGroupMapHom m e.symm.toRingHom
  left_inv g := Subtype.ext <| Units.ext <| Matrix.ext fun i j => by
    simp [sympMatGroupMapHom, Matrix.GeneralLinearGroup.map]
  right_inv g := Subtype.ext <| Units.ext <| Matrix.ext fun i j => by
    simp [sympMatGroupMapHom, Matrix.GeneralLinearGroup.map]
  map_mul' := (sympMatGroupMapHom m e.toRingHom).map_mul

/-- When `m = 2` and `K` has only two elements, `PSp_4(K)` is not simple and `Sp_4(K)` is not
perfect (both transport from `Sp_4(𝔽_2) ≃* S_6`). -/
private lemma projSp_exceptional_two_elems {m : ℕ} {K : Type u} [Field K]
    (hneg : ¬ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1)) :
    ¬ IsSimpleGroup (ProjSp m K) ∧
      (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
        Subgroup (SympMatGroup m K)) ≠ ⊤ := by
  push Not at hneg
  obtain ⟨rfl, h2⟩ := hneg
  obtain ⟨eR⟩ := zmod2_ringEquiv_of_two_elems fun (a : K) => by
    by_cases ha0 : a = 0
    · exact Or.inl ha0
    · exact Or.inr (h2 a ha0)
  let eG : SympMatGroup 2 (ZMod 2) ≃* SympMatGroup 2 K := sympMatGroupMapRingEquiv 2 eR
  have hZbot : Subgroup.center (SympMatGroup 2 K) = ⊥ := by
    have h11 : (-1 : K) = 1 := by
      have hadd := map_add eR 1 1
      have h11z : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11z, map_zero, map_one] at hadd
      exact eq_of_sub_eq_zero (by linear_combination hadd)
    rw [eq_bot_iff]
    intro g hg
    rw [Subgroup.mem_bot]
    refine Subtype.ext (Units.ext ?_)
    rcases (mem_center_sympMatGroup_iff (by decide : 1 ≤ 2) g).mp hg with h | h
    · exact h
    · rw [h]
      change (-1 : Matrix (Fin 4) (Fin 4) K) = 1
      ext i j
      simp only [Matrix.neg_apply, Matrix.one_apply]
      split_ifs
      · exact h11
      · exact neg_zero
  let eQ : ProjSp 2 K ≃* SympMatGroup 2 (ZMod 2) :=
    ((QuotientGroup.quotientMulEquivOfEq hZbot).trans QuotientGroup.quotientBot).trans eG.symm
  refine ⟨fun hS => not_isSimpleGroup_sympMatGroup_two_zmod2 eQ.symm.isSimpleGroup, fun hperf => ?_⟩
  have hmap : (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
      Subgroup (SympMatGroup 2 (ZMod 2))).map eG.toMonoidHom = ⊤ := by
    rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective eG.toMonoidHom eG.surjective, hperf]
  have htop : (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ :
      Subgroup (SympMatGroup 2 (ZMod 2))) = ⊤ := by
    have hsub := Subgroup.comap_map_eq_self_of_injective (f := eG.toMonoidHom) eG.injective
      (⁅(⊤ : Subgroup (SympMatGroup 2 (ZMod 2))), ⊤⁆ : Subgroup (SympMatGroup 2 (ZMod 2)))
    rw [← hsub, hmap, Subgroup.comap_top]
  have h360 := natCard_sympMatGroup_two_zmod2_derived
  rw [htop, Subgroup.card_top, Nat.card_eq_fintype_card, sympMatGroup_two_zmod2_card] at h360
  omega

end ExceptionalField

section SimplicityDichotomy

variable {K : Type u} [Field K]

/-- Action of `PSp_{2m}(K)` on projective space `ℙ K (Fin (2 * m) → K)`. -/
private def projSpActionHom (m : ℕ) (K : Type u) [Field K] (hm : 1 ≤ m) :
    ProjSp m K →* Equiv.Perm (ℙ K (Fin (2 * m) → K)) :=
  QuotientGroup.lift _ (MulAction.toPermHom (SympMatGroup m K) (ℙ K (Fin (2 * m) → K)))
    fun z hz => by
      rw [MonoidHom.mem_ker]
      ext x
      induction x using Projectivization.ind with
      | h v hv =>
        rw [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.one_apply,
          Subgroup.smul_def, Projectivization.smul_mk, Projectivization.mk_eq_mk_iff']
        rcases (mem_center_sympMatGroup_iff hm z).mp hz with h1 | h1
        · exact ⟨1, by
            change (1 : K) • v = z.val.val *ᵥ v
            rw [h1, Matrix.one_mulVec, one_smul]⟩
        · exact ⟨-1, by
            change (-1 : K) • v = z.val.val *ᵥ v
            rw [h1, Matrix.neg_mulVec, Matrix.one_mulVec, neg_one_smul]⟩

/-- Multiplicative action of `PSp_{2m}(K)` on projective space `ℙ K (Fin (2 * m) → K)`. -/
@[instance_reducible]
private def projSpMulAction (m : ℕ) (K : Type u) [Field K] (hm : 1 ≤ m) :
    MulAction (ProjSp m K) (ℙ K (Fin (2 * m) → K)) :=
  MulAction.compHom _ (projSpActionHom m K hm)

private lemma projSp_smul_mk {m : ℕ} (hm : 1 ≤ m) (g : SympMatGroup m K)
    (v : Fin (2 * m) → K) (hv : v ≠ 0) :
    let _ := projSpMulAction m K hm
    (QuotientGroup.mk g : ProjSp m K) • Projectivization.mk K v hv =
      Projectivization.mk K (g.val.val *ᵥ v) ((smul_ne_zero_iff_ne g).mpr hv) :=
  rfl

private lemma projSp_smul_mk_eq_of_mulVec {m : ℕ} (hm : 1 ≤ m) (g : SympMatGroup m K)
    {v w : Fin (2 * m) → K} (hv : v ≠ 0) (hw : w ≠ 0) (h : g.val.val *ᵥ v = w) :
    let _ := projSpMulAction m K hm
    (QuotientGroup.mk g : ProjSp m K) • Projectivization.mk K v hv =
      Projectivization.mk K w hw := by
  intro _
  rw [projSp_smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨1, by rw [one_smul, h]⟩

private abbrev projBasisLine (m : ℕ) (K : Type u) [Field K] (idx : Fin (2 * m)) :
    ℙ K (Fin (2 * m) → K) :=
  Projectivization.mk K (Pi.single idx (1 : K)) (Pi.single_ne_zero_iff.mpr one_ne_zero)

private lemma sympFormPair_single_zero {m : ℕ} (hm : 1 ≤ m) (v : Fin (2 * m) → K) :
    sympFormPair (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K)) v = v ⟨m, by omega⟩ := by
  have h0m : (0 : ℕ) < m := by omega
  simp [darbouxSympForm_mulVec_apply, h0m]

private lemma sympFormPair_single_zero_m {m : ℕ} (hm : 1 ≤ m) :
    sympFormPair (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K))
      (Pi.single (⟨m, by omega⟩ : Fin (2 * m)) (1 : K)) = 1 := by
  rw [sympFormPair_single_zero hm]
  simp

/-- Given `w ≠ 0` not collinear with `e₀`, find `f` paired with `e₀` (`ω(e₀, f) = 1`) and
orthogonal to `w` (`ω(w, f) = 0`). -/
private lemma exists_symp_dual_orth {m : ℕ} (hm : 1 ≤ m) {w : Fin (2 * m) → K} (hw : w ≠ 0)
    (hwx0 : Projectivization.mk K w hw ≠ projBasisLine m K ⟨0, by omega⟩) :
    ∃ f : Fin (2 * m) → K,
      sympFormPair (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K)) f = 1 ∧
        sympFormPair w f = 0 := by
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  let f0 : Fin (2 * m) → K := Pi.single ⟨m, by omega⟩ 1
  have hex_k : ∃ k : Fin (2 * m), k.val ≠ 0 ∧ w k ≠ 0 := by
    by_contra hall
    push Not at hall
    have hw_eq : w = w ⟨0, by omega⟩ • e0 := by
      ext k
      by_cases hk : k = ⟨0, by omega⟩
      · subst hk
        simp [e0]
      · simp [e0, hk, hall k (Fin.val_ne_of_ne hk)]
    exact hwx0 ((Projectivization.mk_eq_mk_iff' K w e0 hw _).mpr ⟨w ⟨0, by omega⟩, hw_eq.symm⟩)
  obtain ⟨k, hk0, hwk⟩ := hex_k
  let j : Fin (2 * m) := if h : k.val < m then ⟨k.val + m, by omega⟩ else ⟨k.val - m, by omega⟩
  let x : Fin (2 * m) → K := Pi.single j 1
  have hj_ne_m : j ≠ ⟨m, by omega⟩ := Fin.ne_of_val_ne (by
    dsimp only [j]
    split_ifs <;> dsimp only <;> omega)
  have hBex : sympFormPair e0 x = 0 := by
    rw [sympFormPair_single_zero hm]
    exact Pi.single_eq_of_ne hj_ne_m.symm 1
  have hBwx : sympFormPair w x ≠ 0 := by
    rw [sympFormPair_antisymm, sympFormPair_single_left, darbouxSympForm_mulVec_apply]
    by_cases hk : k.val < m
    · have hj : ¬ j.val < m := by
        simp only [j, hk, ↓reduceDIte]
        omega
      have hjk : (⟨j.val - m, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by
        simp only [j, hk, ↓reduceDIte]
        omega)
      simp only [hj, ↓reduceDIte, hjk, neg_neg]
      exact hwk
    · have hj : j.val < m := by
        simp only [j, hk, ↓reduceDIte]
        omega
      have hjk : (⟨j.val + m, by omega⟩ : Fin (2 * m)) = k := Fin.ext (by
        simp only [j, hk, ↓reduceDIte]
        omega)
      simp only [hj, ↓reduceDIte, hjk]
      exact neg_ne_zero.mpr hwk
  refine ⟨f0 - (sympFormPair w f0 * (sympFormPair w x)⁻¹) • x, ?_, ?_⟩
  · rw [sympFormPair_sub_right, sympFormPair_smul_right, sympFormPair_single_zero_m hm, hBex,
      mul_zero, sub_zero]
  · rw [sympFormPair_sub_right, sympFormPair_smul_right, mul_assoc, inv_mul_cancel₀ hBwx,
      mul_one, sub_self]

/-- The stabilizer of `[e₀]` in `PSp_{2m}(K)` acts transitively on the non-orthogonal suborbit
`O₂ = {[v] | ω(e₀, v) ≠ 0}`. -/
private lemma projSp_stabilizer_trans_nonOrth {m : ℕ} (hm : 1 ≤ m)
    {v : Fin (2 * m) → K} (hv : v ≠ 0)
    (hpair : sympFormPair (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K)) v ≠ 0) :
    let _ := projSpMulAction m K hm
    ∃ s ∈ MulAction.stabilizer (ProjSp m K) (projBasisLine m K ⟨0, by omega⟩),
      s • projBasisLine m K ⟨m, by omega⟩ = Projectivization.mk K v hv := by
  let _ := projSpMulAction m K hm
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  have h1 : sympFormPair e0 ((sympFormPair e0 v)⁻¹ • v) = 1 := by
    rw [sympFormPair_smul_right, inv_mul_cancel₀ hpair]
  obtain ⟨g, _, hge, hgv⟩ :=
    transvec_closure_trans_hyperbolic (sympFormPair_single_zero_m hm) h1
  refine ⟨QuotientGroup.mk g, projSp_smul_mk_eq_of_mulVec hm g _ _ hge, ?_⟩
  rw [projSp_smul_mk, Projectivization.mk_eq_mk_iff']
  exact ⟨(sympFormPair e0 v)⁻¹, hgv.symm⟩

/-- The stabilizer of `[e₀]` in `PSp_{2m}(K)` (`2 ≤ m`) acts transitively on the orthogonal
suborbit `O₁ = {[v] ≠ [e₀] | ω(e₀, v) = 0}`. -/
private lemma projSp_stabilizer_trans_orth {m : ℕ} (hm : 2 ≤ m)
    {v : Fin (2 * m) → K} (hv : v ≠ 0)
    (hvx0 : Projectivization.mk K v hv ≠ projBasisLine m K ⟨0, by omega⟩)
    (hpair0 : sympFormPair (Pi.single (⟨0, by omega⟩ : Fin (2 * m)) (1 : K)) v = 0) :
    let _ := projSpMulAction m K (by omega)
    ∃ s ∈ MulAction.stabilizer (ProjSp m K) (projBasisLine m K ⟨0, by omega⟩),
      s • projBasisLine m K ⟨1, by omega⟩ = Projectivization.mk K v hv := by
  let _ := projSpMulAction m K (by omega)
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin (2 * m) → K := Pi.single ⟨1, by omega⟩ 1
  let f0 : Fin (2 * m) → K := Pi.single ⟨m, by omega⟩ 1
  obtain ⟨f₁, hf₁e, hf₁v⟩ := exists_symp_dual_orth (by omega) hv hvx0
  obtain ⟨t, _, hte, htf⟩ :=
    transvec_closure_trans_hyperbolic hf₁e (sympFormPair_single_zero_m (by omega))
  set v' := t.val.val *ᵥ v
  have hv'0 : v' ⟨0, by omega⟩ = 0 := by
    have h : sympFormPair v' f0 = v' ⟨0, by omega⟩ := by
      rw [sympFormPair_antisymm, sympFormPair_single_left, darbouxSympForm_mulVec_apply]
      have hm_not : ¬ m < m := Nat.lt_irrefl m
      have hsub : (⟨m - m, by omega⟩ : Fin (2 * m)) = ⟨0, by omega⟩ := Fin.ext (Nat.sub_self m)
      simp only [hm_not, ↓reduceDIte, hsub, neg_neg]
    rw [← h]
    dsimp only [f0]
    rw [← htf, sympFormPair_mulVec (sympMatGroup_isSymp t), hf₁v]
  have hv'm : v' ⟨m, by omega⟩ = 0 := by
    rw [← sympFormPair_single_zero (by omega) v', ← hte,
      sympFormPair_mulVec (sympMatGroup_isSymp t), hpair0]
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hfin2 : ∀ a : Fin 2, a = 0 ∨ a = 1 := fun a => by fin_cases a <;> simp
  have hv'_inl : ∀ a : Fin 2, v' (sympSplitEquiv m' (Sum.inl a)) = 0 := fun a => by
    rcases hfin2 a with rfl | rfl
    · simpa only [sympSplitEquiv_inl_zero] using hv'0
    · simpa only [sympSplitEquiv_inl_one] using hv'm
  let w_sub : Fin (2 * m') → K := v' ∘ sympEmbIdx m'
  let e1_sub : Fin (2 * m') → K := e1 ∘ sympEmbIdx m'
  have hw_ne : w_sub ≠ 0 := fun h0 => (smul_ne_zero_iff_ne t).mpr hv <| by
    ext k
    obtain ⟨a | i, rfl⟩ := (sympSplitEquiv m').surjective k
    · exact hv'_inl a
    · rw [sympSplitEquiv_inr]
      exact congrFun h0 i
  have he1s_ne : e1_sub ≠ 0 := fun h0 => by
    have h := congrFun h0 ⟨0, by omega⟩
    have h0m : (0 : ℕ) < m' := by omega
    simp [e1_sub, sympEmbIdx, h0m, e1] at h
  obtain ⟨h', hh'⟩ := sympMatGroup_transitive_nonzero m' K e1_sub w_sub he1s_ne hw_ne
  have hlift_e1 : (sympLift m' K h').val.val *ᵥ e1 = v' := by
    ext k
    obtain ⟨a | i, rfl⟩ := (sympSplitEquiv m').surjective k
    · rw [sympLift_val, sympLiftMat_mulVec]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, hv'_inl]
      rcases hfin2 a with rfl | rfl
      · rw [sympSplitEquiv_inl_zero]
        exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (show 0 ≠ 1 by omega)) 1
      · rw [sympSplitEquiv_inl_one]
        exact Pi.single_eq_of_ne (Fin.ne_of_val_ne (show m' + 1 ≠ 1 by omega)) 1
    · rw [sympLift_val, sympLiftMat_mulVec]
      simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      rw [sympSplitEquiv_inr]
      exact congrFun hh' i
  have hfix_l := (mem_range_sympLift_iff (sympLift m' K h')).mp ⟨h', rfl⟩
  refine ⟨QuotientGroup.mk (t⁻¹ * sympLift m' K h'),
    projSp_smul_mk_eq_of_mulVec (by omega) _ _ _ ?_,
    projSp_smul_mk_eq_of_mulVec (by omega) _ _ _ ?_⟩
  · change (t⁻¹.val.val * (sympLift m' K h').val.val) *ᵥ e0 = e0
    rw [← Matrix.mulVec_mulVec, hfix_l.left]
    conv_lhs => rw [← hte]
    rw [Matrix.mulVec_mulVec]
    change (t⁻¹.val * t.val).val *ᵥ e0 = e0
    rw [Subgroup.coe_inv, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
  · change (t⁻¹.val.val * (sympLift m' K h').val.val) *ᵥ e1 = v
    rw [← Matrix.mulVec_mulVec, hlift_e1, Matrix.mulVec_mulVec]
    change (t⁻¹.val * t.val).val *ᵥ v = v
    rw [Subgroup.coe_inv, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]

/-- Primitivity of `PSp_{2m}(K)` on `ℙ(K^{2m})` (`2 ≤ m`): any subgroup strictly containing the
stabilizer of `[e₀]` equals `⊤`. -/
private lemma projSp_stabilizer_isMaximal {m : ℕ} (hm : 2 ≤ m) (H : Subgroup (ProjSp m K)) :
    let _ := projSpMulAction m K (by omega)
    MulAction.stabilizer (ProjSp m K) (projBasisLine m K ⟨0, by omega⟩) < H → H = ⊤ := by
  intro _ hlt
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  let e1 : Fin (2 * m) → K := Pi.single ⟨1, by omega⟩ 1
  let f0 : Fin (2 * m) → K := Pi.single ⟨m, by omega⟩ 1
  let x₀ := projBasisLine m K ⟨0, by omega⟩
  let x₁ := projBasisLine m K ⟨1, by omega⟩
  let y₀ := projBasisLine m K ⟨m, by omega⟩
  have hmem_of_fix : ∀ {h₀ t : ProjSp m K} {y : ℙ K (Fin (2 * m) → K)},
      h₀ ∈ H → h₀ • x₀ = y → t • y = y → t ∈ H := by
    intro h₀ t y hh₀ hy hfix
    have hconjS : h₀⁻¹ * t * h₀ ∈ MulAction.stabilizer (ProjSp m K) x₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, hy, hfix, ← hy, inv_smul_smul]
    simpa [mul_assoc] using H.mul_mem (H.mul_mem hh₀ (hlt.le hconjS)) (H.inv_mem hh₀)
  have h_orbit : ∀ y : ℙ K (Fin (2 * m) → K), y ≠ x₀ →
      (∃ s ∈ MulAction.stabilizer (ProjSp m K) x₀, s • x₁ = y) ∨
        (∃ s ∈ MulAction.stabilizer (ProjSp m K) x₀, s • y₀ = y) := by
    intro y hy
    induction y using Projectivization.ind with
    | h v hv =>
      by_cases hBv : sympFormPair e0 v = 0
      · exact Or.inl (projSp_stabilizer_trans_orth hm hv hy hBv)
      · exact Or.inr (projSp_stabilizer_trans_nonOrth (by omega) hv hBv)
  -- Suborbit switching `O₁ → O₂` via the transvection `τ_{f₀, 1}` fixing `[e₁]`.
  have hit_O1_to_O2 : (∃ h₁ ∈ H, h₁ • x₀ = x₁) → ∃ h₂ ∈ H, h₂ • x₀ = y₀ := by
    rintro ⟨h₁, hh₁H, hh₁e1⟩
    let τf : ProjSp m K := QuotientGroup.mk (sympTransvec f0 1)
    have hτf_H : τf ∈ H := hmem_of_fix hh₁H hh₁e1 <|
      projSp_smul_mk_eq_of_mulVec (by omega) _ _ _ <| by
        rw [sympTransvec_val, sympTransvecMat_mulVec]
        have h1m : (1 : ℕ) < m := by omega
        have hB : sympFormPair e1 f0 = 0 := by
          simp only [e1, f0, sympFormPair_single_left, darbouxSympForm_mulVec_apply, h1m,
            ↓reduceDIte]
          exact Pi.single_eq_of_ne (M := fun _ => K) (Fin.ne_of_val_ne (show 1 + m ≠ m by omega)) 1
        rw [hB, mul_zero, zero_smul, add_zero]
    have hact : (sympTransvec f0 1).val.val *ᵥ e0 = e0 + f0 := by
      rw [sympTransvec_val, sympTransvecMat_mulVec, sympFormPair_single_zero_m (by omega),
        mul_one, one_smul]
    have he0f0_ne : e0 + f0 ≠ 0 := fun h0 => by
      have h := congrFun h0 ⟨0, by omega⟩
      have hne : (⟨0, by omega⟩ : Fin (2 * m)) ≠ ⟨m, by omega⟩ :=
        Fin.ne_of_val_ne (show 0 ≠ m by omega)
      simp [e0, f0, hne] at h
    have hB_hit : sympFormPair e0 (e0 + f0) ≠ 0 := by
      rw [sympFormPair_add_right, sympFormPair_self, zero_add,
        sympFormPair_single_zero_m (by omega)]
      exact one_ne_zero
    obtain ⟨s, hsS, hs_map⟩ := projSp_stabilizer_trans_nonOrth (by omega) he0f0_ne hB_hit
    refine ⟨s⁻¹ * τf, H.mul_mem (H.inv_mem (hlt.le hsS)) hτf_H, ?_⟩
    rw [mul_smul, projSp_smul_mk_eq_of_mulVec (by omega) _ _ he0f0_ne hact, ← hs_map,
      inv_smul_smul]
  -- Suborbit switching `O₂ → O₁` via a block-diagonal transvection fixing `[f₀]`.
  have hit_O2_to_O1 : (∃ h₂ ∈ H, h₂ • x₀ = y₀) → ∃ h₁ ∈ H, h₁ • x₀ = x₁ := by
    rintro ⟨h₂, hh₂H, hh₂f0⟩
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    have h10 : i1 ≠ i0 := Fin.ne_of_val_ne Nat.one_ne_zero
    let A := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.transvection h10 (1 : K))
    let bD : ProjSp m K := QuotientGroup.mk (sympBlockDiag A)
    have he0_eq : darbouxEquiv m (Sum.inl i0) = ⟨0, by omega⟩ := darbouxEquiv_inl i0
    have he1_eq : darbouxEquiv m (Sum.inl i1) = ⟨1, by omega⟩ := darbouxEquiv_inl i1
    have hf0_eq : darbouxEquiv m (Sum.inr i0) = ⟨m, by omega⟩ := darbouxEquiv_inr i0
    have hbD_f0 : (sympBlockDiag A).val.val *ᵥ f0 = f0 := by
      funext k
      obtain ⟨x, rfl⟩ := (darbouxEquiv m).surjective k
      simp only [f0, ← hf0_eq, Matrix.mulVec_single_one, Matrix.col_apply,
        sympBlockDiag, Matrix.submatrix_apply, Equiv.symm_apply_apply, Pi.single_apply,
        Equiv.apply_eq_iff_eq]
      cases x with
      | inl j => simp
      | inr j => simp [A, Matrix.SpecialLinearGroup.toGL, -Matrix.SpecialLinearGroup.coe_inv,
          Matrix.SpecialLinearGroup.transvection_inv, Matrix.SpecialLinearGroup.transvection_coe,
          Matrix.one_apply, h10, eq_comm]
    have hbD_H : bD ∈ H := hmem_of_fix hh₂H hh₂f0 <|
      projSp_smul_mk_eq_of_mulVec (by omega) _ _ _ hbD_f0
    have hbD_e0 : (sympBlockDiag A).val.val *ᵥ e0 = e0 + e1 := by
      funext k
      obtain ⟨x, rfl⟩ := (darbouxEquiv m).surjective k
      simp only [e0, e1, ← he0_eq, ← he1_eq, Matrix.mulVec_single_one,
        Matrix.col_apply, sympBlockDiag, Matrix.submatrix_apply, Equiv.symm_apply_apply,
        Pi.add_apply, Pi.single_apply, Equiv.apply_eq_iff_eq]
      cases x with
      | inl j => simp [A, Matrix.SpecialLinearGroup.transvection_coe, Matrix.one_apply,
          Matrix.single_apply, eq_comm]
      | inr j => simp
    have he01_ne : e0 + e1 ≠ 0 := fun h0 => by
      have h := congrFun h0 ⟨0, by omega⟩
      simp [e0, e1, Fin.ext_iff] at h
    have he01_x0 : Projectivization.mk K (e0 + e1) he01_ne ≠ x₀ := fun h => by
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K (e0 + e1) e0 he01_ne _).mp h
      have h1 := congrFun hc ⟨1, by omega⟩
      simp [e0, e1, Fin.ext_iff] at h1
    have hBe01 : sympFormPair e0 (e0 + e1) = 0 := by
      rw [sympFormPair_single_zero (by omega)]
      simp only [e0, e1, Pi.add_apply]
      rw [Pi.single_eq_of_ne (M := fun _ => K) (Fin.ne_of_val_ne (show m ≠ 0 by omega)),
        Pi.single_eq_of_ne (M := fun _ => K) (Fin.ne_of_val_ne (show m ≠ 1 by omega)), add_zero]
    obtain ⟨s, hsS, hs_map⟩ := projSp_stabilizer_trans_orth hm he01_ne he01_x0 hBe01
    refine ⟨s⁻¹ * bD, H.mul_mem (H.inv_mem (hlt.le hsS)) hbD_H, ?_⟩
    rw [mul_smul, projSp_smul_mk_eq_of_mulVec (by omega) _ _ he01_ne hbD_e0, ← hs_map,
      inv_smul_smul]
  -- Combine both suborbits: `H` acts transitively on `ℙ(K^{2m})`, hence `H = ⊤`.
  obtain ⟨h, hhH, hhS⟩ : ∃ h ∈ H, h • x₀ ≠ x₀ := by
    by_contra hall
    push Not at hall
    exact hlt.ne (le_antisymm hlt.le hall)
  have hboth : (∃ h₁ ∈ H, h₁ • x₀ = x₁) ∧ (∃ h₂ ∈ H, h₂ • x₀ = y₀) := by
    rcases h_orbit (h • x₀) hhS with ⟨s, hsS, hs_map⟩ | ⟨s, hsS, hs_map⟩
    · have h1 : ∃ h₁ ∈ H, h₁ • x₀ = x₁ :=
        ⟨s⁻¹ * h, H.mul_mem (H.inv_mem (hlt.le hsS)) hhH, by rw [mul_smul, ← hs_map, inv_smul_smul]⟩
      exact ⟨h1, hit_O1_to_O2 h1⟩
    · have h2 : ∃ h₂ ∈ H, h₂ • x₀ = y₀ :=
        ⟨s⁻¹ * h, H.mul_mem (H.inv_mem (hlt.le hsS)) hhH, by rw [mul_smul, ← hs_map, inv_smul_smul]⟩
      exact ⟨hit_O2_to_O1 h2, h2⟩
  rw [eq_top_iff]
  intro q _
  by_cases hqx : q • x₀ = x₀
  · exact hlt.le hqx
  · have hexH : ∃ h' ∈ H, h' • x₀ = q • x₀ := by
      rcases h_orbit (q • x₀) hqx with ⟨s, hsS, hs_map⟩ | ⟨s, hsS, hs_map⟩
      · obtain ⟨h₁, hh₁H, hh₁⟩ := hboth.left
        exact ⟨s * h₁, H.mul_mem (hlt.le hsS) hh₁H, by rw [mul_smul, hh₁, hs_map]⟩
      · obtain ⟨h₂, hh₂H, hh₂⟩ := hboth.right
        exact ⟨s * h₂, H.mul_mem (hlt.le hsS) hh₂H, by rw [mul_smul, hh₂, hs_map]⟩
    obtain ⟨h', hh'H, hh'q⟩ := hexH
    have hrest : h'⁻¹ * q ∈ MulAction.stabilizer (ProjSp m K) x₀ := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hh'q, inv_smul_smul]
    simpa using H.mul_mem hh'H (hlt.le hrest)

/-- The projective transvection root subgroup `A = {[τ_{e₀, c}] | c ∈ K}` is abelian, normalized by
the stabilizer of `[e₀]`, and its conjugates generate `PSp_{2m}(K)`. -/
private lemma projSp_exists_iwasawa_transvec_subgroup {m : ℕ} (hm : 1 ≤ m) :
    let _ := projSpMulAction m K hm
    ∃ A : Subgroup (ProjSp m K),
      (∀ s ∈ MulAction.stabilizer (ProjSp m K) (projBasisLine m K ⟨0, by omega⟩),
        ∀ a ∈ A, s * a * s⁻¹ ∈ A) ∧
      (∀ a ∈ A, ∀ b ∈ A, a * b = b * a) ∧
      Subgroup.closure {y : ProjSp m K | ∃ g : ProjSp m K, ∃ a ∈ A, y = g * a * g⁻¹} = ⊤ := by
  let _ := projSpMulAction m K hm
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  let π := QuotientGroup.mk' (Subgroup.center (SympMatGroup m K))
  let A_Sp : Subgroup (SympMatGroup m K) :=
    { carrier := {t | ∃ c : K, t = sympTransvec e0 c}
      one_mem' := ⟨0, (sympTransvec_zero_coeff e0).symm⟩
      mul_mem' := by
        rintro _ _ ⟨c, rfl⟩ ⟨d, rfl⟩
        exact ⟨c + d, (sympTransvec_add e0 c d).symm⟩
      inv_mem' := by
        rintro _ ⟨c, rfl⟩
        exact ⟨-c, inv_eq_iff_mul_eq_one.mpr <| by
          rw [← sympTransvec_add, add_neg_cancel, sympTransvec_zero_coeff]⟩ }
  refine ⟨A_Sp.map π, ?_, ?_, ?_⟩
  · rintro s hs _ ⟨_, ⟨c, rfl⟩, rfl⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective s
    rw [MulAction.mem_stabilizer_iff, projSp_smul_mk, Projectivization.mk_eq_mk_iff'] at hs
    obtain ⟨r, hgr⟩ := hs
    refine ⟨sympTransvec e0 (c * r * r), ⟨c * r * r, rfl⟩, ?_⟩
    change π (sympTransvec e0 (c * r * r)) = π g * π (sympTransvec e0 c) * (π g)⁻¹
    rw [← sympTransvec_smul, ← hgr.symm, ← map_inv π, ← map_mul π, ← map_mul π,
      sympTransvec_conj g e0 c]
  · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ _ ⟨_, ⟨d, rfl⟩, rfl⟩
    rw [← map_mul, ← map_mul, ← sympTransvec_add, ← sympTransvec_add, add_comm]
  · set C := Subgroup.closure {y : ProjSp m K |
      ∃ p : ProjSp m K, ∃ a ∈ A_Sp.map π, y = p * a * p⁻¹}
    have hcomap : C.comap π = ⊤ := by
      rw [eq_top_iff, ← sympMatGroup_eq_closure_transvec m K, Subgroup.closure_le]
      rintro _ ⟨u, c, rfl⟩
      by_cases hu : u = 0
      · subst hu
        simp
      · obtain ⟨h, hh⟩ := sympMatGroup_transitive_nonzero m K e0 u
          (Pi.single_ne_zero_iff.mpr one_ne_zero) hu
        apply Subgroup.subset_closure
        refine ⟨π h, π (sympTransvec e0 c), ⟨sympTransvec e0 c, ⟨c, rfl⟩, rfl⟩, ?_⟩
        rw [← map_inv π, ← map_mul π, ← map_mul π, sympTransvec_conj, hh]
    rw [eq_top_iff]
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact (Subgroup.mem_comap (f := π)).mp (hcomap.symm ▸ trivial)

/-- Jordan–Dickson–Dieudonné all-field simplicity dichotomy for `PSp_{2m}(K)` (`2 ≤ m`):
`PSp_{2m}(K)` is simple if and only if `(m, |K|) ≠ (2, 2)`. -/
theorem projSp_isSimpleGroup_iff (m : ℕ) (K : Type u) [Field K] (hm : 2 ≤ m) :
    IsSimpleGroup (ProjSp m K) ↔ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) := by
  refine ⟨fun hS => ?_, fun hcond => ?_⟩
  · by_contra hneg
    exact (projSp_exceptional_two_elems hneg).left hS
  let _ := projSpMulAction m K (by omega)
  let e0 : Fin (2 * m) → K := Pi.single ⟨0, by omega⟩ 1
  let f0 : Fin (2 * m) → K := Pi.single ⟨m, by omega⟩ 1
  let x₀ := projBasisLine m K ⟨0, by omega⟩
  have hfaith : ∀ q : ProjSp m K, (∀ x : ℙ K (Fin (2 * m) → K), q • x = x) → q = 1 := by
    intro q hq
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    rw [QuotientGroup.eq_one_iff, mem_center_sympMatGroup_iff (by omega)]
    refine symp_eq_one_or_neg_one_of_scale (by omega) g fun v hv => ?_
    obtain ⟨c, hc⟩ :=
      (Projectivization.mk_eq_mk_iff' _ _ _ _ _).mp (hq (Projectivization.mk K v hv))
    exact ⟨c, hc.symm⟩
  have htrans : ∀ x : ℙ K (Fin (2 * m) → K), ∃ q : ProjSp m K, q • x₀ = x := fun x => by
    induction x using Projectivization.ind with
    | h v hv =>
      obtain ⟨g, hg⟩ := sympMatGroup_transitive_nonzero m K e0 v
        (Pi.single_ne_zero_iff.mpr one_ne_zero) hv
      exact ⟨QuotientGroup.mk g, projSp_smul_mk_eq_of_mulVec (by omega) g _ hv hg⟩
  have hstab_ne_top : MulAction.stabilizer (ProjSp m K) x₀ ≠ ⊤ := fun htop => by
    obtain ⟨q, hq⟩ := htrans (projBasisLine m K ⟨m, by omega⟩)
    have hfix : q • x₀ = x₀ := MulAction.mem_stabilizer_iff.mp (htop.symm ▸ trivial)
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' K f0 e0 _ _).mp (hq.symm.trans hfix)
    have hm0 := congrFun hc ⟨m, by omega⟩
    have hne : (⟨m, by omega⟩ : Fin (2 * m)) ≠ ⟨0, by omega⟩ :=
      Fin.ne_of_val_ne (show m ≠ 0 by omega)
    simp [f0, e0, hne] at hm0
  have hperf_PSp :
      (⁅(⊤ : Subgroup (ProjSp m K)), (⊤ : Subgroup (ProjSp m K))⁆ :
        Subgroup (ProjSp m K)) = ⊤ := by
    have hmap : ((⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
        Subgroup (SympMatGroup m K))).map
        (QuotientGroup.mk' (Subgroup.center (SympMatGroup m K))) =
        (⁅(⊤ : Subgroup (ProjSp m K)), (⊤ : Subgroup (ProjSp m K))⁆ : Subgroup (ProjSp m K)) := by
      rw [Subgroup.map_commutator, Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective]
    rw [sympMatGroup_perfect_of_cond hm hcond,
      Subgroup.map_top_of_surjective _ QuotientGroup.mk_surjective] at hmap
    exact hmap.symm
  obtain ⟨A, hAnorm, hAab, hAgen⟩ :=
    projSp_exists_iwasawa_transvec_subgroup (K := K) (by omega : 1 ≤ m)
  exact iwasawa_primitive_simplicity hfaith x₀ htrans hstab_ne_top
    (fun H hlt => projSp_stabilizer_isMaximal hm H hlt) hperf_PSp A hAnorm hAab hAgen

/-- Complete all-field perfectness dichotomy for `Sp_{2m}(K)` (`2 ≤ m`):
`Sp_{2m}(K)` is perfect if and only if `(m, |K|) ≠ (2, 2)`. -/
theorem sympMatGroup_commutator_eq_top_iff (m : ℕ) (K : Type u) [Field K] (hm : 2 ≤ m) :
    (⁅(⊤ : Subgroup (SympMatGroup m K)), (⊤ : Subgroup (SympMatGroup m K))⁆ :
      Subgroup (SympMatGroup m K)) = ⊤ ↔ (m = 2 → ∃ a : K, a ≠ 0 ∧ a ≠ 1) :=
  ⟨fun hP => by
     by_contra hneg
     exact (projSp_exceptional_two_elems hneg).right hP,
   sympMatGroup_perfect_of_cond hm⟩

end SimplicityDichotomy

section FiniteOrders

/-- Finite-field order relation between `PSp_{2m}(F)` and `Sp_{2m}(F)` (`1 ≤ m`). -/
theorem projSp_finite_card (m : ℕ) (F : Type u) [Field F] [Fintype F]
    [DecidableEq F] (hm : 1 ≤ m) :
    Nat.card (ProjSp m F) * Nat.gcd 2 (Fintype.card F - 1) = Fintype.card (SympMatGroup m F) := by
  have hcard_Z :
      Nat.card (Subgroup.center (SympMatGroup m F)) = Nat.gcd 2 (Fintype.card F - 1) := by
    let eZ : Subgroup.center (SympMatGroup m F) ≃ rootsOfUnity 2 F :=
      { toFun := fun g =>
          rootsOfUnity.mkOfPowEq (g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) (by
            rcases (mem_center_sympMatGroup_iff hm g.val).mp g.property with h | h <;> simp [h])
        invFun := fun c =>
          have hsq : (c.val.val : F) ^ 2 = 1 := by
            simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
              congrArg Units.val ((mem_rootsOfUnity 2 c.val).mp c.property)
          have hsymp : IsSympMatrix (c.val.val • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) F)) := by
            rw [IsSympMatrix, Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul,
              Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, ← sq, hsq, one_smul]
          ⟨⟨sympMatrixToUnit _ hsymp, (mem_sympMatGroup_iff _).mpr <| by
              rw [sympMatrixToUnit_val]
              exact hsymp⟩,
            (mem_center_sympMatGroup_iff hm _).mpr (by
              rw [sympMatrixToUnit_val]
              rcases sq_eq_one_iff.mp hsq with h1 | h2
              · exact Or.inl (by rw [h1, one_smul])
              · exact Or.inr (by rw [h2, neg_one_smul]))⟩
        left_inv := fun g => by
          refine Subtype.ext (Subtype.ext (Units.ext ?_))
          rw [sympMatrixToUnit_val]
          rcases (mem_center_sympMatGroup_iff hm g.val).mp g.property with h | h <;> (
            change (g.val.val.val ⟨0, by omega⟩ ⟨0, by omega⟩) • 1 = g.val.val.val
            simp [h])
        right_inv := fun c => Subtype.ext (Units.ext (by simp [sympMatrixToUnit_val])) }
    rw [Nat.card_congr eZ, nat_card_rootsOfUnity_eq_gcd 2]
  rw [← hcard_Z, ← Nat.card_eq_fintype_card]
  have hidx := Subgroup.index_mul_card (Subgroup.center (SympMatGroup m F))
  rw [Subgroup.index_eq_card] at hidx
  exact hidx

/-- `PSp_6(𝔽_2) ≃* Sp_6(𝔽_2)` is simple. -/
theorem projSp_three_zmod2_isSimpleGroup : IsSimpleGroup (ProjSp 3 (ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (projSp_isSimpleGroup_iff 3 (ZMod 2) (by omega)).mpr (fun h => by omega)

/-- `PSp_6(𝔽_2) ≃* Sp_6(𝔽_2)` has order `1,451,520`. -/
theorem projSp_three_zmod2_card : Nat.card (ProjSp 3 (ZMod 2)) = 1451520 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hmul := projSp_finite_card 3 (ZMod 2) (by omega)
  rw [sympMatGroup_card 3 (ZMod 2), ZMod.card, Nat.add_sub_cancel_right 1 1,
    Nat.gcd_one_right, mul_one] at hmul
  have hval : 2 ^ (3 ^ 2) * ∏ j : Fin 3, (2 ^ (2 * (j.val + 1)) - 1) = 1451520 := by decide
  exact hmul.trans hval

end FiniteOrders

end Cslib.GroupTheory.SymplecticPSLAndBruhat
