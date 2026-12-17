/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.MvPolynomial
public import Mathlib.LinearAlgebra.Matrix.Permanent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

/-!
# Matrix Immanants, Irreducibility, Projections, and Generalized Laplace Expansion

This module develops general algebraic properties of matrix immanants over commutative rings and
fields, unifying the determinant and the permanent for arbitrary functions
`χ : Equiv.Perm (Fin n) → R`, together with generalized Laplace expansion of determinants along
arbitrary row partitions.

## Main definitions

* `Cslib.Matrix.immanant`: the immanant `∑ σ, χ σ * ∏ i, M i (σ i)`.
* `Cslib.Matrix.immanantMinor`: the `(i₀, j₀)`-th immanant minor
  `∑ σ with σ i₀ = j₀, χ σ * ∏ k ≠ i₀, M k (σ k)`.
* `Cslib.Matrix.principalMinor`: the principal minor obtained by deleting rows and columns
  in a finite index set `B`.
* `Cslib.Matrix.laplaceBasePerm`: canonical permutation sending the first `s` indices in
  order to an `s`-element subset `U` and the remaining `t` indices to `Uᶜ`.

## Main results

* `Cslib.Matrix.immanant_sign_eq_det` and `Cslib.Matrix.immanant_one_eq_permanent`:
  specialization to the determinant and the permanent.
* `Cslib.Matrix.immanant_eq_sum_row`, `Cslib.Matrix.immanant_submatrix_perm`, and
  `Cslib.Matrix.immanant_upperTriangular`: row expansion, row/column permutation reindexing,
  and upper-triangular evaluation.
* `Cslib.Matrix.immanant_ne_zero_of_corrupted_lt`: over an integral domain, replacing
  strictly fewer than `n` entries of the symbolic `n × n` matrix by arbitrary polynomials cannot
  annihilate any nowhere-zero immanant.
* `Cslib.Matrix.immanantMinor_eq_immanant_submatrix` and
  `Cslib.Matrix.immanantMinor_sign_eq_principalMinor`: submatrix reduction of immanant
  minors and equality with principal minors for the sign character.
* `Cslib.Matrix.irreducible_immanant`: for every `n ≥ 1`, every field `F`, and every
  nowhere-zero `χ : Equiv.Perm (Fin n) → F`, the symbolic immanant is irreducible in
  `MvPolynomial (Fin n × Fin n) F`.
* `Cslib.Matrix.det_eq_sum_submatrix_mul_compl`: generalized Laplace expansion of an
  `(s + t) × (s + t)` determinant over all `s`-element column subsets.
-/

public section

namespace Cslib.Matrix

open Finset MvPolynomial Function

/-- The immanant of an `n × n` matrix `M` with respect to `χ : Equiv.Perm (Fin n) → R`. -/
@[expose] def immanant {R : Type*} [CommRing R] {n : ℕ}
    (χ : Equiv.Perm (Fin n) → R) (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ σ : Equiv.Perm (Fin n), χ σ * ∏ i : Fin n, M i (σ i)

/-- The immanant with the sign character equals the determinant. -/
theorem immanant_sign_eq_det {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    immanant (fun σ ↦ (Equiv.Perm.sign σ : R)) M = M.det := by
  rw [immanant, Matrix.det_apply]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
  simp only [Equiv.inv_apply, Equiv.Perm.sign_inv, Units.smul_def, zsmul_eq_mul]
  congr 1
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp

/-- The immanant with the constant `1` character equals the permanent. -/
theorem immanant_one_eq_permanent {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) :
    immanant (fun _ ↦ (1 : R)) M = M.permanent := by
  rw [immanant, Matrix.permanent]
  refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin n))) _ _ fun σ ↦ ?_
  rw [one_mul]
  refine Fintype.prod_equiv σ _ _ fun i ↦ ?_
  simp

/-- Ring homomorphisms commute with `immanant`. -/
theorem map_immanant {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}
    (φ : R →+* S) (χ : Equiv.Perm (Fin n) → R) (M : Matrix (Fin n) (Fin n) R) :
    φ (immanant χ M) = immanant (φ ∘ χ) (M.map φ) := by
  simp [immanant, map_sum, map_mul, map_prod]

/-- The `(i₀, j₀)`-th minor of `immanant χ M`. -/
@[expose] def immanantMinor {R : Type*} [CommRing R] {n : ℕ}
    (χ : Equiv.Perm (Fin n) → R) (M : Matrix (Fin n) (Fin n) R) (i₀ j₀ : Fin n) : R :=
  ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin n) ↦ σ i₀ = j₀),
    χ σ * ∏ k ∈ Finset.univ.erase i₀, M k (σ k)

/-- The principal minor of `M` obtained by deleting the pivot rows and columns in `B`. -/
@[expose] noncomputable def principalMinor {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) R) (B : Finset (Fin n)) : R :=
  (M.submatrix (Subtype.val : {i : Fin n // i ∉ B} → Fin n)
    (Subtype.val : {i : Fin n // i ∉ B} → Fin n)).det

/-- Row expansion of `immanant χ M` along any fixed row `i₀`. -/
theorem immanant_eq_sum_row {R : Type*} [CommRing R] {n : ℕ}
    (χ : Equiv.Perm (Fin n) → R) (M : Matrix (Fin n) (Fin n) R) (i₀ : Fin n) :
    immanant χ M = ∑ j : Fin n, M i₀ j * immanantMinor χ M i₀ j := by
  classical
  rw [immanant]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
    (g := fun σ : Equiv.Perm (Fin n) ↦ σ i₀) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [immanantMinor, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  have hσj : σ i₀ = j := (Finset.mem_filter.mp hσ).2
  rw [← Finset.mul_prod_erase Finset.univ (fun k ↦ M k (σ k)) (Finset.mem_univ i₀), hσj]
  ring

/-- Permuting rows by `σr` and columns by `σc` reindexes the immanant character by
`τ ↦ χ (σc⁻¹ * τ * σr)`. -/
theorem immanant_submatrix_perm {R : Type*} [CommRing R] {n : ℕ}
    (χ : Equiv.Perm (Fin n) → R) (M : Matrix (Fin n) (Fin n) R)
    (σr σc : Equiv.Perm (Fin n)) :
    immanant χ (M.submatrix σr σc) = immanant (fun τ ↦ χ (σc⁻¹ * τ * σr)) M := by
  rw [immanant, immanant]
  let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := {
    toFun := fun ρ ↦ σc * ρ * σr⁻¹
    invFun := fun τ ↦ σc⁻¹ * τ * σr
    left_inv := fun ρ ↦ by group
    right_inv := fun τ ↦ by group
  }
  refine Fintype.sum_equiv e _ _ fun ρ ↦ ?_
  have he_symm : σc⁻¹ * e ρ * σr = ρ := by
    simp only [e, Equiv.coe_fn_mk]; group
  rw [he_symm]
  congr 1
  refine Fintype.prod_equiv σr _ _ fun i ↦ ?_
  simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_mk, Equiv.Perm.mul_apply,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply]

/-- The immanant of an upper-triangular matrix equals `χ 1 * ∏ i, M i i`. -/
theorem immanant_upperTriangular {R : Type*} [CommRing R] {n : ℕ}
    (χ : Equiv.Perm (Fin n) → R) (M : Matrix (Fin n) (Fin n) R)
    (hupper : ∀ i j : Fin n, j < i → M i j = 0) :
    immanant χ M = χ 1 * ∏ i : Fin n, M i i := by
  rw [immanant, Finset.sum_eq_single (1 : Equiv.Perm (Fin n))]
  · simp
  · intro σ _ hσ1
    have ⟨i, hi⟩ : ∃ i : Fin n, σ i < i := by
      by_contra h
      push Not at h
      have hsum : ∑ i : Fin n, (i : ℕ) = ∑ i : Fin n, (σ i : ℕ) :=
        (Equiv.sum_comp σ (fun i : Fin n ↦ (i : ℕ))).symm
      have heq := (Finset.sum_eq_sum_iff_of_le (fun i _ ↦ Fin.le_iff_val_le_val.mp (h i))).mp hsum
      exact hσ1 (Equiv.ext fun i ↦ Fin.ext (heq i (Finset.mem_univ i)).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hupper i (σ i) hi), mul_zero]
  · intro h1; exact absurd (Finset.mem_univ 1) h1

/-- Lift `τ : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` fixing `0`. -/
private def liftPermZero {n : ℕ} (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

private theorem liftPermZero_symm_zero {n : ℕ} (τ : Equiv.Perm (Fin n)) :
    (liftPermZero τ).symm 0 = 0 := by
  rw [Equiv.symm_apply_eq]; exact Equiv.Perm.decomposeFin_symm_apply_zero 0 τ

private theorem liftPermZero_symm_succ {n : ℕ} (τ : Equiv.Perm (Fin n)) (k : Fin n) :
    (liftPermZero τ).symm k.succ = (τ.symm k).succ := by
  rw [Equiv.symm_apply_eq]; simp [liftPermZero]

/-- Any strictly fewer than `n` marked positions in an `n × n` grid can be moved strictly above
the main diagonal by permuting rows and columns. -/
theorem exists_perm_corrupted_above_diag :
    ∀ {n : ℕ} (S : Finset (Fin n × Fin n)), S.card < n →
      ∃ σr σc : Equiv.Perm (Fin n), ∀ p ∈ S, (σr.symm p.1 : ℕ) < (σc.symm p.2 : ℕ) := by
  intro n
  induction n with
  | zero =>
    intro S hS; omega
  | succ n ih =>
    intro S hS
    classical
    rcases S.eq_empty_or_nonempty with rfl | ⟨⟨i₀, j₁⟩, hp₀⟩
    · exact ⟨1, 1, fun _ hp ↦ (Finset.notMem_empty _ hp).elim⟩
    · have hex_col : ∃ j₀ : Fin (n + 1), ∀ i : Fin (n + 1), (i, j₀) ∉ S := by
        have hlt : (S.image Prod.snd).card < (Finset.univ : Finset (Fin (n + 1))).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          exact Finset.card_image_le.trans_lt hS
        obtain ⟨j₀, -, hj₀⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨j₀, fun i hi ↦ hj₀ (Finset.mem_image.mpr ⟨(i, j₀), hi, rfl⟩)⟩
      obtain ⟨j₀, hj₀_free⟩ := hex_col
      let sr : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 i₀
      let sc : Equiv.Perm (Fin (n + 1)) := Equiv.swap 0 j₀
      let S' : Finset (Fin n × Fin n) :=
        Finset.univ.filter fun q ↦ (sr q.1.succ, sc q.2.succ) ∈ S
      have hS'_card : S'.card < n := by
        have hcard_le : S'.card ≤ (S.erase (i₀, j₁)).card := by
          refine Finset.card_le_card_of_injOn (fun q ↦ (sr q.1.succ, sc q.2.succ)) ?_ ?_
          · intro q hq
            refine Finset.mem_erase.mpr ⟨fun heq ↦ ?_, (Finset.mem_filter.mp hq).2⟩
            exact Fin.succ_ne_zero q.1
              (sr.injective ((Prod.ext_iff.mp heq).1.trans (Equiv.swap_apply_left 0 i₀).symm))
          · intro q₁ _ q₂ _ heq
            rcases Prod.ext_iff.mp heq with ⟨h1, h2⟩
            exact Prod.ext (Fin.succ_injective _ (sr.injective h1))
              (Fin.succ_injective _ (sc.injective h2))
        have herase := Finset.card_erase_of_mem hp₀
        have hSpos := Finset.card_pos.mpr ⟨(i₀, j₁), hp₀⟩
        omega
      obtain ⟨τr, τc, hτ⟩ := ih S' hS'_card
      have hlift_pred : ∀ (k₀ x : Fin (n + 1)) (τ : Equiv.Perm (Fin n)), x ≠ k₀ →
          ∃ a : Fin n, a.succ = (Equiv.swap 0 k₀).symm x ∧
            ((Equiv.swap 0 k₀ * liftPermZero τ).symm x : ℕ) = (τ.symm a : ℕ) + 1 := by
        intro k₀ x τ hxk
        have hne0 : (Equiv.swap 0 k₀).symm x ≠ 0 := fun h0 ↦
          hxk (by simpa using (Equiv.symm_apply_eq (Equiv.swap 0 k₀)).mp h0)
        obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero hne0
        refine ⟨a, ha, ?_⟩
        change ((liftPermZero τ).symm ((Equiv.swap 0 k₀).symm x) : ℕ) = (τ.symm a : ℕ) + 1
        rw [← ha, liftPermZero_symm_succ, Fin.val_succ]
      refine ⟨sr * liftPermZero τr, sc * liftPermZero τc, fun p hp ↦ ?_⟩
      obtain ⟨b, hb, hcol_val⟩ := hlift_pred j₀ p.2 τc (fun h ↦ hj₀_free p.1 (h ▸ hp))
      by_cases hp1 : p.1 = i₀
      · have hrow_val : ((sr * liftPermZero τr).symm p.1 : ℕ) = 0 := by
          change ((liftPermZero τr).symm (sr.symm p.1) : ℕ) = 0
          simp [sr, hp1, liftPermZero_symm_zero]
        rw [hrow_val, hcol_val]
        omega
      · obtain ⟨a, ha, hrow_val⟩ := hlift_pred i₀ p.1 τr hp1
        have hab : (a, b) ∈ S' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ha, hb, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hp⟩
        have hlt : (τr.symm a : ℕ) < (τc.symm b : ℕ) := hτ (a, b) hab
        rw [hrow_val, hcol_val]
        omega

/-- Over an integral domain `F`, for any nowhere-zero `χ : Equiv.Perm (Fin n) → F`, if an
`n × n` polynomial matrix agrees with distinct indeterminates outside strictly fewer than `n`
entries, then its immanant is nonzero. -/
theorem immanant_ne_zero_of_corrupted_lt {F σ : Type*} [CommRing F] [IsDomain F] {n : ℕ}
    (χ : Equiv.Perm (Fin n) → F) (hχ : ∀ τ, χ τ ≠ 0)
    (emb : Fin n × Fin n ↪ σ)
    (corrupted : Finset (Fin n × Fin n)) (hcard : corrupted.card < n)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial σ F))
    (hfree : ∀ i j, (i, j) ∉ corrupted → M i j = X (emb (i, j))) :
    immanant (C ∘ χ) M ≠ 0 := by
  classical
  obtain ⟨σr, σc, habove⟩ := exists_perm_corrupted_above_diag corrupted hcard
  let N := M.submatrix σr σc
  have hN_free : ∀ i j : Fin n, j ≤ i → N i j = X (emb (σr i, σc j)) := fun i j hji ↦
    hfree (σr i) (σc j) fun hmem ↦ by
      have hlt := habove (σr i, σc j) hmem
      simp only [Equiv.symm_apply_apply] at hlt
      exact not_lt_of_ge hji hlt
  let φ : MvPolynomial σ F →ₐ[F] MvPolynomial σ F :=
    aeval fun v ↦ if ∃ a b : Fin n, b < a ∧ emb (σr a, σc b) = v then 0 else X v
  have hbelow_iff (i j : Fin n) :
      (∃ a b : Fin n, b < a ∧ emb (σr a, σc b) = emb (σr i, σc j)) ↔ j < i :=
    ⟨fun ⟨a, b, hba, heq⟩ ↦ by
      rcases Prod.ext_iff.mp (emb.injective heq) with ⟨h1, h2⟩
      rw [← σr.injective h1, ← σc.injective h2]; exact hba,
     fun hji ↦ ⟨i, j, hji, rfl⟩⟩
  let χ' : Equiv.Perm (Fin n) → F := fun τ ↦ χ (σc * τ * σr⁻¹)
  have hM_eq_N : immanant (C ∘ χ) M = immanant (C ∘ χ') N := by
    rw [immanant_submatrix_perm]
    congr 1; ext τ; simp only [comp_apply, χ']; congr 1; group
  intro h0
  have hφ0 : immanant (C ∘ χ') (N.map φ.toRingHom) = 0 := by
    have hcomp : (φ.toRingHom ∘ (C ∘ χ')) = (C ∘ χ') := by ext τ; simp [φ]
    have h := congrArg φ.toRingHom (hM_eq_N.symm.trans h0)
    rwa [map_immanant, hcomp, map_zero] at h
  have hupper : ∀ i j : Fin n, j < i → (N.map φ.toRingHom) i j = 0 := fun i j hji ↦ by
    simp only [Matrix.map_apply, hN_free i j hji.le, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      φ, aeval_X, (hbelow_iff i j).mpr hji, ↓reduceIte]
  have hdiag : ∀ i : Fin n, (N.map φ.toRingHom) i i = X (emb (σr i, σc i)) := fun i ↦ by
    simp only [Matrix.map_apply, hN_free i i le_rfl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      φ, aeval_X, mt (hbelow_iff i i).mp (lt_irrefl i), ↓reduceIte]
  rw [immanant_upperTriangular _ _ hupper] at hφ0
  simp_rw [hdiag] at hφ0
  exact mul_ne_zero (by rw [ne_eq, comp_apply, C_eq_zero]; exact hχ _)
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_ne_zero _) hφ0

/-- The symbolic immanant of `Matrix.mvPolynomialX (Fin n) (Fin n) F` is nonzero over any
integral domain for every nowhere-zero character `χ`. -/
theorem immanant_genericMatrix_ne_zero {F : Type*} [CommRing F] [IsDomain F] {n : ℕ}
    (χ : Equiv.Perm (Fin n) → F) (hχ : ∀ τ, χ τ ≠ 0) :
    immanant (C ∘ χ) (Matrix.mvPolynomialX (Fin n) (Fin n) F) ≠ 0 := by
  cases n with
  | zero =>
    rw [immanant_upperTriangular _ _ (fun i ↦ Fin.elim0 i)]
    simp [hχ]
  | succ m =>
    exact immanant_ne_zero_of_corrupted_lt χ hχ (Function.Embedding.refl _) ∅
      (by simp) (Matrix.mvPolynomialX (Fin (m + 1)) (Fin (m + 1)) F)
      (fun _ _ _ ↦ rfl)

/-- Lift `τ : Equiv.Perm (Fin n)` to `Equiv.Perm (Fin (n + 1))` sending `i₀ ↦ j₀`. -/
def liftPermAt {n : ℕ} (i₀ j₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    Equiv.Perm (Fin (n + 1)) :=
  Equiv.swap 0 j₀ * liftPermZero τ * Equiv.swap 0 i₀

private theorem liftPermAt_eq_decomposeFin {n : ℕ} (i₀ j₀ : Fin (n + 1)) (τ : Equiv.Perm (Fin n)) :
    liftPermAt i₀ j₀ τ = Equiv.Perm.decomposeFin.symm (j₀, τ) * Equiv.swap 0 i₀ := by
  ext x
  obtain ⟨y, rfl⟩ := (Equiv.swap 0 i₀).surjective x
  cases y using Fin.cases <;> simp [liftPermAt, liftPermZero]

/-- Every `(i₀, j₀)`-th immanant minor of an `(n + 1) × (n + 1)` matrix equals the `n × n`
immanant of the complementary submatrix with character `τ ↦ χ (liftPermAt i₀ j₀ τ)`. -/
theorem immanantMinor_eq_immanant_submatrix {R : Type*} [CommRing R] {n : ℕ}
    (χ : Equiv.Perm (Fin (n + 1)) → R) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i₀ j₀ : Fin (n + 1)) :
    immanantMinor χ M i₀ j₀ =
      immanant (fun τ ↦ χ (liftPermAt i₀ j₀ τ))
        (M.submatrix (fun k : Fin n ↦ Equiv.swap 0 i₀ k.succ)
          (fun k : Fin n ↦ Equiv.swap 0 j₀ k.succ)) := by
  classical
  rw [immanantMinor, immanant]
  symm
  refine Finset.sum_nbij (liftPermAt i₀ j₀) ?_ ?_ ?_ ?_
  · intro τ _
    simp [liftPermAt_eq_decomposeFin]
  · intro τ₁ _ τ₂ _ h
    rw [liftPermAt_eq_decomposeFin, liftPermAt_eq_decomposeFin] at h
    exact (Prod.mk.inj (Equiv.Perm.decomposeFin.symm.injective (mul_right_cancel h))).2
  · intro σ hσ
    have hσj : σ i₀ = j₀ := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    rcases hp : Equiv.Perm.decomposeFin (σ * Equiv.swap 0 i₀) with ⟨j, τ⟩
    have hsymm : Equiv.Perm.decomposeFin.symm (j, τ) = σ * Equiv.swap 0 i₀ := by
      rw [← hp, Equiv.Perm.decomposeFin.symm_apply_apply]
    have hj : j = j₀ := by
      simpa [hσj] using congrArg (fun ρ : Equiv.Perm (Fin (n + 1)) ↦ ρ 0) hsymm
    refine ⟨τ, Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    rw [liftPermAt_eq_decomposeFin, ← hj, hsymm, mul_assoc, Equiv.swap_mul_self, mul_one]
  · intro τ _
    congr 1
    refine Finset.prod_nbij (fun k : Fin n ↦ Equiv.swap 0 i₀ k.succ) ?_ ?_ ?_ ?_
    · intro k _
      refine Finset.mem_erase.mpr ⟨fun h ↦ Fin.succ_ne_zero k ?_, Finset.mem_univ _⟩
      exact (Equiv.swap 0 i₀).injective (h.trans (Equiv.swap_apply_left 0 i₀).symm)
    · intro k₁ _ k₂ _ h
      exact Fin.succ_injective _ ((Equiv.swap 0 i₀).injective h)
    · intro k hk
      have hne0 : Equiv.swap 0 i₀ k ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp (Finset.mem_coe.mp hk)).1
        (by simpa using congrArg (Equiv.swap 0 i₀) h0)
      obtain ⟨m, hm⟩ := Fin.exists_succ_eq_of_ne_zero hne0
      exact ⟨m, Finset.mem_coe.mpr (Finset.mem_univ _), by simp [hm]⟩
    · intro k _
      simp [liftPermAt_eq_decomposeFin]

/-- For the sign character, the `(i₀, i₀)`-th immanant minor equals `principalMinor M {i₀}`. -/
theorem immanantMinor_sign_eq_principalMinor {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (i₀ : Fin (n + 1)) :
    immanantMinor (fun σ ↦ (Equiv.Perm.sign σ : R)) M i₀ i₀ = principalMinor M {i₀} := by
  classical
  rw [immanantMinor_eq_immanant_submatrix]
  have hχ_eq : (fun τ : Equiv.Perm (Fin n) ↦
      ((Equiv.Perm.sign (liftPermAt i₀ i₀ τ) : ℤˣ) : R)) =
      fun τ ↦ ((Equiv.Perm.sign τ : ℤˣ) : R) := by
    ext τ
    rw [liftPermAt, liftPermZero, map_mul, map_mul, Equiv.Perm.decomposeFin.symm_sign,
      ite_eq_left rfl, one_mul, mul_comm _ (Equiv.Perm.sign τ), mul_assoc, ← map_mul,
      Equiv.swap_mul_self, map_one, mul_one]
  rw [hχ_eq, immanant_sign_eq_det, principalMinor]
  let e : Fin n ≃ {i : Fin (n + 1) // i ∉ ({i₀} : Finset (Fin (n + 1)))} := {
    toFun := fun k ↦ ⟨Equiv.swap 0 i₀ k.succ, Finset.notMem_singleton.mpr fun h ↦
      Fin.succ_ne_zero k ((Equiv.swap 0 i₀).injective (h.trans (Equiv.swap_apply_left 0 i₀).symm))⟩
    invFun := fun x ↦ (Equiv.swap 0 i₀ x.val).pred fun h0 ↦
      Finset.notMem_singleton.mp x.property (by simpa using congrArg (Equiv.swap 0 i₀) h0)
    left_inv := fun k ↦ by simp
    right_inv := fun x ↦ by ext; simp
  }
  exact Matrix.det_submatrix_equiv_self e
    (M.submatrix (Subtype.val : {i : Fin (n + 1) // i ∉ ({i₀} : Finset (Fin (n + 1)))} → _)
      Subtype.val)

private noncomputable def predScaleHom (F : Type*) [CommSemiring F] {n : ℕ}
    (pred : Fin n × Fin n → Prop) [DecidablePred pred] :
    MvPolynomial (Fin n × Fin n) F →ₐ[F] Polynomial (MvPolynomial (Fin n × Fin n) F) :=
  aeval fun p ↦ if pred p then Polynomial.C (X p) * Polynomial.X else Polynomial.C (X p)

private noncomputable def rowScaleHom (F : Type*) [CommSemiring F] {n : ℕ} (i₀ : Fin n) :
    MvPolynomial (Fin n × Fin n) F →ₐ[F] Polynomial (MvPolynomial (Fin n × Fin n) F) :=
  predScaleHom F (fun p ↦ p.1 = i₀)

private noncomputable def colScaleHom (F : Type*) [CommSemiring F] {n : ℕ} (j₀ : Fin n) :
    MvPolynomial (Fin n × Fin n) F →ₐ[F] Polynomial (MvPolynomial (Fin n × Fin n) F) :=
  predScaleHom F (fun p ↦ p.2 = j₀)

private theorem predScaleHom_C {F : Type*} [CommSemiring F] {n : ℕ}
    (pred : Fin n × Fin n → Prop) [DecidablePred pred] (c : F) :
    predScaleHom F pred (C c) = Polynomial.C (C c) := by
  rw [predScaleHom, aeval_C,
    IsScalarTower.algebraMap_apply F (MvPolynomial (Fin n × Fin n) F),
    Polynomial.algebraMap_eq, algebraMap_eq]

private theorem eval_one_predScaleHom {F : Type*} [CommSemiring F] {n : ℕ}
    (pred : Fin n × Fin n → Prop) [DecidablePred pred]
    (P : MvPolynomial (Fin n × Fin n) F) : (predScaleHom F pred P).eval 1 = P := by
  induction P using MvPolynomial.induction_on with
  | C c => rw [predScaleHom_C, Polynomial.eval_C]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p q hp =>
    rw [map_mul, Polynomial.eval_mul, hp]
    simp only [predScaleHom, aeval_X]
    split_ifs <;> simp

private theorem natDegree_predScaleHom_eq_zero_iff {F : Type*} [CommRing F] {n : ℕ}
    (pred : Fin n × Fin n → Prop) [DecidablePred pred]
    (P : MvPolynomial (Fin n × Fin n) F) :
    (predScaleHom F pred P).natDegree = 0 ↔ ∀ p : Fin n × Fin n, pred p → p ∉ P.vars := by
  classical
  let deg (m : Fin n × Fin n →₀ ℕ) : ℕ := ∑ p : Fin n × Fin n, if pred p then m p else 0
  have hexp : predScaleHom F pred P =
      ∑ m ∈ P.support, Polynomial.C (monomial m (P.coeff m)) * Polynomial.X ^ deg m := by
    conv_lhs => rw [P.as_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [monomial_eq, map_mul, map_finsuppProd, predScaleHom_C,
      Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
    have hterm (p : Fin n × Fin n) : predScaleHom F pred (X p ^ m p) =
        Polynomial.C (X p ^ m p) * Polynomial.X ^ (if pred p then m p else 0) := by
      rw [map_pow]; simp only [predScaleHom, aeval_X]; split_ifs <;> simp [mul_pow, map_pow]
    simp_rw [hterm, Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
    rw [← mul_assoc, ← map_mul]
  constructor
  · intro h0 p hp hpv
    obtain ⟨m, hm_supp, hmp⟩ := (mem_vars_iff_mem_support p).mp hpv
    have hpos : 0 < deg m :=
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmp)).trans_le <| by
        simpa [hp] using Finset.single_le_sum
          (f := fun q : Fin n × Fin n ↦ if pred q then m q else 0)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
    have hcd : ((predScaleHom F pred P).coeff (deg m)).coeff m = 0 := by
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    rw [hexp, ← Polynomial.lcoeff_apply, map_sum, coeff_sum] at hcd
    rw [Finset.sum_eq_single m (fun m' _ hm'ne ↦ by
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
      split_ifs <;> simp [coeff_monomial, hm'ne.symm])
      (fun hnot ↦ absurd hm_supp hnot)] at hcd
    simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, ↓reduceIte,
      coeff_monomial] at hcd
    exact mem_support_iff.mp hm_supp hcd
  · intro hnone
    have hdeg0 : ∀ m ∈ P.support, deg m = 0 := fun m hm ↦
      Finset.sum_eq_zero fun p _ ↦ ite_eq_right_iff.mpr fun hp ↦
        by_contra fun hne ↦ hnone p hp <|
          (mem_vars_iff_mem_support p).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr hne⟩
    have hCeq : predScaleHom F pred P = Polynomial.C P := by
      rw [hexp]
      conv_rhs => rw [P.as_sum, map_sum]
      exact Finset.sum_congr rfl fun m hm ↦ by rw [hdeg0 m hm, pow_zero, mul_one]
    rw [hCeq, Polynomial.natDegree_C]

private theorem sum_single_graph_apply {n : ℕ} (f : Fin n → Fin n) (i j : Fin n) :
    (∑ a : Fin n, Finsupp.single (a, f a) (1 : ℕ)) (i, j) = if f i = j then 1 else 0 := by
  rw [sum_apply, Finset.sum_eq_single i]
  · simp [Finsupp.single_apply, eq_comm]
  · intro a _ hai; simp [hai]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem irreducible_immanant {F : Type*} [Field F] {n : ℕ} (hn : 1 ≤ n)
    (χ : Equiv.Perm (Fin n) → F) (hχ : ∀ τ, χ τ ≠ 0) :
    Irreducible (immanant (C ∘ χ) (Matrix.mvPolynomialX (Fin n) (Fin n) F)) := by
  classical
  set P := immanant (C ∘ χ) (Matrix.mvPolynomialX (Fin n) (Fin n) F)
  have hP_ne : P ≠ 0 := immanant_genericMatrix_ne_zero χ hχ
  have hcoeff_perm (σ : Equiv.Perm (Fin n)) :
      P.coeff (∑ i : Fin n, Finsupp.single (i, σ i) 1) = χ σ := by
    rw [show P = ∑ τ : Equiv.Perm (Fin n),
        monomial (∑ i : Fin n, Finsupp.single (i, τ i) 1) (χ τ) by
      simp only [P, immanant, comp_apply, Matrix.mvPolynomialX_apply]
      exact Finset.sum_congr rfl fun τ _ ↦ by simp [monomial_sum_index, X, C_mul']]
    rw [coeff_sum, Finset.sum_eq_single σ]
    · simp [coeff_monomial]
    · intro τ _ hτσ
      have hm_ne : (∑ i : Fin n, Finsupp.single (i, τ i) 1) ≠
          (∑ i : Fin n, Finsupp.single (i, σ i) 1) := fun heq ↦ hτσ <| Equiv.ext fun i ↦ by
        have hi := congrArg (fun m : Fin n × Fin n →₀ ℕ ↦ m (i, τ i)) heq
        simp only [sum_single_graph_apply, ↓reduceIte] at hi
        by_contra h
        simp [Ne.symm h] at hi
      simp [coeff_monomial, hm_ne.symm]
    · intro h; exact absurd (Finset.mem_univ σ) h
  have hpred_P (pred : Fin n × Fin n → Prop) [DecidablePred pred]
      (huniq : ∀ σ : Equiv.Perm (Fin n), ∃ i₀ : Fin n, ∀ i, pred (i, σ i) ↔ i = i₀) :
      predScaleHom F pred P = Polynomial.C P * Polynomial.X := by
    simp only [P, immanant, map_sum, map_mul, map_prod, comp_apply, Matrix.mvPolynomialX_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    obtain ⟨i₀, hi₀⟩ := huniq σ
    rw [predScaleHom_C, mul_assoc]
    congr 1
    conv_rhs => rw [← map_prod]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ (X (i, σ i) : MvPolynomial _ F))
        (Finset.mem_univ i₀)]
    have h1 : predScaleHom F pred (X (i₀, σ i₀)) = Polynomial.C (X (i₀, σ i₀)) * Polynomial.X := by
      simp [predScaleHom, (hi₀ i₀).2 rfl]
    have h2 : ∏ i ∈ Finset.univ.erase i₀, predScaleHom F pred (X (i, σ i)) =
        Polynomial.C (∏ i ∈ Finset.univ.erase i₀, X (i, σ i)) := by
      rw [map_prod]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hne : ¬pred (i, σ i) := fun hp ↦ (Finset.mem_erase.mp hi).1 ((hi₀ i).1 hp)
      simp [predScaleHom, hne]
    rw [h1, h2, map_mul]
    ring
  have hrow_P (i₀ : Fin n) : rowScaleHom F i₀ P = Polynomial.C P * Polynomial.X :=
    hpred_P (fun p ↦ p.1 = i₀) fun _ ↦ ⟨i₀, fun _ ↦ Iff.rfl⟩
  have hcol_P (j₀ : Fin n) : colScaleHom F j₀ P = Polynomial.C P * Polynomial.X :=
    hpred_P (fun p ↦ p.2 = j₀) fun σ ↦ ⟨σ.symm j₀, fun _ ↦ σ.eq_symm_apply.symm⟩
  have hnot_unit : ¬ IsUnit P := fun hu ↦ by
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit (hu.map (rowScaleHom F ⟨0, hn⟩))
    rw [hrow_P ⟨0, hn⟩, Polynomial.natDegree_C_mul_X _ hP_ne] at hdeg
    omega
  refine ⟨hnot_unit, fun A B hAB ↦ by_contra fun hneither ↦ ?_⟩
  push Not at hneither
  rcases hneither with ⟨hAnu, hBnu⟩
  have hAne : A ≠ 0 := fun h0 ↦ hP_ne (by rw [hAB, h0, zero_mul])
  have hBne : B ≠ 0 := fun h0 ↦ hP_ne (by rw [hAB, h0, mul_zero])
  have hnonunit_has_var : ∀ {Q : MvPolynomial (Fin n × Fin n) F},
      Q ≠ 0 → ¬IsUnit Q → ∃ p : Fin n × Fin n, p ∈ Q.vars := fun {Q} hQne hQnu ↦
    by_contra fun hnone ↦ by
      have hQC := MvPolynomial.vars_eq_empty_iff_eq_C.mp
        (Finset.eq_empty_iff_forall_notMem.mpr fun p hp ↦ hnone ⟨p, hp⟩)
      have hc0 : Q.coeff 0 ≠ 0 := fun hc ↦ hQne (by rw [hQC, hc, map_zero])
      exact hQnu (hQC ▸ (IsUnit.mk0 (Q.coeff 0) hc0).map C)
  obtain ⟨⟨i₁, j₁⟩, hAij⟩ := hnonunit_has_var hAne hAnu
  obtain ⟨⟨i₂, j₂⟩, hBij⟩ := hnonunit_has_var hBne hBnu
  have hpred_disj : ∀ (pred : Fin n × Fin n → Prop) [DecidablePred pred]
      (X₁ X₂ : MvPolynomial (Fin n × Fin n) F),
      X₁ ≠ 0 → X₂ ≠ 0 → X₁ * X₂ = P →
      predScaleHom F pred P = Polynomial.C P * Polynomial.X →
      (∃ p, pred p ∧ p ∈ X₁.vars) → ∀ p, pred p → p ∉ X₂.vars := by
    intro pred _ X₁ X₂ hX₁ne hX₂ne hX₁₂ hPdeg ⟨p₀, hp₀, hp₀v⟩
    have hne : ∀ {Q}, Q ≠ 0 → predScaleHom F pred Q ≠ 0 := fun hQ h0 ↦
      hQ (by simpa [eval_one_predScaleHom] using congrArg (Polynomial.eval 1) h0)
    have hdeg_sum :
        (predScaleHom F pred X₁).natDegree + (predScaleHom F pred X₂).natDegree = 1 := by
      rw [← Polynomial.natDegree_mul (hne hX₁ne) (hne hX₂ne), ← map_mul, hX₁₂, hPdeg,
        Polynomial.natDegree_C_mul_X _ hP_ne]
    have h1_pos : 0 < (predScaleHom F pred X₁).natDegree := by
      by_contra h0
      exact (natDegree_predScaleHom_eq_zero_iff pred X₁).mp (by omega) p₀ hp₀ hp₀v
    exact (natDegree_predScaleHom_eq_zero_iff pred X₂).mp (by omega)
  let σ : Equiv.Perm (Fin n) := Equiv.swap i₁ j₂
  let mσ : Fin n × Fin n →₀ ℕ := ∑ i : Fin n, Finsupp.single (i, σ i) 1
  have hmσ_supp : mσ ∈ (A * B).support := by
    rw [← hAB, mem_support_iff, hcoeff_perm σ]; exact hχ σ
  obtain ⟨mA, hmA, mB, hmB, hadd⟩ := Finset.mem_add.mp (support_mul A B hmσ_supp)
  have hsum_entry : mA (i₁, j₂) + mB (i₁, j₂) = 1 := by
    simpa only [add_apply, mσ, sum_single_graph_apply, σ, Equiv.swap_apply_left, ↓reduceIte] using
      congrArg (fun m : Fin n × Fin n →₀ ℕ ↦ m (i₁, j₂)) hadd
  rcases (by omega : mA (i₁, j₂) ≠ 0 ∨ mB (i₁, j₂) ≠ 0) with hApos | hBpos
  · exact hpred_disj (fun p ↦ p.2 = j₂) B A hBne hAne (mul_comm B A ▸ hAB.symm) (hcol_P j₂)
      ⟨(i₂, j₂), rfl, hBij⟩ (i₁, j₂) rfl
      ((mem_vars_iff_mem_support _).mpr ⟨mA, hmA, Finsupp.mem_support_iff.mpr hApos⟩)
  · exact hpred_disj (fun p ↦ p.1 = i₁) A B hAne hBne hAB.symm (hrow_P i₁)
      ⟨(i₁, j₁), rfl, hAij⟩ (i₁, j₂) rfl
      ((mem_vars_iff_mem_support _).mpr ⟨mB, hmB, Finsupp.mem_support_iff.mpr hBpos⟩)

/-- Canonical permutation on `Fin (s + t)` sending the first `s` indices in order to `U` and the
last `t` indices in order to `Uᶜ`. -/
noncomputable def laplaceBasePerm {s t : ℕ} (U : Finset (Fin (s + t))) (hU : U.card = s) :
    Equiv.Perm (Fin (s + t)) :=
  have hUc : Uᶜ.card = t := by rw [Finset.card_compl, Fintype.card_fin, hU]; omega
  let toSum : Fin s ⊕ Fin t → Fin (s + t) :=
    Sum.elim (U.orderEmbOfFin hU) (Uᶜ.orderEmbOfFin hUc)
  have htoSum_inj : Function.Injective toSum := by
    rintro (a₁ | b₁) (a₂ | b₂) h
    · exact congrArg Sum.inl ((U.orderEmbOfFin hU).injective h)
    · simp only [toSum, Sum.elim_inl, Sum.elim_inr] at h
      exact ((Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Uᶜ hUc b₂))
        (h ▸ Finset.orderEmbOfFin_mem U hU a₁)).elim
    · simp only [toSum, Sum.elim_inl, Sum.elim_inr] at h
      exact ((Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Uᶜ hUc b₁))
        (h.symm ▸ Finset.orderEmbOfFin_mem U hU a₂)).elim
    · exact congrArg Sum.inr ((Uᶜ.orderEmbOfFin hUc).injective h)
  finSumFinEquiv.symm.trans <| Equiv.ofBijective toSum <|
    (Fintype.bijective_iff_injective_and_card toSum).mpr ⟨htoSum_inj, by simp⟩

/-- Action of `laplaceBasePerm` on the first `s` indices. -/
theorem laplaceBasePerm_castAdd {s t : ℕ} (U : Finset (Fin (s + t))) (hU : U.card = s)
    (a : Fin s) :
    laplaceBasePerm U hU (Fin.castAdd t a) = U.orderEmbOfFin hU a := by
  simp [laplaceBasePerm]

/-- Action of `laplaceBasePerm` on the last `t` indices. -/
theorem laplaceBasePerm_natAdd {s t : ℕ} (U : Finset (Fin (s + t))) (hU : U.card = s)
    (b : Fin t) :
    laplaceBasePerm U hU (Fin.natAdd s b) =
      Uᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hU]; omega) b := by
  simp [laplaceBasePerm]

/-- Generalized Laplace expansion of an `(s + t) × (s + t)` determinant along the top `s` rows
and bottom `t` rows. -/
theorem det_eq_sum_submatrix_mul_compl {R : Type*} [CommRing R] {s t : ℕ}
    (A : Matrix (Fin (s + t)) (Fin (s + t)) R) :
    A.det = ∑ U ∈ (Finset.univ : Finset (Fin (s + t))).powersetCard s,
      if hU : U.card = s then
        (Equiv.Perm.sign (laplaceBasePerm U hU) : R) *
          (A.submatrix (Fin.castAdd t) (U.orderEmbOfFin hU)).det *
          (A.submatrix (Fin.natAdd s)
            (Uᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hU]; omega))).det
      else 0 := by
  classical
  rw [← immanant_sign_eq_det (M := A), immanant]
  let imgRows : Equiv.Perm (Fin (s + t)) → Finset (Fin (s + t)) := fun σ ↦
    Finset.univ.image fun a : Fin s ↦ σ (Fin.castAdd t a)
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := (Finset.univ : Finset (Fin (s + t))).powersetCard s) (g := imgRows) (fun σ _ ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
        dsimp only [imgRows]
        rw [Finset.card_image_of_injective _
            (fun _ _ h ↦ Fin.castAdd_injective s t (σ.injective h)),
          Finset.card_univ, Fintype.card_fin]⟩)]
  refine Finset.sum_congr rfl fun U hU_mem ↦ ?_
  have hU : U.card = s := (Finset.mem_powersetCard.mp hU_mem).2
  have hUc : Uᶜ.card = t := by rw [Finset.card_compl, Fintype.card_fin, hU]; omega
  rw [dite_eq_left hU, ← immanant_sign_eq_det, ← immanant_sign_eq_det, immanant, immanant,
    mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_product', Finset.univ_product_univ]
  let base := laplaceBasePerm U hU
  let Φ : Equiv.Perm (Fin s) × Equiv.Perm (Fin t) → Equiv.Perm (Fin (s + t)) := fun p ↦
    base * finSumFinEquiv.permCongr (Equiv.Perm.sumCongr p.1 p.2)
  have hΦ_cast (p : Equiv.Perm (Fin s) × Equiv.Perm (Fin t)) (a : Fin s) :
      Φ p (Fin.castAdd t a) = U.orderEmbOfFin hU (p.1 a) := by
    simp [Φ, base, laplaceBasePerm_castAdd]
  have hΦ_nat (p : Equiv.Perm (Fin s) × Equiv.Perm (Fin t)) (b : Fin t) :
      Φ p (Fin.natAdd s b) = Uᶜ.orderEmbOfFin hUc (p.2 b) := by
    simp [Φ, base, laplaceBasePerm_natAdd]
  symm
  refine Finset.sum_nbij Φ ?_ ?_ ?_ ?_
  · intro p _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.ext fun x ↦ ?_⟩
    simp only [imgRows, Finset.mem_image, Finset.mem_univ, true_and, hΦ_cast]
    refine ⟨fun ⟨a, ha⟩ ↦ ha ▸ Finset.orderEmbOfFin_mem U hU (p.1 a), fun hx ↦ ?_⟩
    have hx' : x ∈ Set.range (U.orderEmbOfFin hU) := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨a, ha⟩ := hx'
    exact ⟨p.1.symm a, by simpa using ha⟩
  · intro p₁ _ p₂ _ heq
    refine Prod.ext (Equiv.ext fun a ↦ ?_) (Equiv.ext fun b ↦ ?_)
    · exact (U.orderEmbOfFin hU).injective <| by
        simpa [hΦ_cast] using congrFun (congrArg DFunLike.coe heq) (Fin.castAdd t a)
    · exact (Uᶜ.orderEmbOfFin hUc).injective <| by
        simpa [hΦ_nat] using congrFun (congrArg DFunLike.coe heq) (Fin.natAdd s b)
  · intro σ hσ
    have hσU : imgRows σ = U := (Finset.mem_filter.mp (Finset.mem_coe.mp hσ)).2
    let ψ : Equiv.Perm (Fin s ⊕ Fin t) := finSumFinEquiv.symm.permCongr (base⁻¹ * σ)
    have hmaps : Set.MapsTo ψ (Set.range Sum.inl) (Set.range Sum.inl) := by
      rintro _ ⟨a, rfl⟩
      have hmem : σ (Fin.castAdd t a) ∈ Set.range (U.orderEmbOfFin hU) := by
        rw [Finset.range_orderEmbOfFin, ← hσU]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      obtain ⟨a', ha'⟩ := hmem
      refine ⟨a', ?_⟩
      change Sum.inl a' = finSumFinEquiv.symm (base⁻¹ (σ (Fin.castAdd t a)))
      rw [← ha', ← laplaceBasePerm_castAdd U hU a']
      simp [base]
    obtain ⟨⟨τ₁, τ₂⟩, hτ⟩ := Equiv.Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl hmaps
    rw [Equiv.Perm.sumCongrHom_apply] at hτ
    refine ⟨(τ₁, τ₂), Finset.mem_coe.mpr (Finset.mem_univ _), ?_⟩
    change base * finSumFinEquiv.permCongr (Equiv.Perm.sumCongr τ₁ τ₂) = σ
    rw [hτ]
    ext x
    simp [ψ]
  · intro p _
    have hsign : (Equiv.Perm.sign (Φ p) : R) =
        (Equiv.Perm.sign base : R) * (Equiv.Perm.sign p.1 : R) * (Equiv.Perm.sign p.2 : R) := by
      simp only [Φ, map_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Units.val_mul,
        Int.cast_mul]
      ring
    have hprod : (∏ i : Fin (s + t), A i (Φ p i)) =
        (∏ a : Fin s, A (Fin.castAdd t a) (U.orderEmbOfFin hU (p.1 a))) *
        (∏ b : Fin t, A (Fin.natAdd s b) (Uᶜ.orderEmbOfFin hUc (p.2 b))) := by
      rw [Fin.prod_univ_add]
      congr 1
      · exact Finset.prod_congr rfl fun a _ ↦ by rw [hΦ_cast]
      · exact Finset.prod_congr rfl fun b _ ↦ by rw [hΦ_nat]
    rw [hsign, hprod]
    simp only [Matrix.submatrix_apply]
    ring

end Cslib.Matrix
