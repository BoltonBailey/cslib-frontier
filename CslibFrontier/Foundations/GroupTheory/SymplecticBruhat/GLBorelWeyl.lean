/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.GroupTheory.SymplecticBruhat.TitsBNPair
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Borel Subgroup, Monomial Subgroup, and Weyl Group of `GL_n(K)`

Basic subgroup and Weyl-group infrastructure for `GL_n(K)` over an arbitrary field `K`:
covariant permutation units `glPermUnit`, invertible diagonal units `glDiagUnit`, elementary
transvection units `glTransvecUnit`, the upper-triangular Borel subgroup `glBorelSubgroup`, the
monomial subgroup `glMonomialSubgroup`, normality of the diagonal torus `B_n(K) ⊓ N_n(K) ◁ N_n(K)`,
the computable Weyl-group isomorphism `glWeylMulEquiv : N_n(K) ⧸ T_n(K) ≃* Perm (Fin n)`, and the
simple reflection set `glSimpleReflSet` and Bruhat cell `glBruhatCell`.

## Main definitions

* `glPermUnit`: covariant permutation matrix unit `P_π ∈ GL_n(K)`.
* `glDiagUnit`: invertible diagonal matrix unit in `GL_n(K)`.
* `glTransvecUnit`: elementary transvection unit `I + c E_{i,j} ∈ GL_n(K)`.
* `glBorelSubgroup`: upper-triangular Borel subgroup `B_n(K) ≤ GL_n(K)`.
* `glMonomialSubgroup`: generalized permutation (monomial) subgroup `N_n(K) ≤ GL_n(K)`.
* `instNormalGlTorusInMonomial`: normality of the diagonal torus inside `N_n(K)`.
* `glWeylMulEquiv`: computable Weyl-group isomorphism `N_n(K) ⧸ (B_n(K) ⊓ N_n(K)) ≃* Perm (Fin n)`.
* `glSimpleReflSet`: Coxeter simple reflections (adjacent transpositions) in the Weyl group.
* `glBruhatCell`: concrete double coset `B_n(K) * P_π * B_n(K)` in `GL_n(K)`.

## Main results

* `glPermUnit_val`, `glPermUnit_mul_apply`, `mul_glPermUnit_apply`, `glPermUnit_conj_diagonal`,
  `mul_transvection_apply`, `glBorel_mul_diag`: entrywise multiplication and conjugation laws.
* `mem_glBorelSubgroup_iff`, `mem_glMonomialSubgroup_iff`: specification lemmas for the Borel and
  monomial subgroups.
* `glWeylMulEquiv_permUnit`: `glWeylMulEquiv` sends the coset of `P_π` to `π`.

## Implementation notes

`glPermUnit` is constructed directly without importing the symplectic modules, keeping the
`GL_n(K)` Bruhat/BN-pair development independent of the symplectic development.
-/

namespace Cslib.GroupTheory.SymplecticPSLAndBruhat

public section

assert_not_exists Real
assert_not_exists Complex

universe u

open scoped Matrix

/-! ### Permutation, diagonal, and transvection units in `GL_n(K)` -/

/-- Covariant permutation unit `P_π : GL_n(K)` with entry `(i, j) = 1` if `i = π j` else `0`. -/
def glPermUnit (K : Type u) [CommRing K] {n : ℕ}
    (π : Equiv.Perm (Fin n)) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.of fun i j => if i = π j then 1 else 0
  inv := Matrix.of fun i j => if i = π⁻¹ j then 1 else 0
  val_inv := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π⁻¹ j)]
    · rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply]
      by_cases h : i = j <;> simp [h]
    · intro k _ hk
      simp only [hk, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  inv_val := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (π j)]
    · rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      by_cases h : i = j <;> simp [h]
    · intro k _ hk
      simp only [hk, ↓reduceIte, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Entrywise matrix formula for the covariant permutation unit `glPermUnit K π`. -/
@[simp]
theorem glPermUnit_val (K : Type u) [CommRing K] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (glPermUnit K π).val = Matrix.of fun i j => if i = π j then 1 else 0 := by
  rfl

/-- Left multiplication by `glPermUnit K π` permutes rows by `π⁻¹`. -/
theorem glPermUnit_mul_apply {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ((glPermUnit K π).val * M) i j = M (π⁻¹ i) j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π⁻¹ i)]
  · simp [Equiv.Perm.inv_def]
  · intro k _ hk
    have hne : i ≠ π k := fun h => hk (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
    simp [hne]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Right multiplication by `glPermUnit K π` permutes columns by `π`. -/
private theorem mul_glPermUnit_apply {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    (M * (glPermUnit K π).val) i j = M i (π j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (π j)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- `glPermUnit K` is multiplicative in the permutation argument. -/
theorem glPermUnit_mul (K : Type u) [CommRing K] {n : ℕ} (π σ : Equiv.Perm (Fin n)) :
    glPermUnit K (π * σ) = glPermUnit K π * glPermUnit K σ := by
  apply Units.ext
  ext i j
  rw [Units.val_mul, mul_glPermUnit_apply]
  simp only [glPermUnit_val, Matrix.of_apply, Equiv.Perm.mul_apply]
  by_cases h : i = π (σ j) <;> simp [h]

/-- `glPermUnit K 1` is the identity matrix unit. -/
@[simp]
theorem glPermUnit_one (K : Type u) [CommRing K] {n : ℕ} :
    glPermUnit K (1 : Equiv.Perm (Fin n)) = 1 := by
  apply Units.ext
  ext i j
  simp only [glPermUnit_val, Matrix.of_apply, Equiv.Perm.coe_one, id_eq, Units.val_one,
    Matrix.one_apply]
  by_cases h : i = j <;> simp [h]

/-- `glPermUnit K π⁻¹` is the inverse of `glPermUnit K π`. -/
theorem glPermUnit_inv (K : Type u) [CommRing K] {n : ℕ} (π : Equiv.Perm (Fin n)) :
    glPermUnit K π⁻¹ = (glPermUnit K π)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← glPermUnit_mul, inv_mul_cancel, glPermUnit_one]

/-- Entrywise formula for a monomial matrix `P_σ * diag(d)`. -/
private theorem glPermUnit_mul_diagonal_apply {n : ℕ} {K : Type u} [CommRing K]
    (σ : Equiv.Perm (Fin n)) (d : Fin n → K) (i j : Fin n) :
    ((glPermUnit K σ).val * Matrix.diagonal d) i j = if i = σ j then d j else 0 := by
  rw [Matrix.mul_diagonal]
  simp only [glPermUnit_val, Matrix.of_apply, ite_mul, one_mul, zero_mul]

/-- Entrywise conjugation of a matrix by a permutation unit `P_π`. -/
theorem glPermUnit_conj_apply {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) :
    ((glPermUnit K π).val * M * (glPermUnit K π)⁻¹.val) i j = M (π⁻¹ i) (π⁻¹ j) := by
  rw [← glPermUnit_inv, mul_glPermUnit_apply, glPermUnit_mul_apply]

/-- Conjugating a diagonal matrix by `glPermUnit K π` permutes its diagonal by `π⁻¹`. -/
theorem glPermUnit_conj_diagonal {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) (d : Fin n → K) :
    (glPermUnit K π).val * Matrix.diagonal d * (glPermUnit K π)⁻¹.val =
      Matrix.diagonal (fun i => d (π⁻¹ i)) := by
  ext i j
  rw [glPermUnit_conj_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
  simp [π.symm.injective.eq_iff]

/-- Entrywise right multiplication by an elementary transvection `I + c E_{i, j}`. -/
theorem mul_transvection_apply {n : ℕ} {K : Type u} [CommRing K]
    (M : Matrix (Fin n) (Fin n) K) (i j : Fin n) (c : K) (a b : Fin n) :
    (M * Matrix.transvection i j c) a b = if b = j then M a j + M a i * c else M a b := by
  by_cases hb : b = j
  · subst hb
    simp [Matrix.mul_transvection_apply_same, mul_comm]
  · simp [hb, Matrix.mul_transvection_apply_of_ne _ _ _ _ hb]

/-- Elementary transvection unit `I + c E_{i,j} ∈ GL_n(K)` for `i ≠ j`. -/
def glTransvecUnit {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) (c : K) : Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.transvection i j c
  inv := Matrix.transvection i j (-c)
  val_inv := by
    rw [Matrix.transvection_mul_transvection_same i j hij, add_neg_cancel, Matrix.transvection_zero]
  inv_val := by
    rw [Matrix.transvection_mul_transvection_same i j hij, neg_add_cancel, Matrix.transvection_zero]

/-- Underlying matrix of `glTransvecUnit`. -/
@[simp]
theorem glTransvecUnit_val {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) (c : K) :
    (glTransvecUnit i j hij c).val = Matrix.transvection i j c := by
  rfl

/-- Elementary transvection units with the same `(i, j)` add parameters on multiplication. -/
theorem glTransvecUnit_mul_same {n : ℕ} {K : Type u} [CommRing K]
    (i j : Fin n) (hij : i ≠ j) (c₁ c₂ : K) :
    glTransvecUnit i j hij c₁ * glTransvecUnit i j hij c₂ = glTransvecUnit i j hij (c₁ + c₂) :=
  Units.ext (Matrix.transvection_mul_transvection_same i j hij c₁ c₂)

/-- Elementary transvection unit with parameter `0` is the identity. -/
@[simp]
theorem glTransvecUnit_zero {n : ℕ} {K : Type u} [CommRing K] (i j : Fin n) (hij : i ≠ j) :
    glTransvecUnit i j hij (0 : K) = 1 :=
  Units.ext (Matrix.transvection_zero i j)

/-- Conjugation of an elementary transvection by a permutation unit `P_π`. -/
theorem glPermUnit_conj_transvec {n : ℕ} {K : Type u} [CommRing K]
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (hij : i ≠ j) (c : K) :
    glPermUnit K π * glTransvecUnit i j hij c * (glPermUnit K π)⁻¹ =
      glTransvecUnit (π i) (π j) (fun h => hij (π.injective h)) c := by
  apply Units.ext
  ext a b
  change ((glPermUnit K π).val * Matrix.transvection i j c * (glPermUnit K π)⁻¹.val) a b =
    Matrix.transvection (π i) (π j) c a b
  rw [glPermUnit_conj_apply]
  simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply,
    π.symm.injective.eq_iff, Equiv.Perm.inv_def, Equiv.eq_symm_apply, eq_comm]

/-- Invertible diagonal matrix unit in `GL_n(K)` from a nowhere-vanishing diagonal `d`. -/
def glDiagUnit {n : ℕ} {K : Type u} [Field K] (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    Matrix.GeneralLinearGroup (Fin n) K where
  val := Matrix.diagonal d
  inv := Matrix.diagonal fun i => (d i)⁻¹
  val_inv := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => d i * (d i)⁻¹) = fun _ => 1 := funext fun i => mul_inv_cancel₀ (hd i)
    rw [hfun, Matrix.diagonal_one]
  inv_val := by
    rw [Matrix.diagonal_mul_diagonal]
    have hfun : (fun i => (d i)⁻¹ * d i) = fun _ => 1 := funext fun i => inv_mul_cancel₀ (hd i)
    rw [hfun, Matrix.diagonal_one]

/-- Underlying matrix of `glDiagUnit`. -/
@[simp]
theorem glDiagUnit_val {n : ℕ} {K : Type u} [Field K] (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    (glDiagUnit d hd).val = Matrix.diagonal d := by
  rfl

/-- Underlying matrix of the inverse of `glDiagUnit`. -/
theorem glDiagUnit_inv_val {n : ℕ} {K : Type u} [Field K] (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    (glDiagUnit d hd)⁻¹.val = Matrix.diagonal fun i => (d i)⁻¹ := by
  rfl

/-! ### Borel subgroup, monomial subgroup, and diagonal torus -/

section BorelAndMonomial

variable {n : ℕ} {K : Type u} [Field K]

private lemma upperTri_diag_ne_zero {g : Matrix.GeneralLinearGroup (Fin n) K}
    (hg : ∀ i j : Fin n, j < i → g.val i j = 0) (i : Fin n) : g.val i i ≠ 0 := by
  have hdet_ne : g.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit |>.ne_zero
  have hdet : g.val.det = ∏ k : Fin n, g.val k k := Matrix.det_of_isUpperTriangular hg
  intro h0
  rw [hdet, Finset.prod_eq_zero (f := fun k => g.val k k) (Finset.mem_univ i) h0] at hdet_ne
  exact hdet_ne rfl

/-- Borel subgroup `B_n(K) ≤ GL_n(K)` of invertible upper-triangular matrices. -/
def glBorelSubgroup (n : ℕ) (K : Type u) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | ∀ i j : Fin n, j < i → g.val i j = 0}
  one_mem' := fun _ _ hji => Matrix.one_apply_ne (ne_of_gt hji)
  mul_mem' := by
    intro a b ha hb i j hji
    change (a.val * b.val) i j = 0
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hki : k < i
    · rw [ha i k hki, zero_mul]
    · rw [hb k j (lt_of_lt_of_le hji (not_lt.mp hki)), mul_zero]
  inv_mem' := by
    intro g hg i j hji
    have hdiag : ∀ k : Fin n, g.val k k ≠ 0 := upperTri_diag_ne_zero hg
    -- Solve for `g⁻¹` entries below the diagonal by downward induction on the row index `a`.
    have hind : ∀ d : ℕ, ∀ a b : Fin n, n - 1 - a.val = d → b < a → g.inv a b = 0 := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro a b hd hba
        have hmul := congrFun (congrFun g.val_inv a) b
        rw [Matrix.mul_apply, Matrix.one_apply_ne (ne_of_gt hba)] at hmul
        rw [Finset.sum_eq_single a] at hmul
        · exact (mul_eq_zero.mp hmul).resolve_left (hdiag a)
        · intro k _ hka
          by_cases hlt : k < a
          · rw [hg a k hlt, zero_mul]
          · have hgt : a < k := lt_of_le_of_ne (not_lt.mp hlt) hka.symm
            rw [ih (n - 1 - k.val) (by omega) k b rfl (lt_trans hba hgt), mul_zero]
        · intro h
          exact absurd (Finset.mem_univ _) h
    exact hind (n - 1 - i.val) i j rfl hji

/-- Membership characterization for `glBorelSubgroup`. -/
@[simp]
theorem mem_glBorelSubgroup_iff (g : Matrix.GeneralLinearGroup (Fin n) K) :
    g ∈ glBorelSubgroup n K ↔ ∀ i j : Fin n, j < i → g.val i j = 0 := by
  rfl

/-- Diagonal entries of upper-triangular matrices in `B_n(K)` multiply entrywise. -/
theorem glBorel_mul_diag {a b : Matrix.GeneralLinearGroup (Fin n) K}
    (ha : a ∈ glBorelSubgroup n K) (hb : b ∈ glBorelSubgroup n K) (i : Fin n) :
    (a * b).val i i = a.val i i * b.val i i := by
  change (a.val * b.val) i i = _
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with hlt | hgt
    · rw [ha i k hlt, zero_mul]
    · rw [hb k i hgt, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Every diagonal entry of an element of `glBorelSubgroup n K` is nonzero. -/
theorem glBorel_diag_ne_zero {g : Matrix.GeneralLinearGroup (Fin n) K}
    (hg : g ∈ glBorelSubgroup n K) (i : Fin n) : g.val i i ≠ 0 :=
  upperTri_diag_ne_zero ((mem_glBorelSubgroup_iff g).mp hg) i

/-- Every diagonal unit belongs to the Borel subgroup `B_n(K)`. -/
theorem glDiagUnit_mem_borel (d : Fin n → K) (hd : ∀ i, d i ≠ 0) :
    glDiagUnit d hd ∈ glBorelSubgroup n K :=
  fun _ _ hba => Matrix.diagonal_apply_ne d (ne_of_gt hba)

/-- Every upper-triangular elementary transvection `I + c E_{i,j}` (`i < j`) lies in `B_n(K)`. -/
theorem glTransvecUnit_mem_borel {i j : Fin n} (hij : i < j) (c : K) :
    glTransvecUnit i j (ne_of_lt hij) c ∈ glBorelSubgroup n K := by
  rw [mem_glBorelSubgroup_iff]
  intro a b hba
  change (1 + Matrix.single i j c) a b = 0
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, ne_of_gt hba, ↓reduceIte,
    zero_add]
  grind

private lemma diagonal_mul_glPermUnit (d : Fin n → K) (τ : Equiv.Perm (Fin n)) :
    Matrix.diagonal d * (glPermUnit K τ).val =
      (glPermUnit K τ).val * Matrix.diagonal (fun j => d (τ j)) := by
  ext i j
  rw [mul_glPermUnit_apply, glPermUnit_mul_diagonal_apply, Matrix.diagonal_apply]
  split_ifs with h <;> simp [h]

private theorem glMonomial_mul_val {a b : Matrix.GeneralLinearGroup (Fin n) K}
    {σ τ : Equiv.Perm (Fin n)} {d e : Fin n → Kˣ}
    (ha : a.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val))
    (hb : b.val = (glPermUnit K τ).val * Matrix.diagonal (fun i => (e i).val)) :
    (a * b).val = (glPermUnit K (σ * τ)).val *
      Matrix.diagonal (fun j => (d (τ j) * e j).val) := by
  change a.val * b.val = _
  rw [ha, hb, glPermUnit_mul, Units.val_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_mul_glPermUnit, Matrix.mul_assoc,
    Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc]
  rfl

private theorem glMonomial_inv_val {a : Matrix.GeneralLinearGroup (Fin n) K}
    {σ : Equiv.Perm (Fin n)} {d : Fin n → Kˣ}
    (ha : a.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val)) :
    a⁻¹.val = (glPermUnit K σ⁻¹).val *
      Matrix.diagonal (fun j => ((d (σ⁻¹ j))⁻¹ : Kˣ).val) := by
  have hmul : a.val * ((glPermUnit K σ⁻¹).val *
      Matrix.diagonal (fun j => ((d (σ⁻¹ j))⁻¹ : Kˣ).val)) = 1 := by
    rw [ha, Matrix.mul_assoc, ← Matrix.mul_assoc (Matrix.diagonal _), diagonal_mul_glPermUnit,
      Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, ← Matrix.mul_assoc, ← Units.val_mul,
      ← glPermUnit_mul, mul_inv_cancel, glPermUnit_one, Units.val_one, Matrix.one_mul]
    have hfun : (fun j : Fin n => (d (σ⁻¹ j)).val * ((d (σ⁻¹ j))⁻¹ : Kˣ).val) = fun _ => 1 :=
      funext fun j => Units.mul_inv (d (σ⁻¹ j))
    rw [hfun, Matrix.diagonal_one]
  have heq := congrArg (a.inv * ·) hmul
  rw [← Matrix.mul_assoc, a.inv_val, Matrix.one_mul, Matrix.mul_one] at heq
  exact heq.symm

/-- Monomial subgroup `N_n(K) ≤ GL_n(K)` of generalized permutation matrices `P_π * diag(d)`. -/
def glMonomialSubgroup (n : ℕ) (K : Type u) [Field K] :
    Subgroup (Matrix.GeneralLinearGroup (Fin n) K) where
  carrier := {g | ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
    g.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val)}
  one_mem' := ⟨1, fun _ => 1, by
    rw [glPermUnit_one, Units.val_one, Matrix.one_mul]
    exact Matrix.diagonal_one.symm⟩
  mul_mem' := by
    rintro a b ⟨σ, d, ha⟩ ⟨τ, e, hb⟩
    exact ⟨σ * τ, fun j => d (τ j) * e j, glMonomial_mul_val ha hb⟩
  inv_mem' := by
    rintro a ⟨σ, d, ha⟩
    exact ⟨σ⁻¹, fun j => (d (σ⁻¹ j))⁻¹, glMonomial_inv_val ha⟩

/-- Membership characterization for `glMonomialSubgroup`. -/
@[simp]
theorem mem_glMonomialSubgroup_iff (g : Matrix.GeneralLinearGroup (Fin n) K) :
    g ∈ glMonomialSubgroup n K ↔
      ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ),
        g.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val) := by
  rfl

/-- Every permutation matrix unit belongs to `glMonomialSubgroup`. -/
theorem glPermUnit_mem_monomial (K : Type u) [Field K] (π : Equiv.Perm (Fin n)) :
    glPermUnit K π ∈ glMonomialSubgroup n K :=
  (mem_glMonomialSubgroup_iff _).mpr ⟨π, fun _ => 1, by
    have h1 : Matrix.diagonal (fun _ : Fin n => ((1 : Kˣ) : K)) = 1 := Matrix.diagonal_one
    rw [h1, Matrix.mul_one]⟩

private lemma perm_eq_one_of_le (σ : Equiv.Perm (Fin n)) (h : ∀ j : Fin n, σ j ≤ j) : σ = 1 := by
  have hsum : ∑ j : Fin n, (σ j).val = ∑ j : Fin n, j.val := Equiv.sum_comp σ Fin.val
  have heq :=
    (Finset.sum_eq_sum_iff_of_le (f := fun j : Fin n => (σ j).val) (g := fun j : Fin n => j.val)
      (fun j _ => h j)).mp hsum
  ext j
  exact heq j (Finset.mem_univ j)

/-- A monomial matrix lies in the diagonal torus `B_n(K) ⊓ N_n(K)` iff it is diagonal. -/
theorem mem_glTorus_iff (g : glMonomialSubgroup n K) :
    g ∈ (glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K) ↔
      ∃ d : Fin n → Kˣ, g.val.val = Matrix.diagonal (fun i => (d i).val) := by
  constructor
  · intro hgB
    rw [Subgroup.mem_subgroupOf, mem_glBorelSubgroup_iff] at hgB
    obtain ⟨σ, d, hgN⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
    have hle : ∀ j : Fin n, σ j ≤ j := fun j => by
      by_contra hlt
      have h0 : g.val.val (σ j) j = 0 := hgB (σ j) j (not_le.mp hlt)
      rw [hgN, glPermUnit_mul_diagonal_apply, ite_eq_left rfl] at h0
      exact (d j).ne_zero h0
    refine ⟨d, ?_⟩
    rw [hgN, perm_eq_one_of_le σ hle, glPermUnit_one, Units.val_one, Matrix.one_mul]
  · rintro ⟨d, hd⟩
    rw [Subgroup.mem_subgroupOf, mem_glBorelSubgroup_iff]
    intro i j hji
    rw [hd, Matrix.diagonal_apply_ne _ (ne_of_gt hji)]

/-- Normality of the diagonal torus `B_n(K) ⊓ N_n(K)` inside `N_n(K)`. -/
instance instNormalGlTorusInMonomial (n : ℕ) (K : Type u) [Field K] :
    ((glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K)).Normal where
  conj_mem := by
    intro t ht g
    rw [mem_glTorus_iff] at ht ⊢
    obtain ⟨d, hd⟩ := ht
    obtain ⟨σ, e, hg⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
    refine ⟨fun i => d (σ⁻¹ i), ?_⟩
    have hginv : g.val⁻¹.val =
        Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) * (glPermUnit K σ)⁻¹.val := by
      rw [glMonomial_inv_val hg, ← glPermUnit_inv,
        ← diagonal_mul_glPermUnit (fun i => ((e i)⁻¹ : Kˣ).val) σ⁻¹]
    change (g.val.val * t.val.val) * g.val⁻¹.val = Matrix.diagonal (fun i => (d (σ⁻¹ i)).val)
    rw [hg, hd, hginv, ← glPermUnit_conj_diagonal σ (fun i => (d i).val)]
    have hmid : Matrix.diagonal (fun i => (e i).val) * Matrix.diagonal (fun i => (d i).val) *
        Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) = Matrix.diagonal (fun i => (d i).val) := by
      rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      rw [Units.val_inv_eq_inv_val, mul_comm (e i).val, mul_assoc,
        mul_inv_cancel₀ (e i).ne_zero, mul_one]
    calc
      (glPermUnit K σ).val * Matrix.diagonal (fun i => (e i).val) *
          Matrix.diagonal (fun i => (d i).val) *
          (Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val) * (glPermUnit K σ)⁻¹.val)
          = (glPermUnit K σ).val *
              (Matrix.diagonal (fun i => (e i).val) * Matrix.diagonal (fun i => (d i).val) *
                Matrix.diagonal (fun i => ((e i)⁻¹ : Kˣ).val)) * (glPermUnit K σ)⁻¹.val := by
            simp only [Matrix.mul_assoc]
      _ = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val) *
            (glPermUnit K σ)⁻¹.val := by rw [hmid]

end BorelAndMonomial

/-! ### Computable Weyl group isomorphism and simple reflections -/

section WeylGroup

private theorem monomialPerm_exists_row {n : ℕ} {K : Type u} [Field K]
    (g : glMonomialSubgroup n K) (j : Fin n) : ∃ i : Fin n, g.val.val i j ≠ 0 := by
  obtain ⟨σ, d, hg⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
  refine ⟨σ j, ?_⟩
  rw [hg, glPermUnit_mul_diagonal_apply, ite_eq_left rfl]
  exact (d j).ne_zero

private theorem monomialPerm_exists_col {n : ℕ} {K : Type u} [Field K]
    (g : glMonomialSubgroup n K) (i : Fin n) : ∃ j : Fin n, g.val.val i j ≠ 0 := by
  obtain ⟨σ, d, hg⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
  refine ⟨σ⁻¹ i, ?_⟩
  rw [hg, glPermUnit_mul_diagonal_apply, Equiv.Perm.inv_def, Equiv.apply_symm_apply,
    ite_eq_left rfl]
  exact (d (σ⁻¹ i)).ne_zero

private theorem monomialPerm_find_row {n : ℕ} {K : Type u} [Field K] [DecidableEq K]
    (g : glMonomialSubgroup n K) (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (hg : g.val.val = (glPermUnit K σ).val * Matrix.diagonal (fun k => (d k).val)) (j : Fin n) :
    Fin.find (fun i : Fin n => g.val.val i j ≠ 0) (monomialPerm_exists_row g j) = σ j := by
  set r := Fin.find (fun i : Fin n => g.val.val i j ≠ 0) (monomialPerm_exists_row g j)
  have hspec : g.val.val r j ≠ 0 := Fin.find_spec (monomialPerm_exists_row g j)
  rw [hg, glPermUnit_mul_diagonal_apply] at hspec
  by_contra hne
  exact hspec (ite_eq_right hne)

private theorem monomialPerm_find_col {n : ℕ} {K : Type u} [Field K] [DecidableEq K]
    (g : glMonomialSubgroup n K) (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (hg : g.val.val = (glPermUnit K σ).val * Matrix.diagonal (fun k => (d k).val)) (i : Fin n) :
    Fin.find (fun j : Fin n => g.val.val i j ≠ 0) (monomialPerm_exists_col g i) = σ⁻¹ i := by
  set c := Fin.find (fun j : Fin n => g.val.val i j ≠ 0) (monomialPerm_exists_col g i)
  have hspec : g.val.val i c ≠ 0 := Fin.find_spec (monomialPerm_exists_col g i)
  rw [hg, glPermUnit_mul_diagonal_apply] at hspec
  by_contra hne
  have hne' : i ≠ σ c := fun h => hne (by rw [h, Equiv.Perm.inv_def, Equiv.symm_apply_apply])
  exact hspec (ite_eq_right hne')

private def monomialPermHom (n : ℕ) (K : Type u) [Field K] [DecidableEq K] :
    glMonomialSubgroup n K →* Equiv.Perm (Fin n) where
  toFun g :=
    { toFun := fun j => Fin.find (fun i : Fin n => g.val.val i j ≠ 0) (monomialPerm_exists_row g j)
      invFun := fun i => Fin.find (fun j : Fin n => g.val.val i j ≠ 0) (monomialPerm_exists_col g i)
      left_inv := fun j => by
        dsimp only
        obtain ⟨σ, d, hg⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
        rw [monomialPerm_find_row g σ d hg j, monomialPerm_find_col g σ d hg (σ j),
          Equiv.Perm.inv_def, Equiv.symm_apply_apply]
      right_inv := fun i => by
        dsimp only
        obtain ⟨σ, d, hg⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
        rw [monomialPerm_find_col g σ d hg i, monomialPerm_find_row g σ d hg (σ⁻¹ i),
          Equiv.Perm.inv_def, Equiv.apply_symm_apply] }
  map_one' := Equiv.ext fun j => monomialPerm_find_row 1 1 (fun _ => 1) (by
    rw [glPermUnit_one, Units.val_one, Matrix.one_mul]
    exact Matrix.diagonal_one.symm) j
  map_mul' a b := by
    obtain ⟨σ, d, ha⟩ := (mem_glMonomialSubgroup_iff a.val).mp a.property
    obtain ⟨τ, e, hb⟩ := (mem_glMonomialSubgroup_iff b.val).mp b.property
    have hab := glMonomial_mul_val ha hb
    apply Equiv.ext
    intro j
    change Fin.find _ (monomialPerm_exists_row (a * b) j) =
      Fin.find _ (monomialPerm_exists_row a (Fin.find _ (monomialPerm_exists_row b j)))
    rw [monomialPerm_find_row (a * b) (σ * τ) (fun k => d (τ k) * e k) hab j,
      monomialPerm_find_row b τ e hb j, monomialPerm_find_row a σ d ha (τ j)]
    rfl

private lemma monomialPermHom_eq_of_decomp {n : ℕ} {K : Type u} [Field K] [DecidableEq K]
    (g : glMonomialSubgroup n K) (σ : Equiv.Perm (Fin n)) (d : Fin n → Kˣ)
    (hg : g.val.val = (glPermUnit K σ).val * Matrix.diagonal (fun i => (d i).val)) :
    monomialPermHom n K g = σ :=
  Equiv.ext fun j => monomialPerm_find_row g σ d hg j

/-- Canonical computable Weyl group isomorphism `N_n(K) ⧸ (B_n(K) ⊓ N_n(K)) ≃* Perm (Fin n)`. -/
def glWeylMulEquiv (n : ℕ) (K : Type u) [Field K] [DecidableEq K] :
    TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K) ≃* Equiv.Perm (Fin n) :=
  let toHom : TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K) →* Equiv.Perm (Fin n) :=
    QuotientGroup.lift ((glBorelSubgroup n K).subgroupOf (glMonomialSubgroup n K))
      (monomialPermHom n K)
      (by
        intro g hg
        obtain ⟨d, hd⟩ := (mem_glTorus_iff g).mp hg
        exact monomialPermHom_eq_of_decomp g 1 d (by
          rw [glPermUnit_one, Units.val_one, Matrix.one_mul]
          exact hd))
  { toFun := toHom
    invFun := fun π => QuotientGroup.mk ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩
    left_inv := fun q => by
      induction q using Quotient.ind with
      | _ g =>
        obtain ⟨σ, d, hg⟩ := (mem_glMonomialSubgroup_iff g.val).mp g.property
        have hto : toHom (QuotientGroup.mk g) = σ := monomialPermHom_eq_of_decomp g σ d hg
        rw [hto, QuotientGroup.eq, mem_glTorus_iff]
        refine ⟨d, ?_⟩
        change (glPermUnit K σ).inv * g.val.val = Matrix.diagonal (fun i => (d i).val)
        rw [hg, ← Matrix.mul_assoc, (glPermUnit K σ).inv_val, Matrix.one_mul]
    right_inv := fun π =>
      monomialPermHom_eq_of_decomp ⟨glPermUnit K π, glPermUnit_mem_monomial K π⟩ π (fun _ => 1)
        (by
          have h1 : Matrix.diagonal (fun _ : Fin n => ((1 : Kˣ) : K)) = 1 := Matrix.diagonal_one
          rw [h1, Matrix.mul_one])
    map_mul' := toHom.map_mul }

/-- `glWeylMulEquiv` identifies the coset of each permutation unit `P_π` with `π`. -/
theorem glWeylMulEquiv_permUnit {n : ℕ} {K : Type u} [Field K] [DecidableEq K]
    (π : Equiv.Perm (Fin n)) (hπ : glPermUnit K π ∈ glMonomialSubgroup n K) :
    glWeylMulEquiv n K (QuotientGroup.mk ⟨glPermUnit K π, hπ⟩) = π :=
  monomialPermHom_eq_of_decomp ⟨glPermUnit K π, hπ⟩ π (fun _ => 1) (by
    have h1 : Matrix.diagonal (fun _ : Fin n => ((1 : Kˣ) : K)) = 1 := Matrix.diagonal_one
    rw [h1, Matrix.mul_one])

/-- Coxeter simple reflections in `TitsWeylGroup` of `GL_n(K)`: adjacent transpositions. -/
@[expose] def glSimpleReflSet (n : ℕ) (K : Type u) [Field K] :
    Set (TitsWeylGroup (glBorelSubgroup n K) (glMonomialSubgroup n K)) :=
  {s | ∃ (i : ℕ) (hi : i + 1 < n)
    (h : glPermUnit K (Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩) ∈
      glMonomialSubgroup n K),
    s = QuotientGroup.mk
      ⟨glPermUnit K (Equiv.swap ⟨i, Nat.lt_of_succ_lt hi⟩ ⟨i + 1, hi⟩), h⟩}

/-- Explicit concrete Bruhat cell `B_n(K) * P_π * B_n(K)` in `GL_n(K)`. -/
@[expose] def glBruhatCell {n : ℕ} (K : Type u) [Field K] (π : Equiv.Perm (Fin n)) :
    Set (Matrix.GeneralLinearGroup (Fin n) K) :=
  {g | ∃ b₁ ∈ glBorelSubgroup n K, ∃ b₂ ∈ glBorelSubgroup n K,
    g = b₁ * glPermUnit K π * b₂}

/-- Conjugating `I + c E_{i,j}` by `P_π⁻¹` stays in `B_n(K)` whenever `π⁻¹ i < π⁻¹ j`. -/
theorem glPermUnit_inv_conj_transvec_mem_borel {n : ℕ} {K : Type u} [Field K]
    (π : Equiv.Perm (Fin n)) {i j : Fin n} (hπ : π⁻¹ i < π⁻¹ j) (c : K) :
    (glPermUnit K π)⁻¹ * glTransvecUnit i j (fun h => ne_of_lt hπ (congrArg (⇑π⁻¹) h)) c *
      glPermUnit K π ∈ glBorelSubgroup n K := by
  rw [← glPermUnit_inv, ← inv_inv (glPermUnit K π), ← glPermUnit_inv]
  simpa only [glPermUnit_conj_transvec, inv_inv] using glTransvecUnit_mem_borel hπ c

end WeylGroup

end

end Cslib.GroupTheory.SymplecticPSLAndBruhat
