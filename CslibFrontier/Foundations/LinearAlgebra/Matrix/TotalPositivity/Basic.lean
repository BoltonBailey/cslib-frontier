/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Rat.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyBinet
import CslibFrontier.Foundations.LinearAlgebra.Matrix.JacobiMinors
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

/-!
# Ordered minors, Cauchy–Binet, Desnanot–Jacobi, and total positivity closure

Purely algebraic, strictly zero-`Real` foundations for rectangular ordered minors, the
all-`CommRing` Cauchy–Binet and Desnanot–Jacobi determinantal identities, and closure laws for
totally positive and totally nonnegative matrices over linearly ordered rings and fields.

## Main definitions

* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor`: square ordered minor of a matrix on
  equal-size row and column finsets.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive`: strict positivity of all nonempty
  square ordered minors.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative`: nonnegativity of all square ordered
  minors.

## Main results

* `Cslib.LinearAlgebra.TotalPositivity.orderedMinor_mul`: all-`CommRing` Cauchy–Binet formula for
  ordered minors.
* `Cslib.LinearAlgebra.TotalPositivity.desnanot_jacobi_det`: all-`CommRing` Desnanot–Jacobi /
  Sylvester determinantal condensation identity.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.mul`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.mul`,
  `Cslib.LinearAlgebra.TotalPositivity.exists_isTotallyPositive_mul_not_of_lt`: product closure
  for total nonnegativity and total positivity, together with sharpness of `min m n ≤ p`.
* `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.transpose`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyNonnegative.transpose`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.rev_submatrix`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.diagonal_mul_diagonal`,
  `Cslib.LinearAlgebra.TotalPositivity.IsTotallyPositive.checkerboard_inv`: symmetry and inverse
  closure laws.

## Implementation notes

* `orderedMinor` enumerates `I` and `J` through `Finset.orderEmbOfFin`; sibling modules reuse
  `orderedMinor_eq_det_of_strictMono`, `orderedMinor_congr`, `orderedMinor_univ`,
  `orderedMinor_eq_one_of_eq_empty`, `orderedMinor_transpose`, and `single_le_orderedMinor_mul`
  so every determinantal computation reduces to standard `Matrix.det` submatrix identities.
* `desnanot_jacobi_det` specializes `Cslib.ForMathlib.Matrix.desnanot_jacobi_succAbove` from
  `JacobiMinors.lean` to the boundary rows and columns `0` and `Fin.last (k + 1)`.
* `IsTotallyPositive.checkerboard_inv` reduces the inverse checkerboard minor identity directly to
  `Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv_fin` in `JacobiMinors.lean`.
* `assert_not_exists Real` guards the strictly ordered-field scope.

## References

* A.-L. Cauchy (1812) and J. P. M. Binet (1812), Cauchy–Binet formula (exact locators not verified
  offline).
* P. Desnanot (1819), C. G. J. Jacobi (1833), and J. J. Sylvester (1851), determinantal
  condensation and complementary minor identities (exact locators not verified offline).
-/

assert_not_exists Real

public section

namespace Cslib.LinearAlgebra.TotalPositivity

open Finset _root_.Matrix
open scoped BigOperators

/-! ### 1. Square ordered minors and Cauchy–Binet -/

section OrderedMinors

variable {R : Type*} [CommRing R]

/-- The square `I.card × I.card` minor of `M : Matrix (Fin m) (Fin n) R` on rows `I` and columns
`J` (`hIJ : I.card = J.card`), both enumerated in strictly increasing order on `Fin I.card`. -/
@[expose] def orderedMinor {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) : R :=
  (M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm)).det

/-- An ordered minor equals the determinant of the submatrix indexed by any strictly monotone
enumerations of `I` and `J`. -/
theorem orderedMinor_eq_det_of_strictMono {m n k : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (I : Finset (Fin m)) (J : Finset (Fin n))
    (hIJ : I.card = J.card) (hIk : I.card = k)
    {f : Fin k → Fin m} (hf_mem : ∀ a, f a ∈ I) (hf_mono : StrictMono f)
    {g : Fin k → Fin n} (hg_mem : ∀ b, g b ∈ J) (hg_mono : StrictMono g) :
    orderedMinor A I J hIJ = (A.submatrix f g).det := by
  have hJk : J.card = k := hIJ.symm.trans hIk
  have hf : f = I.orderEmbOfFin hIk := Finset.orderEmbOfFin_unique hIk hf_mem hf_mono
  have hg : g = J.orderEmbOfFin hJk := Finset.orderEmbOfFin_unique hJk hg_mem hg_mono
  unfold orderedMinor
  let e : Fin I.card ≃ Fin k := finCongr hIk
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  apply congrArg Matrix.det
  ext a b
  have h1 : I.orderEmbOfFin rfl (e.symm a) = f a := by
    rw [hf]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  have h2 : J.orderEmbOfFin hIJ.symm (e.symm b) = g b := by
    rw [hg]
    exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  simp only [Matrix.submatrix_apply, h1, h2]

/-- Ordered minors depend only on the row and column finsets, not on the equality proof. -/
theorem orderedMinor_congr {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) {I₁ I₂ : Finset (Fin m)} {J₁ J₂ : Finset (Fin n)}
    (hI : I₁ = I₂) (hJ : J₁ = J₂) (h₁ : I₁.card = J₁.card) (h₂ : I₂.card = J₂.card) :
    orderedMinor A I₁ J₁ h₁ = orderedMinor A I₂ J₂ h₂ := by
  subst hI hJ
  rfl

/-- The full ordered minor of a square matrix is its determinant. -/
theorem orderedMinor_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    orderedMinor A Finset.univ Finset.univ rfl = A.det := by
  rw [orderedMinor_eq_det_of_strictMono A Finset.univ Finset.univ rfl (Fintype.card_fin n)
    (fun _ => Finset.mem_univ _) strictMono_id (fun _ => Finset.mem_univ _) strictMono_id]
  rfl

/-- The empty ordered minor of any matrix equals `1`. -/
theorem orderedMinor_eq_one_of_eq_empty {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hIJ : I.card = J.card) (hI : I = ∅) : orderedMinor M I J hIJ = 1 := by
  subst hI
  unfold orderedMinor
  let e := finCongr (Finset.card_empty : (∅ : Finset (Fin m)).card = 0)
  rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_isEmpty]

/-- Ordered minors commute with matrix transposition by swapping row and column index sets. -/
theorem orderedMinor_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin n)) (J : Finset (Fin m))
    (hIJ : I.card = J.card) :
    orderedMinor M.transpose I J hIJ = orderedMinor M J I hIJ.symm := by
  unfold orderedMinor
  rw [← Matrix.det_transpose]
  let e : Fin I.card ≃ Fin J.card := finCongr hIJ
  rw [← Matrix.det_submatrix_equiv_self e.symm]
  apply congrArg Matrix.det
  ext a b
  have h1 : J.orderEmbOfFin hIJ.symm (e.symm a) = J.orderEmbOfFin rfl a :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  have h2 : I.orderEmbOfFin rfl (e.symm b) = I.orderEmbOfFin hIJ.symm.symm b :=
    Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
  simp only [Matrix.submatrix_apply, Matrix.transpose_apply, h1, h2]

/-- **All-`CommRing` Cauchy–Binet formula for ordered minors:** holds unconditionally for all
dimensions `m, p, n : ℕ`, including `I = ∅` and `I.card > p`. -/
theorem orderedMinor_mul {m p n : ℕ}
    (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin p) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card) :
    orderedMinor (A * B) I J hIJ =
      ∑ S ∈ ((Finset.univ : Finset (Fin p)).powersetCard I.card).attach,
        orderedMinor A I S.val (Finset.mem_powersetCard.mp S.property).right.symm *
          orderedMinor B S.val J
            ((Finset.mem_powersetCard.mp S.property).right.trans hIJ) := by
  classical
  set k := I.card
  set eI := I.orderEmbOfFin rfl
  set eJ := J.orderEmbOfFin hIJ.symm
  have hsub : (A * B).submatrix eI eJ = A.submatrix eI id * B.submatrix id eJ := by
    ext a b
    simp [Matrix.mul_apply]
  unfold orderedMinor
  rw [hsub, Matrix.det_mul_eq_sum_powersetCard]
  -- Reindex `Set.powersetCard` onto the attached finset `powersetCard`.
  let φ : {S : Finset (Fin p) // S ∈ (Finset.univ : Finset (Fin p)).powersetCard k} ≃
      Set.powersetCard (Fin p) k :=
    { toFun := fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).right⟩
      invFun := fun s => ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.prop⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  rw [← Finset.univ_eq_attach]
  refine Fintype.sum_equiv φ _ _ fun S => ?_
  have hcard : S.val.card = k := (Finset.mem_powersetCard.mp S.property).right
  have hemb : Set.powersetCard.ofFinEmbEquiv.symm (φ S) = S.val.orderEmbOfFin hcard := rfl
  rw [hemb]
  have hA : (A.submatrix (I.orderEmbOfFin rfl) (S.val.orderEmbOfFin hcard.symm.symm)).det =
      ((A.submatrix eI id).submatrix id (S.val.orderEmbOfFin hcard)).det := rfl
  have hB :
      (B.submatrix (S.val.orderEmbOfFin rfl) (J.orderEmbOfFin (hcard.trans hIJ).symm)).det =
        ((B.submatrix id eJ).submatrix (S.val.orderEmbOfFin hcard) id).det := by
    let fCast : Fin S.val.card ≃ Fin k := finCongr hcard
    rw [← Matrix.det_submatrix_equiv_self fCast.symm]
    apply congrArg Matrix.det
    ext a b
    have h1 : S.val.orderEmbOfFin rfl (fCast.symm a) = S.val.orderEmbOfFin hcard a :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have h2 : J.orderEmbOfFin (hcard.trans hIJ).symm (fCast.symm b) = eJ b :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    simp only [Matrix.submatrix_apply, id_eq, h1, h2]
  rw [hA, hB]

/-- Lower bound on an ordered minor of a product by a single nonnegative Cauchy–Binet term. -/
theorem single_le_orderedMinor_mul [LinearOrder R] [IsOrderedAddMonoid R] {m p n : ℕ}
    (A : Matrix (Fin m) (Fin p) R) (B : Matrix (Fin p) (Fin n) R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card)
    (S₀ : Finset (Fin p)) (hIS : I.card = S₀.card)
    (hnonneg : ∀ (S : Finset (Fin p)) (hS : I.card = S.card),
      0 ≤ orderedMinor A I S hS * orderedMinor B S J (hS.symm.trans hIJ)) :
    orderedMinor A I S₀ hIS * orderedMinor B S₀ J (hIS.symm.trans hIJ) ≤
      orderedMinor (A * B) I J hIJ := by
  rw [orderedMinor_mul]
  let P := (Finset.univ : Finset (Fin p)).powersetCard I.card
  let f : {S // S ∈ P} → R := fun S =>
    orderedMinor A I S.val (Finset.mem_powersetCard.mp S.property).right.symm *
      orderedMinor B S.val J ((Finset.mem_powersetCard.mp S.property).right.trans hIJ)
  have hS0_mem : S₀ ∈ P := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIS.symm⟩
  have hle : f ⟨S₀, hS0_mem⟩ ≤ ∑ S ∈ P.attach, f S :=
    Finset.single_le_sum
      (fun S _ => hnonneg S.val (Finset.mem_powersetCard.mp S.property).right.symm)
      (Finset.mem_attach P ⟨S₀, hS0_mem⟩)
  exact hle

end OrderedMinors

/-! ### 2. Desnanot–Jacobi / Sylvester condensation identity -/

section DesnanotJacobi

/-- **Desnanot–Jacobi / Sylvester determinantal identity** over every commutative ring `R` and
every size `k + 2 ≥ 2`. -/
theorem desnanot_jacobi_det {R : Type*} [CommRing R] {k : ℕ}
    (A : Matrix (Fin (k + 2)) (Fin (k + 2)) R) :
    A.det * (A.submatrix (Fin.succ ∘ Fin.castSucc) (Fin.succ ∘ Fin.castSucc)).det =
      (A.submatrix Fin.succ Fin.succ).det * (A.submatrix Fin.castSucc Fin.castSucc).det -
        (A.submatrix Fin.succ Fin.castSucc).det * (A.submatrix Fin.castSucc Fin.succ).det := by
  have h := Cslib.ForMathlib.Matrix.desnanot_jacobi_succAbove A
    (i₀ := 0) (i₁ := Fin.last (k + 1)) (j₀ := 0) (j₁ := Fin.last (k + 1))
    Fin.last_pos Fin.last_pos
  simpa [Fin.succAbove_zero, Fin.succAbove_last, Function.comp_def, Fin.castSucc_succ] using h

end DesnanotJacobi

/-! ### 3. Total positivity, total nonnegativity, and closure laws -/

section TotalPositivity

variable {R : Type*} [CommRing R] [LinearOrder R]

/-- A matrix `M` is **totally positive** if every nonempty square ordered minor is strictly
positive. -/
@[expose] def IsTotallyPositive {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    I.Nonempty → 0 < orderedMinor M I J hIJ

/-- A matrix `M` is **totally nonnegative** if every square ordered minor is nonnegative. -/
@[expose] def IsTotallyNonnegative {m n : ℕ} (M : Matrix (Fin m) (Fin n) R) : Prop :=
  ∀ (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card),
    0 ≤ orderedMinor M I J hIJ

/-- The transpose of a totally positive matrix is totally positive. -/
theorem IsTotallyPositive.transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyPositive M.transpose := by
  intro I J hIJ hI
  rw [orderedMinor_transpose]
  have hJ : J.Nonempty := Finset.card_pos.mp (hIJ ▸ Finset.card_pos.mpr hI)
  exact hM J I hIJ.symm hJ

/-- The transpose of a totally nonnegative matrix is totally nonnegative. -/
theorem IsTotallyNonnegative.transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyNonnegative M) : IsTotallyNonnegative M.transpose := by
  intro I J hIJ
  rw [orderedMinor_transpose]
  exact hM J I hIJ.symm

private theorem rev_comp_orderEmbOfFin {m k : ℕ} (I : Finset (Fin m)) (hI : I.card = k)
    (a : Fin k) :
    Fin.rev (I.orderEmbOfFin hI a) =
      (I.map ⟨Fin.rev, Fin.rev_injective⟩).orderEmbOfFin (by simp [hI]) (Fin.rev a) := by
  set I' := I.map ⟨Fin.rev, Fin.rev_injective⟩
  have hcard : I'.card = k := by simp [I', hI]
  let f : Fin k → Fin m := fun x => Fin.rev (I.orderEmbOfFin hI (Fin.rev x))
  have hf_mem : ∀ x : Fin k, f x ∈ I' := fun x =>
    Finset.mem_map.mpr ⟨I.orderEmbOfFin hI (Fin.rev x), Finset.orderEmbOfFin_mem I hI _, rfl⟩
  have hf_mono : StrictMono f := fun _ _ hab =>
    Fin.rev_lt_rev.mpr ((I.orderEmbOfFin hI).strictMono (Fin.rev_lt_rev.mpr hab))
  have h := congrFun (Finset.orderEmbOfFin_unique hcard hf_mem hf_mono) (Fin.rev a)
  simpa [f, Fin.rev_rev] using h

/-- Simultaneously reversing both row and column order preserves total positivity. -/
theorem IsTotallyPositive.rev_submatrix {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyPositive (M.submatrix Fin.rev Fin.rev) := by
  intro I J hIJ hI
  let I' := I.map ⟨Fin.rev, Fin.rev_injective⟩
  let J' := J.map ⟨Fin.rev, Fin.rev_injective⟩
  have hI'card : I'.card = I.card := Finset.card_map _
  have hJ'card : J'.card = J.card := Finset.card_map _
  have hI'J' : I'.card = J'.card := hI'card.trans (hIJ.trans hJ'card.symm)
  have hI'ne : I'.Nonempty := Finset.Nonempty.map hI
  have hminor : orderedMinor (M.submatrix Fin.rev Fin.rev) I J hIJ =
      orderedMinor M I' J' hI'J' := by
    unfold orderedMinor
    rw [← Matrix.det_submatrix_equiv_self Fin.revPerm]
    let e := finCongr hI'card.symm
    rw [← Matrix.det_submatrix_equiv_self e.symm]
    congr 1
    ext a b
    have h1 := rev_comp_orderEmbOfFin I rfl (Fin.rev (e.symm a))
    have h2 := rev_comp_orderEmbOfFin J hIJ.symm (Fin.rev (e.symm b))
    have h1c : I'.orderEmbOfFin hI'card (e.symm a) = I'.orderEmbOfFin rfl a :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    have h2c : J'.orderEmbOfFin (hJ'card.trans hIJ.symm) (e.symm b) =
        J'.orderEmbOfFin hI'J'.symm b :=
      Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
    simp only [Matrix.submatrix_apply, Fin.revPerm_apply]
    rw [h1, h2, Fin.rev_rev, Fin.rev_rev, h1c, h2c]
  rw [hminor]
  exact hM I' J' hI'J' hI'ne

section StrictOrderedRing

variable [IsStrictOrderedRing R]

/-- Every totally positive matrix is totally nonnegative. -/
theorem IsTotallyPositive.isTotallyNonnegative {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyNonnegative M := by
  intro I J hIJ
  rcases I.eq_empty_or_nonempty with rfl | hne
  · rw [orderedMinor_eq_one_of_eq_empty M hIJ rfl]
    exact zero_le_one
  · exact le_of_lt (hM I J hIJ hne)

/-- Products of totally nonnegative matrices are totally nonnegative for all dimensions. -/
theorem IsTotallyNonnegative.mul {m p n : ℕ} {A : Matrix (Fin m) (Fin p) R}
    {B : Matrix (Fin p) (Fin n) R} (hA : IsTotallyNonnegative A)
    (hB : IsTotallyNonnegative B) : IsTotallyNonnegative (A * B) := by
  intro I J hIJ
  rw [orderedMinor_mul]
  refine Finset.sum_nonneg fun S _ => ?_
  exact mul_nonneg (hA I S.val _) (hB S.val J _)

/-- Products of totally positive matrices are totally positive under the sharp inner-dimension
bound `min m n ≤ p`. -/
theorem IsTotallyPositive.mul {m p n : ℕ} (hp : min m n ≤ p)
    {A : Matrix (Fin m) (Fin p) R} {B : Matrix (Fin p) (Fin n) R}
    (hA : IsTotallyPositive A) (hB : IsTotallyPositive B) : IsTotallyPositive (A * B) := by
  intro I J hIJ hI
  rw [orderedMinor_mul]
  have hle_m : I.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ I
  have hle_n : I.card ≤ n := by
    rw [hIJ]
    simpa [Fintype.card_fin] using Finset.card_le_univ J
  have hle_p : I.card ≤ (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact le_trans (le_min hle_m hle_n) hp
  have hne : (((Finset.univ : Finset (Fin p)).powersetCard I.card).attach).Nonempty := by
    rw [Finset.attach_nonempty_iff]
    exact Finset.powersetCard_nonempty.mpr hle_p
  refine Finset.sum_pos (fun S _ => ?_) hne
  have hScard : S.val.card = I.card := (Finset.mem_powersetCard.mp S.property).right
  have hSne : S.val.Nonempty := Finset.card_pos.mp (hScard.symm ▸ Finset.card_pos.mpr hI)
  exact mul_pos (hA I S.val _ hI) (hB S.val J _ hSne)

/-- Scaling rows and columns by strictly positive diagonal matrices preserves total positivity. -/
theorem IsTotallyPositive.diagonal_mul_diagonal {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) {d₁ : Fin m → R} {d₂ : Fin n → R}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    IsTotallyPositive (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) := by
  intro I J hIJ hI
  unfold orderedMinor
  have hsub :
      (Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix
        (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
      Matrix.diagonal (d₁ ∘ I.orderEmbOfFin rfl) *
        M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
        Matrix.diagonal (d₂ ∘ J.orderEmbOfFin hIJ.symm) := by
    ext a b
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  exact mul_pos (mul_pos (Finset.prod_pos fun a _ => hd₁ _) (hM I J hIJ hI))
    (Finset.prod_pos fun b _ => hd₂ _)

end StrictOrderedRing

/-- Sharpness of `min m n ≤ p` in `IsTotallyPositive.mul`: there exist totally positive `2 × 1`
and `1 × 2` matrices over `ℚ` whose product is not totally positive. -/
theorem exists_isTotallyPositive_mul_not_of_lt :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin 2) ℚ),
      IsTotallyPositive A ∧ IsTotallyPositive B ∧ ¬ IsTotallyPositive (A * B) := by
  let A : Matrix (Fin 2) (Fin 1) ℚ := !![1; 1]
  let B : Matrix (Fin 1) (Fin 2) ℚ := !![1, 1]
  have htp : ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℚ), (m = 1 ∨ n = 1) →
      (∀ i j, 0 < M i j) → IsTotallyPositive M := by
    intro m n M h1 hpos I J hIJ hI
    have hcard : I.card = 1 := by
      have hIm : I.card ≤ m := by simpa using Finset.card_le_univ I
      have hJn : J.card ≤ n := by simpa using Finset.card_le_univ J
      have hIpos : 1 ≤ I.card := Finset.card_pos.mpr hI
      omega
    unfold orderedMinor
    let e := finCongr hcard
    rw [← Matrix.det_submatrix_equiv_self e.symm, Matrix.det_fin_one]
    exact hpos _ _
  refine ⟨A, B, htp A (Or.inr rfl) (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [A]),
    htp B (Or.inl rfl) (fun i j => by fin_cases i; fin_cases j <;> norm_num [B]), ?_⟩
  intro hAB
  have hpos := hAB Finset.univ Finset.univ rfl Finset.univ_nonempty
  rw [orderedMinor_univ, Matrix.det_fin_two] at hpos
  norm_num [A, B, Matrix.mul_apply] at hpos

end TotalPositivity

/-! ### 4. Checkerboard inverse preservation -/

section CheckerboardInverse

private theorem det_checkerboard_inv_minor {K : Type*} [Field K] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) K) (hdet : A.det ≠ 0)
    (I J : Finset (Fin n)) (hIJ : I.card = J.card) :
    orderedMinor
        (Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val) * A⁻¹ *
          Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val)) I J hIJ * A.det =
      orderedMinor A Jᶜ Iᶜ (by rw [Finset.card_compl, Finset.card_compl, hIJ]) := by
  set Jmat : Matrix (Fin n) (Fin n) K := Matrix.diagonal fun i => (-1 : K) ^ i.val
  have hsub :
      (Jmat * A⁻¹ * Jmat).submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
        Matrix.diagonal (fun a => (-1 : K) ^ (I.orderEmbOfFin rfl a).val) *
          A⁻¹.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
          Matrix.diagonal (fun b => (-1 : K) ^ (J.orderEmbOfFin hIJ.symm b).val) := by
    ext a b
    simp [Jmat, Matrix.diagonal_mul, Matrix.mul_diagonal]
  have hprod : ∀ (S : Finset (Fin n)) (hS : S.card = I.card),
      ∏ a : Fin I.card, (-1 : K) ^ (S.orderEmbOfFin hS a).val =
        (-1 : K) ^ (∑ i ∈ S, i.val) := fun S hS => by
    rw [← Finset.prod_pow_eq_pow_sum]
    calc
      ∏ a : Fin I.card, (-1 : K) ^ (S.orderEmbOfFin hS a).val =
          ∏ x : S, (-1 : K) ^ x.val.val :=
        Fintype.prod_equiv (S.orderIsoOfFin hS).toEquiv _ _ (fun _ => rfl)
      _ = ∏ i ∈ S, (-1 : K) ^ i.val := Finset.prod_coe_sort S (fun i : Fin n => (-1 : K) ^ i.val)
  have hjac := Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv_fin hdet I J hIJ
  unfold orderedMinor
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    hprod I rfl, hprod J hIJ.symm, hjac]
  have hs : (-1 : K) ^ (∑ i ∈ I, i.val) * (-1 : K) ^ (∑ j ∈ J, j.val) *
      (-1 : K) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) = 1 := by
    rw [← pow_add, ← pow_add, ← two_mul, pow_mul]
    simp
  calc
    (-1 : K) ^ (∑ i ∈ I, i.val) *
          ((-1 : K) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val) * A.det⁻¹ *
            (A.submatrix (Jᶜ.orderEmbOfFin rfl) _).det) *
          (-1 : K) ^ (∑ j ∈ J, j.val) * A.det =
        ((-1 : K) ^ (∑ i ∈ I, i.val) * (-1 : K) ^ (∑ j ∈ J, j.val) *
          (-1 : K) ^ (∑ i ∈ I, i.val + ∑ j ∈ J, j.val)) *
          (A.det⁻¹ * A.det) * (A.submatrix (Jᶜ.orderEmbOfFin rfl) _).det := by ac_rfl
    _ = _ := by rw [hs, inv_mul_cancel₀ hdet, one_mul, one_mul]

/-- Every square totally positive matrix over an ordered field is nonsingular and its
checkerboard-signed inverse `J * A⁻¹ * J` is totally positive. -/
theorem IsTotallyPositive.checkerboard_inv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : IsTotallyPositive A) :
    IsUnit A.det ∧
      IsTotallyPositive
        (Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val) * A⁻¹ *
          Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val)) := by
  have hdet_pos : 0 < A.det := by
    cases n with
    | zero =>
      rw [Matrix.det_isEmpty]
      exact zero_lt_one
    | succ m =>
      have hpos := hA Finset.univ Finset.univ rfl Finset.univ_nonempty
      rwa [orderedMinor_univ] at hpos
  refine ⟨isUnit_iff_ne_zero.mpr (ne_of_gt hdet_pos), ?_⟩
  intro I Kset hIK _
  have hjac := det_checkerboard_inv_minor A (ne_of_gt hdet_pos) I Kset hIK
  have hrhs_pos : 0 < orderedMinor A Ksetᶜ Iᶜ
      (by rw [Finset.card_compl, Finset.card_compl, hIK]) := by
    rcases Ksetᶜ.eq_empty_or_nonempty with hemp | hne
    · rw [orderedMinor_eq_one_of_eq_empty A _ hemp]
      exact zero_lt_one
    · exact hA Ksetᶜ Iᶜ _ hne
  have hprod_pos :
      0 < orderedMinor
          (Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val) * A⁻¹ *
            Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val)) I Kset hIK * A.det :=
    hjac.symm ▸ hrhs_pos
  exact pos_of_mul_pos_left hprod_pos (le_of_lt hdet_pos)

end CheckerboardInverse

end Cslib.LinearAlgebra.TotalPositivity
