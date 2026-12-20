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
  subst hIk
  rw [orderedMinor, Finset.orderEmbOfFin_unique rfl hf_mem hf_mono,
    Finset.orderEmbOfFin_unique hIJ.symm hg_mem hg_mono]

/-- Ordered minors depend only on the row and column finsets, not on the equality proof. -/
theorem orderedMinor_congr {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) {I₁ I₂ : Finset (Fin m)} {J₁ J₂ : Finset (Fin n)}
    (hI : I₁ = I₂) (hJ : J₁ = J₂) (h₁ : I₁.card = J₁.card) (h₂ : I₂.card = J₂.card) :
    orderedMinor A I₁ J₁ h₁ = orderedMinor A I₂ J₂ h₂ := by
  subst hI hJ
  rfl

/-- The full ordered minor of a square matrix is its determinant. -/
theorem orderedMinor_univ {n : ℕ} (A : Matrix (Fin n) (Fin n) R) :
    orderedMinor A Finset.univ Finset.univ rfl = A.det :=
  orderedMinor_eq_det_of_strictMono A Finset.univ Finset.univ rfl (Fintype.card_fin n)
    (fun _ => Finset.mem_univ _) strictMono_id (fun _ => Finset.mem_univ _) strictMono_id

/-- The empty ordered minor of any matrix equals `1`. -/
theorem orderedMinor_eq_one_of_eq_empty {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) {I : Finset (Fin m)} {J : Finset (Fin n)}
    (hIJ : I.card = J.card) (hI : I = ∅) : orderedMinor M I J hIJ = 1 := by
  subst hI
  have : IsEmpty (Fin (∅ : Finset (Fin m)).card) := Finset.card_empty ▸ inferInstance
  exact Matrix.det_isEmpty

/-- Ordered minors commute with matrix transposition by swapping row and column index sets. -/
theorem orderedMinor_transpose {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (I : Finset (Fin n)) (J : Finset (Fin m))
    (hIJ : I.card = J.card) :
    orderedMinor M.transpose I J hIJ = orderedMinor M J I hIJ.symm := by
  rw [orderedMinor, ← Matrix.det_transpose, Matrix.transpose_submatrix]
  exact (orderedMinor_eq_det_of_strictMono M J I hIJ.symm hIJ.symm
    (J.orderEmbOfFin_mem hIJ.symm) (J.orderEmbOfFin hIJ.symm).strictMono
    (I.orderEmbOfFin_mem rfl) (I.orderEmbOfFin rfl).strictMono).symm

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
  rw [orderedMinor, Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
    Matrix.det_mul_eq_sum_powersetCard, ← Finset.univ_eq_attach]
  refine (Fintype.sum_equiv
    ⟨fun S => ⟨S.val, (Finset.mem_powersetCard.mp S.property).2⟩,
      fun s => ⟨s.val, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, s.property⟩⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun S => ?_).symm
  have hcard : S.val.card = I.card := (Finset.mem_powersetCard.mp S.property).2
  exact congrArg (_ * ·) <| orderedMinor_eq_det_of_strictMono B S.val J (hcard.trans hIJ) hcard
    (S.val.orderEmbOfFin_mem hcard) (S.val.orderEmbOfFin hcard).strictMono
    (J.orderEmbOfFin_mem hIJ.symm) (J.orderEmbOfFin hIJ.symm).strictMono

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
  exact Finset.single_le_sum
    (fun S _ => hnonneg S.val (Finset.mem_powersetCard.mp S.property).2.symm)
    (Finset.mem_attach _ ⟨S₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hIS.symm⟩⟩)

private theorem orderedMinor_diagonal_mul_diagonal {m n : ℕ}
    (M : Matrix (Fin m) (Fin n) R) (d₁ : Fin m → R) (d₂ : Fin n → R)
    (I : Finset (Fin m)) (J : Finset (Fin n)) (hIJ : I.card = J.card) :
    orderedMinor (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) I J hIJ =
      (∏ i ∈ I, d₁ i) * orderedMinor M I J hIJ * ∏ j ∈ J, d₂ j := by
  have hprod {p : ℕ} (S : Finset (Fin p)) (hS : S.card = I.card) (d : Fin p → R) :
      ∏ a : Fin I.card, (d ∘ S.orderEmbOfFin hS) a = ∏ i ∈ S, d i :=
    (Fintype.prod_equiv (S.orderIsoOfFin hS).toEquiv _ _ fun _ => rfl).trans
      (Finset.prod_coe_sort S d)
  rw [orderedMinor, show (Matrix.diagonal d₁ * M * Matrix.diagonal d₂).submatrix
      (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) =
      Matrix.diagonal (d₁ ∘ I.orderEmbOfFin rfl) *
        M.submatrix (I.orderEmbOfFin rfl) (J.orderEmbOfFin hIJ.symm) *
        Matrix.diagonal (d₂ ∘ J.orderEmbOfFin hIJ.symm) from
      Matrix.ext fun _ _ => by simp [Matrix.diagonal_mul, Matrix.mul_diagonal],
    Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal,
    hprod I rfl d₁, hprod J hIJ.symm d₂]
  rfl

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
  simpa [Fin.succAbove_zero, Fin.succAbove_last, Function.comp_def, Fin.castSucc_succ] using
    Cslib.ForMathlib.Matrix.desnanot_jacobi_succAbove A (i₀ := 0) (i₁ := Fin.last (k + 1))
      (j₀ := 0) (j₁ := Fin.last (k + 1)) Fin.last_pos Fin.last_pos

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
    (hM : IsTotallyPositive M) : IsTotallyPositive M.transpose :=
  fun I J hIJ hI => orderedMinor_transpose M I J hIJ ▸
    hM J I hIJ.symm (Finset.card_pos.mp (hIJ ▸ hI.card_pos))

/-- The transpose of a totally nonnegative matrix is totally nonnegative. -/
theorem IsTotallyNonnegative.transpose {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyNonnegative M) : IsTotallyNonnegative M.transpose :=
  fun I J hIJ => orderedMinor_transpose M I J hIJ ▸ hM J I hIJ.symm

/-- Simultaneously reversing both row and column order preserves total positivity. -/
theorem IsTotallyPositive.rev_submatrix {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyPositive (M.submatrix Fin.rev Fin.rev) := by
  intro I J hIJ hI
  let e {p} : Fin p ↪ Fin p := ⟨Fin.rev, Fin.rev_injective⟩
  have hI'J' : (I.map e).card = (J.map e).card := by simp [hIJ]
  rw [orderedMinor, ← Matrix.det_submatrix_equiv_self Fin.revPerm]
  convert hM (I.map e) (J.map e) hI'J' (Finset.Nonempty.map hI) using 1
  exact (orderedMinor_eq_det_of_strictMono M (I.map e) (J.map e) hI'J' (Finset.card_map _)
    (fun _ => Finset.mem_map_of_mem e (I.orderEmbOfFin_mem rfl _))
    (fun _ _ h => Fin.rev_lt_rev.mpr ((I.orderEmbOfFin rfl).strictMono (Fin.rev_lt_rev.mpr h)))
    (fun _ => Finset.mem_map_of_mem e (J.orderEmbOfFin_mem hIJ.symm _))
    (fun _ _ h =>
      Fin.rev_lt_rev.mpr ((J.orderEmbOfFin hIJ.symm).strictMono (Fin.rev_lt_rev.mpr h)))).symm

section StrictOrderedRing

variable [IsStrictOrderedRing R]

/-- Every totally positive matrix is totally nonnegative. -/
theorem IsTotallyPositive.isTotallyNonnegative {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) : IsTotallyNonnegative M :=
  fun I J hIJ => I.eq_empty_or_nonempty.elim
    (fun h => orderedMinor_eq_one_of_eq_empty M hIJ h ▸ zero_le_one)
    fun h => (hM I J hIJ h).le

/-- Products of totally nonnegative matrices are totally nonnegative for all dimensions. -/
theorem IsTotallyNonnegative.mul {m p n : ℕ} {A : Matrix (Fin m) (Fin p) R}
    {B : Matrix (Fin p) (Fin n) R} (hA : IsTotallyNonnegative A)
    (hB : IsTotallyNonnegative B) : IsTotallyNonnegative (A * B) :=
  fun I J hIJ => orderedMinor_mul A B I J hIJ ▸
    Finset.sum_nonneg fun S _ => mul_nonneg (hA I S.val _) (hB S.val J _)

/-- Products of totally positive matrices are totally positive under the sharp inner-dimension
bound `min m n ≤ p`. -/
theorem IsTotallyPositive.mul {m p n : ℕ} (hp : min m n ≤ p)
    {A : Matrix (Fin m) (Fin p) R} {B : Matrix (Fin p) (Fin n) R}
    (hA : IsTotallyPositive A) (hB : IsTotallyPositive B) : IsTotallyPositive (A * B) := by
  intro I J hIJ hI
  rw [orderedMinor_mul]
  have hle : I.card ≤ (Finset.univ : Finset (Fin p)).card :=
    (le_min (by simpa using Finset.card_le_univ I)
      (by simpa [← hIJ] using Finset.card_le_univ J)).trans (by simpa using hp)
  exact Finset.sum_pos (fun S _ => mul_pos (hA I S.val _ hI)
    (hB S.val J _
      (Finset.card_pos.mp ((Finset.mem_powersetCard.mp S.property).2.symm ▸ hI.card_pos))))
    (Finset.attach_nonempty_iff.mpr (Finset.powersetCard_nonempty.mpr hle))

/-- Scaling rows and columns by strictly positive diagonal matrices preserves total positivity. -/
theorem IsTotallyPositive.diagonal_mul_diagonal {m n : ℕ} {M : Matrix (Fin m) (Fin n) R}
    (hM : IsTotallyPositive M) {d₁ : Fin m → R} {d₂ : Fin n → R}
    (hd₁ : ∀ i, 0 < d₁ i) (hd₂ : ∀ j, 0 < d₂ j) :
    IsTotallyPositive (Matrix.diagonal d₁ * M * Matrix.diagonal d₂) :=
  fun I J hIJ hI => (orderedMinor_diagonal_mul_diagonal M d₁ d₂ I J hIJ).symm ▸
    mul_pos (mul_pos (Finset.prod_pos fun _ _ => hd₁ _) (hM I J hIJ hI))
      (Finset.prod_pos fun _ _ => hd₂ _)

end StrictOrderedRing

/-- Sharpness of `min m n ≤ p` in `IsTotallyPositive.mul`: there exist totally positive `2 × 1`
and `1 × 2` matrices over `ℚ` whose product is not totally positive. -/
theorem exists_isTotallyPositive_mul_not_of_lt :
    ∃ (A : Matrix (Fin 2) (Fin 1) ℚ) (B : Matrix (Fin 1) (Fin 2) ℚ),
      IsTotallyPositive A ∧ IsTotallyPositive B ∧ ¬ IsTotallyPositive (A * B) := by
  have htp {m n} (h1 : m = 1 ∨ n = 1) :
      IsTotallyPositive (Matrix.of fun (_ : Fin m) (_ : Fin n) => (1 : ℚ)) := fun I J hIJ hI => by
    have hcard : I.card = 1 := le_antisymm
      (h1.elim (fun h => by simpa [h] using Finset.card_le_univ I)
        fun h => by simpa [h, ← hIJ] using Finset.card_le_univ J) hI.card_pos
    rw [orderedMinor, ← Matrix.det_submatrix_equiv_self (finCongr hcard).symm, Matrix.det_fin_one]
    exact zero_lt_one
  refine ⟨_, _, htp (.inr rfl), htp (.inl rfl), fun h => ?_⟩
  have h0 := h Finset.univ Finset.univ rfl Finset.univ_nonempty
  rw [orderedMinor_univ] at h0
  simp [Matrix.det_fin_two, Matrix.mul_apply] at h0

end TotalPositivity

/-! ### 4. Checkerboard inverse preservation -/

section CheckerboardInverse

/-- Every square totally positive matrix over an ordered field is nonsingular and its
checkerboard-signed inverse `J * A⁻¹ * J` is totally positive. -/
theorem IsTotallyPositive.checkerboard_inv {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {n : ℕ} {A : Matrix (Fin n) (Fin n) K}
    (hA : IsTotallyPositive A) :
    IsUnit A.det ∧
      IsTotallyPositive
        (Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val) * A⁻¹ *
          Matrix.diagonal (fun i : Fin n => (-1 : K) ^ i.val)) := by
  have hdet_pos : 0 < A.det := match n with
    | 0 => (Matrix.det_isEmpty (A := A)).symm ▸ zero_lt_one
    | _ + 1 => orderedMinor_univ A ▸ hA Finset.univ Finset.univ rfl Finset.univ_nonempty
  refine ⟨hdet_pos.ne'.isUnit, fun I Kset hIK _ => pos_of_mul_pos_left ?_ hdet_pos.le⟩
  have hsq (m : ℕ) : (-1 : K) ^ m * (-1 : K) ^ m = 1 := by simp [← mul_pow]
  rw [orderedMinor_diagonal_mul_diagonal, orderedMinor,
    Cslib.ForMathlib.Matrix.det_submatrix_orderEmbOfFin_inv_fin hdet_pos.ne' I Kset hIK,
    Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, pow_add]
  convert Ksetᶜ.eq_empty_or_nonempty.elim
    (fun h => orderedMinor_eq_one_of_eq_empty A _ h ▸ zero_lt_one)
    (hA Ksetᶜ Iᶜ (by rw [Finset.card_compl, Finset.card_compl, hIK])) using 1
  rw [orderedMinor]
  grind [inv_mul_cancel₀ hdet_pos.ne']

end CheckerboardInverse

end Cslib.LinearAlgebra.TotalPositivity
