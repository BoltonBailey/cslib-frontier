/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Pfaffian of alternating matrices and Cayley's identity)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Pfaffian.Wick
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Pfaffian of an alternating matrix and Cayley's identity

Defines the Pfaffian `Cslib.ForMathlib.Matrix.pfaffian` of a `(2 * m) × (2 * m)` matrix over any
commutative ring `R` via the Wick expansion `Cslib.Pfaffian.wick` along `List.finRange (2 * m)`, and
proves:

1. **Cayley's identity (`Cslib.ForMathlib.Matrix.pfaffian_sq`)**: for every alternating matrix `A`
   (`Aᵀ = -A` and `∀ i, A i i = 0`) over every commutative ring `R` (including characteristic `2`),
   `pfaffian A ^ 2 = A.det` [Cayley1849].
2. **Standard symplectic block matrix (`Matrix.stdSkew`)**: `Matrix.pfaffian_stdSkew` proves
   `pfaffian (Matrix.stdSkew m) = 1`.
3. **Congruence and functoriality**: `Cslib.ForMathlib.Matrix.pfaffian_map` and
   `Cslib.ForMathlib.Matrix.pfaffian_submatrix_perm` lift `Cslib.Pfaffian.map_wick` and
   `Cslib.Pfaffian.wick_ofFn_comp_perm` to matrices.

## Main definitions

* `Cslib.ForMathlib.Matrix.pfaffian`: the Pfaffian of a `(2 * m) × (2 * m)` matrix over any
  `[CommRing R]`, defined via `Cslib.Pfaffian.wick`.
* `Matrix.stdSkew`: block-diagonal `[[0, 1], [-1, 0]]` alternating matrix of order `2 * m`.

## Main results

* `Matrix.pfaffian_zero`: the Pfaffian of a `0 × 0` matrix is `1`.
* `Cslib.ForMathlib.Matrix.pfaffian_map`: `pfaffian` commutes with ring homomorphisms.
* `Cslib.ForMathlib.Matrix.pfaffian_submatrix_perm`: congruent permutation scales `pfaffian` by the
  permutation sign.
* `Matrix.pfaffian_stdSkew`: `pfaffian (Matrix.stdSkew m) = 1`.
* `Matrix.skewPerturb`, `Matrix.skewPerturb_pfaffian_recurrence`: polynomial perturbation and
  quadratic recurrence for `J_{2m} + X • B`.
* `Matrix.lagrangePolyInt`: division-free `N!`-scaled integer Lagrange basis polynomials.
* `Cslib.ForMathlib.Matrix.pfaffian_sq`: `pfaffian A ^ 2 = A.det` for alternating matrices over
  every `CommRing`.

## References

* [A. Cayley, *Sur les déterminants gauches*][Cayley1849]
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Equiv Equiv.Perm

/-! ### Definition and basic properties via `Cslib.Pfaffian.wick` -/

/-- The Pfaffian of a `(2 * m) × (2 * m)` matrix over any commutative ring `R`, defined as the
Wick expansion (`Cslib.Pfaffian.wick`) along `List.finRange (2 * m)`. -/
@[expose] def pfaffian {R : Type*} [CommRing R] {m : ℕ}
    (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) : R :=
  Cslib.Pfaffian.wick (fun i j => A i j) (List.finRange (2 * m))

/-- `Cslib.ForMathlib.Matrix.pfaffian` commutes with every ring homomorphism. -/
theorem pfaffian_map {R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (f : R →+* S) (A : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    pfaffian (A.map f) = f (pfaffian A) :=
  (Cslib.Pfaffian.map_wick f (fun i j => A i j) (List.finRange (2 * m))).symm

private theorem skew_apply {R : Type*} [Neg R] {n : Type*} {A : Matrix n n R}
    (hA : Aᵀ = -A) (x y : n) : A y x = -A x y := by
  simpa only [transpose_apply, Matrix.neg_apply] using congrFun (congrFun hA x) y

/-- Congruent permutation of rows and columns scales the Pfaffian of a skew-symmetric matrix by
the sign of the permutation. -/
theorem pfaffian_submatrix_perm {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A)
    (σ : Perm (Fin (2 * m))) :
    pfaffian (A.submatrix σ σ) = (Perm.sign σ : ℤ) * pfaffian A := by
  unfold pfaffian
  rw [show (fun x y => A.submatrix σ σ x y) = fun x y => A (σ x) (σ y) from rfl,
    ← Cslib.Pfaffian.wick_map (fun x y => A x y) σ, ← List.ofFn_id (n := 2 * m), List.map_ofFn]
  exact Cslib.Pfaffian.wick_ofFn_comp_perm (skew_apply hA) id σ

end Cslib.ForMathlib.Matrix

namespace Matrix

open Equiv Equiv.Perm Finset Cslib.ForMathlib.Matrix Cslib.Pfaffian

/-- `Cslib.ForMathlib.Matrix.pfaffian` of the empty `0 × 0` matrix is `1`. -/
@[simp] theorem pfaffian_zero {R : Type*} [CommRing R]
    (A : Matrix (Fin (2 * 0)) (Fin (2 * 0)) R) : pfaffian A = 1 :=
  Cslib.Pfaffian.wick_nil _

/-! ### Block-diagonal expansion and standard symplectic matrix `stdSkew` -/

private def shiftTwo {m : ℕ} (k : Fin (2 * m)) : Fin (2 * (m + 1)) := ⟨k.val + 2, by omega⟩

private theorem finRange_two_mul_succ (m : ℕ) :
    List.finRange (2 * (m + 1)) =
      ⟨0, by omega⟩ :: ⟨1, by omega⟩ :: (List.finRange (2 * m)).map shiftTwo := by
  refine List.ext_getElem (by simp [Nat.mul_add]) fun idx _ _ => ?_
  rcases idx with _ | _ | idx <;> simp [shiftTwo]

private theorem pfaffian_blockDiag {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) R}
    (h0 : ∀ k : Fin (2 * m), A ⟨0, by omega⟩ (shiftTwo k) = 0) :
    pfaffian A = A ⟨0, by omega⟩ ⟨1, by omega⟩ * pfaffian (A.submatrix shiftTwo shiftTwo) := by
  unfold pfaffian
  rw [finRange_two_mul_succ, Cslib.Pfaffian.wick_cons, Cslib.Pfaffian.contract_cons,
    Cslib.Pfaffian.contract_eq_zero _ _ fun y hy => by
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 hy
      exact h0 k,
    sub_zero, Cslib.Pfaffian.wick_map]
  rfl

/-- The standard block-diagonal alternating matrix `J_{2m}` with `2 × 2` blocks
`[[0, 1], [-1, 0]]`. -/
@[expose] def stdSkew {R : Type*} [CommRing R] (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) R :=
  Matrix.of fun i j =>
    if i.val % 2 = 0 ∧ j.val = i.val + 1 then 1
    else if j.val % 2 = 0 ∧ i.val = j.val + 1 then -1
    else 0

theorem stdSkew_transpose {R : Type*} [CommRing R] (m : ℕ) :
    (stdSkew (R := R) m)ᵀ = -stdSkew m := by
  ext i j
  simp only [transpose_apply, Matrix.neg_apply, stdSkew, of_apply]
  split_ifs <;> first | omega | simp

theorem stdSkew_diag {R : Type*} [CommRing R] (m : ℕ) (i : Fin (2 * m)) :
    stdSkew (R := R) m i i = 0 := by
  simp only [stdSkew, of_apply]
  split_ifs <;> first | rfl | omega

/-- The Pfaffian of the standard symplectic block matrix `stdSkew m` is `1`. -/
@[simp] theorem pfaffian_stdSkew {R : Type*} [CommRing R] (m : ℕ) :
    pfaffian (stdSkew (R := R) m) = 1 := by
  induction m with
  | zero => exact pfaffian_zero _
  | succ m ih =>
    rw [pfaffian_blockDiag fun k => by
      simp only [stdSkew, of_apply, shiftTwo]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]]
    have hsub : (stdSkew (R := R) (m + 1)).submatrix shiftTwo shiftTwo = stdSkew m := by
      ext i j
      simp only [submatrix_apply, stdSkew, of_apply, shiftTwo, Nat.add_mod_right]
      split_ifs <;> first | rfl | omega
    rw [hsub, ih, mul_one]
    simp only [stdSkew, of_apply]
    norm_num

/-! ### Cayley's identity `pfaffian A ^ 2 = A.det` -/

private theorem det_schur_two {F : Type*} [Field F] {m : ℕ}
    {A : Matrix (Fin (2 * (m + 1))) (Fin (2 * (m + 1))) F}
    (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) (ha : A ⟨0, by omega⟩ ⟨1, by omega⟩ ≠ 0) :
    A.det = A ⟨0, by omega⟩ ⟨1, by omega⟩ ^ 2 *
      (Matrix.of fun r s : Fin (2 * m) =>
        A (shiftTwo r) (shiftTwo s) +
          (A ⟨1, by omega⟩ (shiftTwo r) * A ⟨0, by omega⟩ (shiftTwo s) -
            A ⟨0, by omega⟩ (shiftTwo r) * A ⟨1, by omega⟩ (shiftTwo s)) /
            A ⟨0, by omega⟩ ⟨1, by omega⟩).det := by
  let e := (finCongr (by omega : 2 * (m + 1) = 2 + 2 * m)).trans finSumFinEquiv.symm
  have he (x) : e.symm x = Sum.elim (fun i : Fin 2 => ⟨i.val, by omega⟩) shiftTwo x :=
    Fin.ext (by rcases x with i | s <;> simp [e, finSumFinEquiv, shiftTwo])
  set a := A ⟨0, by omega⟩ ⟨1, by omega⟩
  have h11 : (A.reindex e e).toBlocks₁₁ = !![0, a; -a, 0] := Matrix.ext fun i j => by
    fin_cases i <;> fin_cases j <;>
      simp [toBlocks₁₁, reindex_apply, he, hdiag, skew_apply hA 0 1, a]
  let : Invertible (!![(0 : F), a; -a, 0]) := invertibleOfLeftInverse _ !![0, -a⁻¹; a⁻¹, 0] <|
    Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> simp [ha]
  rw [← Matrix.det_reindex_self e A, ← Matrix.fromBlocks_toBlocks (A.reindex e e), h11,
    Matrix.det_fromBlocks₁₁, Matrix.det_fin_two]
  refine congrArg₂ (· * ·) (by simp [sq]) (congrArg Matrix.det (Matrix.ext fun r s => ?_))
  simp [Matrix.mul_apply, toBlocks₂₂, toBlocks₂₁, toBlocks₁₂, reindex_apply, Fin.sum_univ_two, he,
    show ⅟!![(0 : F), a; -a, 0] = !![0, -a⁻¹; a⁻¹, 0] from rfl, skew_apply hA 0 (shiftTwo r),
    skew_apply hA 1 (shiftTwo r), div_eq_mul_inv]
  ring

private theorem pfaffian_sq_of_field {F : Type*} [Field F] :
    ∀ {m : ℕ} (A : Matrix (Fin (2 * m)) (Fin (2 * m)) F),
      Aᵀ = -A → (∀ i, A i i = 0) → pfaffian A ^ 2 = A.det
  | 0, A, _, _ => by simp [pfaffian_zero]
  | m + 1, A, hA, hdiag => by
    let i0 : Fin (2 * (m + 1)) := ⟨0, by omega⟩
    let i1 : Fin (2 * (m + 1)) := ⟨1, by omega⟩
    by_cases hrow : ∀ j, A i0 j = 0
    · rw [pfaffian_blockDiag (fun k => hrow (shiftTwo k)), hrow i1, zero_mul, zero_pow two_ne_zero,
        Matrix.det_eq_zero_of_row_eq_zero i0 hrow]
    · obtain ⟨j₀, hj₀⟩ := not_forall.mp hrow
      let sw : Perm (Fin (2 * (m + 1))) := Equiv.swap i1 j₀
      let A₁ := A.submatrix sw sw
      let a₁ (x y : Fin (2 * (m + 1))) : F := A₁ x y
      have hA₁_skew : A₁ᵀ = -A₁ := (Matrix.transpose_submatrix _ _ _).trans (hA ▸ rfl)
      have hA₁_diag : ∀ i, A₁ i i = 0 := fun i => hdiag (sw i)
      have ha : A₁ i0 i1 ≠ 0 := by
        have h01 : i0 ≠ i1 := Fin.ne_of_val_ne Nat.zero_ne_one
        simpa only [A₁, submatrix_apply, sw, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne h01 (Ne.symm fun h => hj₀ (h ▸ hdiag _))] using hj₀
      set a : F := A₁ i0 i1
      let S' (x y) : F := a₁ x y + (a₁ i1 x * a₁ i0 y - a₁ i0 x * a₁ i1 y) / a
      let S := Matrix.of fun r s : Fin (2 * m) => S' (shiftTwo r) (shiftTwo s)
      have hpf_ind : ∀ xs, a * wick S' xs = wick a₁ (i0 :: i1 :: xs) := fun xs => by
        induction xs using (measure List.length).wf.induction with
        | h xs ih =>
          rcases xs with _ | ⟨x, ys⟩
          · simp [a, a₁]
          · let σ (z) : F := ∑ k : Fin ys.length,
              (-1 : F) ^ (k : ℕ) * a₁ z ys[k] * wick a₁ (i0 :: i1 :: ys.eraseIdx k)
            have hexp (z) : σ z = wick a₁ (z :: i0 :: i1 :: ys) -
                a₁ z i0 * wick a₁ (i1 :: ys) + a₁ z i1 * wick a₁ (i0 :: ys) := by
              rw [wick_cons, contract_cons, contract_cons, contract_eq_sum]
              ring
            refine mul_left_cancel₀ ha ?_
            rw [wick_cons_eq_sum, Finset.mul_sum, Finset.mul_sum]
            trans a * σ x + a₁ i1 x * σ i0 - a₁ i0 x * σ i1
            · simp only [σ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [show a * (a * ((-1 : F) ^ (k : ℕ) * S' x ys[k] * wick S' (ys.eraseIdx k))) =
                  (-1 : F) ^ (k : ℕ) * (a * S' x ys[k]) * (a * wick S' (ys.eraseIdx k)) by ring,
                ih (ys.eraseIdx k) (by
                  change (ys.eraseIdx k).length < ys.length + 1
                  rw [List.length_eraseIdx_of_lt k.isLt]
                  omega)]
              simp only [S', mul_add, mul_div_cancel₀ _ ha]
              ring
            · have hnd (z) (hz : z = i0 ∨ z = i1) : wick a₁ (z :: i0 :: i1 :: ys) = 0 :=
                wick_eq_zero_of_not_nodup (skew_apply hA₁_skew) hA₁_diag
                  (by rcases hz with rfl | rfl <;> simp)
              rw [hexp x, hexp i0, hexp i1, hnd i0 (.inl rfl), hnd i1 (.inr rfl),
                show wick a₁ (x :: i0 :: i1 :: ys) = wick a₁ (i0 :: i1 :: x :: ys) by
                  simpa using wick_swap_blocks (k := a₁) (skew_apply hA₁_skew) [] [x] [i0, i1] ys]
              simp only [a₁, hA₁_diag, skew_apply hA₁_skew i0 i1, skew_apply hA₁_skew i0 x,
                skew_apply hA₁_skew i1 x, a]
              ring
      rw [show pfaffian A ^ 2 = pfaffian A₁ ^ 2 by
            simp [A₁, pfaffian_submatrix_perm hA sw, mul_pow, ← Int.cast_pow,
              ← Units.val_pow_eq_pow_val, Int.units_sq],
        ← Matrix.det_submatrix_equiv_self sw A,
        show pfaffian A₁ = a * pfaffian S by
          simpa only [pfaffian, finRange_two_mul_succ, wick_map, S, of_apply, a₁] using
            (hpf_ind ((List.finRange (2 * m)).map shiftTwo)).symm,
        det_schur_two hA₁_skew hA₁_diag ha, mul_pow, pfaffian_sq_of_field S
          (Matrix.ext fun r s => by
            simp only [transpose_apply, Matrix.neg_apply, S, of_apply, S', a₁,
              skew_apply hA₁_skew (shiftTwo r) (shiftTwo s), div_eq_mul_inv]
            ring)
          (fun r => by
            simp only [S, of_apply, S', a₁, hA₁_diag]
            ring)]

end Matrix

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

/-- **Cayley's Pfaffian identity** [Cayley1849]: for every alternating `(2 * m) × (2 * m)` matrix
`A` (`Aᵀ = -A` and `∀ i, A i i = 0`) over any commutative ring `R` (including characteristic `2`),
`pfaffian A ^ 2 = A.det`. -/
theorem pfaffian_sq {R : Type*} [CommRing R] {m : ℕ}
    {A : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hA : Aᵀ = -A) (hdiag : ∀ i, A i i = 0) :
    pfaffian A ^ 2 = A.det := by
  let σ := Fin (2 * m) × Fin (2 * m)
  let G : Matrix (Fin (2 * m)) (Fin (2 * m)) (MvPolynomial σ ℤ) :=
    Matrix.of fun i j =>
      if i < j then MvPolynomial.X (i, j) else if j < i then -MvPolynomial.X (j, i) else 0
  have hG_skew : Gᵀ = -G := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [G, hij, hij.not_gt]
    · simp [G]
    · simp [G, hji, hji.not_gt]
  let K := FractionRing (MvPolynomial σ ℤ)
  let ι : MvPolynomial σ ℤ →+* K := algebraMap (MvPolynomial σ ℤ) K
  have hK : pfaffian (G.map ι) ^ 2 = (G.map ι).det :=
    _root_.Matrix.pfaffian_sq_of_field (G.map ι)
      (Matrix.ext fun i j => by simp [← map_neg, skew_apply hG_skew i j])
      (fun i => by simp [G])
  have hG_id : pfaffian G ^ 2 = G.det := IsFractionRing.injective (MvPolynomial σ ℤ) K <| by
    rw [map_pow, ← pfaffian_map, RingHom.map_det]
    exact hK
  let ev : MvPolynomial σ ℤ →+* R := MvPolynomial.eval₂Hom (Int.castRingHom R) fun p => A p.1 p.2
  have hmapG : G.map ev = A := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [G, ev, hij]
    · simp [G, hdiag]
    · simp [G, ev, hji, hji.not_gt, skew_apply hA j i]
  have hres := congrArg ev hG_id
  simpa only [map_pow, ← pfaffian_map, RingHom.map_det, hmapG,
    show ev.mapMatrix G = A from hmapG] using hres

end Cslib.ForMathlib.Matrix

namespace Matrix

open Equiv Equiv.Perm Finset Cslib.ForMathlib.Matrix Cslib.Pfaffian


/-! ### Section 4: Univariate polynomial square-root recurrence for `det(stdSkew m + X • B)` -/

/-- Univariate skew perturbation `J_{2m} + X • B` over `Polynomial R`. -/
@[expose] noncomputable def skewPerturb {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) (Polynomial R) :=
  (stdSkew (R := R) m).map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C

theorem skewPerturb_pfaffian_sq {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : Bᵀ = -B) (hdiag : ∀ i, B i i = 0) :
    pfaffian (skewPerturb B) ^ 2 = (skewPerturb B).det := by
  refine pfaffian_sq (Matrix.ext fun i j => ?_)
    (fun i => by simp [skewPerturb, stdSkew_diag, hdiag])
  simp only [skewPerturb, transpose_apply, Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.neg_apply, skew_apply (stdSkew_transpose (R := R) m) i j,
    skew_apply hB i j, map_neg]
  ring

theorem skewPerturb_pfaffian_coeff_zero {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (pfaffian (skewPerturb B)).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom,
    ← pfaffian_map (Polynomial.evalRingHom (0 : R)),
    show (skewPerturb B).map (Polynomial.evalRingHom (0 : R)) = stdSkew m from
      Matrix.ext fun i j => by simp [skewPerturb],
    pfaffian_stdSkew]

/-- The degree-`m` coefficient of `pfaffian (skewPerturb B)` is `pfaffian B`. -/
theorem skewPerturb_pfaffian_coeff_top {R : Type*} [CommRing R] {m : ℕ}
    (B : Matrix (Fin (2 * m)) (Fin (2 * m)) R) :
    (pfaffian (skewPerturb B)).coeff m = pfaffian B := by
  let b (i j : Fin (2 * m)) : R := B i j
  let j0 (r s : Fin (2 * m)) : R := stdSkew m r s
  have hpw : ∀ (xs : List (Fin (2 * m))) (P : List (Fin (2 * m)) → Polynomial R),
      (∀ s, s.length < xs.length → (P s).coeff m = 0) →
      (partialWick (fun i j => Polynomial.C (j0 i j)) P xs).coeff m = (P xs).coeff m := fun xs => by
    induction xs using (measure List.length).wf.induction with
    | h xs ih =>
      intro P hP
      rcases xs with _ | ⟨x, xs⟩
      · rw [partialWick_nil]
      · rw [partialWick_cons, Polynomial.coeff_add,
          ih xs (Nat.lt_succ_self _) _ fun s hs => hP (x :: s) (Nat.succ_lt_succ hs),
          contract_eq_sum]
        have hsum : (∑ i : Fin xs.length,
            (-1 : Polynomial R) ^ (i : ℕ) * Polynomial.C (j0 x xs[i]) *
            partialWick (fun i j => Polynomial.C (j0 i j)) P (xs.eraseIdx i)).coeff m = 0 := by
          rw [← Polynomial.lcoeff_apply, map_sum]
          refine Finset.sum_eq_zero fun i _ => ?_
          have hlt : (xs.eraseIdx i).length < (x :: xs).length := by
            simp only [List.length_eraseIdx, i.isLt, ↓reduceIte, List.length_cons]; omega
          rw [Polynomial.lcoeff_apply,
            show (-1 : Polynomial R) ^ (i : ℕ) * Polynomial.C (j0 x xs[i]) *
                partialWick (fun i j => Polynomial.C (j0 i j)) P (xs.eraseIdx i) =
              Polynomial.C ((-1 : R) ^ (i : ℕ) * j0 x xs[i]) *
                partialWick (fun i j => Polynomial.C (j0 i j)) P (xs.eraseIdx i) by
              simp only [map_mul, map_pow, map_neg, map_one],
            Polynomial.coeff_C_mul, ih _ hlt P fun s hs => hP s (hs.trans hlt), hP _ hlt, mul_zero]
        rw [hsum, add_zero]
  have hadd : pfaffian (skewPerturb B) = partialWick (fun i j => Polynomial.C (j0 i j))
      (fun s => Polynomial.X ^ (s.length / 2) * Polynomial.C (wick b s))
      (List.finRange (2 * m)) := by
    unfold pfaffian
    rw [show (fun i j => skewPerturb B i j) =
        fun i j => Polynomial.C (j0 i j) + Polynomial.X * Polynomial.C (b i j) from
      funext₂ fun i j => by simp [skewPerturb, b, j0], wick_add]
    congr 1
    funext s
    rw [wick_const_mul, ← map_wick Polynomial.C]
  rw [hadd, hpw _ _ fun s hs => ?_, List.length_finRange, Nat.mul_div_right m two_pos,
    Polynomial.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, Polynomial.coeff_C_zero,
    pfaffian]
  rw [List.length_finRange] at hs
  rw [Polynomial.coeff_X_pow_mul', ite_eq_left (by omega), Polynomial.coeff_C,
    ite_eq_right (by omega)]

/-- The quadratic coefficient recurrence for `Q = pfaffian (skewPerturb B)` and
`P = (skewPerturb B).det`: `2 * Q.coeff j + ∑ i ∈ Ico 1 j, Q.coeff i * Q.coeff (j - i) =
P.coeff j` for every `j ≥ 1`. -/
theorem skewPerturb_pfaffian_recurrence {R : Type*} [CommRing R] {m : ℕ}
    {B : Matrix (Fin (2 * m)) (Fin (2 * m)) R} (hB : Bᵀ = -B) (hdiag : ∀ i, B i i = 0)
    {j : ℕ} (hj : 1 ≤ j) :
    2 * (pfaffian (skewPerturb B)).coeff j +
      ∑ i ∈ Finset.Ico 1 j, (pfaffian (skewPerturb B)).coeff i *
        (pfaffian (skewPerturb B)).coeff (j - i) =
      (skewPerturb B).det.coeff j := by
  set Q := pfaffian (skewPerturb B)
  have hsq : Q * Q = (skewPerturb B).det := by rw [← sq]; exact skewPerturb_pfaffian_sq hB hdiag
  rw [← hsq, Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => Q.coeff a * Q.coeff b) j,
    Finset.sum_range_succ, Nat.sub_self]
  conv_rhs => rw [← Nat.sub_add_cancel hj, Finset.sum_range_succ']
  rw [Nat.sub_add_cancel hj, Nat.sub_zero, skewPerturb_pfaffian_coeff_zero B, one_mul, mul_one,
    Finset.sum_Ico_eq_sum_range,
    Finset.sum_congr rfl fun x _ => show Q.coeff (x + 1) * Q.coeff (j - (x + 1)) =
      Q.coeff (1 + x) * Q.coeff (j - (1 + x)) by rw [add_comm x 1]]
  ring


/-! ### Section 5: Division-free `N!`-scaled integer Lagrange interpolation -/

/-- The `N!`-scaled integer Lagrange basis polynomial on `{0, …, N}` for node `r ≤ N`:
`(-1) ^ (N - r) * choose N r * ∏ s ∈ (range (N + 1)).erase r, (X - C s)`. -/
@[expose] noncomputable def lagrangePolyInt (N r : ℕ) : Polynomial ℤ :=
  Polynomial.C ((-1 : ℤ) ^ (N - r) * (Nat.choose N r : ℤ)) *
    ∏ s ∈ (Finset.range (N + 1)).erase r, (Polynomial.X - Polynomial.C (s : ℤ))

theorem eval_lagrangePolyInt_of_ne {N r k : ℕ} (hk : k ≤ N) (hne : k ≠ r) :
    (lagrangePolyInt N r).eval (k : ℤ) = 0 := by
  simp [lagrangePolyInt, Polynomial.eval_prod,
    Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hne, Finset.mem_range.2 (Nat.lt_succ_of_le hk)⟩)]

theorem eval_lagrangePolyInt_self {N r : ℕ} (hr : r ≤ N) :
    (lagrangePolyInt N r).eval (r : ℤ) = (N.factorial : ℤ) := by
  unfold lagrangePolyInt
  have hsplit : (Finset.range (N + 1)).erase r = Finset.range r ∪ Finset.Ico (r + 1) (N + 1) := by
    ext s
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range r) (Finset.Ico (r + 1) (N + 1)) :=
    Finset.disjoint_left.2 fun s hs1 hs2 => by
      simp only [Finset.mem_range, Finset.mem_Ico] at hs1 hs2
      omega
  have hleft : ∏ s ∈ Finset.range r, ((r : ℤ) - s) = r.factorial := by
    rw [← Finset.prod_range_add_one_eq_factorial, Nat.cast_prod, ← Finset.prod_range_reflect]
    exact Finset.prod_congr rfl fun s hs => by have := Finset.mem_range.1 hs; omega
  have hright : ∏ s ∈ Finset.Ico (r + 1) (N + 1), ((r : ℤ) - s) =
      (-1 : ℤ) ^ (N - r) * (N - r).factorial := by
    rw [Finset.prod_Ico_eq_prod_range, Nat.succ_sub_succ_eq_sub,
      Finset.prod_congr rfl fun k _ => show (r : ℤ) - (r + 1 + k : ℕ) = -((k + 1 : ℕ) : ℤ) by
        push_cast; ring,
      Finset.prod_neg, Finset.card_range, ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hchoose : (Nat.choose N r : ℤ) * r.factorial * (N - r).factorial = N.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, hsplit, Finset.prod_union hdisj, hleft, hright]
  rw [show (-1 : ℤ) ^ (N - r) * (Nat.choose N r : ℤ) *
        (r.factorial * ((-1 : ℤ) ^ (N - r) * (N - r).factorial)) =
      ((-1 : ℤ) ^ (N - r) * (-1 : ℤ) ^ (N - r)) *
        ((Nat.choose N r : ℤ) * r.factorial * (N - r).factorial) by ring,
    ← mul_pow, hchoose]
  simp

/-- **Division-free `N!`-scaled integer Lagrange interpolation**: for every integer polynomial `P`
of degree at most `N`, `∑ r ∈ range (N + 1), C (P.eval r) * lagrangePolyInt N r = C N! * P`. -/
theorem sum_lagrangePolyInt_eq_factorial_mul {N : ℕ} {P : Polynomial ℤ}
    (hP : P.natDegree ≤ N) :
    ∑ r ∈ Finset.range (N + 1), Polynomial.C (P.eval (r : ℤ)) * lagrangePolyInt N r =
      Polynomial.C (N.factorial : ℤ) * P := by
  let D : Polynomial ℤ :=
    (∑ r ∈ Finset.range (N + 1), Polynomial.C (P.eval (r : ℤ)) * lagrangePolyInt N r) -
      Polynomial.C (N.factorial : ℤ) * P
  suffices hD : D = 0 from sub_eq_zero.1 hD
  by_contra hne
  have hdegD : D.natDegree ≤ N := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le
      (Polynomial.natDegree_sum_le_of_forall_le _ _ fun r hr => ?_)
      ((Polynomial.natDegree_C_mul_le _ _).trans hP))
    refine (Polynomial.natDegree_C_mul_le _ _).trans
      ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_))
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.card_erase_of_mem hr, Finset.card_range, Nat.add_sub_cancel, le_refl]
  have hsub : ((Finset.range (N + 1)).image (Nat.cast : ℕ → ℤ)).val ⊆ D.roots := by
    intro z hz
    rw [Finset.mem_val, Finset.mem_image] at hz
    obtain ⟨k, hk, rfl⟩ := hz
    have hkN : k ≤ N := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
    rw [Polynomial.mem_roots hne, Polynomial.IsRoot.def]
    change Polynomial.evalRingHom (k : ℤ) D = 0
    simp only [D, map_sub, map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [Finset.sum_eq_single k
      (fun r _ hrk => by rw [eval_lagrangePolyInt_of_ne hkN hrk.symm, mul_zero])
      (fun h => absurd hk h), eval_lagrangePolyInt_self hkN, mul_comm, sub_self]
  have hcard := (Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).2 hsub)).trans
    (Polynomial.card_roots' D)
  rw [Finset.card_val, Finset.card_image_of_injective _ Nat.cast_injective,
    Finset.card_range] at hcard
  omega

/-- Coefficient form of `N!`-scaled integer Lagrange interpolation. -/
theorem sum_eval_mul_coeff_lagrangePolyInt {N : ℕ} {P : Polynomial ℤ}
    (hP : P.natDegree ≤ N) (j : ℕ) :
    ∑ r ∈ Finset.range (N + 1), P.eval (r : ℤ) * (lagrangePolyInt N r).coeff j =
      (N.factorial : ℤ) * P.coeff j := by
  have h := congrArg (Polynomial.lcoeff ℤ j) (sum_lagrangePolyInt_eq_factorial_mul hP)
  rw [map_sum] at h
  simpa only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul] using h


end Matrix
