/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import CslibFrontier.Foundations.Data.Polynomial.LagrangeEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-!
# Moore Determinants and Ore `q`-Linearized Subspace Polynomials

Pure-algebra (`assert_not_exists Real`, `assert_not_exists Complex`) formalization of E. H. Moore's
(1896) general all-`q` determinant formula and `F`-linear independence criterion together with
Ø. Ore's (1933) `q`-linearized subspace-vanishing and affine-coset polynomials over arbitrary
finite-field extensions `L / F` [Ore1933], [LidlNiederreiter1997].

Cross-references: `CslibFrontier.Foundations.LinearAlgebra.Matrix.Moore` and
`CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial` treat only characteristic-`2`
(`2 ^ j`) exponents.

## Main definitions

* `Cslib.FieldTheory.OreStickelberger.oreMooreMatrix`: general all-`q` Moore matrix
  `(v j ^ (|F| ^ i))_{i, j}`.
* `Cslib.FieldTheory.OreStickelberger.subspaceVanishingPoly`: `q`-linearized vanishing polynomial
  `∏ u : U, (X - C u.val)` of a finite `F`-subspace `U ≤ L`.

## Main results

* `Cslib.FieldTheory.OreStickelberger.det_oreMooreMatrix`: E. H. Moore's (1896) product formula for
  `(oreMooreMatrix F v).det`.
* `Cslib.FieldTheory.OreStickelberger.linearIndependent_iff_det_oreMooreMatrix_ne_zero`:
  `F`-linear independence of `v : Fin n → L` iff `(oreMooreMatrix F v).det ≠ 0`.
* `Cslib.FieldTheory.OreStickelberger.subspaceVanishingPoly_spec`: monicity, degree, `q`-power
  support, and exact zero locus `U` of `subspaceVanishingPoly F U`.
* `Cslib.FieldTheory.OreStickelberger.eval_subspaceVanishingPoly_linear`: `F`-linearity of
  evaluating `subspaceVanishingPoly F U`.
* `Cslib.FieldTheory.OreStickelberger.prod_sub_affineCoset_eq_subspaceVanishingPoly`: Ore's
  affine-coset vanishing polynomial identity.
* `Cslib.FieldTheory.OreStickelberger.card_image_eval_subspaceVanishingPoly`: exact fiber-counting
  image cardinality `|U| * |im L_U| = |L|`.

## Implementation notes

The proof of `det_oreMooreMatrix` proceeds by induction on `n`, viewing the `(n + 1)`-column Moore
determinant as evaluation of the univariate `q`-linearized polynomial `moorePoly F v` obtained by
replacing the final column with `X ^ (|F| ^ i)`. Comparing leading coefficients and counting roots
over `Fin n → F` identifies `moorePoly F v` with `C (det (oreMooreMatrix F v)) * ∏ c, (X - ∑ c v)`
when `v` is linearly independent; the dependent case extracts the maximal nonzero index of a linear
relation to exhibit a vanishing factor. Shared Frobenius-power linearity and monic-root
factorization lemmas are exported for sibling modules in `OreStickelbergerRabin/`.

## References

* [O. Ore, *On a Special Class of Polynomials*][Ore1933].
* [R. Lidl, H. Niederreiter, *Finite Fields*][LidlNiederreiter1997].
* E. H. Moore, *A two-fold generalization of Fermat's theorem*, Bull. Amer. Math. Soc. 2, 1896.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.FieldTheory.OreStickelberger

open scoped BigOperators

universe u v

/-! ### Finite-field Frobenius power linearity and root-product factorization -/

/-- Every finite field `F` has cardinality `p ^ m` for a prime `p = ringChar F` with
`CharP F p`. -/
theorem finiteField_card_eq_prime_pow (F : Type u) [Field F] [Fintype F] :
    ∃ (p : ℕ) (m : ℕ+), p.Prime ∧ CharP F p ∧ Fintype.card F = p ^ (m : ℕ) := by
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨m, hp, hcard⟩ := FiniteField.card F (ringChar F)
  exact ⟨ringChar F, m, hp, ringChar.charP F, hcard⟩

section FrobeniusLinearity

variable (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L] [Algebra F L]

/-- Iterated `|F|`-Frobenius powers distribute over addition in an `F`-algebra `L`. -/
theorem frobPow_add (i : ℕ) (x y : L) :
    (x + y) ^ (Fintype.card F ^ i) =
      x ^ (Fintype.card F ^ i) + y ^ (Fintype.card F ^ i) := by
  obtain ⟨p, m, hp, hcharF, hcard⟩ := finiteField_card_eq_prime_pow F
  have : Fact p.Prime := ⟨hp⟩
  have : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
  rw [hcard, ← pow_mul]
  exact add_pow_char_pow (R := L) (p := p) (n := (m : ℕ) * i) x y

/-- Iterated `|F|`-Frobenius powers distribute over finite sums in an `F`-algebra `L`. -/
theorem frobPow_sum {ι : Type*} (s : Finset ι) (f : ι → L) (i : ℕ) :
    (∑ j ∈ s, f j) ^ (Fintype.card F ^ i) = ∑ j ∈ s, (f j) ^ (Fintype.card F ^ i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hpos : 0 < Fintype.card F ^ i := Nat.pow_pos Fintype.card_pos
    simp [zero_pow hpos.ne']
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, frobPow_add F, ih]

/-- Iterated `|F|`-Frobenius powers commute with scalar multiplication by `c : F`. -/
theorem frobPow_smul (i : ℕ) (c : F) (x : L) :
    (c • x) ^ (Fintype.card F ^ i) = c • (x ^ (Fintype.card F ^ i)) := by
  rw [Algebra.smul_def, Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card_pow i c]

/-- Iterated `|F|`-Frobenius powers commute with negation in an `F`-algebra `L`. -/
private theorem frobPow_neg (i : ℕ) (x : L) :
    (-x) ^ (Fintype.card F ^ i) = -(x ^ (Fintype.card F ^ i)) := by
  have h := frobPow_smul F i (-1 : F) x
  simpa using h

/-- Iterated `|F|`-Frobenius powers distribute over subtraction in an `F`-algebra `L`. -/
theorem frobPow_sub (i : ℕ) (x y : L) :
    (x - y) ^ (Fintype.card F ^ i) =
      x ^ (Fintype.card F ^ i) - y ^ (Fintype.card F ^ i) := by
  rw [sub_eq_add_neg, frobPow_add F, frobPow_neg F, ← sub_eq_add_neg]

end FrobeniusLinearity

/-- A polynomial `P ∈ L[X]` of degree `|ι|` with `|ι|` distinct roots `φ c` factors as
`C P.leadingCoeff * ∏ c : ι, (X - C (φ c))`. -/
theorem poly_eq_C_mul_prod_of_roots {L : Type v} [Field L] {ι : Type*} [Fintype ι]
    {P : Polynomial L} {φ : ι → L} (hφ : Function.Injective φ)
    (hroot : ∀ c : ι, P.eval (φ c) = 0)
    (hdeg : P.natDegree = Fintype.card ι) :
    P = Polynomial.C P.leadingCoeff * ∏ c : ι, (Polynomial.X - Polynomial.C (φ c)) := by
  rcases eq_or_ne P 0 with rfl | hP0
  · simp
  have h := ForMathlib.Lagrange.eq_nodal_of_monic (s := Finset.univ) hφ.injOn
    (Polynomial.monic_mul_leadingCoeff_inv hP0)
    (by rw [Polynomial.natDegree_mul_leadingCoeff_inv P hP0, hdeg, Finset.card_univ])
    fun c _ => by rw [Polynomial.eval_mul, hroot c, zero_mul]
  rw [← Lagrange.nodal_eq, ← h, mul_left_comm, ← Polynomial.C_mul,
    mul_inv_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hP0), Polynomial.C_1, mul_one]

/-! ### 1. E. H. Moore's (1896) general all-`q` determinant and `F`-linear independence -/

/-- General all-`q` Moore matrix `(v j ^ (|F| ^ i))_{i, j}` over a commutative ring `L`.
Generalizes the characteristic-`2` matrix `Cslib.mooreMatrix` in
`CslibFrontier.Foundations.LinearAlgebra.Matrix.Moore` (which uses transposed indexing
`(u l ^ 2 ^ m)` for `q = 2` permanent identities) to arbitrary finite base fields `F`. -/
@[expose] def oreMooreMatrix (F : Type u) [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) : Matrix (Fin n) (Fin n) L :=
  Matrix.of fun i j => (v j) ^ (Fintype.card F ^ i.val)

/-- Univariate Moore polynomial obtained by replacing the last column of `oreMooreMatrix` by
powers `X ^ (|F| ^ i)`. -/
private noncomputable def moorePoly (F : Type u) [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) : Polynomial L :=
  (Matrix.of fun i j : Fin (n + 1) =>
    if h : j.val < n then
      Polynomial.C ((v ⟨j.val, h⟩) ^ (Fintype.card F ^ i.val))
    else
      Polynomial.X ^ (Fintype.card F ^ i.val)).det

/-- Coefficient support, degree bound, and top coefficient of `moorePoly F v`. -/
private structure MoorePolyCoeffSpec (F : Type u) [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) : Prop where
  /-- Every nonzero coefficient of `moorePoly F v` occurs at an exponent `|F| ^ i` with `i ≤ n`. -/
  supp : ∀ k : ℕ, (moorePoly F v).coeff k ≠ 0 → ∃ i : ℕ, i ≤ n ∧ k = Fintype.card F ^ i
  /-- All coefficients above `|F| ^ n` vanish. -/
  coeff_eq_zero_of_gt : ∀ k : ℕ, Fintype.card F ^ n < k → (moorePoly F v).coeff k = 0
  /-- The coefficient of `X ^ (|F| ^ n)` equals `(oreMooreMatrix F v).det`. -/
  coeff_top : (moorePoly F v).coeff (Fintype.card F ^ n) = (oreMooreMatrix F v).det

private theorem eval_moorePoly (F : Type u) [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) (x : L) :
    (moorePoly F v).eval x = (oreMooreMatrix F (Fin.snoc (α := fun _ => L) v x)).det := by
  unfold moorePoly
  change (Polynomial.evalRingHom x) _ = _
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, oreMooreMatrix,
    Polynomial.coe_evalRingHom]
  split_ifs with h
  · simp only [Polynomial.eval_C, Fin.snoc, h, dite_true, cast_eq]
    rfl
  · have hj : j = Fin.last n := Fin.ext <| by
      have hjlt := j.isLt
      simp only [Fin.val_last]
      omega
    subst hj
    simp [Fin.snoc]

private theorem moorePoly_coeff_spec (F : Type u) [Field F] [Fintype F] {L : Type v} [CommRing L]
    {n : ℕ} (v : Fin n → L) : MoorePolyCoeffSpec F v := by
  -- Expand the determinant along the final column `X ^ (q ^ i)`.
  set q := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) (Polynomial L) :=
    Matrix.of fun i j =>
      if h : j.val < n then Polynomial.C ((v ⟨j.val, h⟩) ^ (q ^ i.val))
      else Polynomial.X ^ (q ^ i.val)
  let N (i : Fin (n + 1)) : Matrix (Fin n) (Fin n) L :=
    Matrix.of fun r c => (v c) ^ (q ^ (i.succAbove r).val)
  have hsub : ∀ i : Fin (n + 1),
      (M.submatrix i.succAbove (Fin.last n).succAbove).det = Polynomial.C (N i).det := fun i => by
    have hmat : M.submatrix i.succAbove (Fin.last n).succAbove = (N i).map Polynomial.C := by
      ext r c
      simp [M, N, Fin.succAbove_last, c.isLt]
    rw [hmat, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  have hdet_eq : moorePoly F v =
      ∑ i : Fin (n + 1),
        Polynomial.C ((-1 : L) ^ (i.val + n) * (N i).det) * Polynomial.X ^ (q ^ i.val) := by
    unfold moorePoly
    change M.det = _
    rw [Matrix.det_succ_column M (Fin.last n)]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hlast : M i (Fin.last n) = Polynomial.X ^ (q ^ i.val) := by simp [M]
    rw [hlast, hsub i, Fin.val_last, map_mul, map_pow, map_neg, map_one]
    ring
  -- Read off the `k`-th coefficient term by term.
  have hcoeff : ∀ k : ℕ, (moorePoly F v).coeff k =
      ∑ i : Fin (n + 1),
        if k = q ^ i.val then (-1 : L) ^ (i.val + n) * (N i).det else 0 := fun k => by
    rw [hdet_eq, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split_ifs <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    rw [hcoeff] at hk
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    split_ifs at hi with hEq
    · exact ⟨i.val, Nat.le_of_lt_succ i.isLt, hEq⟩
    · exact absurd rfl hi
  · intro k hk
    change q ^ n < k at hk
    rw [hcoeff]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hle : q ^ i.val ≤ q ^ n := Nat.pow_le_pow_right (by omega) (Nat.le_of_lt_succ i.isLt)
    rw [ite_eq_right fun h => by omega]
  · rw [hcoeff, Finset.sum_eq_single (Fin.last n)]
    · have heven : (-1 : L) ^ ((Fin.last n).val + n) = 1 := by
        rw [Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hNlast : N (Fin.last n) = oreMooreMatrix F v := by
        ext r c
        simp [N, oreMooreMatrix, Fin.succAbove_last, q]
      have hcond : q ^ n = q ^ (Fin.last n).val := rfl
      rw [ite_eq_left hcond, heven, one_mul, hNlast]
    · intro i _ hne
      refine ite_eq_right fun h => ?_
      have hval : n = i.val := Nat.pow_right_injective hq2 h
      exact absurd (Fin.ext hval.symm) hne
    · intro h
      exact absurd (Finset.mem_univ _) h

private theorem moorePoly_natDegree_and_leadingCoeff (F : Type u) [Field F] [Fintype F]
    {L : Type v} [CommRing L] {n : ℕ} (v : Fin n → L)
    (hdet : (oreMooreMatrix F v).det ≠ 0) :
    (moorePoly F v).natDegree = Fintype.card F ^ n ∧
    (moorePoly F v).leadingCoeff = (oreMooreMatrix F v).det := by
  have hspec := moorePoly_coeff_spec F v
  have hdeg : (moorePoly F v).natDegree = Fintype.card F ^ n := by
    refine le_antisymm ?_ ?_
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hspec.coeff_eq_zero_of_gt
    · exact Polynomial.le_natDegree_of_ne_zero (hspec.coeff_top.symm ▸ hdet)
  exact ⟨hdeg, by rw [Polynomial.leadingCoeff, hdeg, hspec.coeff_top]⟩

private theorem det_oreMooreMatrix_eq_zero_of_mulVec {F : Type u} [Field F] [Fintype F]
    {L : Type v} [Field L] [Algebra F L] {n : ℕ} {v : Fin n → L}
    {a : Fin n → F} (ha_ne : a ≠ 0) (hrel : ∑ j : Fin n, a j • v j = 0) :
    (oreMooreMatrix F v).det = 0 := by
  let w : Fin n → L := fun j => algebraMap F L (a j)
  have hw_ne : w ≠ 0 := by
    intro h0
    apply ha_ne
    funext j
    have hj := congrFun h0 j
    exact (map_eq_zero_iff (algebraMap F L) (algebraMap F L).injective).mp hj
  have hmul : (oreMooreMatrix F v).mulVec w = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, oreMooreMatrix, Matrix.of_apply, w, Pi.zero_apply]
    have hstep := congrArg (fun x : L => x ^ (Fintype.card F ^ i.val)) hrel
    have hpos : 0 < Fintype.card F ^ i.val := Nat.pow_pos Fintype.card_pos
    rw [zero_pow hpos.ne', frobPow_sum F] at hstep
    convert hstep using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [frobPow_smul F, Algebra.smul_def, mul_comm]
  have hadj : (oreMooreMatrix F v).adjugate.mulVec ((oreMooreMatrix F v).mulVec w) =
      (oreMooreMatrix F v).det • w := by
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hmul, Matrix.mulVec_zero] at hadj
  rcases smul_eq_zero.mp hadj.symm with hdet | hw0
  · exact hdet
  · exact absurd hw0 hw_ne

private theorem sum_erase_eq_sum_fin_lt {M : Type*} [AddCommMonoid M] {n : ℕ} (i : Fin n)
    (f : Fin n → M) (hzero : ∀ k : Fin n, k ≠ i → ¬ k.val < i.val → f k = 0) :
    ∑ k ∈ Finset.univ.erase i, f k =
      ∑ j : Fin i.val, f ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
  have hsub_er : Finset.univ.filter (fun k : Fin n => k.val < i.val) ⊆
      Finset.univ.erase i := fun k hk =>
    Finset.mem_erase.mpr
      ⟨fun h => by
        subst h
        exact (Finset.mem_filter.mp hk).right.false,
       Finset.mem_univ _⟩
  rw [← Finset.sum_subset hsub_er]
  · symm
    refine Finset.sum_bij
      (fun (j : Fin i.val) _ => (⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ : Fin n))
      (fun j _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h))
      (fun k hk => ⟨⟨k.val, (Finset.mem_filter.mp hk).right⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun _ _ => rfl)
  · intro k hk hnot
    exact hzero k (Finset.mem_erase.mp hk).left fun hlt =>
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)

private theorem linearIndependent_ne_prev_sum {F : Type u} [Field F] {L : Type v} [Field L]
    [Algebra F L] {n : ℕ} {v : Fin n → L} (hv : LinearIndependent F v) (i : Fin n)
    (c : Fin i.val → F) :
    v i - ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ ≠ 0 := by
  intro hsub
  have heq : v i = ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ :=
    sub_eq_zero.mp hsub
  let a : Fin n → F := fun k =>
    if hk : k.val < i.val then c ⟨k.val, hk⟩
    else if k = i then -1 else 0
  have hrel : ∑ k : Fin n, a k • v k = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hi_term : a i • v i = -v i := by simp [a]
    rw [hi_term]
    have hrest : ∑ k ∈ Finset.univ.erase i, a k • v k =
        ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩ := by
      rw [sum_erase_eq_sum_fin_lt i (fun k => a k • v k)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        dsimp only [a]
        rw [dite_eq_left j.isLt]
      · intro k hkne hknlt
        dsimp only [a]
        rw [dite_eq_right hknlt, ite_eq_right hkne, zero_smul]
    rw [hrest, ← heq, neg_add_cancel]
  have hzero := Fintype.linearIndependent_iff.mp hv a hrel i
  simp [a] at hzero

section MooreDeterminant

variable (F : Type u) [Field F] [Fintype F] {L : Type v} [Field L] [Algebra F L]

private theorem eval_moorePoly_linearComb {n : ℕ} (v : Fin n → L) (c : Fin n → F) :
    (moorePoly F v).eval (∑ j : Fin n, c j • v j) = 0 := by
  rw [eval_moorePoly]
  let a : Fin (n + 1) → F := Fin.snoc (α := fun _ => F) c (-1)
  have ha_ne : a ≠ 0 := by
    intro h0
    have hlast := congrFun h0 (Fin.last n)
    simp [a] at hlast
  have hrel : ∑ j : Fin (n + 1), a j • Fin.snoc (α := fun _ => L) v (∑ k : Fin n, c k • v k) j =
      0 := by
    rw [Fin.sum_univ_castSucc]
    simp [a]
  exact det_oreMooreMatrix_eq_zero_of_mulVec ha_ne hrel

private theorem moorePoly_eq_C_det_mul_prod {n : ℕ} {v : Fin n → L}
    (hv : LinearIndependent F v) (hdet : (oreMooreMatrix F v).det ≠ 0) :
    moorePoly F v =
      Polynomial.C (oreMooreMatrix F v).det *
        ∏ c : Fin n → F, (Polynomial.X - Polynomial.C (∑ j : Fin n, c j • v j)) := by
  obtain ⟨hdeg, hlead⟩ := moorePoly_natDegree_and_leadingCoeff F v hdet
  have hinj : Function.Injective (fun c : Fin n → F => ∑ j : Fin n, c j • v j) := by
    intro c₁ c₂ h
    have hdiff : ∑ j : Fin n, (c₁ j - c₂ j) • v j = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, h, sub_self]
    have hzero := Fintype.linearIndependent_iff.mp hv (fun j => c₁ j - c₂ j) hdiff
    funext j
    exact sub_eq_zero.mp (hzero j)
  have hcard : Fintype.card (Fin n → F) = Fintype.card F ^ n := by
    rw [Fintype.card_fun, Fintype.card_fin]
  have hmain := poly_eq_C_mul_prod_of_roots hinj (eval_moorePoly_linearComb F v)
    (hdeg.trans hcard.symm)
  rwa [hlead] at hmain

/-- E. H. Moore's (1896) general all-`q` Moore determinant product formula over every field
extension `L / F` of a finite field `F`. -/
theorem det_oreMooreMatrix {n : ℕ} (v : Fin n → L) :
    (oreMooreMatrix F v).det =
      ∏ i : Fin n, ∏ c : Fin i.val → F,
        (v i - ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩) := by
  classical
  induction n with
  | zero =>
    simp [oreMooreMatrix]
  | succ n ih =>
    -- Split off the last column `v (Fin.last n)` from the prefix `v'`.
    let v' : Fin n → L := fun j => v j.castSucc
    have hv_snoc : v = Fin.snoc (α := fun _ => L) v' (v (Fin.last n)) := by
      funext j
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i
        simp [v']
    by_cases hlin : LinearIndependent F v'
    · -- Case 1: prefix `v'` is linearly independent; evaluate the factored `moorePoly F v'`.
      have hdet_ne : (oreMooreMatrix F v').det ≠ 0 := by
        rw [ih v']
        exact Finset.prod_ne_zero_iff.mpr fun i _ =>
          Finset.prod_ne_zero_iff.mpr fun c _ => linearIndependent_ne_prev_sum hlin i c
      conv_lhs => rw [hv_snoc]
      rw [← eval_moorePoly F v' (v (Fin.last n)), moorePoly_eq_C_det_mul_prod F hlin hdet_ne]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_sub,
        Polynomial.eval_X]
      rw [ih v', Fin.prod_univ_castSucc]
      rfl
    · -- Case 2: prefix `v'` is linearly dependent; both sides vanish.
      obtain ⟨a, ha_rel, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hlin
      have hlhs : (oreMooreMatrix F v).det = 0 := by
        let a' : Fin (n + 1) → F := Fin.snoc (α := fun _ => F) a 0
        have ha'_ne : a' ≠ 0 := by
          intro h0
          have h := congrFun h0 i₀.castSucc
          simp only [a', Fin.snoc_castSucc, Pi.zero_apply] at h
          exact hi₀ h
        have hrel' : ∑ j : Fin (n + 1), a' j • v j = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp [a', v', ha_rel]
        exact det_oreMooreMatrix_eq_zero_of_mulVec ha'_ne hrel'
      -- Express `v' imax` at the largest nonzero index of `a` as a combination of earlier entries.
      have hrhs : (∏ i : Fin (n + 1), ∏ c : Fin i.val → F,
          (v i - ∑ j : Fin i.val, c j • v ⟨j.val, Nat.lt_trans j.isLt i.isLt⟩)) = 0 := by
        let supp := Finset.univ.filter fun k : Fin n => a k ≠ 0
        have hsupp_ne : supp.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi₀⟩⟩
        let imax := supp.max' hsupp_ne
        have himax_ne : a imax ≠ 0 := (Finset.mem_filter.mp (supp.max'_mem hsupp_ne)).right
        let c : Fin imax.val → F :=
          fun j => -(a imax)⁻¹ * a ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩
        refine Finset.prod_eq_zero (Finset.mem_univ imax.castSucc) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ c) ?_
        have hrel_split : a imax • v' imax +
            ∑ j : Fin imax.val,
              a ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩ •
                v' ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩ = 0 := by
          rw [← ha_rel, ← Finset.add_sum_erase _ _ (Finset.mem_univ imax)]
          congr 1
          exact (sum_erase_eq_sum_fin_lt imax (fun k => a k • v' k) fun k hkne hknlt => by
            have ha0 : a k = 0 := by
              by_contra hane
              have hle : k ≤ imax :=
                supp.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hane⟩)
              exact hknlt (lt_of_le_of_ne hle fun heq => hkne (Fin.ext heq))
            simp [ha0]).symm
        have hscale := congrArg (fun x : L => (a imax)⁻¹ • x) hrel_split
        simp only [smul_add, smul_zero, Finset.smul_sum, smul_smul,
          inv_mul_cancel₀ himax_ne, one_smul] at hscale
        change v' imax - ∑ j : Fin imax.val,
            c j • v' ⟨j.val, Nat.lt_trans j.isLt imax.isLt⟩ = 0
        simp only [c, neg_mul, neg_smul, Finset.sum_neg_distrib, sub_neg_eq_add]
        exact hscale
      rw [hlhs, hrhs]

/-- Moore's (1896) linear-independence criterion: `v : Fin n → L` is `F`-linearly independent if
and only if its general `q`-Moore determinant is nonzero. -/
theorem linearIndependent_iff_det_oreMooreMatrix_ne_zero {n : ℕ} (v : Fin n → L) :
    LinearIndependent F v ↔ (oreMooreMatrix F v).det ≠ 0 := by
  constructor
  · intro hv
    rw [det_oreMooreMatrix]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      Finset.prod_ne_zero_iff.mpr fun c _ => linearIndependent_ne_prev_sum hv i c
  · intro hdet
    by_contra hnot
    obtain ⟨a, ha_rel, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnot
    have ha_ne : a ≠ 0 := fun h0 => hi₀ (congrFun h0 i₀)
    exact hdet (det_oreMooreMatrix_eq_zero_of_mulVec ha_ne ha_rel)

end MooreDeterminant

/-! ### 2. Ø. Ore's (1933) `q`-linearized subspace and affine-coset vanishing polynomials -/

/-- Ore's (1933) subspace-vanishing polynomial `∏ u : U, (X - C u.val)` of a finite
`F`-subspace `U ≤ L` [Ore1933]. Generalizes the characteristic-`2` family-indexed
`Cslib.subspacePoly` / `Cslib.IsLinearized` in
`CslibFrontier.Foundations.FieldTheory.Finite.LinearizedPolynomial` to arbitrary finite base
fields `F` and arbitrary `F`-submodules `U ≤ L`. -/
@[expose] noncomputable def subspaceVanishingPoly (F : Type u) {L : Type v} [Field F]
    [Field L] [Algebra F L] (U : Submodule F L) [Fintype U] : Polynomial L :=
  ∏ u : U, (Polynomial.X - Polynomial.C u.val)

section OreSubspace

variable (F : Type u) {L : Type v} [Field F] [Field L] [Algebra F L]

private theorem subspaceVanishingPoly_eq_inv_det_mul_moorePoly [Fintype F]
    (U : Submodule F L) [Fintype U] :
    ∃ (v : Fin (Module.finrank F U) → L),
      (oreMooreMatrix F v).det ≠ 0 ∧
      subspaceVanishingPoly F U =
        Polynomial.C ((oreMooreMatrix F v).det)⁻¹ * moorePoly F v := by
  let b : Module.Basis (Fin (Module.finrank F U)) F U := Module.finBasis F U
  let v : Fin (Module.finrank F U) → L := fun j => (b j).val
  have hv : LinearIndependent F v :=
    b.linearIndependent.map' U.subtype (Submodule.ker_subtype U)
  have hdet : (oreMooreMatrix F v).det ≠ 0 :=
    (linearIndependent_iff_det_oreMooreMatrix_ne_zero F v).mp hv
  refine ⟨v, hdet, ?_⟩
  rw [moorePoly_eq_C_det_mul_prod F hv hdet, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdet,
    map_one, one_mul]
  unfold subspaceVanishingPoly
  symm
  refine Fintype.prod_equiv b.equivFun.symm _ _ fun c => ?_
  congr 2
  have hsymm : b.equivFun.symm c = ∑ j, c j • b j := by
    rw [Module.Basis.equivFun_symm_apply]
  change ∑ j, c j • (U.subtype (b j)) = U.subtype (b.equivFun.symm c)
  rw [hsymm, map_sum]
  exact Finset.sum_congr rfl fun j _ => (map_smul U.subtype (c j) (b j)).symm

/-- Specification of Ore's `subspaceVanishingPoly F U`: it is monic of degree
`|F| ^ finrank F U`, supported solely on `|F|`-power exponents `|F| ^ i` (`i ≤ finrank F U`),
and vanishes precisely on `U`. -/
theorem subspaceVanishingPoly_spec [Fintype F] (U : Submodule F L) [Fintype U] :
    (subspaceVanishingPoly F U).Monic ∧
    (subspaceVanishingPoly F U).natDegree = Fintype.card F ^ Module.finrank F U ∧
    (∀ k : ℕ, (subspaceVanishingPoly F U).coeff k ≠ 0 →
      ∃ i : ℕ, i ≤ Module.finrank F U ∧ k = Fintype.card F ^ i) ∧
    (∀ x : L, (subspaceVanishingPoly F U).eval x = 0 ↔ x ∈ U) := by
  obtain ⟨v, hdet, hEq⟩ := subspaceVanishingPoly_eq_inv_det_mul_moorePoly F U
  have hmonic : (subspaceVanishingPoly F U).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun u _ => Polynomial.monic_X_sub_C u.val
  have hdeg : (subspaceVanishingPoly F U).natDegree = Fintype.card F ^ Module.finrank F U := by
    obtain ⟨hmdeg, _⟩ := moorePoly_natDegree_and_leadingCoeff F v hdet
    rw [hEq, Polynomial.natDegree_C_mul (inv_ne_zero hdet), hmdeg]
  have hsupp : ∀ k : ℕ, (subspaceVanishingPoly F U).coeff k ≠ 0 →
      ∃ i : ℕ, i ≤ Module.finrank F U ∧ k = Fintype.card F ^ i := by
    intro k hk
    rw [hEq, Polynomial.coeff_C_mul] at hk
    have hmc : (moorePoly F v).coeff k ≠ 0 := fun h0 => hk (by rw [h0, mul_zero])
    exact (moorePoly_coeff_spec F v).supp k hmc
  have hzero : ∀ x : L, (subspaceVanishingPoly F U).eval x = 0 ↔ x ∈ U := by
    intro x
    unfold subspaceVanishingPoly
    rw [Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    constructor
    · rintro ⟨u, _, hu⟩
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hu
      exact hu ▸ u.property
    · intro hx
      exact ⟨⟨x, hx⟩, Finset.mem_univ _, by simp⟩
  exact ⟨hmonic, hdeg, hsupp, hzero⟩

/-- Evaluation of Ore's `subspaceVanishingPoly F U` is an `F`-linear map `L →ₗ[F] L`. -/
theorem eval_subspaceVanishingPoly_linear [Finite F] (U : Submodule F L) [Fintype U] :
    (∀ x y : L, (subspaceVanishingPoly F U).eval (x + y) =
      (subspaceVanishingPoly F U).eval x + (subspaceVanishingPoly F U).eval y) ∧
    (∀ (c : F) (x : L), (subspaceVanishingPoly F U).eval (c • x) =
      c • (subspaceVanishingPoly F U).eval x) := by
  let : Fintype F := Fintype.ofFinite F
  have hsupp := (subspaceVanishingPoly_spec F U).right.right.left
  set P := subspaceVanishingPoly F U
  constructor
  · intro x y
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · obtain ⟨i, _, rfl⟩ := hsupp k hk
      rw [frobPow_add F, mul_add]
  · intro c x
    rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : P.coeff k = 0
    · simp [hk]
    · obtain ⟨i, _, rfl⟩ := hsupp k hk
      rw [frobPow_smul F, mul_smul_comm]

/-- Ore's affine-coset identity: the vanishing polynomial of the translate `x₀ + U` equals
`subspaceVanishingPoly F U - C ((subspaceVanishingPoly F U).eval x₀)`. -/
theorem prod_sub_affineCoset_eq_subspaceVanishingPoly [Finite F]
    (U : Submodule F L) [Fintype U] (x₀ : L) :
    (∏ u : U, (Polynomial.X - Polynomial.C (x₀ + u.val))) =
      subspaceVanishingPoly F U - Polynomial.C ((subspaceVanishingPoly F U).eval x₀) := by
  let : Fintype F := Fintype.ofFinite F
  obtain ⟨hmonic, hdeg, _, hzero⟩ := subspaceVanishingPoly_spec F U
  have hadd := (eval_subspaceVanishingPoly_linear F U).left
  have hcardU : Fintype.card U = Fintype.card F ^ Module.finrank F U :=
    Module.card_eq_pow_finrank (K := F) (V := U)
  set P := subspaceVanishingPoly F U - Polynomial.C ((subspaceVanishingPoly F U).eval x₀)
  -- Step 1: verify `P` is monic of degree `|U|`.
  have hdeg_pos : 0 < (subspaceVanishingPoly F U).natDegree := by
    rw [hdeg]
    exact Nat.pow_pos Fintype.card_pos
  have hP_monic : P.Monic := by
    have hPeq : P =
        subspaceVanishingPoly F U + (-Polynomial.C ((subspaceVanishingPoly F U).eval x₀)) := by
      dsimp only [P]
      rw [sub_eq_add_neg]
    rw [hPeq]
    refine hmonic.add_of_left ?_
    rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hmonic.ne_zero]
    exact lt_of_le_of_lt Polynomial.degree_C_le (Nat.cast_pos.mpr hdeg_pos)
  have hP_deg : P.natDegree = Fintype.card U := by
    have hlt : (Polynomial.C ((subspaceVanishingPoly F U).eval x₀)).natDegree <
        (subspaceVanishingPoly F U).natDegree := by
      simpa [Polynomial.natDegree_C] using hdeg_pos
    dsimp only [P]
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg, hcardU]
  -- Step 2: every `x₀ + u` is a distinct root of `P`, so `P` equals the linear-factor product.
  have hinj : Function.Injective (fun u : U => x₀ + u.val) := fun u₁ u₂ h =>
    Subtype.ext (add_left_cancel h)
  have hroot : ∀ u : U, P.eval (x₀ + u.val) = 0 := fun u => by
    simp only [P, Polynomial.eval_sub, Polynomial.eval_C, hadd,
      (hzero u.val).mpr u.property, add_zero, sub_self]
  have hmain := poly_eq_C_mul_prod_of_roots hinj hroot hP_deg
  rw [hP_monic.leadingCoeff, map_one, one_mul] at hmain
  exact hmain.symm

/-- Image cardinality of Ore's subspace-vanishing polynomial `L_U` on a finite extension `L / F`:
`|U| * |im L_U| = |L|` and `|im L_U| = |L| / |U|`. -/
theorem card_image_eval_subspaceVanishingPoly [Finite F] [Fintype L] [DecidableEq L]
    (U : Submodule F L) [Fintype U] :
    Fintype.card U *
      (Finset.univ.image fun x : L => (subspaceVanishingPoly F U).eval x).card =
        Fintype.card L ∧
    (Finset.univ.image fun x : L => (subspaceVanishingPoly F U).eval x).card =
      Fintype.card L / Fintype.card U := by
  have hlin := eval_subspaceVanishingPoly_linear F U
  let : Fintype F := Fintype.ofFinite F
  have hzero := (subspaceVanishingPoly_spec F U).right.right.right
  let f : L → L := fun x => (subspaceVanishingPoly F U).eval x
  -- Every nonempty fiber of the `F`-linear map `f` is a translate of `ker f = U`.
  have hfiber : ∀ y ∈ Finset.univ.image f,
      (Finset.univ.filter fun x : L => f x = y).card = Fintype.card U := by
    intro y hy
    obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hy
    symm
    refine Finset.card_bij (fun u _ => x₀ + u.val)
      (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only [f]
        rw [hlin.left, (hzero u.val).mpr u.property, add_zero]⟩)
      (fun u₁ _ u₂ _ h => Subtype.ext (add_left_cancel h))
      (fun x hx => ?_)
    have hfx : f x = f x₀ := (Finset.mem_filter.mp hx).right
    have hdiff : x - x₀ ∈ U := by
      rw [← hzero]
      have hsub : f (x - x₀) + f x₀ = f x := by
        dsimp only [f]
        rw [← hlin.left, sub_add_cancel]
      dsimp only [f] at hsub hfx
      exact add_right_cancel (hsub.trans (by rw [hfx, zero_add]))
    exact ⟨⟨x - x₀, hdiff⟩, Finset.mem_univ _, add_sub_cancel x₀ x⟩
  -- Sum fiber cardinalities over the image to obtain `|U| * |im f| = |L|`.
  have hcard : Fintype.card U * (Finset.univ.image f).card = Fintype.card L := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := f) (s := Finset.univ) (t := Finset.univ.image f)
      (fun x hx => Finset.mem_image_of_mem f hx)
    rw [Finset.card_univ] at hpart
    rw [hpart, Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]
  have hposU : 0 < Fintype.card U := Fintype.card_pos_iff.mpr ⟨⟨0, U.zero_mem⟩⟩
  exact ⟨hcard, by rw [← hcard, Nat.mul_div_cancel_left _ hposU]⟩

end OreSubspace

end Cslib.FieldTheory.OreStickelberger
