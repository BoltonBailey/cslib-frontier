/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, Polishchuk-Spielman bivariate low-degree theorem)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateResultant
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Linarith

/-!
# Polishchuk–Spielman bivariate low-degree row-column agreement theorem

This module formalizes the Polishchuk–Spielman bivariate low-degree theorem (`#470`) over
arbitrary fields, supplying the bivariate low-degree testing backbone for the quasilinear PCP
stack (`#520` → `#570` → `#1029`, supporting smooth `AC⁰`-verifier 3-query PCPs for
`alg-to-lb-derand` / `NEXP ⊄ ACC⁰` circuit lower bounds).

Given a grid `A ×ˢ B` over **any** field `F` (of arbitrary characteristic, including `char F = 2`
and explicit binary fields `Cslib.BinaryField w`), row polynomials `row y : F[X]` of degree at most
`d₁` for `y ∈ B`, and column polynomials `col x : F[X]` of degree at most `d₂` for `x ∈ A`, let
`rowColDisagree A B row col` be the set `E` of grid points `(x, y) ∈ A ×ˢ B` where
`(row y).eval x ≠ (col x).eval y`.

Under the **Polishchuk–Spielman condition** ([PolishchukSpielman1994], Theorem 9, proved via the
bivariate divisibility lemma, Lemma 8):
```
#B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B     (i.e. (d₁ + e₁) / #A + (d₂ + e₂) / #B < 1)
#E < (e₁ + 1) * (e₂ + 1)                      (which holds whenever #E ≤ e₁ * e₂)
```
there exists a bivariate polynomial `Q : F[X][Y]` of `X`-degree `(swap Q).natDegree ≤ d₁` and
`Y`-degree `Q.natDegree ≤ d₂` such that:

1. **Error-budget row/column agreement** (`exists_bivariate_of_rowCol_disagree_lt`): `Q.eval (C y) =
   row y` for all `y ∈ B` except at most `e₂` rows, and `Q.map (evalRingHom x) = col x` for all
   `x ∈ A` except at most `e₁` columns.
2. **Joint linear-in-`#E` distance boost**
   (`card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree`,
   `card_badRows_mul_le_card_rowColDisagree`, `card_badCols_mul_le_card_rowColDisagree`,
   `card_gridRowDisagree_mul_le_card_rowColDisagree`,
   `card_gridColDisagree_mul_le_card_rowColDisagree`,
   `card_gridDisagree_mul_min_le_card_rowColDisagree`):
   every disagreeing row `y` differs from `Q.eval (C y)` on at least `#A - d₁` columns, hence on at
   least `#A - d₁ - e₁` agreeing columns; symmetrically, every disagreeing column `x` produces at
   least `#B - d₂ - e₂` disagreements in agreeing rows. Since these two witness sets lie in
   agreeing vs. disagreeing columns, they are disjoint subsets of `E`, giving the joint bound
   `#{y ∈ B | Q.eval (C y) ≠ row y} * (#A - d₁ - e₁) +
     #{x ∈ A | Q.map (evalRingHom x) ≠ col x} * (#B - d₂ - e₂) ≤ #E`
   (along with the individual row/column bounds and pointwise grid bounds, including the combined
   union bound for `R ≠ Q ∨ C ≠ Q`).
3. **Uniqueness** (`eq_of_card_badRows_le`, `eq_of_card_badCols_le`,
   `exists_unique_bivariate_of_rowCol_disagree_lt`): the Polishchuk–Spielman inequality
   `#B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B` already implies
   `d₂ + 2 * e₂ < #B ∨ d₁ + 2 * e₁ < #A`, so `Q` is unconditionally unique with no extra
   hypothesis.

## Proof outline (elementary, all characteristics, zero `AlgebraicClosure`)

1. **Error-locator interpolation (`exists_errorLocator`):** dimension counting on the evaluation
   map `(Fin (e₁ + 1) × Fin (e₂ + 1) → F) →ₗ[F] (E → F)` produces a nonzero `D₀ : F[X][Y]` of
   bidegree `(≤ e₁, ≤ e₂)` vanishing on `E`.
2. **Grid interpolation (`exists_gridNumerator`):** univariate Lagrange interpolation in `Y` on a
   `(d₂ + e₂ + 1)`-row subset produces `N₀ : F[X][Y]` of bidegree `(≤ d₁ + e₁, ≤ d₂ + e₂)`
   matching `D₀ * row` on every row `y ∈ B` and `D₀ * col` on every column `x ∈ A`.
3. **Bivariate divisibility via Sylvester resultant (`exists_quotient_of_slice_mul`,
   [PolishchukSpielman1994], Lemma 8):** applying the shared padded Sylvester resultant slice
   divisibility theorem (`Cslib.ForMathlib.Polynomial.Bivariate.exists_quotient_of_slice_mul`)
   directly extracts the quotient `Q : F[X][Y]` with `(swap Q).natDegree ≤ d₁`, `Q.natDegree ≤ d₂`,
   and agreement on every row/column where `D₀` does not vanish identically.

## Convention

In `Q : F[X][Y]`, the inner variable `X` indexes columns `x ∈ A` (degree `(swap Q).natDegree`,
specialization `Q.map (evalRingHom x)`), and the outer variable `Y` indexes rows `y ∈ B` (degree
`Q.natDegree`, specialization `Q.eval (C y)`). The pointwise evaluation at `(x, y)` is
`(Q.eval (C y)).eval x = (Q.map (evalRingHom x)).eval y`.

## Main definitions

* `Polynomial.Bivariate.rowColDisagree`: the set of `(x, y) ∈ A ×ˢ B` where the row and column
  polynomials disagree.

## Main results

* `Polynomial.Bivariate.exists_bivariate_of_rowCol_disagree_lt`: Polishchuk–Spielman bivariate
  low-degree existence theorem over every field `F`.
* `Polynomial.Bivariate.card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree`,
  `Polynomial.Bivariate.card_badRows_mul_le_card_rowColDisagree`,
  `Polynomial.Bivariate.card_badCols_mul_le_card_rowColDisagree`,
  `Polynomial.Bivariate.card_gridRowDisagree_mul_le_card_rowColDisagree`,
  `Polynomial.Bivariate.card_gridColDisagree_mul_le_card_rowColDisagree`,
  `Polynomial.Bivariate.card_gridDisagree_mul_min_le_card_rowColDisagree`: joint and individual
  linear-in-`#E` row, column, and grid distance bounds.
* `Polynomial.Bivariate.eq_of_card_badRows_le`, `Polynomial.Bivariate.eq_of_card_badCols_le`,
  `Polynomial.Bivariate.exists_unique_bivariate_of_rowCol_disagree_lt`: uniqueness and combined
  quantitative soundness theorem for the axis-parallel row-column bivariate low-degree test.

## References

* [A. Polishchuk and D. A. Spielman, *Nearly-Linear Size Holographic
  Proofs*][PolishchukSpielman1994], Lemma 8 (bivariate divisibility) and Theorem 9 (bivariate
  low-degree test).
-/

public section

open scoped Polynomial.Bivariate

namespace Polynomial.Bivariate

open Finset Polynomial
open Cslib.ForMathlib.Polynomial.Bivariate

variable {F : Type*} [Field F]

/-- The set of grid points `(x, y) ∈ A ×ˢ B` where the row polynomial `row y` and column polynomial
`col x` disagree. -/
@[expose] def rowColDisagree [DecidableEq F] (A B : Finset F) (row col : F → F[X]) :
    Finset (F × F) :=
  (A ×ˢ B).filter fun p => (row p.2).eval p.1 ≠ (col p.1).eval p.2

/-! ### Elementary bivariate specialization and root-counting helpers -/

section Helpers

private theorem eval_map_evalRingHom (Q : F[X][Y]) (x y : F) :
    (Q.map (evalRingHom x)).eval y = (Q.eval (C y)).eval x := by
  induction Q using Polynomial.induction_on' <;> simp [*]

private theorem swap_eval_C (Q : F[X][Y]) (x : F) :
    (swap Q).eval (C x) = Q.map (evalRingHom x) :=
  (eval_C_eq_map_swap (swap Q) x).trans (by rw [swap_swap_apply])

private theorem natDegree_eval_C_le (Q : F[X][Y]) (y : F) :
    (Q.eval (C y)).natDegree ≤ (swap Q).natDegree :=
  eval_C_eq_map_swap Q y ▸ natDegree_map_le

private theorem degree_lt_of_natDegree_lt {p : F[X]} {n : ℕ} (h : p.natDegree < n) :
    p.degree < n :=
  degree_le_natDegree.trans_lt (Nat.cast_lt.mpr h)

omit [Field F] in
private theorem card_filter_product_swap (A B : Finset F)
    (p : F × F → Prop) [DecidablePred p] :
    #((B ×ˢ A).filter fun q => p q.swap) = #((A ×ˢ B).filter p) :=
  Finset.card_bij (fun q _ => q.swap)
    (fun ⟨_, _⟩ hq => by simp_all) (fun _ _ _ _ h => Prod.swap_injective h)
    (fun ⟨x, y⟩ hp => ⟨(y, x), by simp_all, rfl⟩)

private theorem card_rowColDisagree_swap [DecidableEq F] (A B : Finset F) (row col : F → F[X]) :
    #(rowColDisagree B A col row) = #(rowColDisagree A B row col) := by
  simpa only [rowColDisagree, Prod.swap, ne_comm] using
    card_filter_product_swap A B fun p => (row p.2).eval p.1 ≠ (col p.1).eval p.2

private theorem card_filter_map_evalRingHom_eq_zero_le [DecidableEq F] {Q : F[X][Y]} (hQ : Q ≠ 0)
    (A : Finset F) : #(A.filter fun x => Q.map (evalRingHom x) = 0) ≤ (swap Q).natDegree := by
  have := card_sub_natDegree_swap_le_filter_map_ne_zero A hQ
  have hsplit := Finset.card_filter_add_card_filter_not (s := A)
    (fun x => Q.map (evalRingHom x) = 0)
  simp only [← ne_eq] at hsplit
  omega

private theorem card_filter_eval_C_eq_zero_le [DecidableEq F] {Q : F[X][Y]} (hQ : Q ≠ 0)
    (B : Finset F) : #(B.filter fun y => Q.eval (C y) = 0) ≤ Q.natDegree := by
  simpa only [eval_C_eq_map_swap, swap_swap_apply] using
    card_filter_map_evalRingHom_eq_zero_le ((map_ne_zero_iff swap swap.injective).2 hQ) B

end Helpers

/-! ### Step 1: Error-locator polynomial by linear algebra -/

section ErrorLocator

-- Kept private here (rather than reusing `Cslib.Code.Sudan.bivariateOf`) so
-- `Foundations/Algebra/Polynomial` does not import `Foundations/Data/Code`.
private noncomputable def polyOfCoeff (e₁ e₂ : ℕ) (c : Fin (e₁ + 1) × Fin (e₂ + 1) → F) :
    F[X][Y] :=
  ∑ ij : Fin (e₁ + 1) × Fin (e₂ + 1), monomial ij.2.val (monomial ij.1.val (c ij))

private theorem coeff_coeff_polyOfCoeff (e₁ e₂ : ℕ) (c : Fin (e₁ + 1) × Fin (e₂ + 1) → F)
    (i j : ℕ) :
    ((polyOfCoeff e₁ e₂ c).coeff j).coeff i =
      if hi : i < e₁ + 1 then if hj : j < e₂ + 1 then c (⟨i, hi⟩, ⟨j, hj⟩) else 0 else 0 := by
  classical
  simp only [polyOfCoeff, finsetSum_coeff, coeff_monomial, Finsupp.single_apply,
    apply_ite (fun p : F[X] => p.coeff i), coeff_zero]
  split_ifs with hi hj
  · refine (Finset.sum_eq_single (⟨i, hi⟩, ⟨j, hj⟩)
      (fun ⟨a, b⟩ _ hne => by grind [Prod.ext_iff, Fin.ext_iff]) (by simp)).trans (by simp)
  · exact Finset.sum_eq_zero fun ⟨_, b⟩ _ => by grind
  · exact Finset.sum_eq_zero fun ⟨a, b⟩ _ => by grind

private theorem exists_errorLocator (E : Finset (F × F)) (e₁ e₂ : ℕ)
    (hE : #E < (e₁ + 1) * (e₂ + 1)) :
    ∃ D : F[X][Y], D ≠ 0 ∧ (swap D).natDegree ≤ e₁ ∧ D.natDegree ≤ e₂ ∧
      ∀ p ∈ E, (D.eval (C p.2)).eval p.1 = 0 := by
  let ev : (Fin (e₁ + 1) × Fin (e₂ + 1) → F) →ₗ[F] (E → F) :=
    { toFun := fun c p => ∑ ij, c ij * p.val.1 ^ ij.1.val * p.val.2 ^ ij.2.val
      map_add' := fun _ _ => funext_iff.2 fun _ => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => funext_iff.2 fun _ => by simp [mul_assoc, Finset.mul_sum] }
  have hker : 0 < Module.finrank F (LinearMap.ker ev) := by
    have := LinearMap.finrank_range_add_finrank_ker ev
    have := Submodule.finrank_le (LinearMap.range ev)
    simp only [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at *
    omega
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker
  exact ⟨polyOfCoeff e₁ e₂ c,
    fun hD => hc_ne (Subtype.ext (_root_.funext fun ij => by
      simpa only [hD, coeff_zero, dite_eq_left ij.1.isLt, dite_eq_left ij.2.isLt, Fin.eta,
        Prod.mk.eta, Submodule.coe_zero, Pi.zero_apply] using
        (coeff_coeff_polyOfCoeff e₁ e₂ c ij.1.val ij.2.val).symm)),
    (natDegree_swap_le_iff _ _).2 fun _ => natDegree_le_iff_coeff_eq_zero.2 fun _ hi => by
      rw [coeff_coeff_polyOfCoeff, dite_eq_right (by omega)],
    natDegree_le_iff_coeff_eq_zero.2 fun _ hj => by
      ext i
      rw [coeff_coeff_polyOfCoeff, coeff_zero]
      split_ifs <;> first | rfl | omega,
    fun p hp => by
      simpa only [polyOfCoeff, eval_finsetSum, eval_monomial, eval_mul, eval_pow, eval_C,
        ev, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] using
        congrFun (LinearMap.mem_ker.mp hc_ker) ⟨p, hp⟩⟩

end ErrorLocator

/-! ### Step 2: Lagrange interpolation of the numerator -/

section GridInterpolation

private theorem exists_gridNumerator [DecidableEq F] {A B : Finset F} {d₁ d₂ e₁ e₂ : ℕ}
    (hd₁ : d₁ + e₁ < #A) (hd₂ : d₂ + e₂ < #B)
    {row col : F → F[X]} (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    {D : F[X][Y]} (hDX : (swap D).natDegree ≤ e₁) (hDY : D.natDegree ≤ e₂)
    (hDE : ∀ p ∈ rowColDisagree A B row col, (D.eval (C p.2)).eval p.1 = 0) :
    ∃ N : F[X][Y],
      (swap N).natDegree ≤ d₁ + e₁ ∧
      N.natDegree ≤ d₂ + e₂ ∧
      (∀ y ∈ B, N.eval (C y) = D.eval (C y) * row y) ∧
      (∀ x ∈ A, N.map (evalRingHom x) = D.map (evalRingHom x) * col x) := by
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq (show d₂ + e₂ + 1 ≤ #B by omega)
  have hg_col (x : F) (hx : x ∈ A) (y : F) (hy : y ∈ B) :
      (D.eval (C y)).eval x * (row y).eval x = (D.eval (C y)).eval x * (col x).eval y :=
    if heq : (row y).eval x = (col x).eval y then congrArg _ heq
    else by rw [hDE (x, y) (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hx, hy⟩, heq⟩),
      zero_mul, zero_mul]
  let N : F[X][Y] := ∑ b ∈ B₀, C (D.eval (C b) * row b) * (Lagrange.basis B₀ id b).map C
  have hNY : N.natDegree ≤ d₂ + e₂ := natDegree_sum_le_of_forall_le _ _ fun b hb =>
    (natDegree_C_mul_le _ _).trans <| natDegree_map_le.trans <| natDegree_le_of_degree_le <|
      (Lagrange.degree_basis (Set.injOn_id (B₀ : Set F)) hb).trans_le
        (by exact_mod_cast (by omega : #B₀ - 1 ≤ d₂ + e₂))
  have hNX : (swap N).natDegree ≤ d₁ + e₁ := (natDegree_swap_le_iff _ _).2 fun _ => by
    rw [finsetSum_coeff]
    exact natDegree_sum_le_of_forall_le _ _ fun b hb => by
      rw [coeff_C_mul, coeff_map]
      exact natDegree_mul_le.trans <| (add_le_add (natDegree_mul_le.trans
        (add_le_add (natDegree_eval_C_le D b) (hrow b (hB₀sub hb))))
        (natDegree_C _).le).trans (by omega)
  have hrow_B₀ (b : F) (hb : b ∈ B₀) : N.eval (C b) = D.eval (C b) * row b := by
    simp only [N, eval_finsetSum, eval_mul, eval_C, Polynomial.eval_map_apply]
    rw [Finset.sum_eq_single_of_mem b hb fun b' _ hne => by
        rw [show (Lagrange.basis B₀ id b').eval b = 0 from
            Lagrange.eval_basis_of_ne (v := id) hne hb, map_zero, mul_zero],
      show (Lagrange.basis B₀ id b).eval b = 1 from Lagrange.eval_basis_self (Set.injOn_id _) hb,
      map_one, mul_one]
  have hcol_A (x : F) (hx : x ∈ A) : N.map (evalRingHom x) = D.map (evalRingHom x) * col x :=
    eq_of_degrees_lt_of_eval_finset_eq B₀
      (degree_lt_of_natDegree_lt (natDegree_map_le.trans_lt (by omega)))
      (degree_lt_of_natDegree_lt ((natDegree_mul_le.trans
        (add_le_add natDegree_map_le (hcol x hx))).trans_lt (by omega))) fun b hb => by
      rw [eval_map_evalRingHom, hrow_B₀ b hb, eval_mul, eval_mul, eval_map_evalRingHom]
      exact hg_col x hx b (hB₀sub hb)
  exact ⟨N, hNX, hNY, fun y hy => eq_of_degrees_lt_of_eval_finset_eq A
    (degree_lt_of_natDegree_lt ((natDegree_eval_C_le N y).trans_lt (by omega)))
    (degree_lt_of_natDegree_lt ((natDegree_mul_le.trans
      (add_le_add (natDegree_eval_C_le D y) (hrow y hy))).trans_lt (by omega))) fun x hx => by
    rw [← eval_map_evalRingHom, hcol_A x hx, eval_mul, eval_mul, eval_map_evalRingHom]
    exact (hg_col x hx y hy).symm, hcol_A⟩

end GridInterpolation

/-! ### Main Polishchuk–Spielman theorems and linear distance boost -/

section MainTheorems

/-- **Polishchuk–Spielman bivariate low-degree theorem** ([PolishchukSpielman1994], Theorem 9, via
Lemma 8). Over every field `F` (of arbitrary characteristic, including `char F = 2`), if row
polynomials `row y` (`y ∈ B`, degree `≤ d₁`) and column polynomials `col x` (`x ∈ A`, degree
`≤ d₂`) disagree on fewer than `(e₁ + 1) * (e₂ + 1)` grid points of `A ×ˢ B` and
`#B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B`, then there exists `Q : F[X][Y]` with
`(swap Q).natDegree ≤ d₁` and `Q.natDegree ≤ d₂` agreeing with all but at most `e₂` rows and all
but at most `e₁` columns. -/
theorem exists_bivariate_of_rowCol_disagree_lt [DecidableEq F] {A B : Finset F}
    {d₁ d₂ e₁ e₂ : ℕ} {row col : F → F[X]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    (hcond : #B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B)
    (hE : #(rowColDisagree A B row col) < (e₁ + 1) * (e₂ + 1)) :
    ∃ Q : F[X][Y],
      (swap Q).natDegree ≤ d₁ ∧
      Q.natDegree ≤ d₂ ∧
      #(B.filter fun y => Q.eval (C y) ≠ row y) ≤ e₂ ∧
      #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁ := by
  obtain ⟨D₀, hD₀0, hD₀X, hD₀Y, hD₀E⟩ :=
    exists_errorLocator (rowColDisagree A B row col) e₁ e₂ hE
  obtain ⟨N₀, hN₀X, hN₀Y, hrow_eq, hcol_eq⟩ :=
    exists_gridNumerator (by nlinarith) (by nlinarith) hrow hcol hD₀X hD₀Y hD₀E
  obtain ⟨Q, -, hQX, hQY, hQcol, hQrow⟩ := exists_quotient_of_slice_mul A B hD₀0 hN₀X hN₀Y
    (by linarith) (by omega) (by omega)
    (fun x hx => ⟨hcol x hx, hcol_eq x hx⟩) (fun y hy => ⟨hrow y hy, hrow_eq y hy⟩)
  exact ⟨Q, hQX, hQY,
    ((Finset.card_le_card fun y hy => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hy).1,
      not_ne_iff.1 (mt (hQrow y (Finset.mem_filter.1 hy).1) (Finset.mem_filter.1 hy).2)⟩).trans
      (card_filter_eval_C_eq_zero_le hD₀0 B)).trans hD₀Y,
    ((Finset.card_le_card fun x hx => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hx).1,
      not_ne_iff.1 (mt (hQcol x (Finset.mem_filter.1 hx).1) (Finset.mem_filter.1 hx).2)⟩).trans
      (card_filter_map_evalRingHom_eq_zero_le hD₀0 A)).trans hD₀X⟩

private theorem card_badRows_mul_le_card_rowColDisagree_goodCol [DecidableEq F] {A B : Finset F}
    {d₁ e₁ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hQX : (swap Q).natDegree ≤ d₁)
    (hbadC : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁) :
    #(B.filter fun y => Q.eval (C y) ≠ row y) * (#A - d₁ - e₁) ≤
      #((rowColDisagree A B row col).filter fun p =>
          Q.map (evalRingHom p.1) = col p.1 ∧ Q.eval (C p.2) ≠ row p.2) := by
  let Bbad := B.filter fun y => Q.eval (C y) ≠ row y
  let Agood := A.filter fun x => Q.map (evalRingHom x) = col x
  have hAgood : #A - e₁ ≤ #Agood := Nat.sub_le_of_le_add <|
    (Finset.card_filter_add_card_filter_not (s := A)
      (fun x => Q.map (evalRingHom x) = col x)).symm.trans_le
      (Nat.add_le_add_left (by simpa only [← ne_eq] using hbadC) _)
  have hrow_slice : ∀ y ∈ Bbad,
      #A - d₁ - e₁ ≤ #(Agood.filter fun x => (row y).eval x ≠ (col x).eval y) := fun y hy => by
    obtain ⟨hyB, hyne⟩ := Finset.mem_filter.mp hy
    have hagree : #(Agood.filter fun x => (row y).eval x = (col x).eval y) ≤ d₁ :=
      (Finset.card_le_card (t := (Q.eval (C y) - row y).roots.toFinset) fun x hx => by
        simp only [Agood, Finset.mem_filter, Multiset.mem_toFinset, mem_roots (sub_ne_zero.2 hyne),
          IsRoot.def, eval_sub, ← eval_map_evalRingHom] at hx ⊢
        rw [hx.1.2, hx.2, sub_self]).trans <| (Multiset.toFinset_card_le _).trans <|
          (card_roots' _).trans <| (natDegree_sub_le _ _).trans <|
            max_le ((natDegree_eval_C_le Q y).trans hQX) (hrow y hyB)
    have hsplit := Finset.card_filter_add_card_filter_not (s := Agood)
      (fun x => (row y).eval x ≠ (col x).eval y)
    simp only [not_not] at hsplit
    omega
  exact ((Bbad.card_nsmul_le_sum _ (#A - d₁ - e₁) hrow_slice).trans_eq
    (Finset.card_sigma ..).symm).trans <|
    Finset.card_le_card_of_injOn (fun p => (p.2, p.1))
      (fun ⟨_, _⟩ h => by simp_all [Bbad, Agood, rowColDisagree])
      (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h => Sigma.ext (Prod.mk.inj h).2 (heq_of_eq (Prod.mk.inj h).1))

/-- **Joint linear row-and-column distance boost**: the witness sets of row-column disagreements
forced by bad rows (in agreeing columns) and by bad columns (in agreeing rows) are disjoint subsets
of `rowColDisagree A B row col`, yielding
`#(badRows) * (#A - d₁ - e₁) + #(badCols) * (#B - d₂ - e₂) ≤ #(rowColDisagree A B row col)`. -/
theorem card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree [DecidableEq F]
    {A B : Finset F} {d₁ d₂ e₁ e₂ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    (hQX : (swap Q).natDegree ≤ d₁)
    (hQY : Q.natDegree ≤ d₂)
    (hbadR : #(B.filter fun y => Q.eval (C y) ≠ row y) ≤ e₂)
    (hbadC : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁) :
    #(B.filter fun y => Q.eval (C y) ≠ row y) * (#A - d₁ - e₁) +
        #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) * (#B - d₂ - e₂) ≤
      #(rowColDisagree A B row col) := by
  have h2 : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) * (#B - d₂ - e₂) ≤
      #((rowColDisagree A B row col).filter fun p =>
          Q.map (evalRingHom p.1) ≠ col p.1 ∧ Q.eval (C p.2) = row p.2) := by
    have hsw := card_badRows_mul_le_card_rowColDisagree_goodCol
      (A := B) (B := A) (d₁ := d₂) (e₁ := e₂) (row := col) (col := row) (Q := swap Q)
      hcol ((swap_swap_apply Q).symm ▸ hQY) (by simpa only [← eval_C_eq_map_swap] using hbadR)
    have hcard := card_filter_product_swap A B fun p =>
      (row p.2).eval p.1 ≠ (col p.1).eval p.2 ∧
        (Q.map (evalRingHom p.1) ≠ col p.1 ∧ Q.eval (C p.2) = row p.2)
    simp only [rowColDisagree, Finset.filter_filter, swap_eval_C, ← eval_C_eq_map_swap,
      Prod.swap, ne_comm, and_comm] at hsw hcard ⊢
    exact hsw.trans_eq hcard
  exact (add_le_add (card_badRows_mul_le_card_rowColDisagree_goodCol hrow hQX hbadC) h2).trans <|
    (card_union_of_disjoint
      (disjoint_filter.mpr fun _ _ h₁ h₂ => h₂.1 h₁.1)).symm.trans_le <|
      card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

/-- **Linear row-distance boost**: if `Q : F[X][Y]` has `X`-degree `≤ d₁` and disagrees with at
most `e₁` columns of `A`, then every disagreeing row of `B` forces at least `#A - d₁ - e₁`
row-column disagreements in `rowColDisagree A B row col`. -/
theorem card_badRows_mul_le_card_rowColDisagree [DecidableEq F] {A B : Finset F}
    {d₁ e₁ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hQX : (swap Q).natDegree ≤ d₁)
    (hbadC : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁) :
    #(B.filter fun y => Q.eval (C y) ≠ row y) * (#A - d₁ - e₁) ≤
      #(rowColDisagree A B row col) :=
  (card_badRows_mul_le_card_rowColDisagree_goodCol hrow hQX hbadC).trans
    (Finset.card_le_card (Finset.filter_subset _ _))

/-- **Linear column-distance boost**: symmetric counterpart of
`card_badRows_mul_le_card_rowColDisagree`. -/
theorem card_badCols_mul_le_card_rowColDisagree [DecidableEq F] {A B : Finset F}
    {d₂ e₂ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    (hQY : Q.natDegree ≤ d₂)
    (hbadR : #(B.filter fun y => Q.eval (C y) ≠ row y) ≤ e₂) :
    #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) * (#B - d₂ - e₂) ≤
      #(rowColDisagree A B row col) := by
  simpa only [swap_eval_C, card_rowColDisagree_swap] using
    card_badRows_mul_le_card_rowColDisagree (A := B) (B := A) (d₁ := d₂) (e₁ := e₂)
      (row := col) (col := row) (Q := swap Q) hcol ((swap_swap_apply Q).symm ▸ hQY)
      (by simpa only [← eval_C_eq_map_swap] using hbadR)

/-- **Pointwise grid row-distance boost**: the number of grid points `(x, y) ∈ A ×ˢ B` where
`(Q.eval (C y)).eval x ≠ (row y).eval x` is bounded linearly in `#(rowColDisagree A B row col)`. -/
theorem card_gridRowDisagree_mul_le_card_rowColDisagree [DecidableEq F] {A B : Finset F}
    {d₁ e₁ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hQX : (swap Q).natDegree ≤ d₁)
    (hbadC : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁) :
    #((A ×ˢ B).filter fun p => (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1) * (#A - d₁ - e₁) ≤
      #A * #(rowColDisagree A B row col) := by
  have hcard : #((A ×ˢ B).filter fun p => (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1) ≤
      #A * #(B.filter fun y => Q.eval (C y) ≠ row y) :=
    (Finset.card_le_card fun ⟨x, y⟩ hp => by
      simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨hp.1.1, hp.1.2, fun h => hp.2 (by rw [h])⟩).trans_eq (Finset.card_product _ _)
  nlinarith [card_badRows_mul_le_card_rowColDisagree hrow hQX hbadC]

/-- **Pointwise grid column-distance boost**: symmetric counterpart of
`card_gridRowDisagree_mul_le_card_rowColDisagree`. -/
theorem card_gridColDisagree_mul_le_card_rowColDisagree [DecidableEq F] {A B : Finset F}
    {d₂ e₂ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    (hQY : Q.natDegree ≤ d₂)
    (hbadR : #(B.filter fun y => Q.eval (C y) ≠ row y) ≤ e₂) :
    #((A ×ˢ B).filter fun p => (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) *
        (#B - d₂ - e₂) ≤
      #B * #(rowColDisagree A B row col) := by
  have h := card_gridRowDisagree_mul_le_card_rowColDisagree (A := B) (B := A) (d₁ := d₂) (e₁ := e₂)
    (row := col) (col := row) (Q := swap Q) hcol ((swap_swap_apply Q).symm ▸ hQY)
    (by simpa only [← eval_C_eq_map_swap] using hbadR)
  have hcard := card_filter_product_swap A B fun p =>
    (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2
  simp only [Prod.fst_swap, Prod.snd_swap] at hcard
  simpa only [swap_eval_C, card_rowColDisagree_swap, hcard] using h

/-- **Joint pointwise grid-disagreement bound**: the set of grid points `(x, y) ∈ A ×ˢ B` where
either the row oracle `row y` or the column oracle `col x` disagrees with `Q` lies in
`(A ×ˢ badRows) ∪ (badCols ×ˢ B)`, so the joint disjointness bound gives a combined bound with no
factor-of-`2` loss relative to summing the separate row and column grid bounds. -/
theorem card_gridDisagree_mul_min_le_card_rowColDisagree [DecidableEq F] {A B : Finset F}
    {d₁ d₂ e₁ e₂ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    (hQX : (swap Q).natDegree ≤ d₁)
    (hQY : Q.natDegree ≤ d₂)
    (hbadR : #(B.filter fun y => Q.eval (C y) ≠ row y) ≤ e₂)
    (hbadC : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁) :
    #((A ×ˢ B).filter fun p =>
        (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
          (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) *
        min (#B * (#A - d₁ - e₁)) (#A * (#B - d₂ - e₂)) ≤
      #A * #B * #(rowColDisagree A B row col) := by
  let Bbad := B.filter fun y => Q.eval (C y) ≠ row y
  let Abad := A.filter fun x => Q.map (evalRingHom x) ≠ col x
  have hcard :
      #((A ×ˢ B).filter fun p =>
          (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
            (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) ≤
        #A * #Bbad + #Abad * #B :=
    (Finset.card_le_card (t := (A ×ˢ Bbad) ∪ (Abad ×ˢ B)) fun ⟨x, y⟩ hp => by
      simp only [Bbad, Abad, Finset.mem_filter, Finset.mem_product, Finset.mem_union] at hp ⊢
      rcases hp with ⟨⟨hx, hy⟩, hne | hne⟩
      · exact Or.inl ⟨hx, hy, fun h => hne (by rw [h])⟩
      · exact Or.inr ⟨⟨hx, fun h => hne (by rw [h])⟩, hy⟩).trans
      ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_product, Finset.card_product]))
  calc _ ≤ (#A * #Bbad + #Abad * #B) * _ := Nat.mul_le_mul_right _ hcard
    _ ≤ #A * #Bbad * (#B * (#A - d₁ - e₁)) + #Abad * #B * (#A * (#B - d₂ - e₂)) := by
        rw [add_mul]
        exact Nat.add_le_add (Nat.mul_le_mul_left _ (min_le_left _ _))
          (Nat.mul_le_mul_left _ (min_le_right _ _))
    _ = #A * #B * (#Bbad * (#A - d₁ - e₁) + #Abad * (#B - d₂ - e₂)) := by ring
    _ ≤ #A * #B * #(rowColDisagree A B row col) := Nat.mul_le_mul_left _
        (card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree hrow hcol hQX hQY hbadR hbadC)

/-- Two bivariate polynomials of `Y`-degree `≤ d₂` that each disagree with `row` on at most `e₂`
rows of `B` are equal whenever `d₂ + 2 * e₂ < #B`. -/
theorem eq_of_card_badRows_le [DecidableEq F] {B : Finset F} {d₂ e₂ : ℕ} {row : F → F[X]}
    {Q₁ Q₂ : F[X][Y]} (hQ₁ : Q₁.natDegree ≤ d₂) (hQ₂ : Q₂.natDegree ≤ d₂)
    (h1 : #(B.filter fun y => Q₁.eval (C y) ≠ row y) ≤ e₂)
    (h2 : #(B.filter fun y => Q₂.eval (C y) ≠ row y) ≤ e₂)
    (hB : d₂ + 2 * e₂ < #B) :
    Q₁ = Q₂ := by
  by_contra hne
  have hzero_le := (card_filter_eval_C_eq_zero_le (sub_ne_zero.mpr hne) B).trans
    ((natDegree_sub_le Q₁ Q₂).trans (max_le hQ₁ hQ₂))
  have := (Finset.card_le_card (s := B) (t := (B.filter fun y => (Q₁ - Q₂).eval (C y) = 0) ∪
      ((B.filter fun y => Q₁.eval (C y) ≠ row y) ∪ (B.filter fun y => Q₂.eval (C y) ≠ row y)))
      fun y hy => by
        simp only [Finset.mem_union, Finset.mem_filter, eval_sub, sub_eq_zero]
        grind).trans <|
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  omega

/-- Two bivariate polynomials of `X`-degree `≤ d₁` that each disagree with `col` on at most `e₁`
columns of `A` are equal whenever `d₁ + 2 * e₁ < #A`. -/
theorem eq_of_card_badCols_le [DecidableEq F] {A : Finset F} {d₁ e₁ : ℕ} {col : F → F[X]}
    {Q₁ Q₂ : F[X][Y]} (hQ₁ : (swap Q₁).natDegree ≤ d₁) (hQ₂ : (swap Q₂).natDegree ≤ d₁)
    (h1 : #(A.filter fun x => Q₁.map (evalRingHom x) ≠ col x) ≤ e₁)
    (h2 : #(A.filter fun x => Q₂.map (evalRingHom x) ≠ col x) ≤ e₁)
    (hA : d₁ + 2 * e₁ < #A) :
    Q₁ = Q₂ :=
  swap.injective <| eq_of_card_badRows_le (B := A) (d₂ := d₁) (e₂ := e₁) (row := col) hQ₁ hQ₂
    (by simpa only [swap_eval_C] using h1) (by simpa only [swap_eval_C] using h2) hA

/-- **Quantitative soundness of the axis-parallel row-column bivariate low-degree test**
([PolishchukSpielman1994], Theorem 9, via Lemma 8). Combines existence, bidegree `(≤ d₁, ≤ d₂)`,
error-budget row/column bounds (`≤ e₂`, `≤ e₁`), the joint linear-in-`#E` row-and-column distance
bound, and unconditional uniqueness (since `#B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B` implies
`d₂ + 2 * e₂ < #B ∨ d₁ + 2 * e₁ < #A`). -/
theorem exists_unique_bivariate_of_rowCol_disagree_lt [DecidableEq F] {A B : Finset F}
    {d₁ d₂ e₁ e₂ : ℕ} {row col : F → F[X]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    (hcond : #B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B)
    (hE : #(rowColDisagree A B row col) < (e₁ + 1) * (e₂ + 1)) :
    ∃! Q : F[X][Y],
      (swap Q).natDegree ≤ d₁ ∧
      Q.natDegree ≤ d₂ ∧
      #(B.filter fun y => Q.eval (C y) ≠ row y) ≤ e₂ ∧
      #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁ ∧
      #(B.filter fun y => Q.eval (C y) ≠ row y) * (#A - d₁ - e₁) +
          #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) * (#B - d₂ - e₂) ≤
        #(rowColDisagree A B row col) := by
  obtain ⟨Q, hQX, hQY, hbadR, hbadC⟩ := exists_bivariate_of_rowCol_disagree_lt hrow hcol hcond hE
  refine ⟨Q, ⟨hQX, hQY, hbadR, hbadC,
    card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree hrow hcol hQX hQY hbadR hbadC⟩,
    fun Q' ⟨hQ'X, hQ'Y, hbadR', hbadC', _⟩ => (show d₂ + 2 * e₂ < #B ∨ d₁ + 2 * e₁ < #A by
      by_contra! h
      nlinarith).elim (eq_of_card_badRows_le hQ'Y hQY hbadR' hbadR)
      (eq_of_card_badCols_le hQ'X hQX hbadC' hbadC)⟩

end MainTheorems

end Polynomial.Bivariate
