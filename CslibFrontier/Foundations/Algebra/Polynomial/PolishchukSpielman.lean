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
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Polynomial.UniqueFactorization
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
2. **Grid interpolation (`exists_gridNumerator`):** bivariate Lagrange interpolation on a
   `(d₁ + e₁ + 1) × (d₂ + e₂ + 1)` subgrid produces `N₀ : F[X][Y]` matching `D₀ * row` on every row
   `y ∈ B` and `D₀ * col` on every column `x ∈ A`, with bidegrees
   `(swap N₀).natDegree ≤ d₁ + (swap D₀).natDegree` and `N₀.natDegree ≤ d₂ + D₀.natDegree`.
3. **Bivariate divisibility via Sylvester resultant (`dvd_of_rowCol_mul_eq`,
   [PolishchukSpielman1994], Lemma 8):** by strong induction on `(swap D).natDegree + D.natDegree`
   in the UFD `F[X][Y]` tracking `N₀ = G * N`, `D₀ = G * D`, an irreducible factor `P ∣ D` with
   `P ∤ N` of bidegree `(a, b) ≠ (0, 0)` is relatively prime to `N`. Applying the shared padded
   Sylvester resultant counting bound
   (`Polynomial.Bivariate.card_mul_natDegree_le_of_isRelPrime_resultant`) to `swap N` and `swap P`
   across all rows `y ∈ B` with `G.eval (C y) ≠ 0` (`≥ #B - G.natDegree` rows) yields
   `a * (#B - d₂ - e₂) ≤ b * (d₁ + e₁)`, and `Bivariate.swap` yields
   `b * (#A - d₁ - e₁) ≤ a * (d₂ + e₂)`, contradicting `#B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B`.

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
  induction Q using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c => simp

private theorem swap_map_evalRingHom (Q : F[X][Y]) (y : F) :
    (swap Q).map (evalRingHom y) = Q.eval (C y) :=
  (eval_C_eq_map_swap Q y).symm

private theorem swap_eval_C (Q : F[X][Y]) (x : F) :
    (swap Q).eval (C x) = Q.map (evalRingHom x) :=
  (eval_C_eq_map_swap (swap Q) x).trans (by rw [swap_swap_apply])

private theorem natDegree_eval_C_le (Q : F[X][Y]) (y : F) :
    (Q.eval (C y)).natDegree ≤ (swap Q).natDegree := by
  rw [← swap_map_evalRingHom]
  exact natDegree_map_le

private theorem degree_lt_of_natDegree_lt {p : F[X]} {n : ℕ} (h : p.natDegree < n) :
    p.degree < n :=
  degree_le_natDegree.trans_lt (Nat.cast_lt.mpr h)

private theorem natDegree_le_of_map_evalRingHom {A : Finset F} {P : F[X][Y]}
    {D : ℕ} (hPX : (swap P).natDegree < #A)
    (hcol : ∀ x ∈ A, (P.map (evalRingHom x)).natDegree ≤ D) : P.natDegree ≤ D := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj =>
    eq_zero_of_degree_lt_of_eval_finset_eq_zero A
      (degree_lt_of_natDegree_lt ((natDegree_coeff_le_natDegree_swap P j).trans_lt hPX))
      fun x hx => ?_
  have hcoeff : (P.coeff j).eval x = (P.map (evalRingHom x)).coeff j := by simp [coeff_map]
  rw [hcoeff]
  exact coeff_eq_zero_of_natDegree_lt ((hcol x hx).trans_lt hj)

private theorem card_rowColDisagree_swap [DecidableEq F] (A B : Finset F) (row col : F → F[X]) :
    #(rowColDisagree B A col row) = #(rowColDisagree A B row col) := by
  have himg : (rowColDisagree B A col row).image Prod.swap = rowColDisagree A B row col := by
    ext ⟨x, y⟩
    simp [rowColDisagree, ne_comm, and_comm]
  rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]

private theorem card_filter_eval_C_eq_zero_le [DecidableEq F] {Q : F[X][Y]} (hQ : Q ≠ 0)
    (B : Finset F) : #(B.filter fun y => Q.eval (C y) = 0) ≤ Q.natDegree := by
  have hsw : swap Q ≠ 0 := fun h => hQ (by simpa using congrArg swap h)
  let i := (swap Q).natDegree
  let p : F[X] := (swap Q).coeff i
  have hp0 : p ≠ 0 := leadingCoeff_ne_zero.mpr hsw
  have hpdeg : p.natDegree ≤ Q.natDegree := by
    have h := natDegree_coeff_le_natDegree_swap (swap Q) i
    rwa [swap_swap_apply] at h
  have hsub : B.filter (fun y => Q.eval (C y) = 0) ⊆ p.roots.toFinset := by
    intro y hy
    rw [Finset.mem_filter] at hy
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def]
    have hcoeff : p.eval y = ((swap Q).map (evalRingHom y)).coeff i := by
      simp [p, coeff_map]
    rw [hcoeff, swap_map_evalRingHom, hy.2, coeff_zero]
  exact (Finset.card_le_card hsub).trans
    (((Multiset.toFinset_card_le _).trans (card_roots' _)).trans hpdeg)

private theorem card_filter_map_evalRingHom_eq_zero_le [DecidableEq F] {Q : F[X][Y]} (hQ : Q ≠ 0)
    (A : Finset F) : #(A.filter fun x => Q.map (evalRingHom x) = 0) ≤ (swap Q).natDegree := by
  have hsw : swap Q ≠ 0 := fun h => hQ (by simpa using congrArg swap h)
  have h := card_filter_eval_C_eq_zero_le hsw A
  simpa [swap_eval_C] using h

private theorem one_le_bidegree_of_irreducible {P : F[X][Y]} (hP : Irreducible P) :
    1 ≤ (swap P).natDegree + P.natDegree := by
  by_contra hlt
  have hdegY : P.natDegree = 0 := by omega
  have hdegX : (swap P).natDegree = 0 := by omega
  have hP0 : P = C (P.coeff 0) := eq_C_of_natDegree_eq_zero hdegY
  have hc0_deg : (P.coeff 0).natDegree = 0 := by
    have := natDegree_coeff_le_natDegree_swap P 0
    omega
  have hc0 : P.coeff 0 = C ((P.coeff 0).coeff 0) := eq_C_of_natDegree_eq_zero hc0_deg
  have hconst : (P.coeff 0).coeff 0 ≠ 0 := fun h => by
    apply hP.ne_zero
    rw [hP0, hc0, h, map_zero, map_zero]
  have hunit : IsUnit P := by
    rw [hP0, hc0]
    exact ((Ne.isUnit hconst).map C).map C
  exact hP.not_isUnit hunit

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
  simp only [polyOfCoeff, finsetSum_coeff]
  split_ifs with hi hj
  · refine (Finset.sum_eq_single (⟨i, hi⟩, ⟨j, hj⟩) (fun ⟨a, b⟩ _ hne => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans (by simp)
    by_cases hbj : b.val = j
    · simp [coeff_monomial, hbj,
        show a.val ≠ i from fun h => hne (Prod.ext (Fin.ext h) (Fin.ext hbj))]
    · simp [coeff_monomial, hbj]
  · refine Finset.sum_eq_zero fun ij _ => ?_
    simp [coeff_monomial, show ij.2.val ≠ j from fun h => hj (h ▸ ij.2.isLt)]
  · refine Finset.sum_eq_zero fun ij _ => ?_
    have hai : ij.1.val ≠ i := fun h => hi (h ▸ ij.1.isLt)
    by_cases hbj : ij.2.val = j <;> simp [coeff_monomial, hbj, hai]

private theorem exists_errorLocator (E : Finset (F × F)) (e₁ e₂ : ℕ)
    (hE : #E < (e₁ + 1) * (e₂ + 1)) :
    ∃ D : F[X][Y], D ≠ 0 ∧ (swap D).natDegree ≤ e₁ ∧ D.natDegree ≤ e₂ ∧
      ∀ p ∈ E, (D.eval (C p.2)).eval p.1 = 0 := by
  let V := Fin (e₁ + 1) × Fin (e₂ + 1) → F
  let ev : V →ₗ[F] (E → F) :=
    { toFun := fun c p => ((polyOfCoeff e₁ e₂ c).eval (C p.val.2)).eval p.val.1
      map_add' := fun c₁ c₂ => by
        ext p
        have hadd : polyOfCoeff e₁ e₂ (c₁ + c₂) =
            polyOfCoeff e₁ e₂ c₁ + polyOfCoeff e₁ e₂ c₂ := by
          rw [polyOfCoeff, polyOfCoeff, polyOfCoeff, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun ij _ => by
            change monomial ij.2.val (monomial ij.1.val (c₁ ij + c₂ ij)) = _
            rw [map_add, map_add]
        simp [hadd]
      map_smul' := fun r c => by
        ext p
        have hsmul : polyOfCoeff e₁ e₂ (r • c) = C (C r) * polyOfCoeff e₁ e₂ c := by
          rw [polyOfCoeff, polyOfCoeff, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ij _ => by
            change monomial ij.2.val (monomial ij.1.val (r * c ij)) = _
            simp only [← C_mul_X_pow_eq_monomial, map_mul, mul_assoc]
        simp [hsmul] }
  have hdimV : Module.finrank F V = (e₁ + 1) * (e₂ + 1) := by
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  have hdimE : Module.finrank F (E → F) = #E := by
    rw [Module.finrank_pi, Fintype.card_coe]
  have hker_pos : 0 < Module.finrank F (LinearMap.ker ev) := by
    have := LinearMap.finrank_range_add_finrank_ker ev
    have := Submodule.finrank_le (LinearMap.range ev)
    omega
  obtain ⟨⟨c, hc_ker⟩, hc_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hker_pos
  refine ⟨polyOfCoeff e₁ e₂ c,
    fun hD => hc_ne (Subtype.ext (_root_.funext fun ij => ?_)), ?_, ?_,
    fun p hp => congrFun (LinearMap.mem_ker.mp hc_ker) ⟨p, hp⟩⟩
  · have hcc := coeff_coeff_polyOfCoeff e₁ e₂ c ij.1.val ij.2.val
    rw [hD, coeff_zero, coeff_zero, dite_eq_left ij.1.isLt, dite_eq_left ij.2.isLt] at hcc
    exact hcc.symm
  · rw [natDegree_swap_le_iff]
    exact fun j => natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
      rw [coeff_coeff_polyOfCoeff, dite_eq_right (by omega)]
  · refine natDegree_le_iff_coeff_eq_zero.mpr fun j hj => ?_
    ext i
    rw [coeff_coeff_polyOfCoeff, coeff_zero]
    split_ifs <;> first | rfl | omega

end ErrorLocator

/-! ### Step 2: Bivariate Lagrange interpolation of the numerator -/

section GridInterpolation

private theorem exists_gridNumerator [DecidableEq F] {A B : Finset F} {d₁ d₂ e₁ e₂ : ℕ}
    (hd₁ : d₁ + e₁ < #A) (hd₂ : d₂ + e₂ < #B)
    {row col : F → F[X]} (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    {D : F[X][Y]} (hDX : (swap D).natDegree ≤ e₁) (hDY : D.natDegree ≤ e₂)
    (hDE : ∀ p ∈ rowColDisagree A B row col, (D.eval (C p.2)).eval p.1 = 0) :
    ∃ N : F[X][Y],
      (swap N).natDegree ≤ d₁ + (swap D).natDegree ∧
      N.natDegree ≤ d₂ + D.natDegree ∧
      (∀ y ∈ B, N.eval (C y) = D.eval (C y) * row y) ∧
      (∀ x ∈ A, N.map (evalRingHom x) = D.map (evalRingHom x) * col x) := by
  obtain ⟨A₀, hA₀sub, hA₀card⟩ := Finset.exists_subset_card_eq (show d₁ + e₁ + 1 ≤ #A by omega)
  obtain ⟨B₀, hB₀sub, hB₀card⟩ := Finset.exists_subset_card_eq (show d₂ + e₂ + 1 ≤ #B by omega)
  let g : F → F → F := fun x y => (D.eval (C y)).eval x * (row y).eval x
  have hg_col : ∀ x ∈ A, ∀ y ∈ B, g x y = (D.eval (C y)).eval x * (col x).eval y := by
    intro x hx y hy
    dsimp only [g]
    by_cases heq : (row y).eval x = (col x).eval y
    · rw [heq]
    · have hmem : (x, y) ∈ rowColDisagree A B row col :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, heq⟩
      rw [hDE (x, y) hmem, zero_mul, zero_mul]
  let N : F[X][Y] :=
    ∑ a ∈ A₀, ∑ b ∈ B₀,
      C (C (g a b) * Lagrange.basis A₀ id a) * (Lagrange.basis B₀ id b).map C
  have hdeg_basis : ∀ {S : Finset F} {s : F} {k : ℕ}, #S = k + 1 → s ∈ S →
      (Lagrange.basis S id s).natDegree ≤ k := fun {S s k} hcard hs =>
    natDegree_le_of_degree_le <| by
      rw [Lagrange.degree_basis (Set.injOn_id (S : Set F)) hs]
      exact_mod_cast (by omega : #S - 1 ≤ k)
  have hNY0 : N.natDegree ≤ d₂ + e₂ :=
    natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_sum_le_of_forall_le _ _ fun b hb =>
      (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (hdeg_basis hB₀card hb))
  have hNX0 : (swap N).natDegree ≤ d₁ + e₁ := by
    rw [natDegree_swap_le_iff]
    intro j
    rw [finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun a ha => ?_
    rw [finsetSum_coeff]
    refine natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
    rw [coeff_C_mul, coeff_map]
    exact (natDegree_mul_le).trans <| by
      rw [natDegree_C, add_zero]
      exact (natDegree_C_mul_le _ _).trans (hdeg_basis hA₀card ha)
  have hrow_B₀ : ∀ b ∈ B₀, N.eval (C b) = D.eval (C b) * row b := fun b hb => by
    refine eq_of_degrees_lt_of_eval_finset_eq A₀
      (degree_lt_of_natDegree_lt ((natDegree_eval_C_le N b).trans_lt (by omega)))
      (degree_lt_of_natDegree_lt
        ((natDegree_mul_le.trans
          (add_le_add (natDegree_eval_C_le D b) (hrow b (hB₀sub hb)))).trans_lt (by omega)))
      fun x hx => ?_
    have hNb : N.eval (C b) = ∑ a ∈ A₀, C (g a b) * Lagrange.basis A₀ id a := by
      simp only [N, eval_finsetSum, eval_mul, eval_C]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b]
      · rw [Polynomial.eval_map_apply,
          show (Lagrange.basis B₀ id b).eval b = 1 from
            Lagrange.eval_basis_self (Set.injOn_id (B₀ : Set F)) hb,
          map_one, mul_one]
      · intro b' _ hne
        rw [Polynomial.eval_map_apply,
          show (Lagrange.basis B₀ id b').eval b = 0 from
            Lagrange.eval_basis_of_ne (v := id) hne hb,
          map_zero, mul_zero]
      · exact fun h => absurd hb h
    rw [hNb, eval_finsetSum, Finset.sum_eq_single x]
    · rw [eval_mul, eval_C,
        show (Lagrange.basis A₀ id x).eval x = 1 from
          Lagrange.eval_basis_self (Set.injOn_id (A₀ : Set F)) hx,
        mul_one, eval_mul]
    · exact fun a _ hne => by
        rw [eval_mul,
          show (Lagrange.basis A₀ id a).eval x = 0 from
            Lagrange.eval_basis_of_ne (v := id) hne hx,
          mul_zero]
    · exact fun h => absurd hx h
  have hcol_A : ∀ x ∈ A, N.map (evalRingHom x) = D.map (evalRingHom x) * col x := fun x hx => by
    refine eq_of_degrees_lt_of_eval_finset_eq B₀
      (degree_lt_of_natDegree_lt (natDegree_map_le.trans_lt (by omega)))
      (degree_lt_of_natDegree_lt
        ((natDegree_mul_le.trans (add_le_add natDegree_map_le (hcol x hx))).trans_lt
          (by omega))) fun b hb => ?_
    rw [eval_map_evalRingHom, hrow_B₀ b hb, eval_mul, eval_mul, eval_map_evalRingHom]
    exact hg_col x hx b (hB₀sub hb)
  have hrow_B : ∀ y ∈ B, N.eval (C y) = D.eval (C y) * row y := fun y hy => by
    refine eq_of_degrees_lt_of_eval_finset_eq A
      (degree_lt_of_natDegree_lt ((natDegree_eval_C_le N y).trans_lt (by omega)))
      (degree_lt_of_natDegree_lt
        ((natDegree_mul_le.trans (add_le_add (natDegree_eval_C_le D y) (hrow y hy))).trans_lt
          (by omega))) fun x hx => ?_
    rw [← eval_map_evalRingHom, hcol_A x hx, eval_mul, eval_mul, eval_map_evalRingHom]
    exact (hg_col x hx y hy).symm
  have hNX : (swap N).natDegree ≤ d₁ + (swap D).natDegree :=
    natDegree_le_of_map_evalRingHom (A := B) (P := swap N) (by rw [swap_swap_apply]; omega)
      fun y hy => by
        rw [swap_map_evalRingHom, hrow_B y hy]
        exact natDegree_mul_le.trans (by
          have := natDegree_eval_C_le D y
          have := hrow y hy
          omega)
  have hNY : N.natDegree ≤ d₂ + D.natDegree :=
    natDegree_le_of_map_evalRingHom (A := A) (by omega) fun x hx => by
      rw [hcol_A x hx]
      exact natDegree_mul_le.trans (by
        have := natDegree_map_le (f := evalRingHom x) (p := D)
        have := hcol x hx
        omega)
  exact ⟨N, hNX, hNY, hrow_B, hcol_A⟩

end GridInterpolation

/-! ### Step 3: Bivariate divisibility via shared Sylvester resultant bound -/

section Divisibility

private theorem row_sylvester_ineq {B : Finset F} {d₁ d₂ e₁ e₂ : ℕ}
    (hd₂ : d₂ + e₂ < #B)
    {row : F → F[X]} (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    {N₀ D₀ G N D P : F[X][Y]} (hD₀X : (swap D₀).natDegree ≤ e₁) (hD₀Y : D₀.natDegree ≤ e₂)
    (hD₀0 : D₀ ≠ 0) (hGN : N₀ = G * N) (hGD : D₀ = G * D)
    (hNX : (swap N₀).natDegree ≤ d₁ + (swap D₀).natDegree)
    (hNY : N₀.natDegree ≤ d₂ + D₀.natDegree)
    (hrow_eq : ∀ y ∈ B, N₀.eval (C y) = D₀.eval (C y) * row y)
    (hirr : Irreducible P) (hPD : P ∣ D) (hPN : ¬ P ∣ N) :
    (swap P).natDegree * (#B - d₂ - e₂) ≤ P.natDegree * (d₁ + e₁) := by
  classical
  have hG0 : G ≠ 0 := left_ne_zero_of_mul (hGD ▸ hD₀0)
  have hD0 : D ≠ 0 := right_ne_zero_of_mul (hGD ▸ hD₀0)
  have hN0 : N ≠ 0 := fun h => hPN (h ▸ dvd_zero P)
  have hDX_eq := hGD ▸ natDegree_swap_mul hG0 hD0
  have hDY_eq := hGD ▸ natDegree_mul hG0 hD0
  have hNX_eq := hGN ▸ natDegree_swap_mul hG0 hN0
  have hNY_eq := hGN ▸ natDegree_mul hG0 hN0
  have hN_X : (swap N).natDegree ≤ d₁ + (swap D).natDegree := by omega
  have hN_Y : N.natDegree ≤ d₂ + D.natDegree := by omega
  let a := (swap P).natDegree
  let b := P.natDegree
  let m := d₁ + (swap D).natDegree
  have hirr_sw : Irreducible (swap P) := hirr.map swap
  have hndvd_sw : ¬ swap P ∣ swap N := fun ⟨Q, hQ⟩ =>
    hPN ⟨swap Q, by simpa [map_mul, swap_swap_apply] using congrArg swap hQ⟩
  have hrel : IsRelPrime (swap N) (swap P) := fun r hrN hrP =>
    (hirr_sw.dvd_iff.mp hrP).resolve_right fun hass => hndvd_sw (hass.dvd_iff_dvd_left.mpr hrN)
  obtain ⟨Q', hQ'⟩ := hPD
  have hDQ' : (swap D).natDegree = a + (swap Q').natDegree :=
    hQ' ▸ natDegree_swap_mul hirr.ne_zero (right_ne_zero_of_mul (hQ' ▸ hD0))
  let Bgood := B.filter fun y => G.eval (C y) ≠ 0
  have hle_deg : a * #Bgood ≤ a * (d₂ + D.natDegree) + m * b :=
    card_mul_natDegree_le_of_isRelPrime_resultant hrel hirr_sw.ne_zero hN_X
      (fun k => (natDegree_coeff_le_natDegree_swap (swap N) k).trans
        (by rw [swap_swap_apply]; exact hN_Y))
      (fun k => (natDegree_coeff_le_natDegree_swap (swap P) k).trans (by rw [swap_swap_apply]))
      fun y hy => by
        rw [Finset.mem_filter] at hy
        have heq_y : N.eval (C y) = D.eval (C y) * row y := by
          have h0 := hrow_eq y hy.1
          rw [hGN, hGD, eval_mul, eval_mul, mul_assoc] at h0
          exact mul_left_cancel₀ hy.2 h0
        refine ⟨Q'.eval (C y) * row y, ?_, ?_⟩
        · have := natDegree_mul_le.trans (add_le_add (natDegree_eval_C_le Q' y) (hrow y hy.1))
          omega
        · rw [swap_map_evalRingHom, swap_map_evalRingHom, heq_y, hQ', eval_mul]
          ring
  have hbad_le : #(B.filter fun y => G.eval (C y) = 0) ≤ G.natDegree :=
    card_filter_eval_C_eq_zero_le hG0 B
  have hB_split : #Bgood + #(B.filter fun y => G.eval (C y) = 0) = #B := by
    simpa [Bgood] using Finset.card_filter_add_card_filter_not
      (s := B) (p := fun y => G.eval (C y) ≠ 0)
  have hmul_le : m * b ≤ (d₁ + e₁) * b := Nat.mul_le_mul_right b (by omega)
  have h1 : a * (#B - d₂ - e₂) + a * (d₂ + D.natDegree) ≤ a * #Bgood := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left a (by omega)
  nlinarith

private theorem dvd_of_rowCol_mul_eq {A B : Finset F} {d₁ d₂ e₁ e₂ : ℕ}
    (hcond : #B * (d₁ + e₁) + #A * (d₂ + e₂) < #A * #B)
    {row col : F → F[X]} (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hcol : ∀ x ∈ A, (col x).natDegree ≤ d₂)
    {N₀ D₀ : F[X][Y]} (hD₀0 : D₀ ≠ 0)
    (hD₀X : (swap D₀).natDegree ≤ e₁) (hD₀Y : D₀.natDegree ≤ e₂)
    (hN₀X : (swap N₀).natDegree ≤ d₁ + (swap D₀).natDegree)
    (hN₀Y : N₀.natDegree ≤ d₂ + D₀.natDegree)
    (hrow_eq : ∀ y ∈ B, N₀.eval (C y) = D₀.eval (C y) * row y)
    (hcol_eq : ∀ x ∈ A, N₀.map (evalRingHom x) = D₀.map (evalRingHom x) * col x) :
    D₀ ∣ N₀ := by
  classical
  have hd₁ : d₁ + e₁ < #A := by nlinarith
  have hd₂ : d₂ + e₂ < #B := by nlinarith
  suffices hgen : ∀ k : ℕ, ∀ G N D : F[X][Y],
      (swap D).natDegree + D.natDegree ≤ k → N₀ = G * N → D₀ = G * D → D ∣ N by
    exact hgen ((swap D₀).natDegree + D₀.natDegree) 1 N₀ D₀ le_rfl
      (one_mul _).symm (one_mul _).symm
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G N D hk hGN hGD
    have hD0 : D ≠ 0 := right_ne_zero_of_mul (hGD ▸ hD₀0)
    by_cases hunit : IsUnit D
    · exact hunit.dvd
    · obtain ⟨P, hirr, hPD⟩ := WfDvdMonoid.exists_irreducible_factor hunit hD0
      have h1 := one_le_bidegree_of_irreducible hirr
      by_cases hPN : P ∣ N
      · obtain ⟨N₁, rfl⟩ := hPN
        obtain ⟨D₁, rfl⟩ := hPD
        have hsum : (swap (P * D₁)).natDegree + (P * D₁).natDegree =
            ((swap P).natDegree + P.natDegree) + ((swap D₁).natDegree + D₁.natDegree) := by
          rw [natDegree_swap_mul hirr.ne_zero (right_ne_zero_of_mul hD0),
            natDegree_mul hirr.ne_zero (right_ne_zero_of_mul hD0)]
          omega
        exact mul_dvd_mul_left P <| ih ((swap D₁).natDegree + D₁.natDegree) (by omega)
          (G * P) N₁ D₁ le_rfl (by rw [hGN, mul_assoc]) (by rw [hGD, mul_assoc])
      · exfalso
        have hineq_row :=
          row_sylvester_ineq hd₂ hrow hD₀X hD₀Y hD₀0 hGN hGD hN₀X hN₀Y hrow_eq hirr hPD hPN
        have hineq_col : P.natDegree * (#A - d₁ - e₁) ≤ (swap P).natDegree * (d₂ + e₂) := by
          have hndvd_sw : ¬ swap P ∣ swap N := fun ⟨Q, hQ⟩ =>
            hPN ⟨swap Q, by simpa [map_mul, swap_swap_apply] using congrArg swap hQ⟩
          have hsw := row_sylvester_ineq (B := A) (d₁ := d₂) (d₂ := d₁) (e₁ := e₂) (e₂ := e₁)
            hd₁ hcol (by rw [swap_swap_apply]; exact hD₀Y) hD₀X
            (fun h => hD₀0 (by simpa using congrArg swap h))
            (by rw [hGN, map_mul]) (by rw [hGD, map_mul])
            (by rw [swap_swap_apply, swap_swap_apply]; exact hN₀Y) hN₀X
            (fun x hx => by rw [swap_eval_C, swap_eval_C]; exact hcol_eq x hx)
            (hirr.map swap) (_root_.map_dvd swap hPD) hndvd_sw
          rwa [swap_swap_apply] at hsw
        set a := (swap P).natDegree
        set b := P.natDegree
        set x := #A - d₁ - e₁
        set y := #B - d₂ - e₂
        have hA_eq : #A = x + (d₁ + e₁) := by omega
        have hB_eq : #B = y + (d₂ + e₂) := by omega
        rw [hA_eq, hB_eq] at hcond
        have hmul := Nat.mul_le_mul hineq_row hineq_col
        rcases eq_or_ne a 0 with ha | ha <;> rcases eq_or_ne b 0 with hb | hb <;> nlinarith

end Divisibility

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
  have hd₁ : d₁ + e₁ < #A := by nlinarith
  have hd₂ : d₂ + e₂ < #B := by nlinarith
  obtain ⟨D₀, hD₀0, hD₀X, hD₀Y, hD₀E⟩ :=
    exists_errorLocator (rowColDisagree A B row col) e₁ e₂ hE
  obtain ⟨N₀, hN₀X, hN₀Y, hrow_eq, hcol_eq⟩ :=
    exists_gridNumerator hd₁ hd₂ hrow hcol hD₀X hD₀Y hD₀E
  obtain ⟨Q, hQ⟩ :=
    dvd_of_rowCol_mul_eq hcond hrow hcol hD₀0 hD₀X hD₀Y hN₀X hN₀Y hrow_eq hcol_eq
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · have := hQ ▸ natDegree_swap_mul hD₀0 hQ0
      omega
  · rcases eq_or_ne Q 0 with rfl | hQ0
    · simp
    · have := hQ ▸ natDegree_mul hD₀0 hQ0
      omega
  · refine (Finset.card_le_card fun y hy => ?_).trans
      ((card_filter_eval_C_eq_zero_le hD₀0 B).trans hD₀Y)
    rw [Finset.mem_filter] at hy ⊢
    exact ⟨hy.1, Classical.byContradiction fun hDy =>
      hy.2 (mul_left_cancel₀ hDy (by simpa [hQ] using hrow_eq y hy.1))⟩
  · refine (Finset.card_le_card fun x hx => ?_).trans
      ((card_filter_map_evalRingHom_eq_zero_le hD₀0 A).trans hD₀X)
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, Classical.byContradiction fun hDx =>
      hx.2 (mul_left_cancel₀ hDx (by simpa [hQ, Polynomial.map_mul] using hcol_eq x hx.1))⟩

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
  have hAgood : #A - e₁ ≤ #Agood := by
    have h := Finset.card_filter_add_card_filter_not
      (s := A) (p := fun x => Q.map (evalRingHom x) = col x)
    simp only [← ne_eq] at h
    dsimp only [Agood] at *
    omega
  have hrow_slice : ∀ y ∈ Bbad,
      #A - d₁ - e₁ ≤ #(Agood.filter fun x => (row y).eval x ≠ (col x).eval y) := by
    intro y hy
    rw [Finset.mem_filter] at hy
    have hdiff : Q.eval (C y) - row y ≠ 0 := sub_ne_zero.mpr hy.2
    have hsub : Agood.filter (fun x => (row y).eval x = (col x).eval y) ⊆
        (Q.eval (C y) - row y).roots.toFinset := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have hx_good := (Finset.mem_filter.mp hx.1).2
      rw [Multiset.mem_toFinset, mem_roots hdiff, IsRoot.def, eval_sub, ← eval_map_evalRingHom,
        hx_good, hx.2, sub_self]
    have hagree_le : #(Agood.filter fun x => (row y).eval x = (col x).eval y) ≤ d₁ := by
      refine (Finset.card_le_card hsub).trans
        (((Multiset.toFinset_card_le _).trans (card_roots' _)).trans ?_)
      have := natDegree_sub_le (Q.eval (C y)) (row y)
      have := natDegree_eval_C_le Q y
      have := hrow y hy.1
      omega
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := Agood) (p := fun x => (row y).eval x = (col x).eval y)
    simp only [← ne_eq] at hsplit
    omega
  calc #Bbad * (#A - d₁ - e₁)
      = ∑ _y ∈ Bbad, (#A - d₁ - e₁) := by simp
    _ ≤ ∑ y ∈ Bbad, #(Agood.filter fun x => (row y).eval x ≠ (col x).eval y) :=
        Finset.sum_le_sum hrow_slice
    _ = #((Bbad.biUnion fun y =>
          (Agood.filter fun x => (row y).eval x ≠ (col x).eval y).image fun x => (x, y))) := by
        rw [Finset.card_biUnion]
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1]
        · intro y₁ _ y₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          rintro p hp1 hp2
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
          obtain ⟨_, _, hp2⟩ := Finset.mem_image.mp hp2
          exact hne (Prod.mk.inj hp2).2.symm
    _ ≤ #((rowColDisagree A B row col).filter fun p =>
          Q.map (evalRingHom p.1) = col p.1 ∧ Q.eval (C p.2) ≠ row p.2) := by
        refine Finset.card_le_card fun p hp => ?_
        obtain ⟨y, hy, hpy⟩ := Finset.mem_biUnion.mp hp
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hpy
        rw [Finset.mem_filter] at hx hy
        have hx' := Finset.mem_filter.mp hx.1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx'.1, hy.1⟩, hx.2⟩, hx'.2, hy.2⟩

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
  let E₁ := (rowColDisagree A B row col).filter fun p =>
    Q.map (evalRingHom p.1) = col p.1 ∧ Q.eval (C p.2) ≠ row p.2
  let E₂ := (rowColDisagree A B row col).filter fun p =>
    Q.map (evalRingHom p.1) ≠ col p.1 ∧ Q.eval (C p.2) = row p.2
  have h1 : #(B.filter fun y => Q.eval (C y) ≠ row y) * (#A - d₁ - e₁) ≤ #E₁ :=
    card_badRows_mul_le_card_rowColDisagree_goodCol hrow hQX hbadC
  have h2 : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) * (#B - d₂ - e₂) ≤ #E₂ := by
    have hsw := card_badRows_mul_le_card_rowColDisagree_goodCol
      (A := B) (B := A) (d₁ := d₂) (e₁ := e₂) (row := col) (col := row) (Q := swap Q)
      hcol (by rw [swap_swap_apply]; exact hQY) (by simpa [swap_map_evalRingHom] using hbadR)
    have himg :
        ((rowColDisagree B A col row).filter fun p =>
            (swap Q).map (evalRingHom p.1) = row p.1 ∧ (swap Q).eval (C p.2) ≠ col p.2).image
          Prod.swap = E₂ := by
      ext ⟨x, y⟩
      simp [E₂, rowColDisagree, swap_map_evalRingHom, swap_eval_C, ne_comm]
      tauto
    have hcard :
        #((rowColDisagree B A col row).filter fun p =>
            (swap Q).map (evalRingHom p.1) = row p.1 ∧ (swap Q).eval (C p.2) ≠ col p.2) = #E₂ := by
      rw [← himg, Finset.card_image_of_injective _ Prod.swap_injective]
    rw [hcard] at hsw
    simpa [swap_eval_C] using hsw
  have hdisj : Disjoint E₁ E₂ :=
    Finset.disjoint_filter.mpr fun _ _ h₁ h₂ => h₂.1 h₁.1
  have hsub : E₁ ∪ E₂ ⊆ rowColDisagree A B row col :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  calc #(B.filter fun y => Q.eval (C y) ≠ row y) * (#A - d₁ - e₁) +
          #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) * (#B - d₂ - e₂)
      ≤ #E₁ + #E₂ := Nat.add_le_add h1 h2
    _ = #(E₁ ∪ E₂) := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ #(rowColDisagree A B row col) := Finset.card_le_card hsub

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
  have h := card_badRows_mul_le_card_rowColDisagree (A := B) (B := A) (d₁ := d₂) (e₁ := e₂)
    (row := col) (col := row) (Q := swap Q) hcol
    (by rw [swap_swap_apply]; exact hQY)
    (by simpa [swap_map_evalRingHom] using hbadR)
  simpa [swap_eval_C, card_rowColDisagree_swap] using h

/-- **Pointwise grid row-distance boost**: the number of grid points `(x, y) ∈ A ×ˢ B` where
`(Q.eval (C y)).eval x ≠ (row y).eval x` is bounded linearly in `#(rowColDisagree A B row col)`. -/
theorem card_gridRowDisagree_mul_le_card_rowColDisagree [DecidableEq F] {A B : Finset F}
    {d₁ e₁ : ℕ} {row col : F → F[X]} {Q : F[X][Y]}
    (hrow : ∀ y ∈ B, (row y).natDegree ≤ d₁)
    (hQX : (swap Q).natDegree ≤ d₁)
    (hbadC : #(A.filter fun x => Q.map (evalRingHom x) ≠ col x) ≤ e₁) :
    #((A ×ˢ B).filter fun p => (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1) * (#A - d₁ - e₁) ≤
      #A * #(rowColDisagree A B row col) := by
  have hsub : (A ×ˢ B).filter (fun p => (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1) ⊆
      A ×ˢ (B.filter fun y => Q.eval (C y) ≠ row y) := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, hne⟩
    exact Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr
      ⟨hy, fun h => hne (by rw [h])⟩⟩
  have hcard : #((A ×ˢ B).filter fun p => (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1) ≤
      #A * #(B.filter fun y => Q.eval (C y) ≠ row y) :=
    (Finset.card_le_card hsub).trans_eq (Finset.card_product _ _)
  calc #((A ×ˢ B).filter fun p => (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1) * (#A - d₁ - e₁)
      ≤ (#A * #(B.filter fun y => Q.eval (C y) ≠ row y)) * (#A - d₁ - e₁) :=
        Nat.mul_le_mul_right _ hcard
    _ = #A * (#(B.filter fun y => Q.eval (C y) ≠ row y) * (#A - d₁ - e₁)) := mul_assoc _ _ _
    _ ≤ #A * #(rowColDisagree A B row col) :=
        Nat.mul_le_mul_left _ (card_badRows_mul_le_card_rowColDisagree hrow hQX hbadC)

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
    (row := col) (col := row) (Q := swap Q) hcol (by rw [swap_swap_apply]; exact hQY)
    (by simpa [swap_map_evalRingHom] using hbadR)
  have himg : ((B ×ˢ A).filter fun p =>
      ((swap Q).eval (C p.2)).eval p.1 ≠ (col p.2).eval p.1).image Prod.swap =
      (A ×ˢ B).filter fun p => (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2 := by
    ext ⟨x, y⟩
    simp [swap_eval_C, and_comm]
  rw [← Finset.card_image_of_injective _ Prod.swap_injective, himg, card_rowColDisagree_swap] at h
  exact h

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
  have hsub : ((A ×ˢ B).filter fun p =>
        (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
          (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) ⊆
      (A ×ˢ Bbad) ∪ (Abad ×ˢ B) := by
    intro ⟨x, y⟩ hp
    rw [Finset.mem_filter, Finset.mem_product] at hp
    rcases hp with ⟨⟨hx, hy⟩, hne | hne⟩
    · exact Finset.mem_union_left _
        (Finset.mem_product.mpr ⟨hx, Finset.mem_filter.mpr ⟨hy, fun h => hne (by rw [h])⟩⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, fun h => hne (by rw [h])⟩, hy⟩)
  have hcard :
      #((A ×ˢ B).filter fun p =>
          (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
            (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) ≤
        #A * #Bbad + #Abad * #B :=
    (Finset.card_le_card hsub).trans
      ((Finset.card_union_le _ _).trans_eq (by rw [Finset.card_product, Finset.card_product]))
  set m := min (#B * (#A - d₁ - e₁)) (#A * (#B - d₂ - e₂))
  have hm₁ : m ≤ #B * (#A - d₁ - e₁) := min_le_left _ _
  have hm₂ : m ≤ #A * (#B - d₂ - e₂) := min_le_right _ _
  have hjoint := card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree
    hrow hcol hQX hQY hbadR hbadC
  calc #((A ×ˢ B).filter fun p =>
          (Q.eval (C p.2)).eval p.1 ≠ (row p.2).eval p.1 ∨
            (Q.map (evalRingHom p.1)).eval p.2 ≠ (col p.1).eval p.2) * m
      ≤ (#A * #Bbad + #Abad * #B) * m := Nat.mul_le_mul_right m hcard
    _ = (#A * #Bbad) * m + (#Abad * #B) * m := Nat.add_mul _ _ _
    _ ≤ (#A * #Bbad) * (#B * (#A - d₁ - e₁)) + (#Abad * #B) * (#A * (#B - d₂ - e₂)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hm₁) (Nat.mul_le_mul_left _ hm₂)
    _ = #A * #B * (#Bbad * (#A - d₁ - e₁) + #Abad * (#B - d₂ - e₂)) := by ring
    _ ≤ #A * #B * #(rowColDisagree A B row col) := Nat.mul_le_mul_left _ hjoint

/-- Two bivariate polynomials of `Y`-degree `≤ d₂` that each disagree with `row` on at most `e₂`
rows of `B` are equal whenever `d₂ + 2 * e₂ < #B`. -/
theorem eq_of_card_badRows_le [DecidableEq F] {B : Finset F} {d₂ e₂ : ℕ} {row : F → F[X]}
    {Q₁ Q₂ : F[X][Y]} (hQ₁ : Q₁.natDegree ≤ d₂) (hQ₂ : Q₂.natDegree ≤ d₂)
    (h1 : #(B.filter fun y => Q₁.eval (C y) ≠ row y) ≤ e₂)
    (h2 : #(B.filter fun y => Q₂.eval (C y) ≠ row y) ≤ e₂)
    (hB : d₂ + 2 * e₂ < #B) :
    Q₁ = Q₂ := by
  by_contra hne
  have hsub : Q₁ - Q₂ ≠ 0 := sub_ne_zero.mpr hne
  have hzero_le : #(B.filter fun y => (Q₁ - Q₂).eval (C y) = 0) ≤ d₂ :=
    (card_filter_eval_C_eq_zero_le hsub B).trans ((natDegree_sub_le Q₁ Q₂).trans (max_le hQ₁ hQ₂))
  have hcov : B ⊆ (B.filter fun y => (Q₁ - Q₂).eval (C y) = 0) ∪
      ((B.filter fun y => Q₁.eval (C y) ≠ row y) ∪
        (B.filter fun y => Q₂.eval (C y) ≠ row y)) := by
    intro y hy
    by_cases h1y : Q₁.eval (C y) = row y
    · by_cases h2y : Q₂.eval (C y) = row y
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hy, by rw [eval_sub, h1y, h2y, sub_self]⟩)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h2y⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h1y⟩))
  have hle := (Finset.card_le_card hcov).trans <|
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
  omega

/-- Two bivariate polynomials of `X`-degree `≤ d₁` that each disagree with `col` on at most `e₁`
columns of `A` are equal whenever `d₁ + 2 * e₁ < #A`. -/
theorem eq_of_card_badCols_le [DecidableEq F] {A : Finset F} {d₁ e₁ : ℕ} {col : F → F[X]}
    {Q₁ Q₂ : F[X][Y]} (hQ₁ : (swap Q₁).natDegree ≤ d₁) (hQ₂ : (swap Q₂).natDegree ≤ d₁)
    (h1 : #(A.filter fun x => Q₁.map (evalRingHom x) ≠ col x) ≤ e₁)
    (h2 : #(A.filter fun x => Q₂.map (evalRingHom x) ≠ col x) ≤ e₁)
    (hA : d₁ + 2 * e₁ < #A) :
    Q₁ = Q₂ := by
  have h := eq_of_card_badRows_le (B := A) (d₂ := d₁) (e₂ := e₁) (row := col)
    (Q₁ := swap Q₁) (Q₂ := swap Q₂) hQ₁ hQ₂
    (by simpa [swap_eval_C] using h1)
    (by simpa [swap_eval_C] using h2) hA
  simpa using congrArg swap h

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
  have huniq : d₂ + 2 * e₂ < #B ∨ d₁ + 2 * e₁ < #A := by
    by_contra h
    push Not at h
    nlinarith
  obtain ⟨Q, hQX, hQY, hbadR, hbadC⟩ :=
    exists_bivariate_of_rowCol_disagree_lt hrow hcol hcond hE
  refine ⟨Q, ⟨hQX, hQY, hbadR, hbadC,
    card_badRows_mul_add_card_badCols_mul_le_card_rowColDisagree
      hrow hcol hQX hQY hbadR hbadC⟩, ?_⟩
  rintro Q' ⟨hQ'X, hQ'Y, hbadR', hbadC', _⟩
  rcases huniq with hB | hA
  · exact eq_of_card_badRows_le hQ'Y hQY hbadR' hbadR hB
  · exact eq_of_card_badCols_le hQ'X hQX hbadC' hbadC hA

end MainTheorems

end Polynomial.Bivariate
