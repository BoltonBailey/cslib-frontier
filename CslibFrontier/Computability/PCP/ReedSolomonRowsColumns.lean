/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.ReedSolomon
public import CslibFrontier.Computability.PCP.ReedSolomonRowDomains
public import Mathlib.Algebra.Polynomial.Bivariate
import CslibFrontier.Foundations.Algebra.Polynomial.BivariateSwap
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Code.SudanInterpolant
import CslibFrontier.Foundations.Data.Hamming
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateDegreeSplitting
import CslibFrontier.Foundations.RingTheory.Polynomial.BivariateResultant
import Mathlib.FieldTheory.Finiteness

/-!
# Reed–Solomon rows and columns extending a word

A polynomial of degree below `q.natDegree * k` admits a bivariate evaluation table
that agrees with its evaluations on the graph of `q`. Its rows have degree below
`q.natDegree` and its columns have degree below `k`. The rows and columns can be
restricted to different evaluation sets. For the basis split in the additive
recursion, the table gives codewords at the cutoffs derived from the domain sizes.

This is the construction of the honest evaluation table in the proof of
[BenSassonSudan2008], Proposition 6.10, using the degree bounds in (6.7).
When every row and column on a product domain is a codeword, interpolation recovers
a single polynomial with both degree bounds. For approximate agreement, the row
distance bound transfers a bivariate fit on the common columns to an enlarged row.
With few disagreements on a product domain, a vanishing polynomial makes the
products with the row and column fits agree and admit one bivariate interpolant.
Dividing by the vanishing polynomial then recovers a bivariate fit that matches
whole row and column polynomials outside the exceptional slices. When the strict degree
cutoffs are at most a quarter of their respective side lengths, the univariate distance
bound controls the pointwise error by the number of disagreements between the supplied fits.
Consequently, fitting an arbitrary table separately by rows and by columns bounds
its distance to one bivariate polynomial with both cutoffs.
-/

public section

namespace Cslib.PCP

open Polynomial Code Module
open Cslib.ForMathlib.Polynomial
  (degree_eval_lt_mul_iff existsUnique_eval_eq_of_natDegree_pos)
open Cslib.ForMathlib.Polynomial.Bivariate
open scoped Polynomial.Bivariate

variable {F : Type*} [Field F]

private theorem degree_eval_C_lt_of_coeff_degree_lt (Q : F[X][Y]) (y : F) {d : ℕ}
    (hcoeff : ∀ i, (Q.coeff i).degree < d) : (Q.eval (C y)).degree < d := by
  rw [eval_eq_sum, Polynomial.sum]
  refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe d)).2 fun i _ => ?_)
  have := hcoeff i
  compute_degree!

/-- Transfer a bivariate fit on the common columns `A` to the enlarged row `B`, using a
low-degree fit `p` on `B`. Two distinct row polynomials disagree on at least three quarters of
`A`, and `B` has at most twice as many points. This is a row estimate for the extension step
in [BenSassonSudan2008], §6.4, Step 2. -/
theorem hammingDist_evalEval_row_le_of_row_fit [DecidableEq F] (A B : Finset F) {d : ℕ}
    (hcore : 4 * d ≤ A.card) (hrow : B.card ≤ 2 * A.card)
    (f : F → F) (p : F[X]) (Q : F[X][Y]) (y : F)
    (hp : p.degree < d) (hQ : ∀ i, (Q.coeff i).degree < d) :
    hammingDist (fun x : B => f x) (fun x : B => Q.evalEval x y) ≤
      hammingDist (fun x : B => f x) (fun x : B => p.eval x) +
        3 * (hammingDist (fun x : A => f x) (fun x : A => p.eval x) +
          hammingDist (fun x : A => f x) (fun x : A => Q.evalEval x y)) := by
  let q := Q.eval (C y)
  have hq : q.degree < d := degree_eval_C_lt_of_coeff_degree_lt Q y hQ
  change hammingDist _ (fun x : B => q.eval (x : F)) ≤
    _ + 3 * (_ + hammingDist _ (fun x : A => q.eval (x : F)))
  rcases eq_or_ne p q with rfl | heq
  · exact Nat.le_add_right _ _
  have hagree := card_filter_eval_eq_eval_le (ι := A) Subtype.val_injective
    (natDegree_le_pred_of_degree_lt hp) (natDegree_le_pred_of_degree_lt hq) heq
  have htot : _ + hammingDist (fun x : A => p.eval (x : F)) (fun x : A => q.eval (x : F)) =
      A.card := Fintype.card_coe A ▸ card_filter_eq_add_hammingDist _ _
  have := hammingDist_triangle_left (fun x : A => p.eval (x : F))
    (fun x : A => q.eval (x : F)) (fun x : A => f x)
  have := hammingDist_triangle (fun x : B => f x) (fun x : B => p.eval (x : F))
    (fun x : B => q.eval (x : F))
  have : hammingDist (fun x : B => p.eval (x : F)) (fun x : B => q.eval (x : F)) ≤ B.card :=
    Fintype.card_coe B ▸ hammingDist_le_card_fintype
  omega

private theorem evalEval_on_graph (Q : F[X][Y]) (q : F[X]) (z : F) :
    Q.evalEval z (q.eval z) = (Q.eval q).eval z := by
  rw [← eval₂_evalRingHom, ← RingHom.comp_id (evalRingHom z)]
  exact (hom_eval₂ Q (RingHom.id _) (evalRingHom z) q).symm

/-- A polynomial of degree below `q.natDegree * k` extends along the graph of a positive-degree
`q` to a table with Reed–Solomon rows of degree cutoff `q.natDegree` and columns of degree
cutoff `k`. The same table works on every choice of row and column evaluation sets. -/
theorem exists_reedSolomon_rows_columns (p q : F[X]) (hq : 0 < q.natDegree) {k : ℕ}
    (hp : p.natDegree < q.natDegree * k) :
    ∃ table : F → F → F,
      (∀ z, table z (q.eval z) = p.eval z) ∧
      (∀ y (S : Set F), (fun x : S => table x y) ∈ reedSolomon Subtype.val q.natDegree) ∧
      (∀ x (S : Set F), (fun y : S => table x y) ∈ reedSolomon Subtype.val k) := by
  obtain ⟨Q, ⟨heval, _, hcoeff⟩, _⟩ := existsUnique_eval_eq_of_natDegree_pos hq p
  have hrow (i : ℕ) : (Q.coeff i).degree < q.natDegree :=
    degree_eq_natDegree (ne_zero_of_natDegree_gt hq) ▸ hcoeff i
  have hcol : Q.degree < ↑k := (degree_eval_lt_mul_iff hq Q hcoeff k).1 <|
    heval ▸ degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hp)
  exact ⟨Q.evalEval, fun z => (evalEval_on_graph Q q z).trans (congrArg (eval z) heval),
    fun y _ => eval_mem_reedSolomon Subtype.val (degree_eval_C_lt_of_coeff_degree_lt Q y hrow),
    fun x _ => mem_reedSolomon.2 ⟨Q.map (evalRingHom x), degree_map_le.trans_lt hcol,
      funext fun y => map_evalRingHom_eval x y Q⟩⟩

private theorem two_pow_div_eight_eq {k : ℕ} (hk : 5 ≤ k) :
    2 ^ k / 8 = 2 ^ (k / 2) * (2 ^ (k - k / 2) / 8) := by
  rw [← Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 (by omega : 3 ≤ k - k / 2)), ← pow_add,
    Nat.add_sub_of_le (Nat.div_le_self k 2)]

/-- The one-eighth cutoffs for the additive split, expressed in terms of the input dimension. -/
theorem additive_rowColumn_cutoffs [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ} (v : Fin k → F)
    (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) :
    let split := reedSolomonSplitOfBasis v hk
    (∀ label, Nat.card (split.rowSpace label) / 8 = 2 ^ (k / 2)) ∧
      Nat.card split.columnSpace / 8 = 2 ^ (k - k / 2) / 8 := by
  obtain ⟨_, _, _, _, hrows, hcolumns⟩ := reedSolomon_row_column_domains_of_basis v hv hk
  refine ⟨fun label => ?_, ?_⟩
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hrows label, Nat.card_zmod, pow_add,
      show (2 : ℕ) ^ 3 = 8 by decide, Nat.mul_div_cancel _ (by decide : 0 < 8)]
  · rw [Module.natCard_eq_pow_finrank (K := ZMod 2), hcolumns, Nat.card_zmod]

/-- The honest table for the additive Reed–Solomon recursion. On the original graph
it agrees with the input polynomial, and each recursive row or column is a codeword
at the cutoff given by one eighth of the corresponding domain size. This is the
table construction in the proof of [BenSassonSudan2008], Proposition 6.10. -/
theorem exists_additive_reedSolomon_recursive_table [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k)
    (p : F[X]) (hp : p.natDegree < 2 ^ k / 8) :
    let split := reedSolomonSplitOfBasis v hk
    let q := split.vertical
    let rows := split.rowSpace
    let columns := split.columnSpace
    ∃ table : F → F → F,
      (∀ z ∈ Submodule.span (ZMod 2) (Set.range v), table z (q.eval z) = p.eval z) ∧
      (∀ label ∈ split.rowLabels, (fun x : rows label => table x (q.eval label)) ∈
        reedSolomon Subtype.val (Nat.card (rows label) / 8)) ∧
      (∀ x ∈ split.columnLabels, (fun y : columns => table x y) ∈
        reedSolomon Subtype.val (Nat.card columns / 8)) := by
  intro split q rows columns
  obtain ⟨hrows, hcolumns⟩ := additive_rowColumn_cutoffs v hv hk
  have hq : q.natDegree = 2 ^ (k / 2) := natDegree_subspacePoly _
  obtain ⟨table, hagree, hrow, hcol⟩ := exists_reedSolomon_rows_columns p q
    (hq ▸ Nat.two_pow_pos _) ((hq.symm ▸ two_pow_div_eight_eq hk) ▸ hp)
  exact ⟨table, fun z _ => hagree z,
    fun l _ => (hrows l).symm ▸ hq ▸ hrow (q.eval l) (rows l),
    fun x _ => hcolumns.symm ▸ hcol x columns⟩

/-- Restrict a low-bidegree polynomial to the additive split's input graph to obtain a
Reed–Solomon codeword. This is the degree step in [BenSassonSudan2008], §6.4, Step 3. -/
theorem evalEval_additiveGraph_mem_reedSolomon [Algebra (ZMod 2) F] {k : ℕ}
    (v : Fin k → F) (hk : 5 ≤ k) (Q : F[X][Y])
    (hcoeff : ∀ i, (Q.coeff i).degree < ↑(2 ^ (k / 2) : ℕ))
    (hdegree : Q.degree < ↑(2 ^ (k - k / 2) / 8 : ℕ)) :
    let q := (reedSolomonSplitOfBasis v hk).vertical
    ∀ S : Set F, (fun z : S => Q.evalEval (z : F) (q.eval (z : F))) ∈
      reedSolomon Subtype.val (2 ^ k / 8) := by
  intro q S
  have hq : q.natDegree = 2 ^ (k / 2) := natDegree_subspacePoly _
  have hpos : 0 < q.natDegree := hq ▸ Nat.two_pow_pos _
  refine mem_reedSolomon.2 ⟨Q.eval q, ?_, funext fun z => (evalEval_on_graph Q q z).symm⟩
  rw [two_pow_div_eight_eq hk, ← hq]
  exact (degree_eval_lt_mul_iff hpos Q
    (by simpa only [degree_eq_natDegree (ne_zero_of_natDegree_gt hpos), hq] using hcoeff) _).2
    hdegree

/-- A table on a product set whose rows and columns are Reed–Solomon codewords is the
evaluation of one polynomial with both degree cutoffs. Interpolate from a set of `a`
columns, each represented by a polynomial of degree below `b`. -/
theorem exists_bivariate_of_reedSolomon_rows_columns (A B : Finset F) (a b : ℕ)
    (ha : a ≤ A.card) (table : F → F → F)
    (hrow : ∀ y : B, (fun x : A => table x y) ∈ reedSolomon Subtype.val a)
    (hcol : ∀ x : A, (fun y : B => table x y) ∈ reedSolomon Subtype.val b) :
    ∃ Q : F[X][Y], (∀ i, (Q.coeff i).degree < ↑a) ∧ Q.degree < ↑b ∧
      ∀ x ∈ A, ∀ y ∈ B, Q.evalEval x y = table x y := by
  classical
  obtain ⟨S, hSA, hcard⟩ := Finset.exists_subset_card_eq ha
  choose col hcolDegree hcolEval using fun x => mem_reedSolomon.mp (hcol x)
  let P (x : F) : F[X] := if hx : x ∈ A then col ⟨x, hx⟩ else 0
  let Q : F[X][Y] := ∑ x ∈ S, C (Lagrange.basis S id x) * (P x).map C
  refine ⟨Q, fun i => ?_, ?_, fun x hx y hy => ?_⟩
  · simp only [Q, finsetSum_coeff, coeff_C_mul, coeff_map, Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe a)).2 fun x hx => ?_)
    rw [← hcard]
    compute_degree
    rw [Lagrange.degree_basis (Set.injOn_id (S : Set F)) hx]
    exact WithBot.coe_lt_coe.mpr (Nat.sub_lt (Finset.card_pos.mpr ⟨x, hx⟩) Nat.zero_lt_one)
  · rw [Nat.cast_withBot]
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe b)).2 fun x hx => ?_)
    compute_degree
    simpa only [P, dite_eq_left (hSA hx), Nat.cast_withBot] using hcolDegree ⟨x, hSA hx⟩
  · obtain ⟨row, hdegree, heval⟩ := mem_reedSolomon.mp (hrow ⟨y, hy⟩)
    have hQrow : Q.eval (C y) = row :=
      (show Q.eval (C y) = Lagrange.interpolate S id (fun i => (P i).eval y) by
          simp only [Q, Lagrange.interpolate_apply, eval_finsetSum, eval_mul, eval_C,
            eval_map_apply, mul_comm]).trans
        (Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id (S : Set F)) (hcard.symm ▸ hdegree)
          fun i hi => by
            simpa only [P, dite_eq_left (hSA hi), id_eq] using
              (congrFun heval ⟨i, hSA hi⟩).trans
                (congrFun (hcolEval ⟨i, hSA hi⟩) ⟨y, hy⟩).symm).symm
    exact (congrArg (eval x) hQrow).trans (congrFun heval ⟨x, hx⟩)

/-- When the grid disagreements are fewer than `eX * eY`, a nonzero locator `E` with
those degree cutoffs makes the multiplied row and column polynomials agree. If the
grid has enough points for the resulting degree bounds, all those products are
the restrictions of one bivariate polynomial `N`. This is the interpolation step
toward the common-grid proximity bound of [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_locator_mul_slices [DecidableEq F] (A B : Finset F) (rows cols : F → F[X])
    {a b eX eY : ℕ} (hrow : ∀ y ∈ B, (rows y).degree < a)
    (hcol : ∀ x ∈ A, (cols x).degree < b)
    (ha : eX + a ≤ A.card) (hb : eY + b ≤ B.card)
    (hbad : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card < eX * eY) :
    ∃ E N : F[X][Y], E ≠ 0 ∧ (∀ j, (E.coeff j).degree < eX) ∧ E.degree < eY ∧
      (∀ j, (N.coeff j).degree < ↑(eX + a)) ∧ N.degree < ↑(eY + b) ∧
      (∀ y ∈ B, N.eval (C y) = E.eval (C y) * rows y) ∧
      (∀ x ∈ A, N.map (evalRingHom x) = E.map (evalRingHom x) * cols x) := by
  obtain ⟨E, hE, hEX, hEY, hzero⟩ :=
    Polynomial.Bivariate.exists_ne_zero_evalEval_eq_zero_of_card_lt _ hbad
  let row (y : F) := E.eval (C y) * rows y
  let col (x : F) := E.map (evalRingHom x) * cols x
  have hrowDeg (y : F) (hy : y ∈ B) : (row y).degree < ↑(eX + a) :=
    degree_mul_lt_add_of_lt_of_le (degree_eval_C_lt_of_coeff_degree_lt E y hEX) (hrow y hy).le
  have hcolDeg (x : F) (hx : x ∈ A) : (col x).degree < ↑(eY + b) :=
    degree_mul_lt_add_of_lt_of_le (degree_map_le.trans_lt hEY) (hcol x hx).le
  have hagree {x y : F} (hx : x ∈ A) (hy : y ∈ B) : (row y).eval x = (col x).eval y := by
    simp only [row, col, eval_mul, map_evalRingHom_eval]
    by_cases heq : (rows y).eval x = (cols x).eval y
    · rw [heq]
    · rw [← evalEval, hzero (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, heq⟩),
        zero_mul, zero_mul]
  obtain ⟨N, hNX, hNY, hN⟩ := exists_bivariate_of_reedSolomon_rows_columns A B _ _ ha
    (fun x y => (row y).eval x)
    (fun y => eval_mem_reedSolomon Subtype.val (hrowDeg y y.property))
    (fun x => mem_reedSolomon.mpr ⟨col x, hcolDeg x x.property,
      funext fun y => (hagree x.property y.property).symm⟩)
  exact ⟨E, N, hE, hEX, hEY, hNX, hNY,
    fun y hy => eq_of_degrees_lt_of_eval_finset_eq A
      ((degree_eval_C_lt_of_coeff_degree_lt N y hNX).trans_le (Nat.cast_le.mpr ha))
      ((hrowDeg y hy).trans_le (Nat.cast_le.mpr ha)) fun x hx => hN x hx y hy,
    fun x hx => eq_of_degrees_lt_of_eval_finset_eq B
      (degree_map_le.trans_lt (hNY.trans_le (Nat.cast_le.mpr hb)))
      ((hcolDeg x hx).trans_le (Nat.cast_le.mpr hb)) fun y hy => by
        rw [map_evalRingHom_eval, hN x hx y hy, hagree hx hy]⟩

/-- If the row and column fits disagree at fewer than `eX * eY` grid points, the
same bivariate polynomial fits all but at most `eY - 1` rows and `eX - 1` columns,
provided the two interpolant degree bounds divided by the corresponding grid sizes
sum to less than one. The degree cutoffs `a` and `b` are positive. This is a slice
agreement step toward the product-set proximity estimate in [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_agree_on_grid_slices [DecidableEq F] (A B : Finset F)
    (rows cols : F → F[X])
    {a b eX eY : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b)
    (hsize : (eX + a - 1) * B.card + (eY + b - 1) * A.card < A.card * B.card)
    (hbad : ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card < eX * eY) :
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      B.card - (eY - 1) ≤ (B.filter fun y => Q.eval (C y) = rows y).card ∧
      A.card - (eX - 1) ≤ (A.filter fun x => Q.map (evalRingHom x) = cols x).card := by
  have hA : eX + a ≤ A.card := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ eX + a)]
  have hB : eY + b ≤ B.card := by nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ eY + b)]
  obtain ⟨E, N, hE, hEX, hEY, hNX, hNY, hNrow, hNcol⟩ :=
    exists_bivariate_locator_mul_slices A B rows cols hrow hcol hA hB hbad
  have hEdegX := (Bivariate.natDegree_swap_le_iff E _).2 fun j =>
    natDegree_le_pred_of_degree_lt (hEX j)
  have hEdegY := natDegree_le_pred_of_degree_lt hEY
  obtain ⟨Q, _, hQX, hQY, hQcol, hQrow⟩ := exists_quotient_of_slice_mul
    (rX := a - 1) (rY := b - 1) A B hE
    ((Bivariate.natDegree_swap_le_iff N _).2 fun j => natDegree_le_pred_of_degree_lt (hNX j))
    (natDegree_le_pred_of_degree_lt hNY) hsize (by omega) (by omega)
    (fun x hx => ⟨natDegree_le_pred_of_degree_lt (hcol x hx), hNcol x hx⟩)
    (fun y hy => ⟨natDegree_le_pred_of_degree_lt (hrow y hy), hNrow y hy⟩)
  exact ⟨Q, fun j => degree_le_natDegree.trans_lt (Nat.cast_lt.mpr
      (((Bivariate.natDegree_swap_le_iff Q _).1 hQX j).trans_lt (by omega))),
    degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (by omega)),
    (Nat.sub_le_sub_left hEdegY _).trans <|
      (show B.card - E.natDegree ≤ (B.filter fun y => E.eval (C y) ≠ 0).card by
        simpa only [Bivariate.swap_swap_apply, ← Bivariate.eval_C_eq_map_swap] using
          card_sub_natDegree_swap_le_filter_map_ne_zero B
            ((map_ne_zero_iff Bivariate.swap Bivariate.swap.injective).2 hE)).trans
        (Finset.card_le_card (Finset.monotone_filter_right B hQrow)),
    (Nat.sub_le_sub_left hEdegX _).trans
      ((card_sub_natDegree_swap_le_filter_map_ne_zero A hE).trans
        (Finset.card_le_card (Finset.monotone_filter_right A hQcol)))⟩

private theorem card_filter_eval_ne_le_twice [DecidableEq F] (A S : Finset F)
    (hSA : S ⊆ A) {p q : F[X]} {d : ℕ} (hp : p.degree < d) (hq : q.degree < d)
    (hsize : A.card ≤ 2 * (S.card - (d - 1))) (f : F → F)
    (hf : ∀ x ∈ S, q.eval x = f x) :
    (A.filter fun x => p.eval x ≠ q.eval x).card ≤ 2 * (A.filter fun x => p.eval x ≠ f x).card := by
  rcases eq_or_ne p q with rfl | heq
  · simp
  have hagree : (S.filter fun x => p.eval x = q.eval x).card ≤ d - 1 :=
    (card_le_degree_of_subset_roots fun x hx => (mem_roots (sub_ne_zero.2 heq)).2
      (by simp [(Finset.mem_filter.1 hx).2])).trans
      ((natDegree_sub_le_of_le (natDegree_le_pred_of_degree_lt hp)
        (natDegree_le_pred_of_degree_lt hq)).trans_eq (max_self _))
  have hsep := Finset.card_filter_add_card_filter_not (s := S) (fun x => p.eval x = q.eval x)
  have hsub := Finset.card_le_card (s := S.filter fun x => ¬p.eval x = q.eval x)
    (t := A.filter fun x => p.eval x ≠ f x) fun x hx =>
      Finset.mem_filter.2 ⟨hSA (Finset.mem_filter.1 hx).1,
        hf x (Finset.mem_filter.1 hx).1 ▸ (Finset.mem_filter.1 hx).2⟩
  have hA := Finset.card_filter_le A (fun x => p.eval x ≠ q.eval x)
  omega

/-- For degree cutoffs at most one quarter of the corresponding side lengths, a common
bivariate fit disagrees with each family of slice fits on at most sixteen times the
number of grid points where the families disagree. This bounds the distance to the
common fit in the product-set argument of [BenSassonSudan2008], §6.6. -/
theorem exists_bivariate_close_to_grid_slices [DecidableEq F] (A B : Finset F)
    (rows cols : F → F[X]) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : 4 * a ≤ A.card) (hB : 4 * b ≤ B.card)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b) :
    let bad := ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ Q.evalEval z.1 z.2).card ≤ 16 * bad ∧
      ((A ×ˢ B).filter fun z => (cols z.1).eval z.2 ≠ Q.evalEval z.1 z.2).card ≤ 16 * bad := by
  let bad := ((A ×ˢ B).filter fun z => (rows z.2).eval z.1 ≠ (cols z.1).eval z.2).card
  let eX := (A.card + 3) / 4
  let eY := (B.card + 3) / 4
  by_cases hsmall : bad < eX * eY
  · have hsize : (eX + a - 1) * B.card + (eY + b - 1) * A.card < A.card * B.card := by
      nlinarith [show 2 * (eX + a - 1) < A.card by omega,
        show 2 * (eY + b - 1) < B.card by omega,
        show 0 < A.card by omega, show 0 < B.card by omega]
    obtain ⟨Q, hQX, hQY, hgoodRows, hgoodCols⟩ :=
      exists_bivariate_agree_on_grid_slices A B rows cols ha hb hrow hcol hsize hsmall
    set goodRows := B.filter fun y => Q.eval (C y) = rows y
    set goodCols := A.filter fun x => Q.map (evalRingHom x) = cols x
    have hscale : 2 * bad ≤ 16 * bad := Nat.mul_le_mul_right _ (by decide)
    refine ⟨Q, hQX, hQY, (le_trans ?_ hscale), (le_trans ?_ hscale)⟩
    · simpa only [bad, Finset.card_filter, Finset.sum_product_right, evalEval, ← Finset.mul_sum]
        using Finset.sum_le_sum (s := B) fun y hy =>
          card_filter_eval_ne_le_twice A goodCols (Finset.filter_subset _ _) (hrow y hy)
            (degree_eval_C_lt_of_coeff_degree_lt Q y hQX) (by omega)
            (fun x => (cols x).eval y) fun x hx => by
              rw [← evalEval, ← map_evalRingHom_eval, (Finset.mem_filter.1 hx).2]
    · simpa only [bad, Finset.card_filter, Finset.sum_product, ← map_evalRingHom_eval, ne_comm,
        ← Finset.mul_sum] using Finset.sum_le_sum (s := A) fun x hx =>
          card_filter_eval_ne_le_twice B goodRows (Finset.filter_subset _ _) (hcol x hx)
            (degree_map_le.trans_lt hQY) (by omega)
            (fun y => (rows y).eval x) fun y hy => by
              rw [map_evalRingHom_eval, evalEval, (Finset.mem_filter.1 hy).2]
  · have hgrid : (A ×ˢ B).card ≤ 16 * bad := by
      rw [Finset.card_product]
      nlinarith [show A.card ≤ 4 * eX by omega, show B.card ≤ 4 * eY by omega]
    exact ⟨0, by simp, by simp, (Finset.card_filter_le _ _).trans hgrid,
      (Finset.card_filter_le _ _).trans hgrid⟩

private theorem card_filter_ne_triangle {ι β : Type*} [DecidableEq β] (S : Finset ι)
    (f g h : ι → β) :
    (S.filter fun i => f i ≠ h i).card ≤
      (S.filter fun i => f i ≠ g i).card + (S.filter fun i => g i ≠ h i).card := by
  classical
  exact (Finset.card_le_card fun i hi => by
    simp only [Finset.mem_union, Finset.mem_filter] at hi ⊢
    grind).trans (Finset.card_union_le _ _)

/-- A table on a product set has a common bivariate fit with distance at most seventeen
times the sum of the supplied row and column error counts on that grid. The positive
strict degree cutoffs `a` and `b` satisfy `4 * a ≤ A.card` and `4 * b ≤ B.card`.
This estimate is adapted from [BenSassonSudan2008], Lemma 6.13, which uses minimum
fractional errors over all fits and inclusive degree bounds `d₁ ≤ |A| / 4` and
`d₂ ≤ |B| / 8`. The strict first-axis cutoff here can exclude the lemma's endpoint
when `A.card` is a multiple of four. -/
theorem exists_bivariate_close_to_received_grid [DecidableEq F] (A B : Finset F)
    (table : F → F → F) (rows cols : F → F[X]) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : 4 * a ≤ A.card) (hB : 4 * b ≤ B.card)
    (hrow : ∀ y ∈ B, (rows y).degree < a) (hcol : ∀ x ∈ A, (cols x).degree < b) :
    let grid := A ×ˢ B
    let rowErrors := (grid.filter fun z => table z.1 z.2 ≠ (rows z.2).eval z.1).card
    let colErrors := (grid.filter fun z => table z.1 z.2 ≠ (cols z.1).eval z.2).card
    ∃ Q : F[X][Y], (∀ j, (Q.coeff j).degree < a) ∧ Q.degree < b ∧
      (grid.filter fun z => table z.1 z.2 ≠ Q.evalEval z.1 z.2).card ≤
        17 * (rowErrors + colErrors) := by
  dsimp only
  obtain ⟨Q, hQX, hQY, hQrow, _⟩ :=
    exists_bivariate_close_to_grid_slices A B rows cols ha hb hA hB hrow hcol
  have hfam := card_filter_ne_triangle (A ×ˢ B) (fun z => (rows z.2).eval z.1)
    (fun z => table z.1 z.2) (fun z => (cols z.1).eval z.2)
  have htable := card_filter_ne_triangle (A ×ˢ B) (fun z => table z.1 z.2)
    (fun z => (rows z.2).eval z.1) (fun z => Q.evalEval z.1 z.2)
  rw [Finset.filter_congr fun _ _ => ne_comm (b := table _ _)] at hfam
  exact ⟨Q, hQX, hQY, by omega⟩

/-- If all enlarged rows and common columns are codewords, the additive split's
input graph is a codeword. This is the exact-agreement case of the table argument
in [BenSassonSudan2008], §6.4. -/
theorem mem_reedSolomon_additiveGraph_of_rows_columns [Algebra (ZMod 2) F]
    [FiniteDimensional (ZMod 2) F] {k : ℕ} (v : Fin k → F)
    (hv : LinearIndependent (ZMod 2) v) (hk : 5 ≤ k) (table : F → F → F) :
    let split := reedSolomonSplitOfBasis v hk
    (∀ label : split.rowLabels, (fun x : split.rowSpace label =>
      table x (split.vertical.eval label)) ∈ reedSolomon Subtype.val
        (Nat.card (split.rowSpace label) / 8)) →
    (∀ x : split.columnLabels, (fun y : split.columnSpace => table x y) ∈
      reedSolomon Subtype.val (Nat.card split.columnSpace / 8)) →
    (fun z : Submodule.span (ZMod 2) (Set.range v) => table z (split.vertical.eval z)) ∈
      reedSolomon Subtype.val (2 ^ k / 8) := by
  classical
  intro split hrow hcolumn
  let : Finite F := Module.finite_of_finite (ZMod 2)
  let hA := Set.toFinite (split.columnLabels : Set F)
  let hB := Set.toFinite (split.columnSpace : Set F)
  have hW (label : F) : split.columnLabels ≤ split.rowSpace label := le_sup_left
  have hcard : 2 ^ (k / 2) ≤ hA.toFinset.card :=
    (card_toFinset_reedSolomonSplitOfBasis_columnLabels v hv hk).symm ▸
      Nat.le_mul_of_pos_left _ (by decide)
  obtain ⟨hrowCutoff, hcolCutoff⟩ := additive_rowColumn_cutoffs v hv hk
  choose row hdeg heval using fun label => mem_reedSolomon.mp (hrow label)
  obtain ⟨Q, hcoeff, hQdeg, hagree⟩ := exists_bivariate_of_reedSolomon_rows_columns hA.toFinset
    hB.toFinset (2 ^ (k / 2)) (2 ^ (k - k / 2) / 8) hcard table
    (fun y => by
      obtain ⟨l, hl, hyl⟩ := Submodule.mem_map.mp (hB.mem_toFinset.mp y.property)
      change split.vertical.eval l = y.val at hyl
      exact mem_reedSolomon.mpr ⟨row ⟨l, hl⟩, hrowCutoff l ▸ hdeg ⟨l, hl⟩, funext fun x =>
        (congrFun (heval ⟨l, hl⟩) ⟨x, hW l (hA.mem_toFinset.mp x.property)⟩).trans
          (congrArg (table x) hyl)⟩)
    (fun x => mem_reedSolomon.mpr <|
      (mem_reedSolomon.mp (hcolumn ⟨x, hA.mem_toFinset.mp x.property⟩)).imp
        fun _ ⟨hp, hpval⟩ => ⟨hcolCutoff ▸ hp, funext fun y =>
          congrFun hpval ⟨y, hB.mem_toFinset.mp y.property⟩⟩)
  obtain ⟨_, hgraph, _, _, _, _⟩ := reedSolomon_row_column_domains_of_basis v hv hk
  convert evalEval_additiveGraph_mem_reedSolomon v hk Q hcoeff hQdeg
    (Submodule.span (ZMod 2) (Set.range v) : Set F) using 1
  funext z
  obtain ⟨l, hl, hz, hy⟩ := hgraph z z.property
  change split.vertical.eval (z : F) = split.vertical.eval l at hy
  rw [hy, evalEval, eq_of_degrees_lt_of_eval_finset_eq hA.toFinset
    ((degree_eval_C_lt_of_coeff_degree_lt _ _ hcoeff).trans_le (Nat.cast_le.mpr hcard))
    ((hrowCutoff l ▸ hdeg ⟨l, hl⟩).trans_le (Nat.cast_le.mpr hcard)) fun x hx =>
      (hagree x hx (split.vertical.eval l)
        (hB.mem_toFinset.mpr (Submodule.mem_map.mpr ⟨l, hl, rfl⟩))).trans
        (congrFun (heval ⟨l, hl⟩) ⟨x, hW l (hA.mem_toFinset.mp hx)⟩).symm]
  exact (congrFun (heval ⟨l, hl⟩) ⟨z, hz⟩).symm

end Cslib.PCP
