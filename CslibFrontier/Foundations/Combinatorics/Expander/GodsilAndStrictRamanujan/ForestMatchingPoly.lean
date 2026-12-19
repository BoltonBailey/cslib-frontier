/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.Internal
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Forest Matching Polynomials, Sachs' Identity, and Strict Heilmann–Lieb Confinement

Proves strict two-sided `|r| < 2 √(d - 1)` root confinement for `matchingPoly G` (`2 ≤ d`),
Sachs' forest identity `matchingPoly T = (T.adjMatrix ℝ).charpoly` on finite acyclic graphs, and
strict eigenvalue confinement on forests.

## References

* H. Sachs, *Beziehungen zwischen den in einem Graphen enthaltenen Kreisen und seinem
  charakteristischen Polynom*, Publ. Math. Debrecen 11, 119–134, 1964.
* [O. J. Heilmann and E. H. Lieb, *Theory of Monomer-Dimer Systems*][HeilmannLieb1972]
-/

public section

namespace Cslib.InterlacingFamilies

open Finset Matrix Polynomial
open scoped BigOperators

private theorem matchingPoly_eval_neg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : ℝ) :
    (Cslib.Ramanujan.matchingPoly G).eval (-x) =
      (-1 : ℝ) ^ Fintype.card V * (Cslib.Ramanujan.matchingPoly G).eval x := by
  change (Polynomial.evalRingHom (-x)) (∑ M ∈ Cslib.Ramanujan.matchingsFinset G, _) =
    (-1 : ℝ) ^ Fintype.card V *
      (Polynomial.evalRingHom x) (∑ M ∈ Cslib.Ramanujan.matchingsFinset G, _)
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  have h2le := Cslib.Ramanujan.two_mul_card_le_of_mem_matchingsFinset hM
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coe_evalRingHom, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hneg_pow : (-x) ^ (Fintype.card V - 2 * M.card) =
      (-1 : ℝ) ^ Fintype.card V * x ^ (Fintype.card V - 2 * M.card) := by
    rw [neg_eq_neg_one_mul x, mul_pow]
    congr 1
    have hsq : (-1 : ℝ) ^ (2 * M.card) = 1 := by
      rw [pow_mul]
      norm_num
    conv_rhs =>
      rw [show Fintype.card V = (Fintype.card V - 2 * M.card) + 2 * M.card by omega,
        pow_add, hsq, mul_one]
  rw [hneg_pow]
  ring

/-- Strict two-sided `|r| < 2 √(d - 1)` confinement for all roots of `matchingPoly G` (`2 ≤ d`). -/
theorem abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d)
    {r : ℝ} (hr : r ∈ (Cslib.Ramanujan.matchingPoly G).roots) :
    |r| < 2 * Real.sqrt ((d : ℝ) - 1) := by
  have heval0 : (Cslib.Ramanujan.matchingPoly G).eval r = 0 := Polynomial.isRoot_of_mem_roots hr
  rw [abs_lt]
  refine ⟨?_, ?_⟩
  · by_contra hle
    push Not at hle
    have hpos := Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le G hd hdeg (by linarith :
      2 * Real.sqrt ((d : ℝ) - 1) ≤ -r)
    rw [matchingPoly_eval_neg G r, heval0, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  · by_contra hge
    push Not at hge
    have hpos := Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le G hd hdeg hge
    linarith

/-- Every nonempty finite acyclic graph has a vertex of degree at most `1`. -/
private theorem exists_degree_le_one_of_isAcyclic {W : Type*} [Fintype W]
    [Nonempty W] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    ∃ v : W, T.degree v ≤ 1 := by
  classical
  by_contra hall
  push Not at hall
  have hsum_deg : ∑ _ : W, 2 ≤ ∑ v : W, T.degree v := Finset.sum_le_sum fun v _ => hall v
  rw [Finset.sum_const, card_univ, smul_eq_mul] at hsum_deg
  have htwice := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset] at hedge
  omega

/-- Reindexing an induced subgraph's `charmatrix` agrees with `submatrix` of the ambient
`charmatrix`. -/
private theorem det_charmatrix_submatrix_induce {W α : Type*} [Fintype W] [DecidableEq W]
    [Fintype α] [DecidableEq α] (T : SimpleGraph W) [DecidableRel T.Adj]
    {P : Set W} [Fintype P] (e : α ≃ P) :
    ((T.adjMatrix ℝ).charmatrix.submatrix (fun i => (e i).val) (fun i => (e i).val)).det =
      ((T.induce P).adjMatrix ℝ).charpoly := by
  have h : (T.adjMatrix ℝ).charmatrix.submatrix (fun i => (e i).val) (fun i => (e i).val) =
      Matrix.reindex e.symm e.symm ((T.induce P).adjMatrix ℝ).charmatrix := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.submatrix_apply, Matrix.reindex_apply, Equiv.symm_symm,
      Matrix.charmatrix, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      RingHom.mapMatrix_apply, Matrix.map_apply, SimpleGraph.adjMatrix_apply,
      SimpleGraph.induce_adj, Subtype.ext_iff]
  rw [h, Matrix.det_reindex_self, Matrix.charpoly]

/-- Determinant of a square matrix whose column `0` vanishes below the diagonal. -/
private theorem det_of_col_zero_succ_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (B : Matrix (Fin (n + 1)) (Fin (n + 1)) R) (h0 : ∀ i : Fin n, B i.succ 0 = 0) :
    B.det = B 0 0 * (B.submatrix Fin.succ Fin.succ).det := by
  rw [Matrix.det_succ_column_zero B, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun i _ => by rw [h0 i, mul_zero, zero_mul], add_zero]
  simp

/-- Adjacency `charpoly` cofactor identity at an isolated vertex `v`. -/
private theorem adjMatrix_charpoly_of_neighborFinset_empty {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (v : W) (hnb : T.neighborFinset v = ∅) :
    (T.adjMatrix ℝ).charpoly =
      Polynomial.X * ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charpoly := by
  let m := Fintype.card {w : W | w ≠ v}
  let e₁ : Fin m ≃ {w : W | w ≠ v} := (Fintype.equivFin _).symm
  let e : Fin (m + 1) ≃ W :=
    (finSuccEquiv m).trans <| (Equiv.optionCongr e₁).trans (Equiv.optionSubtypeNe v)
  have he0 : e 0 = v := rfl
  have he_succ : ∀ i : Fin m, e i.succ = (e₁ i).val := fun _ => rfl
  let A : Matrix (Fin (m + 1)) (Fin (m + 1)) (Polynomial ℝ) :=
    (T.adjMatrix ℝ).charmatrix.submatrix e e
  have hcol0 : ∀ i : Fin m, A i.succ 0 = 0 := fun i => by
    have hne : (e₁ i).val ≠ v := (e₁ i).property
    have hna : ¬ T.Adj (e₁ i).val v := fun hadj =>
      notMem_empty (e₁ i).val (hnb ▸ (SimpleGraph.mem_neighborFinset T v _).mpr hadj.symm)
    simp [A, he0, he_succ, Matrix.charmatrix, SimpleGraph.adjMatrix_apply, hne, hna]
  have hdet1 : (A.submatrix Fin.succ Fin.succ).det =
      ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charpoly := by
    simpa only [A, Matrix.submatrix_submatrix, Function.comp_def, he_succ] using
      det_charmatrix_submatrix_induce T e₁
  rw [Matrix.charpoly, ← Matrix.det_reindex_self e.symm, Matrix.reindex_apply, Equiv.symm_symm]
  change A.det = _
  rw [det_of_col_zero_succ_eq_zero A hcol0, hdet1,
    show A 0 0 = Polynomial.X by simp [A, he0, Matrix.charmatrix, SimpleGraph.adjMatrix_apply]]

/-- Enumeration of `W \ {v}` placing `u` at `0` and `e₂` on `Fin.succ`. -/
private def equivFinNeFirst {W : Type*} [DecidableEq W] {v u : W} (hvu : v ≠ u) {m : ℕ}
    (e₂ : Fin m ≃ {w : W | w ≠ v ∧ w ≠ u}) :
    Fin (m + 1) ≃ {w : W | w ≠ v} :=
  let u' : {w : W | w ≠ v} := ⟨u, hvu.symm⟩
  let eSub : {w : W | w ≠ v ∧ w ≠ u} ≃ {w : {w : W | w ≠ v} // w ≠ u'} :=
    { toFun := fun w => ⟨⟨w.val, w.property.1⟩, fun h => w.property.2 (congrArg Subtype.val h)⟩
      invFun := fun w => ⟨w.val.val, w.val.property, fun h => w.property (Subtype.ext h)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  (finSuccEquiv m).trans <| (Equiv.optionCongr (e₂.trans eSub)).trans (Equiv.optionSubtypeNe u')

/-- Adjacency `charpoly` cofactor identity at a leaf vertex `v` with unique neighbor `u`. -/
private theorem adjMatrix_charpoly_of_neighborFinset_singleton {W : Type*} [Fintype W]
    [DecidableEq W] (T : SimpleGraph W) [DecidableRel T.Adj] (v u : W)
    (hnb : T.neighborFinset v = {u}) :
    (T.adjMatrix ℝ).charpoly =
      Polynomial.X * ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charpoly -
        ((T.induce {w : W | w ≠ v ∧ w ≠ u}).adjMatrix ℝ).charpoly := by
  classical
  have huv : T.Adj v u :=
    (SimpleGraph.mem_neighborFinset T v u).mp (hnb ▸ mem_singleton_self u)
  have hvu : v ≠ u := T.ne_of_adj huv
  have honly : ∀ w : W, T.Adj v w ↔ w = u := fun w => by
    rw [← SimpleGraph.mem_neighborFinset, hnb, mem_singleton]
  let W₁ := {w : W | w ≠ v}
  let W₂ := {w : W | w ≠ v ∧ w ≠ u}
  let m := Fintype.card W₂
  let e₂ : Fin m ≃ W₂ := (Fintype.equivFin W₂).symm
  let e₁ : Fin (m + 1) ≃ W₁ := equivFinNeFirst hvu e₂
  let e : Fin (m + 2) ≃ W :=
    (finSuccEquiv (m + 1)).trans <| (Equiv.optionCongr e₁).trans (Equiv.optionSubtypeNe v)
  have he0 : e 0 = v := rfl
  have he1 : e 1 = u := rfl
  have he_succ : ∀ i : Fin (m + 1), e i.succ = (e₁ i).val := fun _ => rfl
  have he_ss : ∀ i : Fin m, e i.succ.succ = (e₂ i).val := fun _ => rfl
  let A : Matrix (Fin (m + 2)) (Fin (m + 2)) (Polynomial ℝ) :=
    (T.adjMatrix ℝ).charmatrix.submatrix e e
  have hA0_ss : ∀ j : Fin m, A 0 j.succ.succ = 0 := fun j => by
    have hna : ¬ T.Adj v (e₂ j).val := fun h => (e₂ j).property.2 ((honly _).mp h)
    simp [A, he0, he_ss, Matrix.charmatrix, SimpleGraph.adjMatrix_apply,
      (e₂ j).property.1.symm, hna]
  have hdet1 : (A.submatrix Fin.succ Fin.succ).det = ((T.induce W₁).adjMatrix ℝ).charpoly := by
    simpa only [A, Matrix.submatrix_submatrix, Function.comp_def, he_succ] using
      det_charmatrix_submatrix_induce T e₁
  have hdet2 : (A.submatrix Fin.succ (Fin.succ 0).succAbove).det =
      -((T.induce W₂).adjMatrix ℝ).charpoly := by
    let B := A.submatrix Fin.succ (Fin.succ 0).succAbove
    have hBcol0 : ∀ i : Fin m, B i.succ 0 = 0 := fun i => by
      have hna : ¬ T.Adj (e₂ i).val v := fun h => (e₂ i).property.2 ((honly _).mp h.symm)
      simp [B, A, he0, he_ss, Matrix.charmatrix, SimpleGraph.adjMatrix_apply,
        (e₂ i).property.1, hna]
    have hB00 : B 0 0 = -1 := by
      simp [B, A, he0, he1, Matrix.charmatrix, SimpleGraph.adjMatrix_apply, hvu.symm, huv.symm]
    have hBsub : B.submatrix Fin.succ Fin.succ =
        (T.adjMatrix ℝ).charmatrix.submatrix (fun i => (e₂ i).val) (fun i => (e₂ i).val) :=
      Matrix.ext fun i j => by
        have h1s : (Fin.succ 0 : Fin (m + 2)).succAbove j.succ = j.succ.succ :=
          Fin.ext (by simp [Fin.succAbove, Fin.lt_def])
        simp only [B, A, Matrix.submatrix_apply, h1s, he_ss]
    rw [det_of_col_zero_succ_eq_zero B hBcol0, hB00, hBsub,
      det_charmatrix_submatrix_induce T e₂, neg_one_mul]
  rw [Matrix.charpoly, ← Matrix.det_reindex_self e.symm, Matrix.reindex_apply, Equiv.symm_symm]
  change A.det = _
  rw [Matrix.det_succ_row_zero A, Fin.sum_univ_succ, Fin.sum_univ_succ,
    Finset.sum_eq_zero fun j _ => by rw [hA0_ss j, mul_zero, zero_mul], add_zero,
    Fin.val_zero, pow_zero, one_mul, Fin.succAbove_zero, hdet1,
    Fin.val_succ, Fin.val_zero, pow_one, hdet2,
    show A 0 0 = Polynomial.X by simp [A, he0, Matrix.charmatrix, SimpleGraph.adjMatrix_apply],
    show A 0 (Fin.succ 0) = -1 by
      simp [A, he0, he1, Matrix.charmatrix, SimpleGraph.adjMatrix_apply, hvu, huv]]
  ring

/-- Cofactor recurrence for `(T.adjMatrix ℝ).charpoly` at a vertex `v` of degree `≤ 1`. -/
private theorem adjMatrix_charpoly_of_degree_le_one {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (v : W) (hdeg : T.degree v ≤ 1) :
    (T.adjMatrix ℝ).charpoly =
      Polynomial.X * ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charpoly -
      ∑ u ∈ T.neighborFinset v,
        ((T.induce {w : W | w ≠ v ∧ w ≠ u}).adjMatrix ℝ).charpoly := by
  have hcard : (T.neighborFinset v).card ≤ 1 := by rwa [SimpleGraph.card_neighborFinset_eq_degree]
  rcases Nat.eq_zero_or_pos (T.neighborFinset v).card with h0 | hpos
  · have hemp : T.neighborFinset v = ∅ := Finset.card_eq_zero.mp h0
    rw [hemp, Finset.sum_empty, sub_zero]
    exact adjMatrix_charpoly_of_neighborFinset_empty T v hemp
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (T.neighborFinset v).card = 1)
    rw [hu, Finset.sum_singleton]
    exact adjMatrix_charpoly_of_neighborFinset_singleton T v u hu

private theorem matchingPoly_eq_charpoly_of_isAcyclic_ind :
    ∀ (n : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
      (F : SimpleGraph U) [DecidableRel F.Adj],
      Fintype.card U = n → F.IsAcyclic →
      Cslib.Ramanujan.matchingPoly F = (F.adjMatrix ℝ).charpoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ F _ hcard hF
    by_cases hn0 : n = 0
    · have : IsEmpty U := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      rw [Internal.matchingPoly_eq_one_of_isEmpty F]
      exact (Polynomial.eq_one_of_monic_natDegree_zero (F.adjMatrix ℝ).charpoly_monic
        ((F.adjMatrix ℝ).charpoly_natDegree_eq_dim.trans Fintype.card_eq_zero)).symm
    · have : Nonempty U := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨v, hv_deg⟩ := exists_degree_le_one_of_isAcyclic F hF
      rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum F v,
        adjMatrix_charpoly_of_degree_le_one F v hv_deg]
      have hcard_lt : ∀ {P : Set U} [Fintype P], v ∉ P → Fintype.card P < n := fun hnv => by
        rw [← hcard]
        exact Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          fun hsurj => by
            obtain ⟨w, hw⟩ := hsurj v
            exact hnv (hw ▸ w.property)
      rw [ih _ (hcard_lt (by simp : v ∉ {w : U | w ≠ v})) _ rfl
        (hF.of_comap (Function.Embedding.subtype _))]
      congr 1
      refine Finset.sum_congr rfl fun u _ =>
        ih _ (hcard_lt (by simp : v ∉ {w : U | w ≠ v ∧ w ≠ u})) _ rfl
          (hF.of_comap (Function.Embedding.subtype _))

/-- Forest matching polynomial equals adjacency characteristic polynomial (Sachs 1964). -/
theorem matchingPoly_eq_charpoly_of_isAcyclic {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    Cslib.Ramanujan.matchingPoly T = (T.adjMatrix ℝ).charpoly :=
  matchingPoly_eq_charpoly_of_isAcyclic_ind (Fintype.card W) T rfl hT

/-- Strict `|r| < 2 √(d - 1)` eigenvalue bound on finite forests (`2 ≤ d`; Heilmann–Lieb 1972). -/
theorem abs_lt_two_mul_sqrt_of_isAcyclic {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic)
    {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ w, T.degree w ≤ d)
    {r : ℝ} (hr : r ∈ (T.adjMatrix ℝ).charpoly.roots) :
    |r| < 2 * Real.sqrt ((d : ℝ) - 1) := by
  rw [← matchingPoly_eq_charpoly_of_isAcyclic T hT] at hr
  exact abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly T hd hdeg hr

end Cslib.InterlacingFamilies
