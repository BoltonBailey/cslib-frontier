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
  simp only [Cslib.Ramanujan.matchingPoly, Polynomial.smul_eq_C_mul, eval_finsetSum, eval_mul,
    eval_C, eval_pow, eval_X, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M hM => ?_
  rw [neg_eq_neg_one_mul x, mul_pow, mul_left_comm]
  congr 1
  conv_rhs =>
    rw [← Nat.sub_add_cancel (Cslib.Ramanujan.two_mul_card_le_of_mem_matchingsFinset hM),
      pow_add, (even_two_mul M.card).neg_one_pow, mul_one]

/-- Strict two-sided `|r| < 2 √(d - 1)` confinement for all roots of `matchingPoly G` (`2 ≤ d`). -/
theorem abs_lt_two_mul_sqrt_of_mem_roots_matchingPoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d)
    {r : ℝ} (hr : r ∈ (Cslib.Ramanujan.matchingPoly G).roots) :
    |r| < 2 * Real.sqrt ((d : ℝ) - 1) := by
  have heval0 : (Cslib.Ramanujan.matchingPoly G).eval r = 0 := isRoot_of_mem_roots hr
  exact abs_lt.mpr
    ⟨lt_of_not_ge fun hle => (Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le G hd hdeg
        (le_neg.mp hle)).ne' (by rw [matchingPoly_eval_neg, heval0, mul_zero]),
      lt_of_not_ge fun hge =>
        (Cslib.Ramanujan.matchingPoly_pos_of_two_mul_sqrt_le G hd hdeg hge).ne' heval0⟩

/-- Every nonempty finite acyclic graph has a vertex of degree at most `1`. -/
private theorem exists_degree_le_one_of_isAcyclic {W : Type*} [Fintype W]
    [Nonempty W] (T : SimpleGraph W) [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    ∃ v : W, T.degree v ≤ 1 := by
  classical
  by_contra hall
  have hsum : ∑ _ : W, 2 ≤ ∑ v : W, T.degree v :=
    Finset.sum_le_sum fun v _ => Nat.succ_le_of_lt (not_le.mp (not_exists.mp hall v))
  have hedge := hT.ncard_edgeSet_add_one_le_card
  simp only [Finset.sum_const, card_univ, smul_eq_mul, T.sum_degrees_eq_twice_card_edges] at hsum
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.coe_edgeFinset T, Set.ncard_coe_finset] at hedge
  omega

/-- Restricting the Leibniz expansion of `charmatrix` to permutations matching `g` outside `P`
factors out `sign g` and the off-`P` product times `charpoly (T.induce P)`. -/
private theorem sum_perm_charmatrix_eq_induce {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (P : Set W) [DecidablePred (· ∈ P)]
    (g : Equiv.Perm W) (hg : ∀ w ∈ P, g w = w) :
    ∑ σ ∈ univ.filter (fun σ : Equiv.Perm W => ∀ w, w ∉ P → σ w = g w),
        (Equiv.Perm.sign σ : ℝ[X]) * ∏ w : W, (T.adjMatrix ℝ).charmatrix (σ w) w =
      (Equiv.Perm.sign g : ℝ[X]) *
        (∏ w : {w : W // w ∉ P}, (T.adjMatrix ℝ).charmatrix (g w.val) w.val) *
        ((T.induce P).adjMatrix ℝ).charpoly := by
  classical
  rw [Matrix.charpoly, Matrix.det_apply', Finset.mul_sum]
  refine (Finset.sum_bij (fun τ _ => g * Equiv.Perm.ofSubtype (p := (· ∈ P)) τ)
    (fun τ _ => mem_filter.mpr ⟨mem_univ _, fun w hw => by
      simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ hw]⟩)
    (fun _ _ _ _ h => Equiv.Perm.ofSubtype_injective (mul_left_cancel h))
    (fun σ hσ => ?_) fun τ _ => ?_).symm
  · have hfix : ∀ w, w ∉ P → (g⁻¹ * σ) w = w := fun w hw => by
      simp [(mem_filter.mp hσ).right w hw]
    exact ⟨(g⁻¹ * σ).subtypePerm fun w => by
        by_cases hw : w ∈ P
        · exact iff_of_true (by_contra fun h =>
            h (((g⁻¹ * σ).injective (hfix _ h)).symm ▸ hw)) hw
        · rw [hfix w hw],
      mem_univ _, by
        rw [Equiv.Perm.ofSubtype_subtypePerm _ fun w hw => by_contra fun h => hw (hfix w h),
          mul_inv_cancel_left]⟩
  · rw [map_mul, Equiv.Perm.sign_ofSubtype, Units.val_mul, Int.cast_mul,
      ← Fintype.prod_subtype_mul_prod_subtype (· ∈ P),
      Finset.prod_congr rfl fun (w : P) _ => show (T.adjMatrix ℝ).charmatrix
          ((g * Equiv.Perm.ofSubtype (p := (· ∈ P)) τ) w.val) w.val =
          ((T.induce P).adjMatrix ℝ).charmatrix (τ w) w by
        simp [Equiv.Perm.ofSubtype_apply_coe, hg _ (τ w).property, Matrix.charmatrix,
          Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, Subtype.val_injective.eq_iff],
      Finset.prod_congr rfl fun (w : {w : W // w ∉ P}) _ => show (T.adjMatrix ℝ).charmatrix
          ((g * Equiv.Perm.ofSubtype (p := (· ∈ P)) τ) w.val) w.val =
          (T.adjMatrix ℝ).charmatrix (g w.val) w.val by
        simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ w.property]]
    ac_rfl

/-- Cofactor recurrence for `(T.adjMatrix ℝ).charpoly` at a vertex `v` of degree `≤ 1`. -/
private theorem adjMatrix_charpoly_of_degree_le_one {W : Type*} [Fintype W] [DecidableEq W]
    (T : SimpleGraph W) [DecidableRel T.Adj] (v : W) (hdeg : T.degree v ≤ 1) :
    (T.adjMatrix ℝ).charpoly =
      Polynomial.X * ((T.induce {w : W | w ≠ v}).adjMatrix ℝ).charpoly -
      ∑ u ∈ T.neighborFinset v,
        ((T.induce {w : W | w ≠ v ∧ w ≠ u}).adjMatrix ℝ).charpoly := by
  classical
  rw [Matrix.charpoly, Matrix.det_apply',
    ← Finset.sum_filter_add_sum_filter_not univ (fun σ : Equiv.Perm W => σ v = v), sub_eq_add_neg]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.filter_congr (q := fun σ : Equiv.Perm W =>
        ∀ w, w ∉ {w : W | w ≠ v} → σ w = (1 : Equiv.Perm W) w) fun _ _ => by simp,
      sum_perm_charmatrix_eq_induce T {w | w ≠ v} 1 fun _ _ => rfl,
      Finset.prod_eq_single_of_mem ⟨v, not_not.mpr rfl⟩ (mem_univ _) fun w _ hw =>
        absurd (Subtype.ext (not_not.mp w.property)) hw]
    simp
  · rcases Nat.eq_zero_or_pos (T.neighborFinset v).card with h0 | hpos
    · have hnb := Finset.card_eq_zero.mp h0
      rw [hnb, Finset.sum_empty, neg_zero]
      exact Finset.sum_eq_zero fun σ hσ =>
        (mul_eq_zero_of_right _ <| Finset.prod_eq_zero (mem_univ v) <| by
          simp [(mem_filter.mp hσ).right, show ¬ T.Adj (σ v) v from fun h =>
            notMem_empty _ (hnb ▸ (SimpleGraph.mem_neighborFinset T v _).mpr h.symm)])
    · obtain ⟨u, hnb⟩ := Finset.card_eq_one.mp
        (le_antisymm (T.card_neighborFinset_eq_degree v ▸ hdeg) hpos)
      have hadj (w : W) : T.Adj v w ↔ w = u := by
        rw [← SimpleGraph.mem_neighborFinset, hnb, mem_singleton]
      have huv : T.Adj v u := (hadj u).mpr rfl
      rw [hnb, Finset.sum_singleton, ← Finset.sum_subset
          (s₁ := univ.filter fun σ : Equiv.Perm W =>
            ∀ w, w ∉ {w : W | w ≠ v ∧ w ≠ u} → σ w = Equiv.swap v u w)
          (fun σ hσ => mem_filter.mpr ⟨mem_univ _, by
            simpa [(mem_filter.mp hσ).right v (by simp)] using huv.ne'⟩)
          fun σ hσ hnot => by
            by_cases h1 : σ v = u
            · exact mul_eq_zero_of_right _ <| Finset.prod_eq_zero (mem_univ (σ.symm v)) <| by
                simp [show v ≠ σ.symm v from fun h =>
                  (mem_filter.mp hσ).right (by simpa [← h] using σ.apply_symm_apply v),
                  hadj, show σ.symm v ≠ u from fun h => hnot (mem_filter.mpr ⟨mem_univ _,
                    fun w hw => by
                      rcases (not_and_or.mp hw).imp not_not.mp not_not.mp with rfl | rfl
                      · simp [h1]
                      · simp [← h]⟩)]
            · exact mul_eq_zero_of_right _ <| Finset.prod_eq_zero (mem_univ v) <| by
                simp [(mem_filter.mp hσ).right, T.adj_comm, hadj, h1],
        sum_perm_charmatrix_eq_induce T {w | w ≠ v ∧ w ≠ u} (Equiv.swap v u)
          fun _ hw => Equiv.swap_apply_of_ne_of_ne hw.left hw.right,
        show (univ : Finset {w : W // w ∉ {w : W | w ≠ v ∧ w ≠ u}}) =
          {⟨v, by simp⟩, ⟨u, by simp⟩} from Finset.ext fun ⟨_, hw⟩ => by
            simpa [Subtype.mk.injEq] using (not_and_or.mp hw).imp not_not.mp not_not.mp,
        Finset.prod_pair (mt (congrArg Subtype.val) huv.ne)]
      simp [Equiv.Perm.sign_swap huv.ne, huv.ne, huv.ne', huv, huv.symm]

private theorem matchingPoly_eq_charpoly_of_isAcyclic_ind :
    ∀ (n : ℕ) {U : Type*} [Fintype U] [DecidableEq U]
      (F : SimpleGraph U) [DecidableRel F.Adj],
      Fintype.card U = n → F.IsAcyclic →
      Cslib.Ramanujan.matchingPoly F = (F.adjMatrix ℝ).charpoly := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U _ _ F _ hcard hF
    rcases isEmpty_or_nonempty U with _ | _
    · simp [Internal.matchingPoly_eq_one_of_isEmpty, Matrix.charpoly]
    · obtain ⟨v, hv⟩ := exists_degree_le_one_of_isAcyclic F hF
      have hstep {P : Set U} [Fintype P] (hnv : v ∉ P) :=
        ih _ (hcard ▸ Fintype.card_lt_of_injective_not_surjective Subtype.val
          Subtype.val_injective fun hs => (hs v).elim fun w hw => hnv (hw ▸ w.property))
          (F.induce P) rfl (hF.of_comap (Function.Embedding.subtype _))
      rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum F v,
        adjMatrix_charpoly_of_degree_le_one F v hv, hstep (by simp)]
      exact congrArg (_ - ·) (Finset.sum_congr rfl fun _ _ => hstep (by simp))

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
