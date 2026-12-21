/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Algebra.Polynomial.InterlacingFamilies
public import CslibFrontier.Foundations.Combinatorics.Expander.MarcusSpielmanSrivastava
public import CslibFrontier.Init

import CslibFrontier.Foundations.Combinatorics.Expander.GodsilAndStrictRamanujan.Internal

/-!
# Heilmann–Lieb Real-Rootedness and Vertex-Deletion Interlacing of Matching Polynomials

Proves that `matchingPoly G` is real-rooted of degree `|V|` and interlaced by
`matchingPoly (G \ {u})` for every vertex `u` (`matchingPoly_isRealRooted_and_interlaces`), via a
pure-polynomial recurrence interlacing theorem for `(X - C a) * Q - ∑ v ∈ S, R v`.

## References

* [O. J. Heilmann and E. H. Lieb, *Theory of Monomer-Dimer Systems*][HeilmannLieb1972]
* C. D. Godsil, *Matchings and walks in graphs*, J. Graph Theory 5(3), 285–297, 1981.
-/

public section

namespace Cslib.InterlacingFamilies

open Finset Polynomial
open scoped BigOperators

/-- Sign-alternation branch of recurrence interlacing when no root of `Q` is common to all `R v`. -/
private theorem interlaces_X_sub_C_mul_sub_sum_of_no_shared_root {m : ℕ} {Q : Polynomial ℝ}
    {ι : Type*} {S : Finset ι} {R : ι → Polynomial ℝ} (a : ℝ) (hQ : IsRealRooted Q)
    (hQ_deg : Q.natDegree = m) (hR : ∀ v ∈ S, Interlaces (R v) Q)
    (hno : ∀ k < m, ∃ v ∈ S, ¬ (R v).IsRoot (orderedRoot Q k)) :
    Interlaces Q ((Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v) := by
  subst hQ_deg
  have hXQ_deg : ((X - C a) * Q).natDegree = Q.natDegree + 1 := by
    rw [natDegree_mul (monic_X_sub_C a).ne_zero hQ.left.ne_zero, natDegree_X_sub_C, add_comm]
  have hsum_lt : (∑ v ∈ S, R v).natDegree < ((X - C a) * Q).natDegree :=
    (natDegree_sum_le S R).trans_lt <| (Finset.fold_max_lt _).mpr ⟨by omega, fun v hv =>
      hXQ_deg ▸ Nat.lt_succ_of_lt (Nat.lt_of_succ_le (hR v hv).right.right.left.le)⟩
  refine (isRealRooted_and_interlaces_of_root_sign_alternation
    (((monic_X_sub_C a).mul hQ.left).sub_of_left (degree_lt_degree hsum_lt))
    ((natDegree_sub_eq_left_of_natDegree_lt hsum_lt).trans hXQ_deg) hQ rfl fun k hk => ?_).right
  obtain ⟨vw, hvw_S, hvw_not⟩ := hno k hk
  rw [show Q.natDegree - k = (Q.natDegree - 1 - k) + 1 by omega, pow_succ, eval_sub, eval_mul,
    isRoot_of_mem_roots (mem_roots_orderedRoot hQ hk), mul_zero, zero_sub, eval_finsetSum, mul_neg,
    mul_neg_one, neg_mul, neg_neg, Finset.mul_sum]
  have hterm_ge (v : ι) (hv : v ∈ S) :
      0 ≤ (-1 : ℝ) ^ (Q.natDegree - 1 - k) * (R v).eval (orderedRoot Q k) := by
    obtain ⟨hR_rr, _, hR_deg, hR_int⟩ := hR v hv
    exact eval_sign_nonneg_of_orderedRoot hR_rr (by omega)
      (fun j hj => (hR_int j (by omega)).right.trans (orderedRoot_mono hQ (by omega) hk))
      (fun j hj1 hj2 => (orderedRoot_mono hQ hj1 (by omega)).trans (hR_int j (by omega)).left)
  exact Finset.sum_pos' hterm_ge ⟨vw, hvw_S, lt_of_le_of_ne (hterm_ge vw hvw_S)
    (Ne.symm (mul_ne_zero (pow_ne_zero _ (by norm_num)) hvw_not))⟩

/-- Pure-polynomial recurrence interlacing theorem: if every `R v` (`v ∈ S`) interlaces `Q`, then
`Q` interlaces `(X - C a) * Q - ∑ v ∈ S, R v`. -/
private theorem interlaces_X_sub_C_mul_sub_sum :
    ∀ (m : ℕ) {Q : Polynomial ℝ} {ι : Type*} (S : Finset ι) (R : ι → Polynomial ℝ) (a : ℝ),
      IsRealRooted Q → Q.natDegree = m →
      (∀ v ∈ S, Interlaces (R v) Q) →
      Interlaces Q ((Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro Q ι S R a hQ hQ_deg hR
    by_cases hshared : ∃ k < m, ∀ v ∈ S, (R v).IsRoot (orderedRoot Q k)
    · obtain ⟨k₀, hk₀, hall_root⟩ := hshared
      set r := orderedRoot Q k₀
      set d : Polynomial ℝ := X - C r
      have hQ_eq : d * (Q /ₘ d) = Q := mul_divByMonic_eq_iff_isRoot.mpr
        (isRoot_of_mem_roots (mem_roots_orderedRoot hQ (hQ_deg.symm ▸ hk₀)))
      have hQ'_mon : (Q /ₘ d).Monic := (monic_X_sub_C r).of_mul_monic_left (hQ_eq.symm ▸ hQ.left)
      have hQ'_deg : (Q /ₘ d).natDegree = m - 1 := Nat.eq_sub_of_add_eq' <| by
        rw [← natDegree_X_sub_C r, ← natDegree_mul (monic_X_sub_C r).ne_zero hQ'_mon.ne_zero,
          hQ_eq, hQ_deg]
      have hR_eq {v : ι} (hv : v ∈ S) : d * (R v /ₘ d) = R v :=
        mul_divByMonic_eq_iff_isRoot.mpr (hall_root v hv)
      rw [← hQ_eq, Finset.sum_congr rfl fun v hv => (hR_eq hv).symm, ← Finset.mul_sum,
        mul_left_comm, ← mul_sub]
      exact interlaces_mul_X_sub_C (ih (m - 1) (by omega) S (fun v => R v /ₘ d) a
        (isRealRooted_of_dvd hQ hQ'_mon (dvd_of_mul_left_eq d hQ_eq)).left hQ'_deg
        fun v hv => interlaces_of_mul_X_sub_C r ((hR_eq hv).symm ▸ hQ_eq.symm ▸ hR v hv)) r
    · push Not at hshared
      exact interlaces_X_sub_C_mul_sub_sum_of_no_shared_root a hQ hQ_deg hR hshared

private theorem matchingPoly_isRealRooted_and_interlaces_ind :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W = n →
      IsRealRooted (Cslib.Ramanujan.matchingPoly H) ∧
      ∀ u : W, Interlaces (Cslib.Ramanujan.matchingPoly (H.induce {v : W | v ≠ u}))
        (Cslib.Ramanujan.matchingPoly H) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ H _ hcard
    rcases isEmpty_or_nonempty W with hE | hne
    · rw [Internal.matchingPoly_eq_one_of_isEmpty H]
      exact ⟨⟨monic_one, by simp⟩, fun u => hE.elim u⟩
    · have hinter (u : W) : Interlaces (Cslib.Ramanujan.matchingPoly (H.induce {v : W | v ≠ u}))
          (Cslib.Ramanujan.matchingPoly H) := by
        have hc' : Fintype.card {v : W | v ≠ u} = n - 1 :=
          (Fintype.card_subtype_compl (· = u)).trans (by rw [Fintype.card_subtype_eq, hcard])
        obtain ⟨hrr, hint⟩ := ih (n - 1) (Nat.sub_lt (hcard ▸ Fintype.card_pos_iff.mpr hne) one_pos)
          (H.induce {v : W | v ≠ u}) hc'
        rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum H u, ← sub_zero X, ← C_0]
        exact interlaces_X_sub_C_mul_sub_sum (n - 1) (H.neighborFinset u) _ 0 hrr
          ((Internal.matchingPoly_monic_and_natDegree _).right.trans hc') fun v hv =>
            Internal.matchingPoly_induce_del_del H u
              ⟨v, ((SimpleGraph.mem_neighborFinset H u v).mp hv).ne.symm⟩ ▸ hint _
      exact hne.elim fun u₀ => ⟨(hinter u₀).right.left, hinter⟩

/-- Real-rootedness and vertex-deletion interlacing of `matchingPoly G`
(Heilmann–Lieb 1972; Godsil 1981). -/
theorem matchingPoly_isRealRooted_and_interlaces {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsRealRooted (Cslib.Ramanujan.matchingPoly G) ∧
    (Cslib.Ramanujan.matchingPoly G).natDegree = Fintype.card V ∧
    ∀ u : V, Interlaces (Cslib.Ramanujan.matchingPoly (G.induce {v : V | v ≠ u}))
      (Cslib.Ramanujan.matchingPoly G) := by
  obtain ⟨hrr, hinter⟩ := matchingPoly_isRealRooted_and_interlaces_ind (Fintype.card V) G rfl
  exact ⟨hrr, (Internal.matchingPoly_monic_and_natDegree G).right, hinter⟩

end Cslib.InterlacingFamilies
