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
import Mathlib.Tactic.Ring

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

private theorem interlaces_self_mul_X_sub_C {q : Polynomial ℝ} (hq : IsRealRooted q) (a : ℝ) :
    Interlaces q ((Polynomial.X - Polynomial.C a) * q) := by
  have hlin : IsRealRooted (Polynomial.X - Polynomial.C a) := ⟨Polynomial.monic_X_sub_C a, by simp⟩
  have hm := hlin.left.mul hq.left
  have hp_rr : IsRealRooted ((Polynomial.X - Polynomial.C a) * q) := ⟨hm, by
    rw [Polynomial.roots_mul hm.ne_zero, Multiset.card_add, hlin.right, hq.right,
      Polynomial.natDegree_mul hlin.left.ne_zero hq.left.ne_zero]⟩
  have hdeg : q.natDegree + 1 = ((Polynomial.X - Polynomial.C a) * q).natDegree := by
    rw [Polynomial.natDegree_mul hlin.left.ne_zero hq.left.ne_zero, Polynomial.natDegree_X_sub_C,
      add_comm]
  rw [interlaces_iff_countRootsLe hq hp_rr hdeg]
  intro x
  rw [countRootsLe_mul hm.ne_zero x]
  have hc_le1 : countRootsLe (Polynomial.X - Polynomial.C a) x ≤ 1 :=
    (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (by simp)
  omega

/-- Monicity and degree `m + 1` for `(X - C a) * Q - ∑ v ∈ S, R v` when each `R v`
interlaces `Q`. -/
private theorem monic_and_natDegree_X_sub_C_mul_sub_sum {m : ℕ} {Q : Polynomial ℝ} {ι : Type*}
    {S : Finset ι} {R : ι → Polynomial ℝ} (a : ℝ) (hQ : IsRealRooted Q) (hQ_deg : Q.natDegree = m)
    (hR : ∀ v ∈ S, Interlaces (R v) Q) :
    ((Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v).Monic ∧
    ((Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v).natDegree = m + 1 := by
  have hsum_lt : (∑ v ∈ S, R v).natDegree < m + 1 := by
    refine (Polynomial.natDegree_sum_le S R).trans_lt ?_
    rw [Finset.fold_max_lt]
    refine ⟨by omega, fun v hv => ?_⟩
    dsimp only [Function.comp_apply]
    have := (hR v hv).right.right.left
    omega
  have hXQ_mon : ((Polynomial.X - Polynomial.C a) * Q).Monic :=
    (Polynomial.monic_X_sub_C a).mul hQ.left
  have hXQ_deg : ((Polynomial.X - Polynomial.C a) * Q).natDegree = m + 1 := by
    rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C a).ne_zero hQ.left.ne_zero,
      Polynomial.natDegree_X_sub_C, hQ_deg, add_comm]
  have hP_deg : ((Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v).natDegree = m + 1 := by
    rw [sub_eq_add_neg, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · exact hXQ_deg
    · rw [Polynomial.natDegree_neg, hXQ_deg]
      exact hsum_lt
  refine ⟨?_, hP_deg⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hP_deg, Polynomial.coeff_sub, ← hXQ_deg,
    hXQ_mon.coeff_natDegree, hXQ_deg, Polynomial.coeff_eq_zero_of_natDegree_lt hsum_lt, sub_zero]

/-- Sign-alternation branch of recurrence interlacing when no root of `Q` is common to all `R v`. -/
private theorem interlaces_X_sub_C_mul_sub_sum_of_no_shared_root {m : ℕ} {Q : Polynomial ℝ}
    {ι : Type*} {S : Finset ι} {R : ι → Polynomial ℝ} (a : ℝ) (hQ : IsRealRooted Q)
    (hQ_deg : Q.natDegree = m) (hR : ∀ v ∈ S, Interlaces (R v) Q)
    (hno : ∀ k < m, ∃ v ∈ S, ¬ (R v).IsRoot (orderedRoot Q k)) :
    Interlaces Q ((Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v) := by
  set P : Polynomial ℝ := (Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v
  obtain ⟨hP_mon, hP_deg⟩ := monic_and_natDegree_X_sub_C_mul_sub_sum a hQ hQ_deg hR
  have hsign_Q : ∀ k < m, 0 < (-1 : ℝ) ^ (m - k) * P.eval (orderedRoot Q k) := by
    intro k hk
    obtain ⟨vw, hvw_S, hvw_not⟩ := hno k hk
    have hQ0 : Q.eval (orderedRoot Q k) = 0 :=
      (Polynomial.mem_roots hQ.left.ne_zero).mp (mem_roots_orderedRoot hQ (hQ_deg.symm ▸ hk))
    have hP_ev : P.eval (orderedRoot Q k) = -∑ v ∈ S, (R v).eval (orderedRoot Q k) := by
      dsimp only [P]
      rw [Polynomial.eval_sub, Polynomial.eval_mul, hQ0, mul_zero, zero_sub,
        ← Polynomial.coe_evalRingHom, map_sum]
    have hflip : (-1 : ℝ) ^ (m - k) * P.eval (orderedRoot Q k) =
        ∑ v ∈ S, (-1 : ℝ) ^ (m - 1 - k) * (R v).eval (orderedRoot Q k) := by
      rw [hP_ev, mul_neg, show m - k = (m - 1 - k) + 1 by omega, pow_succ, mul_neg_one,
        neg_mul, neg_neg, Finset.mul_sum]
    rw [hflip]
    have hterm_ge : ∀ v ∈ S,
        0 ≤ (-1 : ℝ) ^ (m - 1 - k) * (R v).eval (orderedRoot Q k) := fun v hv => by
      have hdeg := (hR v hv).2.2.1
      exact eval_sign_nonneg_of_orderedRoot (hR v hv).1 (by omega)
        (fun j hj => ((hR v hv).2.2.2 j (by omega)).2.trans
          (orderedRoot_mono hQ (by omega : j + 1 ≤ k) (by omega)))
        (fun j hj1 hj2 => (orderedRoot_mono hQ hj1 (by omega)).trans
          ((hR v hv).2.2.2 j (by omega)).1)
    refine Finset.sum_pos' hterm_ge ⟨vw, hvw_S,
      lt_of_le_of_ne (hterm_ge vw hvw_S) (Ne.symm fun h0 => ?_)⟩
    rcases mul_eq_zero.mp h0 with hp0 | hr0
    · exact pow_ne_zero _ (by norm_num) hp0
    · exact hvw_not hr0
  exact (isRealRooted_and_interlaces_of_root_sign_alternation hP_mon hP_deg hQ (by omega)
    (fun k hk => hQ_deg.symm ▸ hsign_Q k (hQ_deg ▸ hk))).2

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
    by_cases hS_emp : S = ∅
    · subst hS_emp
      rw [Finset.sum_empty, sub_zero]
      exact interlaces_self_mul_X_sub_C hQ a
    · by_cases hshared : ∃ k < m, ∀ v ∈ S, (R v).IsRoot (orderedRoot Q k)
      · obtain ⟨k₀, hk₀, hall_root⟩ := hshared
        set r := orderedRoot Q k₀
        have hr_Q : Q.IsRoot r :=
          (Polynomial.mem_roots hQ.left.ne_zero).mp (mem_roots_orderedRoot hQ (hQ_deg.symm ▸ hk₀))
        obtain ⟨Q', hQ_eq⟩ := Polynomial.dvd_iff_isRoot.mpr hr_Q
        have hQ'_mon : Q'.Monic :=
          (Polynomial.monic_X_sub_C r).of_mul_monic_left (hQ_eq ▸ hQ.left)
        have hQ'_rr : IsRealRooted Q' :=
          (isRealRooted_of_dvd hQ hQ'_mon
            ⟨Polynomial.X - Polynomial.C r, by rw [mul_comm, ← hQ_eq]⟩).left
        have hQ'_deg : Q'.natDegree = m - 1 := by
          have hd := hQ_deg
          rw [hQ_eq, Polynomial.natDegree_mul (Polynomial.monic_X_sub_C r).ne_zero hQ'_mon.ne_zero,
            Polynomial.natDegree_X_sub_C] at hd
          omega
        classical
        have hR_div : ∀ v : ι, ∃ Rv' : Polynomial ℝ,
            (v ∈ S → R v = (Polynomial.X - Polynomial.C r) * Rv' ∧ Interlaces Rv' Q') := by
          intro v
          by_cases hv : v ∈ S
          · obtain ⟨Rv', hRv_eq⟩ := Polynomial.dvd_iff_isRoot.mpr (hall_root v hv)
            exact ⟨Rv', fun _ => ⟨hRv_eq,
              interlaces_of_mul_X_sub_C r (hRv_eq ▸ hQ_eq ▸ hR v hv)⟩⟩
          · exact ⟨0, fun h => absurd h hv⟩
        choose R' hR'_spec using hR_div
        have hint_step := ih (m - 1) (by omega) S R' a hQ'_rr hQ'_deg
          (fun v hv => (hR'_spec v hv).right)
        have hP_fact : (Polynomial.X - Polynomial.C a) * Q - ∑ v ∈ S, R v =
            (Polynomial.X - Polynomial.C r) *
              ((Polynomial.X - Polynomial.C a) * Q' - ∑ v ∈ S, R' v) := by
          have hsum_eq : ∑ v ∈ S, R v = (Polynomial.X - Polynomial.C r) * ∑ v ∈ S, R' v := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun v hv => (hR'_spec v hv).left
          rw [hQ_eq, hsum_eq]
          ring
        rw [hP_fact, hQ_eq]
        exact interlaces_mul_X_sub_C hint_step r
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
    by_cases hn0 : n = 0
    · have hemp : IsEmpty W := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      rw [Internal.matchingPoly_eq_one_of_isEmpty H]
      exact ⟨⟨Polynomial.monic_one, by simp⟩, fun u => hemp.elim u⟩
    · have hinter : ∀ u : W,
          Interlaces (Cslib.Ramanujan.matchingPoly (H.induce {v : W | v ≠ u}))
            (Cslib.Ramanujan.matchingPoly H) := fun u => by
        let H' := H.induce {v : W | v ≠ u}
        have hc' : Fintype.card {v : W | v ≠ u} = n - 1 := by
          change Fintype.card {v : W // ¬ v = u} = n - 1
          rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
        obtain ⟨hH'_rr, hH'_inter⟩ := ih (n - 1) (by omega) H' hc'
        have hH'_deg : (Cslib.Ramanujan.matchingPoly H').natDegree = n - 1 :=
          (Internal.matchingPoly_monic_and_natDegree H').right.trans hc'
        rw [Cslib.Ramanujan.matchingPoly_eq_sub_sum H u,
          show Polynomial.X * Cslib.Ramanujan.matchingPoly H' =
            (Polynomial.X - Polynomial.C 0) * Cslib.Ramanujan.matchingPoly H' by simp]
        refine interlaces_X_sub_C_mul_sub_sum (n - 1) (H.neighborFinset u)
          (fun v => Cslib.Ramanujan.matchingPoly (H.induce {w : W | w ≠ u ∧ w ≠ v})) 0
          hH'_rr hH'_deg fun v hv => ?_
        let v' : {w : W | w ≠ u} := ⟨v, ((SimpleGraph.mem_neighborFinset H u v).mp hv).ne.symm⟩
        rw [← Internal.matchingPoly_induce_del_del H u v']
        exact hH'_inter v'
      obtain ⟨u₀⟩ : Nonempty W := Fintype.card_pos_iff.mp (by omega)
      exact ⟨(hinter u₀).right.left, hinter⟩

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
