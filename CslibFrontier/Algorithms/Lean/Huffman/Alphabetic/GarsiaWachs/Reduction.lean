/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.Basic
public import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.TreeSurgery
import CslibFrontier.Algorithms.Lean.Huffman.Alphabetic.GarsiaWachs.LevelCut
import CslibFrontier.Foundations.Data.Nat.LeastGreatest
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Garsia–Wachs Critical-Pair Reduction (Theorems A and B)

This module proves the algebraic reduction theorems of [GarsiaWachs1977] and [Kingston1988] for a
critical-pair split `W = A ++ B ++ [x, y] ++ C` and its reduced sequence
`W' = A ++ [x + y] ++ B ++ C` (bundled in `GWSplit β`):

1. **Theorem A (`exists_reduced_add_le`)**: every optimal alphabetic tree `T₀` on `W` yields an
   alphabetic tree `T'` on `W'` satisfying `T'.weightedPathLength id + (x + y) ≤ T₀.wpl`. The
   proof equalizes the depths of `x` and `y` (Step A0), bounds all depths in `B` from below
   (Claim A1), and cuts at depth `d'` into Right-Type 1 (`reduce_rightType1`) and Right-Type 2
   (`reduce_rightType2`) surgeries.
2. **Theorem B (`exists_lift_of_optimal`)**: every optimal alphabetic tree `T'` on `W'` lifts back
   to an alphabetic tree `T` on `W` preserving the depth blocks of `A`, `B`, `C`, placing `x` and
   `y` at depth `dz + 1`, and achieving exact cost `T'.weightedPathLength id + (x + y)`
   (`LiftSpec`). The proof bounds all depths in `B` by `dz ≤ d_p ≤ dz + 1` (Parts B1 and B2) and
   replaces the uniform-depth slice starting at `x + y` (Part B3, handling both exact fit and a
   straddling final block via `lift_straddling_block`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.GWSplit`: bundled critical-pair split
  `W = A ++ B ++ [x, y] ++ C` and `W' = A ++ [x + y] ++ B ++ C` with its Phase 1 invariants.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.LiftSpec`: `Prop`-valued specification of lifting an
  optimal tree on `s.W'` back to `s.W` with preserved outer depth blocks and exact cost shift.

## Main results

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.exists_reduced_add_le`: Theorem A
  (`opt(W') + (x + y) ≤ opt(W)`).
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.exists_lift_of_optimal`: Theorem B (exact lifting
  with depth-block preservation).

## Implementation notes

The 2-decreasing prefix inequalities, splice index accessors, Claim A1, Parts B1–B2, and the
per-case surgery lemmas (`reduce_rightType1`, `reduce_rightType2`, `lift_straddling_block`) stay
private to this module so the exported surface consists solely of `GWSplit`, `LiftSpec`,
`exists_reduced_add_le`, and `exists_lift_of_optimal`.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman.GarsiaWachs

/-! ## Strictly 2-decreasing prefix inequalities and splice accessors -/

/-- In a strictly 2-decreasing list `P = Q ++ [x, y]`, any adjacent pair `(P[i], P[i + 1])` with
`i + 1 < Q.length` has sum strictly greater than `x + y`. -/
private theorem twoDec_adj_sum_gt {β : Type*} [AddCommMonoid β] [LinearOrder β]
    [IsOrderedCancelAddMonoid β] {Q : List β} {x y : β}
    (h2dec : ∀ i (hi : i + 2 < (Q ++ [x, y]).length),
      (Q ++ [x, y])[i + 2]'hi < (Q ++ [x, y])[i]'(by omega))
    {i : ℕ} (hi : i + 1 < Q.length) :
    x + y < Q[i]'(by omega) + Q[i + 1]'hi := by
  have hlt (k j : ℕ) (hj : j < (Q ++ [x, y]).length) (h : k < j) (hp : (j - k) % 2 = 0) :
      (Q ++ [x, y])[j]'hj < (Q ++ [x, y])[k]'(by omega) := by
    induction hn : j - k using Nat.strong_induction_on generalizing k with
    | _ n ih =>
      by_cases h2 : k + 2 = j
      · subst h2
        exact h2dec k hj
      · exact (ih (j - (k + 2)) (by omega) (k + 2) (by omega) (by omega) rfl).trans
          (h2dec k (by omega))
  by_cases hpar : (Q.length - i) % 2 = 0
  · exact add_lt_add
      (by simpa [List.getElem_append_left (show i < Q.length by omega)] using
        hlt i Q.length (by simp) (by omega) hpar)
      (by simpa [List.getElem_append_left hi, show Q.length + 1 - Q.length = 1 by omega] using
        hlt (i + 1) (Q.length + 1) (by simp) (by omega) (by omega))
  · simpa only [add_comm x y] using add_lt_add
      (by simpa [List.getElem_append_left (show i < Q.length by omega),
        show Q.length + 1 - Q.length = 1 by omega] using
        hlt i (Q.length + 1) (by simp) (by omega) (by omega))
      (by simpa [List.getElem_append_left hi] using
        hlt (i + 1) Q.length (by simp) (by omega) (by omega))

/-! ## `GWSplit` context and invariants -/

/-- Bundled Garsia–Wachs critical-pair split `W = A ++ B ++ [x, y] ++ C` and
`W' = A ++ [x + y] ++ B ++ C` together with the Phase 1 invariants. -/
structure GWSplit (β : Type*) [AddCommMonoid β] [LinearOrder β] where
  /-- Prefix left of the reinsertion point. -/
  A : List β
  /-- Skipped elements strictly lighter than `x + y`. -/
  B : List β
  /-- Suffix right of the combined adjacent pair `(x, y)`. -/
  C : List β
  /-- Left weight of the combined adjacent pair. -/
  x : β
  /-- Right weight of the combined adjacent pair. -/
  y : β
  /-- Every weight in `W` is nonnegative. -/
  hnn : ∀ a ∈ A ++ B ++ [x, y] ++ C, 0 ≤ a
  /-- The prefix `A ++ B ++ [x, y]` is strictly 2-decreasing. -/
  h2dec : ∀ i (hi : i + 2 < (A ++ B ++ [x, y]).length),
    (A ++ B ++ [x, y])[i + 2]'hi < (A ++ B ++ [x, y])[i]'(by omega)
  /-- If `C` is nonempty, `x` is no heavier than its head. -/
  hC : ∀ c cs, C = c :: cs → x ≤ c
  /-- If `A` is nonempty, its last element is at least `x + y`. -/
  hA : ∀ ha : A ≠ [], x + y ≤ A.getLast ha
  /-- Every skipped element in `B` is strictly lighter than `x + y`. -/
  hB : ∀ b ∈ B, b < x + y

section GWSplitBasic

variable {β : Type*} [AddCommMonoid β] [LinearOrder β]

/-- Original weight sequence `A ++ B ++ [x, y] ++ C`. -/
abbrev GWSplit.W (s : GWSplit β) : List β :=
  s.A ++ s.B ++ [s.x, s.y] ++ s.C

/-- Reduced weight sequence `A ++ [x + y] ++ B ++ C`. -/
abbrev GWSplit.W' (s : GWSplit β) : List β :=
  s.A ++ [s.x + s.y] ++ s.B ++ s.C

/-- Combined weight `x + y`. -/
abbrev GWSplit.z (s : GWSplit β) : β :=
  s.x + s.y

private theorem GWSplit.length_W (s : GWSplit β) :
    s.W.length = s.A.length + s.B.length + 2 + s.C.length := by
  simp
  omega

private theorem GWSplit.length_W' (s : GWSplit β) :
    s.W'.length = s.A.length + 1 + s.B.length + s.C.length := by
  simp
  omega

/-- Nonnegativity of all weights in the reduced sequence `s.W'`. -/
theorem GWSplit.hnn' [IsOrderedAddMonoid β] (s : GWSplit β) : ∀ a ∈ s.W', 0 ≤ a := by
  intro a ha
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with ((ha | rfl) | ha) | ha <;>
    first
    | exact s.hnn a (by simp [ha])
    | exact add_nonneg (s.hnn s.x (by simp)) (s.hnn s.y (by simp))

private theorem GWSplit.W_getElem_k (s : GWSplit β)
    (hi : s.A.length + s.B.length < s.W.length := by rw [s.length_W]; omega) :
    s.W[s.A.length + s.B.length]'hi = s.x := by
  grind

private theorem GWSplit.W_getElem_k1 (s : GWSplit β)
    (hi : s.A.length + s.B.length + 1 < s.W.length := by rw [s.length_W]; omega) :
    s.W[s.A.length + s.B.length + 1]'hi = s.y := by
  grind

private theorem GWSplit.W'_getElem?_a (s : GWSplit β) : s.W'[s.A.length]? = some s.z := by
  grind

private theorem GWSplit.W_lt_z_of_B (s : GWSplit β)
    {p : ℕ} (hlo : s.A.length ≤ p) (hhi : p < s.A.length + s.B.length)
    (hp : p < s.W.length := by rw [s.length_W]; omega) : s.W[p]'hp < s.z := by
  rw [show s.W[p]'hp = s.B[p - s.A.length]'(by omega) by grind]
  exact s.hB _ (List.getElem_mem _)

private theorem GWSplit.W'_lt_z_of_B (s : GWSplit β)
    {p : ℕ} (hlo : s.A.length < p) (hhi : p ≤ s.A.length + s.B.length)
    (hp : p < s.W'.length := by rw [s.length_W']; omega) : s.W'[p]'hp < s.z := by
  rw [show s.W'[p]'hp = s.B[p - (s.A.length + 1)]'(by omega) by grind]
  exact s.hB _ (List.getElem_mem _)

private theorem GWSplit.W_k_le_k2 (s : GWSplit β)
    (h2 : s.A.length + s.B.length + 2 < s.W.length) :
    s.W[s.A.length + s.B.length]'(by omega) ≤ s.W[s.A.length + s.B.length + 2]'h2 := by
  rcases List.exists_cons_of_ne_nil
      (List.ne_nil_of_length_pos (by have := s.length_W; omega : 0 < s.C.length)) with
    ⟨c, cs, hC_eq⟩
  rw [s.W_getElem_k, show s.W[s.A.length + s.B.length + 2]'h2 = c by grind]
  exact s.hC c cs hC_eq

private theorem GWSplit.y_lt_W_prev (s : GWSplit β)
    (h1 : 0 < s.A.length + s.B.length)
    (hp : s.A.length + s.B.length - 1 < s.W.length := by rw [s.length_W]; omega) :
    s.y < s.W[s.A.length + s.B.length - 1]'hp := by
  have hdec := s.h2dec (s.A.length + s.B.length - 1) (by simp; omega)
  rwa [show (s.A ++ s.B ++ [s.x, s.y])[s.A.length + s.B.length - 1 + 2]'(by simp; omega) = s.y by
      grind,
    show (s.A ++ s.B ++ [s.x, s.y])[s.A.length + s.B.length - 1]'(by simp; omega) =
      s.W[s.A.length + s.B.length - 1]'hp by grind] at hdec

private theorem GWSplit.W'_adj_sum_gt [IsOrderedCancelAddMonoid β] (s : GWSplit β)
    {q : ℕ} (hq : q + 1 < s.W'.length) (hlo : s.A.length + 1 ≤ q)
    (hhi : q ≤ s.A.length + s.B.length) :
    s.z < s.W'[q]'(by omega) + s.W'[q + 1]'hq := by
  have hW'_len := s.length_W'
  by_cases hlt : q < s.A.length + s.B.length
  · have hj : q - 1 + 1 < (s.A ++ s.B).length := by simp; omega
    have hsum :=
      twoDec_adj_sum_gt (Q := s.A ++ s.B) (by simpa [List.append_assoc] using s.h2dec) hj
    rwa [show s.W'[q]'(by omega) = (s.A ++ s.B)[q - 1]'(by omega) by grind,
      show s.W'[q + 1]'hq = (s.A ++ s.B)[q - 1 + 1]'hj by grind]
  · rcases List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos (by omega : 0 < s.C.length)) with
      ⟨c, cs, hC_eq⟩
    rw [show s.W'[q]'(by omega) =
        s.W[s.A.length + s.B.length - 1]'(by rw [s.length_W]; omega) by grind,
      show s.W'[q + 1]'hq = c by grind]
    simpa only [add_comm s.x s.y] using
      add_lt_add_of_lt_of_le (s.y_lt_W_prev (by omega)) (s.hC c cs hC_eq)

end GWSplitBasic

/-! ## Claim A1 and Theorem A (`opt(W') + (x + y) ≤ opt(W)`) -/

section TheoremA

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]

/-- **Claim A1**: in an optimal alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` where `x` and
`y` have depth `d' + 1`, every leaf in `B` has depth `≥ d'`. -/
private theorem depth_ge_of_optimal_W
    (s : GWSplit β) {T : CodeTree β} {d' : ℕ}
    (hopt : IsAlphabeticOptimal id s.W T)
    (hdk : (depths T)[s.A.length + s.B.length]? = some (d' + 1)) :
    ∀ p (hp : p < (depths T).length),
      s.A.length ≤ p → p < s.A.length + s.B.length → d' ≤ (depths T)[p]'hp := by
  intro p₀ hp₀ hp₀_lo hp₀_hi
  set k := s.A.length + s.B.length
  have hW_len := s.length_W
  have hT_dlen : (depths T).length = s.W.length := by rw [length_depths, hopt.1]
  by_contra hnot
  obtain ⟨p, hp_lo, hp_hi, ⟨hp_lt, hd_lt⟩, hge_after⟩ := Nat.exists_greatest_between
    (P := fun q => ∃ hq : q < (depths T).length, (depths T)[q]'hq < d')
    (Nat.le_sub_one_of_lt hp₀_hi) ⟨hp₀, Nat.lt_of_not_ge hnot⟩
  have hdk_eq : (depths T)[k]'(by omega) = d' + 1 :=
    Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hdk)
  refine contradiction_of_deep_after_shallow hopt (show p < k by omega) (by omega) rfl (by omega)
    (fun q hq hlo hhi => by
      rcases eq_or_lt_of_le hlo with rfl | hgt
      · exact le_rfl
      · rcases eq_or_lt_of_le hhi with rfl | hlt
        · omega
        · exact le_of_lt (hd_lt.trans_le (Nat.le_of_not_lt fun h =>
            hge_after q hgt (Nat.le_sub_one_of_lt hlt) ⟨hq, h⟩)))
    fun qv hqv hqv_lo hqv_hi _ S pos hget _ hpos_le hk_lt h2S => ?_
  rcases adj_sum_le_weight_of_covers s.hnn hget hpos_le hk_lt h2S with ⟨_, hle⟩ | ⟨_, _, hle⟩
  · exact (s.W_lt_z_of_B (by omega) hqv_hi hqv).trans_le
      (by simpa only [k, s.W_getElem_k, s.W_getElem_k1] using hle)
  · rw [s.W_getElem_k] at hle
    exact ((s.W_lt_z_of_B (by omega) hqv_hi hqv).trans
      (by simpa only [add_comm s.x s.y] using
        add_lt_add_left (s.y_lt_W_prev (by omega)) s.x)).trans_le hle

/-- **Right-Type 1 surgery** for Theorem A: when both `k` and `k + 1` lie inside the last uniform
slice block `u_last`, we have `u_last = .branch (.leaf s.x) (.leaf s.y)` and `Y_C = []`, so
inserting `s.z` after `X` into `U.dropLast` produces the reduced forest `V`. -/
private theorem reduce_rightType1 (s : GWSplit β) {T : CodeTree β} {d' : ℕ}
    {ldP ldQ : List (CodeTree β × ℕ)} {U : List (CodeTree β)} {X Y_C : List β}
    (hs : UniformSliceRange d' T s.A.length (s.A.length + s.B.length + 1) ldP ldQ U)
    (hX_len : X.length = s.A.length - (flatLeaves ldP).length)
    (hYC_len : Y_C.length = (flatLeaves ldP).length + (forestLeaves U).length -
      (s.A.length + s.B.length + 2))
    (hU_flat : forestLeaves U = X ++ s.B ++ [s.x, s.y] ++ Y_C)
    (hXB_nn : ∀ a ∈ X ++ s.B, 0 ≤ a)
    (hz_X : ∀ hX : X ≠ [], s.z ≤ X.getLast hX)
    (hdk : (depths T)[s.A.length + s.B.length]? = some (d' + 1))
    (hdk1 : (depths T)[s.A.length + s.B.length + 1]? = some (d' + 1))
    (hWk : T.leaves[s.A.length + s.B.length]? = some s.x)
    (hWk1 : T.leaves[s.A.length + s.B.length + 1]? = some s.y)
    (hRT1 : (flatLeaves (ldP ++ U.dropLast.map (·, d'))).length ≤ s.A.length + s.B.length) :
    ∃ V : List (CodeTree β),
      V.length = U.length ∧
      forestLeaves V = X ++ [s.z] ++ s.B ++ Y_C ∧
      forestWpl V + s.z ≤ forestWpl U := by
  cases U using List.reverseRecOn with
  | nil => exact absurd rfl hs.nonempty
  | append_singleton U_init u_last =>
    set k := s.A.length + s.B.length
    set s_last := (flatLeaves (ldP ++ U_init.map (·, d'))).length
    have hRT1' : s_last ≤ k := by simpa [s_last, List.dropLast_concat] using hRT1
    have hsplit_last : (cutAtDepth d' T).leafDepths =
        (ldP ++ U_init.map (·, d')) ++ (u_last, d') :: ldQ := by
      simpa [List.append_assoc] using hs.leafDepths_eq
    have hk1_rel : k - s_last + 1 < u_last.leaves.length := by
      have := hs.hi_lt_end
      simp only [s_last, flatLeaves_append, flatLeaves_map_pair, forestLeaves_append,
        forestLeaves_cons, forestLeaves_nil, List.append_nil, List.length_append] at this hRT1' ⊢
      omega
    obtain ⟨hdk_rel, hlk_opt⟩ :=
      cutAtDepth_rel_depth_one hsplit_last (j := k - s_last) (by omega) (by omega) hdk
    obtain ⟨hdk1_rel, hlk1_opt⟩ :=
      cutAtDepth_rel_depth_one hsplit_last (j := k - s_last + 1) hk1_rel (by omega) hdk1
    obtain ⟨_, hu_xy⟩ := eq_branch_leaf_leaf_of_adj_depth_one hk1_rel hdk_rel hdk1_rel
    rw [Option.some.inj (hlk_opt.symm.trans hWk),
      Option.some.inj (hlk1_opt.symm.trans hWk1)] at hu_xy
    have hYC_nil : Y_C = [] := List.length_eq_zero_iff.mp (by
      simp [s_last, hu_xy, hYC_len] at hRT1' ⊢
      omega)
    have hUinit_flat : forestLeaves U_init = X ++ s.B := List.append_cancel_right (bs := [s.x, s.y])
      (by simpa [hu_xy, hYC_nil, List.append_assoc] using hU_flat)
    obtain ⟨V, hV_len, hV_flat, hV_wpl, _⟩ := insertAfterPrefix_le hUinit_flat hXB_nn hz_X
      fun u₀ Ms hEq _ => hX_len ▸ Nat.sub_le_of_le_add
        (by simpa [hEq, Nat.add_comm] using Nat.le_of_lt hs.lo_lt_head)
    exact ⟨V, by simp [hV_len], by simpa [hYC_nil] using hV_flat, by
      simpa [hu_xy, GWSplit.z] using add_le_add hV_wpl (le_refl s.z)⟩

/-- **Right-Type 2 surgery** for Theorem A: when `k` is the rightmost leaf of `u_x` and `k + 1` is
the leftmost leaf of `u_last`, we have `u_x = .branch L_x (.leaf s.x)` and
`u_last = .branch (.leaf s.y) R_y`; inserting `s.z` after `X` into `U_pre ++ [L_x]` and pairing its
last tree with `R_y` yields the reduced forest `V`. -/
private theorem reduce_rightType2 (s : GWSplit β) {T : CodeTree β} {d' : ℕ}
    {ldP ldQ : List (CodeTree β × ℕ)} {U : List (CodeTree β)} {X Y_C : List β}
    (hs : UniformSliceRange d' T s.A.length (s.A.length + s.B.length + 1) ldP ldQ U)
    (hX_len : X.length = s.A.length - (flatLeaves ldP).length)
    (hU_flat : forestLeaves U = X ++ s.B ++ [s.x, s.y] ++ Y_C)
    (hXB_nn : ∀ a ∈ X ++ s.B, 0 ≤ a)
    (hz_X : ∀ hX : X ≠ [], s.z ≤ X.getLast hX)
    (hdk : (depths T)[s.A.length + s.B.length]? = some (d' + 1))
    (hdk1 : (depths T)[s.A.length + s.B.length + 1]? = some (d' + 1))
    (hWk : T.leaves[s.A.length + s.B.length]? = some s.x)
    (hWk1 : T.leaves[s.A.length + s.B.length + 1]? = some s.y)
    (hRT2 : ¬ (flatLeaves (ldP ++ U.dropLast.map (·, d'))).length ≤ s.A.length + s.B.length) :
    ∃ V : List (CodeTree β),
      V.length = U.length ∧
      forestLeaves V = X ++ [s.z] ++ s.B ++ Y_C ∧
      forestWpl V + s.z ≤ forestWpl U := by
  cases U using List.reverseRecOn with
  | nil => exact absurd rfl hs.nonempty
  | append_singleton U_init u_last =>
    set k := s.A.length + s.B.length
    have hUinit_len : (flatLeaves (ldP ++ U_init.map (·, d'))).length = k + 1 :=
      Nat.le_antisymm (by simpa [List.dropLast_concat] using hs.dropLast_le_hi)
        (Nat.lt_of_not_ge (by simpa [List.dropLast_concat] using hRT2))
    obtain ⟨hdk1_rel, hlk1_opt⟩ := cutAtDepth_rel_depth_one
      (show _ = (ldP ++ U_init.map (·, d')) ++ (u_last, d') :: ldQ by
        simpa [List.append_assoc] using hs.leafDepths_eq)
      (j := 0) u_last.one_le_length_leaves (by omega) hdk1
    obtain ⟨R_y, hu_y⟩ := eq_branch_leaf_right_of_first_depth_one hdk1_rel
    rw [Option.some.inj (hlk1_opt.symm.trans hWk1)] at hu_y
    cases U_init using List.reverseRecOn with
    | nil =>
      exact absurd (by simpa using hUinit_len : (flatLeaves ldP).length = k + 1)
        (Nat.ne_of_lt (Nat.lt_succ_of_le (hs.prefix_le_lo.trans (Nat.le_add_right _ _))))
    | append_singleton U_pre u_x =>
      have hux : (flatLeaves (ldP ++ U_pre.map (·, d'))).length + u_x.leaves.length = k + 1 := by
        simpa [Nat.add_assoc] using hUinit_len
      obtain ⟨hdk_ux, hlx_opt⟩ := cutAtDepth_rel_depth_one
        (show _ = (ldP ++ U_pre.map (·, d')) ++ (u_x, d') :: (u_last, d') :: ldQ by
          simpa [List.append_assoc] using hs.leafDepths_eq)
        (j := u_x.leaves.length - 1) (Nat.sub_lt u_x.one_le_length_leaves Nat.zero_lt_one)
        (by rw [← Nat.add_sub_assoc u_x.one_le_length_leaves, hux, Nat.add_sub_cancel]) hdk
      obtain ⟨L_x, hu_x⟩ := eq_branch_left_leaf_of_last_depth_one hdk_ux
      rw [Option.some.inj (hlx_opt.symm.trans hWk)] at hu_x
      obtain ⟨hM_flat, hRy_eq⟩ := List.append_inj
        (show forestLeaves (U_pre ++ [L_x]) ++ ([s.x, s.y] ++ R_y.leaves) =
            (X ++ s.B) ++ ([s.x, s.y] ++ Y_C) by
          rw [← List.append_assoc, ← List.append_assoc, ← hU_flat, hu_x, hu_y]
          simp [List.append_assoc])
        (by
          have := hs.prefix_le_lo
          simp [hu_x] at hux ⊢
          omega)
      obtain ⟨M', hM'_len, hM'_flat, hM'_wpl, hM'_last⟩ := insertAfterPrefix_le hM_flat hXB_nn hz_X
        fun u₀ Ms hEq _ => by
          cases U_pre with
          | nil => exact (by simpa [(List.cons.inj hEq).1] using congrArg List.length hM_flat :
              u₀.leaves.length = X.length + s.B.length) ▸ Nat.le_add_right X.length s.B.length
          | cons u' _ => exact hX_len ▸ Nat.sub_le_of_le_add (by
              simpa [(List.cons.inj hEq).1, Nat.add_comm] using Nat.le_of_lt hs.lo_lt_head)
      obtain ⟨hM'_ne, hlast_wt⟩ := hM'_last (by simp)
      cases M' using List.reverseRecOn with
      | nil => exact absurd rfl hM'_ne
      | append_singleton M'_init L'_x =>
        simp only [List.getLast_append_singleton] at hlast_wt
        refine ⟨M'_init ++ [.branch L'_x R_y], by simpa using hM'_len, ?_, ?_⟩
        · simpa [← List.append_assoc, List.append_cancel_left hRy_eq] using
            congrArg (· ++ Y_C) hM'_flat
        · simp only [hu_x, hu_y, forestWpl_append, forestWpl_cons, forestWpl_nil, add_zero,
            CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
            CodeTree.weight_leaf, zero_add, id_eq, GWSplit.z] at hM'_wpl ⊢
          exact (by ac_rfl : _ = (forestWpl M'_init + L'_x.weightedPathLength id) +
              R_y.weightedPathLength id + (L'_x.weight id + R_y.weight id) + (s.x + s.y)).trans_le
            ((add_le_add (add_le_add (add_le_add hM'_wpl le_rfl) (add_le_add hlast_wt le_rfl))
              le_rfl).trans_eq (by ac_rfl))

/-- **Theorem A**: given an optimal alphabetic tree `T₀` on `W = A ++ B ++ [x, y] ++ C`, there
exists an alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C` with
`T'.weightedPathLength id + (x + y) ≤ T₀.weightedPathLength id`. -/
theorem exists_reduced_add_le
    (s : GWSplit β) {T₀ : CodeTree β} (hopt₀ : IsAlphabeticOptimal id s.W T₀) :
    ∃ T' : CodeTree β,
      T'.leaves = s.W' ∧
      T'.weightedPathLength id + s.z ≤ T₀.weightedPathLength id := by
  set k := s.A.length + s.B.length
  have hW_len : s.W.length = k + 2 + s.C.length := s.length_W
  obtain ⟨T, hopt, d', hdk, hdk1⟩ := exists_equal_depth_optimal hopt₀ s.hnn
    (k := k) (by omega) s.W_k_le_k2 (fun h1 => le_of_lt (s.W_getElem_k1 ▸ s.y_lt_W_prev h1))
  have hT_leaves : T.leaves = s.W := hopt.1
  have hT_dlen : (depths T).length = s.W.length := by rw [length_depths, hT_leaves]
  obtain ⟨ldP, ldQ, U, hs⟩ := cutAtDepth_sliceRange_uniform d' T
    (by omega : s.A.length ≤ k + 1) (by rw [hT_leaves]; omega) fun p hp hlo hhi => by
      by_cases hlt : p < k
      · exact depth_ge_of_optimal_W s hopt hdk p hp hlo hlt
      · rcases (by omega : p = k ∨ p = k + 1) with rfl | rfl <;> grind
  set sP := (flatLeaves ldP).length
  have hW_eq : flatLeaves ldP ++ forestLeaves U ++ flatLeaves ldQ = s.W := by
    simpa [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth d' T] using
      (congrArg flatLeaves hs.leafDepths_eq).symm
  set X := s.A.drop sP
  have hA_split : s.A = flatLeaves ldP ++ X := by
    have h1 := congrArg (List.take sP) hW_eq
    rw [List.append_assoc, List.take_left, GWSplit.W, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length hs.prefix_le_lo] at h1
    exact h1 ▸ (List.take_append_drop sP s.A).symm
  set rLen := sP + (forestLeaves U).length - (k + 2)
  set Y_C := s.C.take rLen
  have hC_split : s.C = Y_C ++ flatLeaves ldQ := by
    have h1 := congrArg (List.drop (sP + (forestLeaves U).length)) hW_eq
    rw [← List.length_append, List.drop_left, List.length_append, GWSplit.W, List.drop_append,
      List.drop_eq_nil_of_le (by have := hs.hi_lt_end; simp; omega), List.nil_append,
      show (s.A ++ s.B ++ [s.x, s.y]).length = k + 2 by simp [k]; omega] at h1
    exact h1 ▸ (List.take_append_drop rLen s.C).symm
  have hU_flat : forestLeaves U = X ++ s.B ++ [s.x, s.y] ++ Y_C :=
    List.append_cancel_right (bs := flatLeaves ldQ) <|
      List.append_cancel_left (as := flatLeaves ldP) <| by
        rw [← List.append_assoc, hW_eq, GWSplit.W, hA_split, hC_split]
        simp [List.append_assoc]
  have hXB_nn : ∀ a ∈ X ++ s.B, 0 ≤ a := fun a ha => s.hnn a (hA_split ▸ by
    rcases List.mem_append.mp ha with h | h <;> simp [h])
  have hz_X : ∀ hX : X ≠ [], s.z ≤ X.getLast hX := fun hX => by
    simpa [hA_split, List.getLast_append_right hX] using s.hA fun h => hX (by simp [X, h])
  have hWk : T.leaves[k]? = some s.x := by grind
  have hWk1 : T.leaves[k + 1]? = some s.y := by grind
  have hYC_len : Y_C.length = rLen := by
    have := congrArg List.length hW_eq
    simp [Y_C] at this ⊢
    omega
  obtain ⟨V, hV_len, hV_flat, hV_wpl⟩ :=
    if hRT1 : (flatLeaves (ldP ++ U.dropLast.map (·, d'))).length ≤ k then
      reduce_rightType1 s hs List.length_drop hYC_len hU_flat hXB_nn hz_X hdk hdk1 hWk hWk1 hRT1
    else
      reduce_rightType2 s hs List.length_drop hU_flat hXB_nn hz_X hdk hdk1 hWk hWk1 hRT1
  obtain ⟨T', hT'_leaves, _, C₀, hT'_cost, hT_cost⟩ :=
    replaceUniformSlice hs.leafDepths_eq hV_len (by
      rw [hV_flat, hU_flat]
      simp only [X, sP, List.sum_append, List.sum_cons, List.sum_nil, add_zero, GWSplit.z]
      ac_rfl)
  refine ⟨T', ?_, ?_⟩
  · rw [hT'_leaves, hV_flat, GWSplit.W', hA_split, hC_split]
    simp [GWSplit.z, List.append_assoc]
  · rw [hT'_cost, add_assoc]
    exact (add_le_add le_rfl hV_wpl).trans (hT_cost ▸ hopt.2 T₀ hopt₀.1)

end TheoremA

/-! ## Theorem B: Depth bounds on `W'` and lifting `T'` back to `W` -/

section TheoremB

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]

/-- **Part B1**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≥ d_z` (the depth of `x + y`). -/
private theorem depth_le_of_optimal_W'
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T')
    {p : ℕ} (hp : p < (depths T').length)
    (hp_lo : s.A.length < p) (hp_hi : p ≤ s.A.length + s.B.length) :
    (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp) ≤ (depths T')[p]'hp := by
  set n := s.W'.length
  set hi := n - 1 - s.A.length
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = n := by rw [length_depths, hopt.1]
  set dz := (depths T')[s.A.length]'(by omega)
  by_contra hnot
  obtain ⟨p', hp'_lo, hp'_hi, ⟨hp'_lt, hd_lt⟩, hge_before⟩ := Nat.exists_least_between
    (P := fun q => ∃ hq : q < (depths T').length, (depths T')[q]'hq < dz)
    (a := s.A.length + 1) (by omega) ⟨hp, Nat.lt_of_not_ge hnot⟩
  set d := (depths T')[p']'hp'_lt
  set M := mirror T'
  have hM_len : M.leaves.length = n := by rw [leaves_mirror, List.length_reverse, hopt.1]
  have hM_dlen : (depths M).length = n := by rw [length_depths, hM_len]
  have hM_d (q) (hq : q < n) : (depths M)[q]'(by omega) = (depths T')[n - 1 - q]'(by omega) := by
    simp only [M, getElem_mirror_depths, hopt.1, n]
  have hM_l (q) (hq : q < n) : M.leaves[q]'(by omega) = s.W'[n - 1 - q]'(by omega) := by
    simp only [M, getElem_mirror_leaves, hopt.1, n]
  obtain ⟨_, ldQ, pre₂, qv, hqv, _, L, R, hlo_qv, hqv_pre₂, -, hslice, hpre₂, hs₂_le, hhi_lt, -⟩ :=
    cutAtDepth_slice_leaf_branches_branch d M (lo := n - 1 - p') (hi := hi) (by omega) (by omega)
      ((hM_d (n - 1 - p') (by omega)).trans (by simp [d, show n - 1 - (n - 1 - p') = p' by omega]))
      (lt_of_lt_of_eq (by simpa only [show n - 1 - hi = s.A.length by omega] using hd_lt)
        (hM_d hi (by omega)).symm)
      fun q hq hlo hhi => Nat.le_of_not_lt fun hlt => by
        rw [hM_d q (by omega)] at hlt
        have : n - 1 - q ≠ p' := fun h => by simp [h, d] at hlt
        have : n - 1 - q ≠ s.A.length := fun h => Nat.not_lt_of_gt hd_lt (by simpa [h] using hlt)
        exact hge_before (n - 1 - q) (by omega) (by omega) ⟨by omega, hlt.trans hd_lt⟩
  have hgt {u} (hu : u = L ∨ u = R) {j} (hj : j < u.leaves.length) (hzb : s.z ≤ u.leaves[j]'hj) :
      (CodeTree.leaf (M.leaves[qv]'hqv)).weight id < u.weight id := by
    rw [CodeTree.weight_leaf, CodeTree.weight_eq_sum_leaves, List.map_id, id_eq, hM_l qv (by omega)]
    refine (s.W'_lt_z_of_B (by omega) (by omega) _).trans_le <| hzb.trans <|
      List.single_le_sum (fun x hx => s.hnn' x <| List.mem_reverse.mp ?_) _ (List.getElem_mem hj)
    rw [← hopt.1, ← leaves_mirror, leaves_eq_flatLeaves_cutAtDepth d M, hpre₂]
    rcases hu with rfl | rfl <;> simp [hx]
  set s₂ := (flatLeaves pre₂).length
  have hz_at : (CodeTree.branch L R).leaves[hi - s₂]'(by omega) = s.z :=
    (cutAtDepth_block_leaf hpre₂ rfl (idx := hi) (by omega) (by omega) (by omega)).trans <| by
      simp [hM_l hi (by omega), show n - 1 - hi = s.A.length by omega, GWSplit.W', GWSplit.z]
  refine shiftRight_contradiction (isAlphabeticOptimal_mirror hopt) hslice ?_
  by_cases hinL : hi - s₂ < L.leaves.length
  · cases L with
    | branch P_L P_R => exact .inr ⟨P_L, P_R, rfl, hgt (.inl rfl) hinL
        (getElem_leaves_branch_left (.branch P_L P_R) R hinL ▸ hz_at ▸ le_rfl)⟩
    | leaf _ =>
      have h1R : 0 < R.leaves.length := R.one_le_length_leaves
      have hM_eq : M.leaves.length = s₂ + (R.leaves.length + (flatLeaves ldQ).length + 1) := by
        simpa [s₂, leaves_eq_flatLeaves_cutAtDepth d M] using
          congrArg (List.length ∘ flatLeaves) hpre₂
      simp only [CodeTree.leaves_leaf, List.length_singleton] at hinL
      have hAne : s.A ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine .inl (hgt (.inr rfl) (j := 0) h1R ?_)
      have hq : R.leaves[0]'h1R = s.W'[s.A.length - 1]'(by omega) := by
        simpa [s₂, hM_l (s₂ + 1) (by omega), show n - 1 - (s₂ + 1) = s.A.length - 1 by omega] using
          cutAtDepth_block_leaf hpre₂ rfl (j := 1) (by simpa using h1R) rfl (by omega)
      simpa [hq, GWSplit.W', List.append_assoc, List.getLast_eq_getElem hAne,
        List.getElem_append_left (show s.A.length - 1 < s.A.length by omega)] using s.hA hAne
  · have hR : hi - s₂ - L.leaves.length < R.leaves.length :=
      Nat.sub_lt_left_of_lt_add (by omega) (by simpa using Nat.sub_lt_left_of_lt_add hs₂_le hhi_lt)
    exact .inl (hgt (.inr rfl) hR (getElem_leaves_branch_right L R (by omega) hR ▸ hz_at ▸ le_rfl))

/-- **Part B2**: in an optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`, every leaf
in `B` has depth `≤ d_z + 1`. -/
private theorem depth_le_succ_of_optimal_W'
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T')
    {p : ℕ} (hp : p < (depths T').length)
    (hp_lo : s.A.length < p) (hp_hi : p ≤ s.A.length + s.B.length) :
    (depths T')[p]'hp ≤ (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp) + 1 := by
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hopt.1]
  by_contra hnot
  refine contradiction_of_deep_after_shallow hopt hp_lo (by omega) rfl (by omega)
    (fun q hq hlo hhi => ?_) fun qv hqv hqv_lo hqv_hi _ S pos hget _ hpos_le hp_lt h2S => ?_
  · rcases eq_or_lt_of_le hlo with rfl | hgt
    · exact le_rfl
    · exact depth_le_of_optimal_W' s hopt hq hgt (hhi.trans hp_hi)
  · have hv_le_z : s.W'[qv]'hqv ≤ s.z := by
      rcases eq_or_lt_of_le hqv_lo with rfl | hgt
      · exact le_of_eq (by grind)
      · exact le_of_lt (s.W'_lt_z_of_B hgt (by omega) hqv)
    rcases adj_sum_le_weight_of_covers s.hnn' hget hpos_le hp_lt h2S with ⟨h1, hle⟩ | ⟨_, _, hle⟩
    · exact (lt_of_le_of_lt hv_le_z (s.W'_adj_sum_gt h1 (by omega) hp_hi)).trans_le hle
    · have hgt := s.W'_adj_sum_gt (q := p - 1) (by omega) (by omega) (by omega)
      simp only [show p - 1 + 1 = p by omega] at hgt
      exact (lt_of_le_of_lt hv_le_z hgt).trans_le hle

/-- Specification of lifting an optimal tree `T'` on `s.W'` back to an alphabetic tree `T` on
`s.W`, preserving the depth blocks `dA`, `dB`, `dC` of `A`, `B`, `C`, placing `x` and `y` at
depth `dz + 1`, and achieving exact cost `T'.weightedPathLength id + s.z`. -/
structure LiftSpec (s : GWSplit β) (T' T : CodeTree β)
    (dA dB dC : List ℕ) (dz : ℕ) : Prop where
  /-- The lifted tree has left-to-right leaves `s.W`. -/
  leaves_eq : T.leaves = s.W
  /-- Depth block `dA` has the length of `s.A`. -/
  length_dA : dA.length = s.A.length
  /-- Depth block `dB` has the length of `s.B`. -/
  length_dB : dB.length = s.B.length
  /-- Reduced tree depths decompose as `dA ++ [dz] ++ dB ++ dC`. -/
  depths_reduced : depths T' = dA ++ [dz] ++ dB ++ dC
  /-- Lifted tree depths decompose as `dA ++ dB ++ [dz + 1, dz + 1] ++ dC`. -/
  depths_lifted : depths T = dA ++ dB ++ [dz + 1, dz + 1] ++ dC
  /-- Exact cost increase `s.z = x + y`. -/
  wpl_eq : T.weightedPathLength id = T'.weightedPathLength id + s.z

/-- Straddling-block case of Part B3: when `s.B.length < (forestLeaves U_rest).length`, the final
block `u_last` extends into `s.C`, splits as `.branch (.leaf b_last) R`, and lifts into
`U_in ++ [.branch (.leaf b_last) (.leaf s.x), .branch (.leaf s.y) R]`. -/
private theorem lift_straddling_block (s : GWSplit β) {T' : CodeTree β} {dz : ℕ}
    {ldP ldQ : List (CodeTree β × ℕ)} {U_rest : List (CodeTree β)}
    (hopt : IsAlphabeticOptimal id s.W' T')
    (hdz : dz = (depths T')[s.A.length]'(by rw [length_depths, hopt.1]; simp))
    (hs : LeafSliceRange dz T' s.A.length (s.A.length + s.B.length) s.z ldP ldQ U_rest)
    (hrest_leaves : forestLeaves U_rest ++ flatLeaves ldQ = s.B ++ s.C)
    (hne : (forestLeaves U_rest).length ≠ s.B.length) :
    ∃ (V : List (CodeTree β)) (dB dC : List ℕ),
      dB.length = s.B.length ∧
      forestDepths dz U_rest ++ flatDepths ldQ = dB ++ dC ∧
      V.length = U_rest.length + 1 ∧
      forestLeaves V ++ flatLeaves ldQ = s.B ++ [s.x, s.y] ++ s.C ∧
      forestDepths dz V ++ flatDepths ldQ = dB ++ [dz + 1, dz + 1] ++ dC ∧
      forestWpl V = forestWpl U_rest + s.z := by
  set k := s.A.length + s.B.length
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hopt.1]
  rcases hs with ⟨hld, hpre_len, hhi₁, hhi₂⟩
  cases U_rest using List.reverseRecOn with
  | nil =>
    simp at hhi₂ hne
    omega
  | append_singleton U_in u_last =>
    set s_last := (flatLeaves (ldP ++ (.leaf s.z :: U_in).map (·, dz))).length
    have hs_last_eq : s_last = s.A.length + 1 + (forestLeaves U_in).length := by
      simp [s_last, hpre_len, Nat.add_assoc, Nat.add_comm 1]
    have hs_last_le : s_last ≤ k := by
      rw [← List.cons_append, List.dropLast_concat] at hhi₁
      simpa [hs_last_eq, Nat.add_assoc, Nat.add_comm 1] using hhi₁
    have hlast_pos_lt : k - s_last + 1 < u_last.leaves.length := by
      simp at hhi₂ hne
      omega
    have hd_last_eq1 : (depths u_last)[k - s_last]'(by rw [length_depths]; omega) = 1 := by
      have hblk := cutAtDepth_block_depth
        (show _ = (ldP ++ (.leaf s.z :: U_in).map (·, dz)) ++ (u_last, dz) :: ldQ by
          simpa [List.append_assoc] using hld)
        (idx := k) (j := k - s_last) (by omega) (by omega) (by omega)
      have hle := depth_le_succ_of_optimal_W' s hopt (p := k) (by omega) (by omega) le_rfl
      have hpos := pos_of_mem_depths_of_two_le (by omega)
        (List.getElem_mem (l := depths u_last) (n := k - s_last) (by rw [length_depths]; omega))
      omega
    obtain ⟨hj0, R, hu_last_eq⟩ :=
      eq_branch_leaf_right_of_nonlast_depth_one hlast_pos_lt hd_last_eq1
    set b_last := u_last.leaves[0]'(by omega)
    have hUin_len : (forestLeaves U_in).length = s.B.length - 1 := by omega
    have hBC_inj := List.append_inj
      (show (forestLeaves U_in ++ [b_last]) ++ (R.leaves ++ flatLeaves ldQ) = s.B ++ s.C by
        simpa [hu_last_eq, List.append_assoc] using hrest_leaves)
      (by simp [hUin_len]; omega)
    refine ⟨U_in ++ [.branch (.leaf b_last) (.leaf s.x), .branch (.leaf s.y) R],
      forestDepths dz U_in ++ [dz + 1], (depths R).map (· + (dz + 1)) ++ flatDepths ldQ,
      by simp [hUin_len]; omega,
      by simp [hu_last_eq, depths_branch_leaf_map, List.append_assoc],
      by simp,
      by simp [← hBC_inj.1, ← hBC_inj.2, List.append_assoc],
      by simp [depths_branch_leaf_map, List.append_assoc], ?_⟩
    rw [hu_last_eq]
    simp only [forestWpl_append, forestWpl_cons, forestWpl_nil, add_zero,
      CodeTree.weightedPathLength_branch, CodeTree.weightedPathLength_leaf,
      CodeTree.weight_leaf, zero_add, id_eq, GWSplit.z]
    ac_rfl

/-- **Part B3 (Theorem B)**: any optimal alphabetic tree `T'` on `W' = A ++ [x + y] ++ B ++ C`
lifts to an alphabetic tree `T` on `W = A ++ B ++ [x, y] ++ C` satisfying `LiftSpec`. -/
theorem exists_lift_of_optimal
    (s : GWSplit β) {T' : CodeTree β} (hopt : IsAlphabeticOptimal id s.W' T') :
    ∃ (T : CodeTree β) (dA dB dC : List ℕ) (dz : ℕ), LiftSpec s T' T dA dB dC dz := by
  set k := s.A.length + s.B.length
  have hT_leaves : T'.leaves = s.W' := hopt.1
  have hW'_len := s.length_W'
  have hT_dlen : (depths T').length = s.W'.length := by rw [length_depths, hT_leaves]
  have ha_lt : s.A.length < (depths T').length := by omega
  set dz := (depths T')[s.A.length]'ha_lt
  obtain ⟨ldP, ldQ, U_rest, hs⟩ :=
    cutAtDepth_sliceRange_from_leaf dz T' (Nat.le_add_right s.A.length s.B.length)
      (by rw [hT_leaves]; omega)
      (fun q hq hlo hhi => (eq_or_lt_of_le hlo).elim (fun h => h ▸ le_rfl)
        (fun hgt => depth_le_of_optimal_W' s hopt hq hgt hhi))
      (List.getElem?_eq_getElem ha_lt) (by rw [hT_leaves, s.W'_getElem?_a])
  have hW'_eq : flatLeaves ldP ++ (s.z :: forestLeaves U_rest) ++ flatLeaves ldQ = s.W' := by
    simpa [← hT_leaves, leaves_eq_flatLeaves_cutAtDepth dz T'] using
      (congrArg flatLeaves hs.leafDepths_eq).symm
  have hldP_leaves : flatLeaves ldP = s.A := by
    have h1 := congrArg (List.take s.A.length) hW'_eq
    rw [List.append_assoc, ← hs.prefix_len, List.take_left] at h1
    simpa [List.append_assoc, hs.prefix_len] using h1
  have hrest_leaves : forestLeaves U_rest ++ flatLeaves ldQ = s.B ++ s.C := by
    simpa [hldP_leaves, List.append_assoc] using hW'_eq
  obtain ⟨V, dB, dC, hdB_len, hT'_rest, hV_len, hV_l, hV_d, hV_wpl⟩ :=
    if hne : (forestLeaves U_rest).length ≠ s.B.length then
      lift_straddling_block (dz := dz) s hopt rfl hs hrest_leaves hne
    else
      have hExact : (forestLeaves U_rest).length = s.B.length := not_not.mp hne
      have hBC_inj := List.append_inj hrest_leaves hExact
      ⟨U_rest ++ [.branch (.leaf s.x) (.leaf s.y)], forestDepths dz U_rest, flatDepths ldQ,
        by rw [length_forestDepths, hExact], rfl, by simp,
        by simp [hBC_inj.1, hBC_inj.2, List.append_assoc],
        by simp [depths_branch_leaf_map, List.append_assoc], by simp [GWSplit.z]⟩
  obtain ⟨T, hT_l, hT_d, C₀, hT_c, hT'_c⟩ :=
    replaceUniformSlice hs.leafDepths_eq (by simpa using hV_len) (by
      apply add_right_cancel (b := (flatLeaves ldQ).sum)
      rw [← List.sum_append, hV_l, forestLeaves_cons, CodeTree.leaves_leaf, List.singleton_append,
        List.sum_cons, add_assoc, ← List.sum_append, hrest_leaves]
      simp only [List.sum_append, List.sum_cons, List.sum_nil, add_zero, GWSplit.z]
      ac_rfl)
  refine ⟨T, flatDepths ldP, dB, dC, dz, ?_, by rw [length_flatDepths, hs.prefix_len], hdB_len,
    ?_, ?_, ?_⟩
  · rw [hT_l, hldP_leaves, List.append_assoc, hV_l]
    simp [List.append_assoc]
  · rw [depths_eq_flatDepths_cutAtDepth dz T', hs.leafDepths_eq]
    simp [← hT'_rest, List.append_assoc]
  · rw [hT_d, List.append_assoc, hV_d]
    simp [List.append_assoc]
  · rw [hT_c, hT'_c, hV_wpl]
    simp [add_assoc]

end TheoremB

end Cslib.Algorithms.Lean.Huffman.GarsiaWachs
