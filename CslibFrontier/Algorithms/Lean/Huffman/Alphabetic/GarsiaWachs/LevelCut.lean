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
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Level-Cut Slicing, Pair-Shift Algebra, and Optimality Contradiction Lemmas

This module builds the `cutAtDepth` block-slicing infrastructure and optimal-tree contradiction
theorems used in Theorems A and B of the Garsia–Wachs proof ([GarsiaWachs1977], [Kingston1988]):

1. **Skeleton block accessors** (`depths_eq_flatDepths_cutAtDepth`,
   `leaves_eq_flatLeaves_cutAtDepth`, `cutAtDepth_block_depth`, `cutAtDepth_block_leaf`,
   `cutAtDepth_rel_depth_one`).
2. **Range slicing over uniform-depth blocks**, packaged in documented `Prop`-valued structures
   `UniformSliceRange`, `LeafSliceRange`, and `LeafBranchesBranchSlice`
   (`cutAtDepth_sliceRange_uniform`, `cutAtDepth_sliceRange_from_leaf`,
   `cutAtDepth_slice_leaf_branches_branch`).
3. **Rightward pair-shift contradiction** (`shiftRight_contradiction`) and its deep-after-shallow
   specialization (`contradiction_of_deep_after_shallow`), together with the adjacent-pair weight
   lower bound (`adj_sum_le_weight_of_covers`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.UniformSliceRange`: `Prop`-valued specification of a
  uniform-depth slice of `(cutAtDepth d T).leafDepths` spanning `[lo, hi]`.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.LeafSliceRange`: specialization when leaf `lo` sits
  at exact depth `d`.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.LeafBranchesBranchSlice`: decomposition ending in a
  last depth-`d` leaf, zero or more `.branch` blocks, and a final `.branch L R` covering `hi`.

## Main results

* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.cutAtDepth_sliceRange_uniform`,
  `cutAtDepth_sliceRange_from_leaf`, `cutAtDepth_slice_leaf_branches_branch`: uniform-depth
  slicing theorems.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.shiftRight_contradiction`: rules out a lighter
  leading block before a sequence of branches ending in `.branch L R`.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.contradiction_of_deep_after_shallow`: shared
  contradiction engine driving both Claim A1 and Part B2.
* `Cslib.Algorithms.Lean.Huffman.GarsiaWachs.adj_sum_le_weight_of_covers`: any multi-leaf subtree
  covering index `idx` weighs at least one adjacent leaf pair touching `idx`.

## Implementation notes

The pair-shift recursion (`pairShiftRight`), list-position slicers (`sliceAtPos`, `sliceRange`),
and auxiliary list predicates stay private to this module. Packaging the slice invariants as
`Prop`-valued structures with named fields eliminates long positional `obtain` tuples across
`Reduction.lean`.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Kingston1988] Jeffrey H. Kingston, *A New Proof of the Garsia–Wachs Algorithm*, Journal of
  Algorithms 9(1), pp. 129–136, 1988.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman.GarsiaWachs

/-! ## Pair-shift algebra -/

/-- Shift `x` rightwards through pairs `[(l₁, r₁), ..., (lₛ, rₛ)]`, returning
`([branch x l₁, branch r₁ l₂, ..., branch r_{s-1} lₛ], rₛ)`. -/
private def pairShiftRight {α : Type*} (x : CodeTree α) :
    List (CodeTree α × CodeTree α) → List (CodeTree α) × CodeTree α
  | [] => ([], x)
  | (l, r) :: ps =>
    let res := pairShiftRight r ps
    (.branch x l :: res.1, res.2)

private theorem pairShiftRight_snd_concat {α : Type*} (x L R : CodeTree α)
    (ps : List (CodeTree α × CodeTree α)) :
    (pairShiftRight x (ps ++ [(L, R)])).2 = R := by
  induction ps generalizing x with
  | nil => rfl
  | cons q ps ih => exact ih q.2

private theorem pairShiftRight_spec {β : Type*} [AddCommMonoid β] (x : CodeTree β)
    (ps : List (CodeTree β × CodeTree β)) :
    (pairShiftRight x ps).1.length = ps.length ∧
      forestLeaves (pairShiftRight x ps).1 ++ (pairShiftRight x ps).2.leaves =
        x.leaves ++ forestLeaves (ps.map fun p => .branch p.1 p.2) ∧
      forestWpl (pairShiftRight x ps).1 + (pairShiftRight x ps).2.weightedPathLength id +
          (pairShiftRight x ps).2.weight id =
        x.weightedPathLength id + x.weight id +
          forestWpl (ps.map fun p => .branch p.1 p.2) := by
  induction ps generalizing x with
  | nil => simp [pairShiftRight]
  | cons p ps ih =>
    rcases p with ⟨l, r⟩
    obtain ⟨hlen, hleaves, hwpl⟩ := ih r
    refine ⟨by simp [pairShiftRight, hlen],
      by simp [pairShiftRight, hleaves, List.append_assoc], ?_⟩
    simp only [pairShiftRight, forestWpl_cons, List.map_cons, CodeTree.weightedPathLength_branch]
    calc _ = (forestWpl (pairShiftRight r ps).1 + (pairShiftRight r ps).2.weightedPathLength id +
              (pairShiftRight r ps).2.weight id) +
              (x.weightedPathLength id + l.weightedPathLength id +
                (x.weight id + l.weight id)) := by ac_rfl
      _ = _ := by
        rw [hwpl]
        ac_rfl

/-! ## Block accessors and range slicing over `cutAtDepth` skeletons -/

section BlockSlicing

variable {α : Type*}

private theorem depths_getElem_of_cutAtDepth {d : ℕ} {T : CodeTree α}
    {ldP ldQ : List (CodeTree α × ℕ)} {u : CodeTree α} {du : ℕ}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ (u, du) :: ldQ)
    {j : ℕ} (hj : j < u.leaves.length) :
    (depths T)[(flatLeaves ldP).length + j]? =
      some ((depths u)[j]'(by rwa [length_depths]) + du) := by
  rw [depths_eq_flatDepths_cutAtDepth d T, hL, flatDepths_append, flatDepths_cons,
    List.getElem?_append_right (by rw [length_flatDepths]; omega), length_flatDepths,
    Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rwa [List.length_map, length_depths]),
    List.getElem?_eq_getElem (by rwa [List.length_map, length_depths]),
    List.getElem_map]

private theorem leaves_getElem_of_cutAtDepth {d : ℕ} {T : CodeTree α}
    {ldP ldQ : List (CodeTree α × ℕ)} {u : CodeTree α} {du : ℕ}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ (u, du) :: ldQ)
    {j : ℕ} (hj : j < u.leaves.length) :
    T.leaves[(flatLeaves ldP).length + j]? = some (u.leaves[j]'hj) := by
  rw [leaves_eq_flatLeaves_cutAtDepth d T, hL, flatLeaves_append, flatLeaves_cons,
    List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj, List.getElem?_eq_getElem hj]

theorem cutAtDepth_block_depth {d : ℕ} {T : CodeTree α}
    {ldP ldQ : List (CodeTree α × ℕ)} {u : CodeTree α} {du idx j : ℕ}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ (u, du) :: ldQ)
    (hj : j < u.leaves.length) (hidx : (flatLeaves ldP).length + j = idx)
    (hT : idx < (depths T).length) :
    (depths u)[j]'(by rwa [length_depths]) + du = (depths T)[idx]'hT := by
  simpa [hidx, List.getElem?_eq_getElem hT] using (depths_getElem_of_cutAtDepth hL hj).symm

theorem cutAtDepth_block_leaf {d : ℕ} {T : CodeTree α} {ws : List α}
    {ldP ldQ : List (CodeTree α × ℕ)} {u : CodeTree α} {du idx j : ℕ}
    (hL : (cutAtDepth d T).leafDepths = ldP ++ (u, du) :: ldQ)
    (hT : T.leaves = ws) (hj : j < u.leaves.length)
    (hidx : (flatLeaves ldP).length + j = idx) (hws : idx < ws.length) :
    u.leaves[j]'hj = ws[idx]'hws := by
  simpa [hidx, hT, List.getElem?_eq_getElem hws] using (leaves_getElem_of_cutAtDepth hL hj).symm

theorem cutAtDepth_rel_depth_one {d : ℕ} {T : CodeTree α}
    {pre post : List (CodeTree α × ℕ)} {u : CodeTree α} {idx j : ℕ}
    (hsplit : (cutAtDepth d T).leafDepths = pre ++ (u, d) :: post)
    (hj : j < u.leaves.length) (hidx : (flatLeaves pre).length + j = idx)
    (hd : (depths T)[idx]? = some (d + 1)) :
    (depths u)[j]'(by rwa [length_depths]) = 1 ∧
      T.leaves[idx]? = some (u.leaves[j]'hj) :=
  ⟨Nat.add_right_cancel (Nat.add_comm 1 d ▸ Option.some.inj
      ((depths_getElem_of_cutAtDepth hsplit hj).symm.trans (hidx ▸ hd))),
    hidx ▸ leaves_getElem_of_cutAtDepth hsplit hj⟩

/-- Locate the unique block in `L` covering leaf index `idx`. -/
private theorem sliceAtPos (L : List (CodeTree α × ℕ)) {idx : ℕ}
    (hidx : idx < (flatLeaves L).length) :
    ∃ L₁ p L₂,
      L = L₁ ++ p :: L₂ ∧
      (flatLeaves L₁).length ≤ idx ∧
      idx < (flatLeaves L₁).length + p.1.leaves.length := by
  induction L generalizing idx with
  | nil => simp at hidx
  | cons p L ih =>
    rw [flatLeaves_cons, List.length_append] at hidx
    by_cases hlt : idx < p.1.leaves.length
    · exact ⟨[], p, L, rfl, by simp, by simpa using hlt⟩
    · obtain ⟨L₁, q, L₂, rfl, hlo, hhi⟩ := ih (idx := idx - p.1.leaves.length) (by omega)
      exact ⟨p :: L₁, q, L₂, rfl, by simp; omega, by simp; omega⟩

/-- Slice `L` into `ldP ++ mid ++ ldQ` spanning leaf indices `[lo, hi]`. -/
private theorem sliceRange (L : List (CodeTree α × ℕ)) {lo hi : ℕ}
    (hlohi : lo ≤ hi) (hhi : hi < (flatLeaves L).length) :
    ∃ ldP mid ldQ,
      L = ldP ++ mid ++ ldQ ∧
      ∃ hmid : mid ≠ [],
        (flatLeaves ldP).length ≤ lo ∧
        lo < (flatLeaves ldP).length + (mid.head hmid).1.leaves.length ∧
        (flatLeaves ldP).length + (flatLeaves mid.dropLast).length ≤ hi ∧
        hi < (flatLeaves ldP).length + (flatLeaves mid).length := by
  obtain ⟨L₁, p₁, R₁, rfl, hlo₁, hlo₂⟩ := sliceAtPos L (lt_of_le_of_lt hlohi hhi)
  by_cases hsame : hi < (flatLeaves L₁).length + p₁.1.leaves.length
  · exact ⟨L₁, [p₁], R₁, by simp, List.cons_ne_nil _ _, hlo₁, hlo₂,
      by simp; omega, by simpa using hsame⟩
  · obtain ⟨M, p₂, L₂, rfl, hhi₁, hhi₂⟩ := sliceAtPos R₁ (by
      simp at hhi
      omega : hi - ((flatLeaves L₁).length + p₁.1.leaves.length) < (flatLeaves R₁).length)
    refine ⟨L₁, p₁ :: (M ++ [p₂]), L₂, by simp [List.append_assoc], List.cons_ne_nil _ _,
      hlo₁, hlo₂, ?_, by simp; omega⟩
    rw [← List.cons_append, List.dropLast_concat]
    simp only [flatLeaves_cons, List.length_append]
    omega

/-- Every block in `mid` from `sliceRange` has depth `d` when `L = (cutAtDepth d T).leafDepths`
and every leaf in `[lo, hi]` has depth `≥ d` in `T`. -/
private theorem cutAtDepth_slice_depth_eq (d : ℕ) (T : CodeTree α)
    {ldP mid ldQ : List (CodeTree α × ℕ)} {lo hi : ℕ} (hmid : mid ≠ [])
    (hL : (cutAtDepth d T).leafDepths = ldP ++ mid ++ ldQ)
    (hlo₂ : lo < (flatLeaves ldP).length + (mid.head hmid).1.leaves.length)
    (hhi₁ : (flatLeaves ldP).length + (flatLeaves mid.dropLast).length ≤ hi)
    (hge : ∀ p (hp : p < (depths T).length), lo ≤ p → p ≤ hi → d ≤ (depths T)[p]'hp) :
    ∀ q ∈ mid, q.2 = d := by
  intro q hq
  rcases List.append_of_mem hq with ⟨m₁, m₂, rfl⟩
  obtain ⟨hle_d, hlt_d⟩ := cutAtDepth_spec d T q (by rw [hL]; simp)
  by_contra hne
  obtain ⟨a, hq_leaf⟩ := hlt_d (Nat.lt_of_le_of_ne hle_d hne)
  set pos := (flatLeaves (ldP ++ m₁)).length
  have hsplit : (cutAtDepth d T).leafDepths = (ldP ++ m₁) ++ (.leaf a, q.2) :: (m₂ ++ ldQ) := by
    rw [hL, show q = (.leaf a, q.2) from Prod.ext hq_leaf rfl]
    simp [List.append_assoc]
  have hpos_ge_lo : lo ≤ pos := by
    cases m₁ <;> simp only [pos, List.nil_append, List.cons_append, List.head_cons, hq_leaf,
      CodeTree.leaves_leaf, List.length_singleton, List.append_nil, flatLeaves_append,
      flatLeaves_cons, List.length_append] at hlo₂ ⊢ <;> omega
  have hpos_le_hi : pos ≤ hi := by
    cases m₂ with
    | nil => simpa [pos, List.dropLast_concat] using hhi₁
    | cons _ _ =>
      rw [List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hhi₁
      simp only [pos, flatLeaves_append, List.length_append] at hhi₁ ⊢
      omega
  have hpos_lt : pos < (depths T).length := by
    rw [depths_eq_flatDepths_cutAtDepth d T, hsplit, length_flatDepths]
    simp [pos]
  have hd_eq := cutAtDepth_block_depth hsplit (j := 0) (by simp) (by simp [pos]) hpos_lt
  have := hge pos hpos_lt hpos_ge_lo hpos_le_hi
  simp only [depths_leaf, List.getElem_singleton, zero_add] at hd_eq
  omega

private theorem exists_map_pair_of_snd_eq (L : List (CodeTree α × ℕ)) (d : ℕ)
    (h : ∀ q ∈ L, q.2 = d) :
    ∃ U : List (CodeTree α), L = U.map (·, d) := by
  refine ⟨L.map Prod.fst, ?_⟩
  rw [List.map_map]
  conv_lhs => rw [← List.map_id L]
  exact List.map_congr_left fun q hq => Prod.ext rfl (h q hq)

private theorem exists_branch_pairs {L : List (CodeTree α)}
    (h : ∀ u ∈ L, ∃ l r, u = .branch l r) :
    ∃ ps : List (CodeTree α × CodeTree α), L = ps.map fun p => .branch p.1 p.2 := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons u us ih =>
    obtain ⟨l, r, rfl⟩ := h u List.mem_cons_self
    obtain ⟨ps, rfl⟩ := ih fun v hv => h v (List.mem_cons_of_mem _ hv)
    exact ⟨(l, r) :: ps, rfl⟩

private theorem split_last_leaf :
    ∀ (L : List (CodeTree α)), (∃ a, CodeTree.leaf a ∈ L) →
      ∃ L₁ a L₂, L = L₁ ++ .leaf a :: L₂ ∧ ∀ u ∈ L₂, ∃ l r, u = .branch l r
  | [], ⟨_, h⟩ => nomatch h
  | u :: us, h => by
    by_cases hex : ∃ a, CodeTree.leaf a ∈ us
    · obtain ⟨L₁, a, L₂, rfl, hbr⟩ := split_last_leaf us hex
      exact ⟨u :: L₁, a, L₂, rfl, hbr⟩
    · cases u with
      | branch _ _ =>
        obtain ⟨a, ha⟩ := h
        exact absurd ⟨a, (List.mem_cons.mp ha).resolve_left (by simp)⟩ hex
      | leaf a =>
        exact ⟨[], a, us, rfl, fun v hv => by
          cases v with
          | leaf b => exact absurd ⟨b, hv⟩ hex
          | branch l r => exact ⟨l, r, rfl⟩⟩

/-- Specification of a uniform-depth slice `U` of `(cutAtDepth d T).leafDepths` spanning leaf
indices `[lo, hi]`. -/
structure UniformSliceRange (d : ℕ) (T : CodeTree α) (lo hi : ℕ)
    (ldP ldQ : List (CodeTree α × ℕ)) (U : List (CodeTree α)) : Prop where
  /-- Exact decomposition of `(cutAtDepth d T).leafDepths`. -/
  leafDepths_eq : (cutAtDepth d T).leafDepths = ldP ++ U.map (·, d) ++ ldQ
  /-- The uniform slice `U` is nonempty. -/
  nonempty : U ≠ []
  /-- Prefix `ldP` ends at or before `lo`. -/
  prefix_le_lo : (flatLeaves ldP).length ≤ lo
  /-- The first block of `U` covers `lo`. -/
  lo_lt_head : lo < (flatLeaves ldP).length + (U.head nonempty).leaves.length
  /-- All blocks before the last block of `U` end at or before `hi`. -/
  dropLast_le_hi : (flatLeaves ldP).length + (forestLeaves U.dropLast).length ≤ hi
  /-- The slice `U` covers `hi`. -/
  hi_lt_end : hi < (flatLeaves ldP).length + (forestLeaves U).length

/-- Slice `(cutAtDepth d T).leafDepths` across `[lo, hi]` as `ldP ++ U.map (·, d) ++ ldQ` when
every leaf in `[lo, hi]` has depth `≥ d` in `T`. -/
theorem cutAtDepth_sliceRange_uniform (d : ℕ) (T : CodeTree α)
    {lo hi : ℕ} (hlohi : lo ≤ hi) (hhi : hi < T.leaves.length)
    (hge : ∀ q (hq : q < (depths T).length), lo ≤ q → q ≤ hi → d ≤ (depths T)[q]'hq) :
    ∃ (ldP ldQ : List (CodeTree α × ℕ)) (U : List (CodeTree α)),
      UniformSliceRange d T lo hi ldP ldQ U := by
  obtain ⟨ldP, mid, ldQ, hld, hmid, hlo₁, hlo₂, hhi₁, hhi₂⟩ :=
    sliceRange (cutAtDepth d T).leafDepths hlohi (by rwa [← leaves_eq_flatLeaves_cutAtDepth])
  obtain ⟨U, rfl⟩ := exists_map_pair_of_snd_eq mid d
    (cutAtDepth_slice_depth_eq d T hmid hld hlo₂ hhi₁ hge)
  have hU : U ≠ [] := fun h => hmid (by simp [h])
  refine ⟨ldP, ldQ, U, hld, hU, hlo₁, ?_, ?_, ?_⟩
  · simpa [List.head_map] using hlo₂
  · simpa [← List.map_dropLast] using hhi₁
  · simpa using hhi₂

private theorem cutAtDepth_leaf_of_depth_eq {d : ℕ} {T : CodeTree α}
    {pre post : List (CodeTree α × ℕ)} {u : CodeTree α} {idx : ℕ} {val : α}
    (hsplit : (cutAtDepth d T).leafDepths = pre ++ (u, d) :: post)
    (hlo : (flatLeaves pre).length ≤ idx)
    (hhi : idx < (flatLeaves pre).length + u.leaves.length)
    (hd : (depths T)[idx]? = some d)
    (hval : T.leaves[idx]? = some val) :
    u = .leaf val ∧ (flatLeaves pre).length = idx := by
  have h1 := depths_getElem_of_cutAtDepth hsplit (j := idx - (flatLeaves pre).length) (by omega)
  have h2 := leaves_getElem_of_cutAtDepth hsplit (j := idx - (flatLeaves pre).length) (by omega)
  rw [Nat.add_sub_of_le hlo, hd] at h1
  rw [Nat.add_sub_of_le hlo, hval] at h2
  obtain ⟨hleaf, hsub0⟩ := eq_leaf_of_depth_zero (u := u) (j := idx - (flatLeaves pre).length)
    (by omega) (Nat.right_eq_add.mp (Option.some.inj h1))
  exact ⟨Option.some.inj h2 ▸ hleaf, by omega⟩

/-- Specialization of `UniformSliceRange` when leaf `lo` has exact depth `d` and label `val`,
so the uniform slice starts with `.leaf val` and `(flatLeaves ldP).length = lo`. -/
structure LeafSliceRange (d : ℕ) (T : CodeTree α) (lo hi : ℕ) (val : α)
    (ldP ldQ : List (CodeTree α × ℕ)) (U_rest : List (CodeTree α)) : Prop where
  /-- Exact decomposition of `(cutAtDepth d T).leafDepths` starting at `.leaf val`. -/
  leafDepths_eq : (cutAtDepth d T).leafDepths = ldP ++ (.leaf val :: U_rest).map (·, d) ++ ldQ
  /-- Prefix `ldP` has exact leaf count `lo`. -/
  prefix_len : (flatLeaves ldP).length = lo
  /-- All blocks before the last block end at or before `hi`. -/
  dropLast_le_hi : lo + (forestLeaves (CodeTree.leaf val :: U_rest).dropLast).length ≤ hi
  /-- The slice covers `hi`. -/
  hi_lt_end : hi < lo + 1 + (forestLeaves U_rest).length

/-- Specialization of `cutAtDepth_sliceRange_uniform` when the left endpoint `lo` has exact depth
`d` and value `val`. -/
theorem cutAtDepth_sliceRange_from_leaf (d : ℕ) (T : CodeTree α)
    {lo hi : ℕ} {val : α} (hlohi : lo ≤ hi) (hhi : hi < T.leaves.length)
    (hge : ∀ q (hq : q < (depths T).length), lo ≤ q → q ≤ hi → d ≤ (depths T)[q]'hq)
    (hd_lo : (depths T)[lo]? = some d) (hval_lo : T.leaves[lo]? = some val) :
    ∃ (ldP ldQ : List (CodeTree α × ℕ)) (U_rest : List (CodeTree α)),
      LeafSliceRange d T lo hi val ldP ldQ U_rest := by
  obtain ⟨ldP, ldQ, U, hs⟩ := cutAtDepth_sliceRange_uniform d T hlohi hhi hge
  rcases List.exists_cons_of_ne_nil hs.nonempty with ⟨u₁, U_rest, rfl⟩
  obtain ⟨rfl, hldP_len⟩ := cutAtDepth_leaf_of_depth_eq
    (show _ = ldP ++ (u₁, d) :: (U_rest.map (·, d) ++ ldQ) by
      simpa [List.append_assoc] using hs.leafDepths_eq)
    hs.prefix_le_lo (by simpa using hs.lo_lt_head) hd_lo hval_lo
  refine ⟨ldP, ldQ, U_rest, hs.leafDepths_eq, hldP_len, hldP_len ▸ hs.dropLast_le_hi, ?_⟩
  have := hs.hi_lt_end
  simp [hldP_len] at this
  omega

/-- Specification of a rightward uniform-depth slice `.leaf v :: branches ++ [.branch L R]` of
`cutAtDepth d T` spanning `[lo, hi]`, where `v = T.leaves[qv]` is the last depth-`d` leaf before
the final `.branch L R` block covering `hi`. -/
structure LeafBranchesBranchSlice (d : ℕ) (T : CodeTree α) (lo hi : ℕ)
    (ldP ldQ pre₂ : List (CodeTree α × ℕ)) (qv : ℕ) (hqv : qv < T.leaves.length)
    (ps : List (CodeTree α × CodeTree α)) (L R : CodeTree α) : Prop where
  /-- Index `qv` lies at or after `lo`. -/
  lo_le_qv : lo ≤ qv
  /-- Index `qv` precedes the start of the final `.branch L R` block. -/
  qv_lt_pre₂ : qv < (flatLeaves pre₂).length
  /-- Leaf `qv` sits at exact depth `d` in `T`. -/
  depth_qv : (depths T)[qv]'(by rwa [length_depths]) = d
  /-- Uniform slice decomposition from `.leaf (T.leaves[qv])` through `.branch L R`. -/
  slice_eq : (cutAtDepth d T).leafDepths =
    ldP ++ ((CodeTree.leaf (T.leaves[qv]'hqv) ::
      ps.map (fun (p : CodeTree α × CodeTree α) => CodeTree.branch p.1 p.2) ++
      [CodeTree.branch L R]).map (·, d)) ++ ldQ
  /-- Skeleton decomposition isolating the final `.branch L R` block. -/
  pre₂_eq : (cutAtDepth d T).leafDepths = pre₂ ++ (CodeTree.branch L R, d) :: ldQ
  /-- The final `.branch L R` block starts at or before `hi`. -/
  pre₂_le_hi : (flatLeaves pre₂).length ≤ hi
  /-- The final `.branch L R` block covers `hi`. -/
  hi_lt_end : hi < (flatLeaves pre₂).length + (CodeTree.branch L R).leaves.length
  /-- Relative depth of `hi` inside `.branch L R` plus `d` equals its depth in `T`. -/
  rel_depth_hi :
    (depths (.branch L R))[hi - (flatLeaves pre₂).length]'(by
      rw [length_depths]
      have := pre₂_le_hi
      have := hi_lt_end
      omega) + d =
    (depths T)[hi]'(by
      rw [length_depths]
      have hT : (flatLeaves pre₂).length + (CodeTree.branch L R).leaves.length ≤
          T.leaves.length := by
        rw [leaves_eq_flatLeaves_cutAtDepth d T, pre₂_eq]
        simp
      have := hi_lt_end
      omega)

/-- Extract a rightward uniform-depth slice `.leaf v :: branches ++ [.branch L R]` from
`cutAtDepth d T` spanning `[lo, hi]` whenever `(depths T)[lo] = d`, `(depths T)[hi] > d`, and
every leaf in `[lo, hi]` has depth `≥ d`. -/
theorem cutAtDepth_slice_leaf_branches_branch (d : ℕ) (T : CodeTree α)
    {lo hi : ℕ} (hlohi : lo < hi) (hhi : hi < T.leaves.length)
    (hd_lo : (depths T)[lo]'(by rw [length_depths]; omega) = d)
    (hd_hi : d < (depths T)[hi]'(by rw [length_depths]; omega))
    (hge : ∀ q (hq : q < (depths T).length), lo ≤ q → q ≤ hi → d ≤ (depths T)[q]'hq) :
    ∃ (ldP ldQ pre₂ : List (CodeTree α × ℕ)) (qv : ℕ) (hqv : qv < T.leaves.length)
      (ps : List (CodeTree α × CodeTree α)) (L R : CodeTree α),
      LeafBranchesBranchSlice d T lo hi ldP ldQ pre₂ qv hqv ps L R := by
  obtain ⟨ldP₀, ldQ, U_rest, hs⟩ :=
    cutAtDepth_sliceRange_from_leaf d T (le_of_lt hlohi) hhi hge
      (by rw [List.getElem?_eq_getElem (by rw [length_depths]; omega), hd_lo])
      (List.getElem?_eq_getElem (by omega))
  cases U_rest using List.reverseRecOn with
  | nil =>
    have := hs.hi_lt_end
    simp at this
    omega
  | append_singleton U_in u₂ =>
    set U_init := CodeTree.leaf (T.leaves[lo]'(by omega)) :: U_in
    obtain ⟨U₁, v, U₂, hUinit_split, hU₂_br⟩ := split_last_leaf U_init ⟨_, List.mem_cons_self⟩
    obtain ⟨ps, rfl⟩ := exists_branch_pairs hU₂_br
    set ldP := ldP₀ ++ U₁.map (·, d)
    set pre₂ := ldP₀ ++ U_init.map (·, d)
    set qv := (flatLeaves ldP).length
    have hsplit_v : (cutAtDepth d T).leafDepths =
        ldP ++ (.leaf v, d) ::
          ((ps.map fun p => .branch p.1 p.2).map (·, d) ++ (u₂, d) :: ldQ) := by
      rw [hs.leafDepths_eq, show _ :: (U_in ++ [u₂]) = U_init ++ [u₂] from rfl, hUinit_split]
      simp [ldP, List.append_assoc]
    have hsplit_u₂ : (cutAtDepth d T).leafDepths = pre₂ ++ (u₂, d) :: ldQ := by
      rw [hs.leafDepths_eq, show _ :: (U_in ++ [u₂]) = U_init ++ [u₂] from rfl]
      simp [pre₂, List.append_assoc]
    have hqv_lt_s₂ : qv < (flatLeaves pre₂).length := by simp [qv, pre₂, ldP, hUinit_split]
    have hs₂_le : (flatLeaves pre₂).length ≤ hi := by
      have := hs.dropLast_le_hi
      rw [← List.cons_append, List.dropLast_concat] at this
      simpa [pre₂, U_init, hs.prefix_len] using this
    have hhi_lt : hi < (flatLeaves pre₂).length + u₂.leaves.length := by
      have := hs.hi_lt_end
      simp [pre₂, U_init, hs.prefix_len] at this ⊢
      omega
    have hqv : qv < T.leaves.length := by omega
    have hv : v = T.leaves[qv]'hqv :=
      cutAtDepth_block_leaf hsplit_v rfl (j := 0) (by simp) (by simp [qv]) hqv
    have hd_rel : (depths u₂)[hi - (flatLeaves pre₂).length]'(by rw [length_depths]; omega) + d =
        (depths T)[hi]'(by rw [length_depths]; omega) :=
      cutAtDepth_block_depth hsplit_u₂ (by omega) (by omega) (by rw [length_depths]; omega)
    cases u₂ with
    | leaf a =>
      simp only [CodeTree.leaves_leaf, List.length_singleton] at hhi_lt
      simp only [show hi - (flatLeaves pre₂).length = 0 by omega, depths_leaf,
        List.getElem_singleton, zero_add] at hd_rel
      omega
    | branch L R =>
      refine ⟨ldP, ldQ, pre₂, qv, hqv, ps, L, R, by simp [qv, ldP, hs.prefix_len], hqv_lt_s₂,
        by simpa using (cutAtDepth_block_depth hsplit_v (idx := qv) (j := 0) (by simp)
          (by simp [qv]) (by rwa [length_depths])).symm,
        ?_, hsplit_u₂, hs₂_le, hhi_lt, hd_rel⟩
      rw [hs.leafDepths_eq, show _ :: (U_in ++ [_]) = U_init ++ [_] from rfl, hUinit_split, hv]
      simp [ldP, List.append_assoc]

end BlockSlicing

/-! ## Optimal-tree contradiction engines and adjacent-pair weight lower bound -/

section OptimalityContradictions

variable {β : Type*} [AddCommMonoid β] [LinearOrder β] [IsOrderedCancelAddMonoid β]

/-- Replacing a uniform-depth slice `U` of `cutAtDepth d T` by a same-length, same-leaf-order
slice `V` with strictly smaller total `weightedPathLength` contradicts `IsAlphabeticOptimal`. -/
private theorem contradiction_of_uniform_slice_wpl_lt
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    {d : ℕ} {ldP ldQ : List (CodeTree β × ℕ)} {U V : List (CodeTree β)}
    (hld : (cutAtDepth d T).leafDepths = ldP ++ U.map (·, d) ++ ldQ)
    (hV_len : V.length = U.length) (hV_leaves : forestLeaves V = forestLeaves U)
    (hlt_wpl : forestWpl V < forestWpl U) : False := by
  obtain ⟨T', hT'_leaves, _, C₀, hT'_cost, hT_cost⟩ :=
    replaceUniformSlice hld hV_len (congrArg List.sum hV_leaves)
  have hT'_ws : T'.leaves = ws := by
    rw [hT'_leaves, hV_leaves, ← hopt.1, leaves_eq_flatLeaves_cutAtDepth d T, hld]
    simp
  exact not_le_of_gt (hT'_cost ▸ hT_cost ▸ add_lt_add_right hlt_wpl C₀) (hopt.2 T' hT'_ws)

/-- **Shared rightward-shift contradiction lemma** (drives B1 via `mirror`, B2, and Claim A1): in an
optimal alphabetic tree `T` on `ws`, a uniform-depth slice `v :: branches ++ [branch L R]` cannot
have `v.weight < R.weight`, nor `L = branch P_L P_R` with `v.weight < L.weight`. -/
theorem shiftRight_contradiction
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    {d : ℕ} {ldP ldQ : List (CodeTree β × ℕ)}
    {v L R : CodeTree β} {ps : List (CodeTree β × CodeTree β)}
    (hld : (cutAtDepth d T).leafDepths =
      ldP ++ ((v :: ps.map (fun (p : CodeTree β × CodeTree β) => CodeTree.branch p.1 p.2) ++
        [CodeTree.branch L R]).map (·, d)) ++ ldQ)
    (himp : v.weight id < R.weight id ∨
      ∃ P_L P_R, L = .branch P_L P_R ∧ v.weight id < L.weight id) : False := by
  have hlt_of_eq : ∀ {a b c d' : β}, a + b = c + d' → d' < b → a < c := fun {a _ _ _} h hlt =>
    lt_of_add_lt_add_right (h ▸ add_lt_add_right hlt a)
  rcases himp with hR_gt | ⟨P_L, P_R, rfl, hL_gt⟩
  · let ps' := ps ++ [(L, R)]
    obtain ⟨hlen, hleaves, hwpl⟩ := pairShiftRight_spec v ps'
    let U := v :: ps.map (fun p => CodeTree.branch p.1 p.2) ++ [.branch L R]
    let V := (pairShiftRight v ps').1 ++ [(pairShiftRight v ps').2]
    have h1 : forestWpl V + R.weight id = forestWpl U + v.weight id := by
      simp only [V, U, ps', List.map_append, List.map_singleton, forestWpl_append,
        forestWpl_cons, forestWpl_nil, add_zero, pairShiftRight_snd_concat] at hwpl ⊢
      rw [hwpl]
      ac_rfl
    exact contradiction_of_uniform_slice_wpl_lt hopt hld (by simp [V, ps', hlen])
      (by simpa [V, U, ps'] using hleaves) (hlt_of_eq h1 hR_gt)
  · obtain ⟨hlen, hleaves, hwpl⟩ := pairShiftRight_spec v ps
    let res := pairShiftRight v ps
    let U := v :: ps.map (fun p => CodeTree.branch p.1 p.2) ++ [.branch (.branch P_L P_R) R]
    let V := res.1 ++ [.branch res.2 P_L, .branch P_R R]
    have h1 : forestWpl V + (P_L.weight id + P_R.weight id) = forestWpl U + v.weight id := by
      simp only [V, U, res, forestWpl_append, forestWpl_cons, forestWpl_nil, add_zero,
        CodeTree.weightedPathLength_branch, CodeTree.weight_branch]
      calc _ = (forestWpl (pairShiftRight v ps).1 + (pairShiftRight v ps).2.weightedPathLength id +
                (pairShiftRight v ps).2.weight id) +
                (P_L.weightedPathLength id + P_R.weightedPathLength id + R.weightedPathLength id +
                  (P_L.weight id + P_R.weight id) +
                  (P_L.weight id + P_R.weight id + R.weight id)) := by ac_rfl
        _ = _ := by
          rw [hwpl]
          ac_rfl
    exact contradiction_of_uniform_slice_wpl_lt hopt hld (by simp [V, res, hlen])
      (by simp [V, res, ← List.append_assoc, hleaves])
      (hlt_of_eq h1 (by simpa [CodeTree.weight_branch] using hL_gt))

/-- **Shared deep-leaf contradiction lemma** (drives both Claim A1 and Part B2): in an optimal
alphabetic tree `T` on `ws`, if leaf `lo` has depth `d`, leaf `hi > lo` has depth `≥ d + 2`, every
leaf in `[lo, hi]` has depth `≥ d`, and every multi-leaf subtree covering `hi` strictly to the right
of any depth-`d` leaf `qv ∈ [lo, hi)` is heavier than `ws[qv]`, we reach a contradiction. -/
theorem contradiction_of_deep_after_shallow
    {ws : List β} {T : CodeTree β} (hopt : IsAlphabeticOptimal id ws T)
    {d lo hi : ℕ} (hlohi : lo < hi) (hhi : hi < ws.length)
    (hd_lo : (depths T)[lo]'(by rw [length_depths, hopt.1]; omega) = d)
    (hd_hi : d + 2 ≤ (depths T)[hi]'(by rw [length_depths, hopt.1]; omega))
    (hge : ∀ q (hq : q < (depths T).length), lo ≤ q → q ≤ hi → d ≤ (depths T)[q]'hq)
    (hsub_gt : ∀ qv (hqv : qv < ws.length), lo ≤ qv → qv < hi →
      (depths T)[qv]'(by rw [length_depths, hopt.1]; exact hqv) = d →
      ∀ (S : CodeTree β) (pos : ℕ),
        (∀ j (hj : j < S.leaves.length), ws[pos + j]? = some (S.leaves[j]'hj)) →
        qv < pos → pos ≤ hi → hi < pos + S.leaves.length →
        2 ≤ S.leaves.length → ws[qv]'hqv < S.weight id) : False := by
  have hT_leaves : T.leaves = ws := hopt.1
  obtain ⟨ldP, ldQ, pre₂, qv, hqv, ps, L, R,
      hlo_qv, hqv_lt_s₂, hdv, hslice, hpre₂, hs₂_le, hhi_lt, hd_rel⟩ :=
    cutAtDepth_slice_leaf_branches_branch d T hlohi (hT_leaves ▸ hhi) hd_lo (by omega) hge
  set s₂ := (flatLeaves pre₂).length
  have hqv_ws : qv < ws.length := hT_leaves ▸ hqv
  refine shiftRight_contradiction hopt hslice ?_
  by_cases hinL : hi - s₂ < L.leaves.length
  · right
    rw [getElem_depths_branch_left L R hinL] at hd_rel
    cases L with
    | leaf _ =>
      simp only [depths_leaf, List.getElem_singleton] at hd_rel
      omega
    | branch P_L P_R =>
      refine ⟨P_L, P_R, rfl, ?_⟩
      simpa [CodeTree.weight_leaf, hT_leaves] using hsub_gt qv hqv_ws hlo_qv (by omega) hdv
        (.branch P_L P_R) s₂
        (fun j hj => by
          simpa only [s₂, hT_leaves, getElem_leaves_branch_left (.branch P_L P_R) R hj] using
            leaves_getElem_of_cutAtDepth hpre₂ (j := j)
              (show j < ((P_L.branch P_R).branch R).leaves.length by
                rw [CodeTree.leaves_branch, List.length_append]
                omega))
        hqv_lt_s₂ hs₂_le (by omega) (CodeTree.two_le_length_leaves_of_branch P_L P_R)
  · left
    have hidx_sub_R : hi - s₂ - L.leaves.length < R.leaves.length := by
      simp only [CodeTree.leaves_branch, List.length_append] at hhi_lt
      omega
    rw [getElem_depths_branch_right L R (by omega) hidx_sub_R] at hd_rel
    cases R with
    | leaf _ =>
      simp only [depths_leaf, List.getElem_singleton] at hd_rel
      omega
    | branch R₁ R₂ =>
      simpa [CodeTree.weight_leaf, hT_leaves] using hsub_gt qv hqv_ws hlo_qv (by omega) hdv
        (.branch R₁ R₂) (s₂ + L.leaves.length)
        (fun j hj => by
          simpa [hT_leaves, add_assoc, CodeTree.leaves_branch,
            List.getElem_append_right (Nat.le_add_right L.leaves.length j)] using
            leaves_getElem_of_cutAtDepth hpre₂ (j := L.leaves.length + j)
              (show L.leaves.length + j < (L.branch (R₁.branch R₂)).leaves.length by
                rw [CodeTree.leaves_branch, List.length_append]
                omega))
        (by omega) (by omega) (by omega) (CodeTree.two_le_length_leaves_of_branch R₁ R₂)

end OptimalityContradictions

private theorem getElem_add_next_le_sum {β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {L : List β} (hnn : ∀ a ∈ L, 0 ≤ a)
    {j : ℕ} (hj : j + 1 < L.length) :
    L[j]'(by omega) + L[j + 1]'hj ≤ L.sum := by
  have hsplit : L = L.take j ++ L[j]'(by omega) :: L[j + 1]'hj :: L.drop (j + 2) := by
    conv_lhs => rw [← List.take_append_drop j L]
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hj]
  conv_rhs => rw [hsplit]
  simp only [List.sum_append, List.sum_cons]
  exact (add_le_add le_rfl
    (le_add_of_nonneg_right (List.sum_nonneg fun a ha => hnn a (List.mem_of_mem_drop ha)))).trans
    (le_add_of_nonneg_left (List.sum_nonneg fun a ha => hnn a (List.mem_of_mem_take ha)))

/-- Any subtree `S` of size `≥ 2` aligned to `L` at `sS` covering index `idx` has weight at least
one of the two adjacent pairs `(L[idx], L[idx + 1])` or `(L[idx - 1], L[idx])`. -/
theorem adj_sum_le_weight_of_covers {β : Type*}
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β]
    {L : List β} (hnn : ∀ a ∈ L, 0 ≤ a) {S : CodeTree β} {sS idx : ℕ}
    (hget : ∀ j (hj : j < S.leaves.length), L[sS + j]? = some (S.leaves[j]'hj))
    (hsS_le : sS ≤ idx) (hidx_lt : idx < sS + S.leaves.length) (h2S : 2 ≤ S.leaves.length) :
    (∃ h1 : idx + 1 < L.length, L[idx]'(by omega) + L[idx + 1]'h1 ≤ S.weight id) ∨
    (sS < idx ∧ ∃ h0 : idx < L.length, L[idx - 1]'(by omega) + L[idx]'h0 ≤ S.weight id) := by
  have hS_nn : ∀ a ∈ S.leaves, 0 ≤ a := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨hL, heq⟩ := List.getElem?_eq_some_iff.mp (hget j hj)
    exact heq ▸ hnn _ (List.getElem_mem hL)
  have hpair (j : ℕ) (hj : j + 1 < S.leaves.length) :
      ∃ h1 : sS + j + 1 < L.length, L[sS + j]'(by omega) + L[sS + j + 1]'h1 ≤ S.weight id := by
    obtain ⟨_, e0⟩ := List.getElem?_eq_some_iff.mp (hget j (by omega))
    obtain ⟨h1, e1⟩ := List.getElem?_eq_some_iff.mp (hget (j + 1) hj)
    rw [CodeTree.weight_eq_sum_leaves, List.map_id]
    exact ⟨by omega,
      by simpa only [← e0, ← e1, Nat.add_assoc] using getElem_add_next_le_sum hS_nn hj⟩
  by_cases hnext : idx + 1 < sS + S.leaves.length
  · obtain ⟨h1, hsum⟩ := hpair (idx - sS) (by omega)
    exact .inl ⟨by omega, by simpa only [show sS + (idx - sS) = idx by omega] using hsum⟩
  · obtain ⟨h1, hsum⟩ := hpair (idx - 1 - sS) (by omega)
    exact .inr ⟨by omega, by omega, by
      simpa only [show sS + (idx - 1 - sS) = idx - 1 by omega,
        show idx - 1 + 1 = idx by omega] using hsum⟩

end Cslib.Algorithms.Lean.Huffman.GarsiaWachs
