/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Zaslavsky
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.SortSearch
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.Linarith

/-!
# Unified Block-Difference and Staircase Search Engine

This module implements the shared Grønlund–Pettie block-difference sorting and staircase search
engine (`gpThreeWaySearch`) used by 4-linear 3SUM, Convolution-3SUM, and odd `k`-SUM decision
trees ([GronlundPettie2018]).

## Main definitions

* `Cslib.Query.ThreeSum.DiffEntry`: tagged intra-block difference descriptor `(isV, block, lo, hi)`.
* `Cslib.Query.ThreeSum.BlockPair`: index pair `(leftIdx, rightIdx)` in a block sumset `U_p + V_q`.
* `Cslib.Query.ThreeSum.diffEntries`, `Cslib.Query.ThreeSum.diffForms`,
  `Cslib.Query.ThreeSum.decodeDiffEntries`: enumeration and linear-form encoding of the
  `g * s * (s - 1)` intra-block differences for `U` and `V`.
* `Cslib.Query.ThreeSum.blockPairList`, `Cslib.Query.ThreeSum.blockSumCmp`: exact index pairs in
  block `(p, q)` and the zero-query comparator derived from Fredman-sorted difference entries.
* `Cslib.Query.ThreeSum.gpThreeWaySearch`: unified `(4 * r)`-linear block-difference staircase
  search over sorted arrays `U, V : Fin N → LinearQuery n_vars r` and targets `W`.

## Main results

* `Cslib.Query.ThreeSum.blockSumCmp_respects_of_dom`: whenever coordinatewise dominance respects
  sums (as on monotone blocks or fixed anti-diagonals), `blockSumCmp` agrees with true sums on all
  strict inequalities.
* `Cslib.Query.ThreeSum.fredmanSort_diffForms_spec`: correctness and Fredman–Zaslavsky query bound
  for sorting `diffForms`.
* `Cslib.Query.ThreeSum.gpThreeWaySearch_spec`: correctness and query bound for `gpThreeWaySearch`
  in both non-strict and strict-distinct (`strictMode = true`) modes.

## Implementation notes

Each `g × g` block sumset `blockPairList N s p q` is sorted offline via `pureMergeSort` using
`blockSumCmp` (zero oracle queries) and verified monotone by the Tie-Cycle Monotonicity Lemma
(`pairwise_pureMergeSort_of_strict`). The `StaircaseGrid` predicate packages the monotone/strict
and per-block sorting invariants shared across the staircase induction steps.

## References

* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018].
-/

public section

namespace Cslib.Query.ThreeSum

section DiffEntries

/-- A tagged intra-block difference descriptor `(isV, block, lo, hi)` representing either
`U[block * s + hi] - U[block * s + lo]` (`isV = false`) or
`V[block * s + hi] - V[block * s + lo]` (`isV = true`) for `lo < hi`. -/
structure DiffEntry (g s : ℕ) where
  /-- `false` for a `U`-block difference, `true` for a `V`-block difference. -/
  isV : Bool
  /-- Block index in `Fin g`. -/
  block : Fin g
  /-- Lower offset inside the block. -/
  lo : Fin s
  /-- Upper offset inside the block. -/
  hi : Fin s
  deriving DecidableEq

/-- An index pair `(leftIdx, rightIdx)` in a block sumset `U_p + V_q`. -/
structure BlockPair (N : ℕ) where
  /-- Index into `U : Fin N → ...`. -/
  leftIdx : Fin N
  /-- Index into `V : Fin N → ...`. -/
  rightIdx : Fin N
  deriving DecidableEq

/-- All strictly increasing offset pairs `(lo, hi)` in `Fin s` with `lo < hi`. -/
private def blockOffsetPairs (s : ℕ) : List (Fin s × Fin s) :=
  (List.finRange s).flatMap fun u₁ =>
    ((List.finRange s).filter fun u₂ => decide (u₁ < u₂)).map fun u₂ => (u₁, u₂)

private lemma mem_blockOffsetPairs {s : ℕ} {p : Fin s × Fin s} :
    p ∈ blockOffsetPairs s ↔ p.fst < p.snd := by
  simp [blockOffsetPairs, Prod.ext_iff]

private lemma length_blockOffsetPairs (s : ℕ) :
    2 * (blockOffsetPairs s).length = s * (s - 1) := by
  have hnodup : (blockOffsetPairs s).Nodup := by
    unfold blockOffsetPairs
    refine List.nodup_flatMap.mpr ⟨fun _ _ =>
      ((List.nodup_finRange s).filter _).map fun _ _ h => (Prod.mk.inj h).2,
      (List.nodup_finRange s).imp fun hab => List.disjoint_left.mpr fun _ ha hb => ?_⟩
    simp only [List.mem_map] at ha hb
    grind
  rw [← List.toFinset_card_of_nodup hnodup,
    show (blockOffsetPairs s).toFinset = Finset.univ.filter fun p : Fin s × Fin s => p.1 < p.2 by
      ext p
      simp [mem_blockOffsetPairs],
    Fin.card_lt_pairs_eq_choose_two, Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self s).two_dvd]

/-- Complete list of `g * s * (s - 1)` intra-block difference entries for `U` and `V`. -/
def diffEntries (g s : ℕ) : List (DiffEntry g s) :=
  let uList := (List.finRange g).flatMap fun p =>
    (blockOffsetPairs s).map fun pr => DiffEntry.mk false p pr.fst pr.snd
  let vList := (List.finRange g).flatMap fun q =>
    (blockOffsetPairs s).map fun pr => DiffEntry.mk true q pr.fst pr.snd
  uList ++ vList

/-- `diffEntries g s` has exact length `g * (s * (s - 1))`. -/
private theorem length_diffEntries (g s : ℕ) :
    (diffEntries g s).length = g * (s * (s - 1)) := by
  simp only [diffEntries, List.length_append, List.length_flatMap, List.length_map,
    List.map_const', List.sum_replicate, List.length_finRange, smul_eq_mul]
  nlinarith [length_blockOffsetPairs s]

private lemma mem_diffEntries {g s : ℕ} (isV : Bool) (b : Fin g) {lo hi : Fin s} (hlt : lo < hi) :
    DiffEntry.mk isV b lo hi ∈ diffEntries g s := by
  cases isV <;> simp [diffEntries, mem_blockOffsetPairs, hlt]

/-- The `(r + r)`-linear form associated to a `DiffEntry` on arrays `U, V : Fin N → LinearQuery`. -/
private def diffEntryForm {n_vars r N g s : ℕ} (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (e : DiffEntry g s) :
    LinearQuery n_vars (r + r) :=
  let iHi : Fin N := ⟨min (e.block.val * s + e.hi.val) (N - 1), by omega⟩
  let iLo : Fin N := ⟨min (e.block.val * s + e.lo.val) (N - 1), by omega⟩
  if e.isV then (V iHi).sub (V iLo) else (U iHi).sub (U iLo)

/-- Indexed family of difference forms on `Fin (diffEntries g s).length`. -/
def diffForms {n_vars r N : ℕ} (g s : ℕ) (hN : 0 < N) (U V : Fin N → LinearQuery n_vars r) :
    Fin (diffEntries g s).length → LinearQuery n_vars (r + r) :=
  fun idx => diffEntryForm hN U V (diffEntries g s)[idx.val]

/-- Decode a list of indices into `diffEntries g s` back into the corresponding `DiffEntry` list. -/
@[expose] def decodeDiffEntries (g s : ℕ) (sortedD : List (Fin (diffEntries g s).length)) :
    List (DiffEntry g s) :=
  sortedD.map fun idx => (diffEntries g s)[idx.val]

/-- Zero-query comparator on block `(p, q)` sum pairs `BlockPair N`, derived from the
sorted list `sortedEntries` of difference entries produced by `fredmanSort`. -/
def blockSumCmp {N g s : ℕ} (sortedEntries : List (DiffEntry g s))
    (p q : Fin g) (a b : BlockPair N) : Bool :=
  let u₁ := a.leftIdx.val - p.val * s
  let u₂ := b.leftIdx.val - p.val * s
  let v₁ := a.rightIdx.val - q.val * s
  let v₂ := b.rightIdx.val - q.val * s
  if u₁ ≤ u₂ ∧ v₁ ≤ v₂ then true
  else if u₂ ≤ u₁ ∧ v₂ ≤ v₁ then false
  else if h1 : u₁ < u₂ ∧ v₂ < v₁ ∧ u₂ < s ∧ v₁ < s then
    let eU := DiffEntry.mk false p ⟨u₁, by omega⟩ ⟨u₂, by omega⟩
    let eV := DiffEntry.mk true q ⟨v₂, by omega⟩ ⟨v₁, by omega⟩
    decide (sortedEntries.idxOf eV ≤ sortedEntries.idxOf eU)
  else if h2 : u₂ < u₁ ∧ v₁ < v₂ ∧ u₁ < s ∧ v₂ < s then
    let eU := DiffEntry.mk false p ⟨u₂, by omega⟩ ⟨u₁, by omega⟩
    let eV := DiffEntry.mk true q ⟨v₁, by omega⟩ ⟨v₂, by omega⟩
    decide (sortedEntries.idxOf eU ≤ sortedEntries.idxOf eV)
  else false

private lemma sortedEntries_idxOf_le_imp {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] (hN : 0 < N) (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hN U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    {e₁ e₂ : DiffEntry g s} (he₁ : e₁ ∈ diffEntries g s) (he₂ : e₂ ∈ diffEntries g s)
    (hle : (decodeDiffEntries g s sortedD).idxOf e₁ ≤ (decodeDiffEntries g s sortedD).idxOf e₂) :
    (diffEntryForm hN U V e₁).eval x ≤ (diffEntryForm hN U V e₂).eval x := by
  set se := decodeDiffEntries g s sortedD
  have hidx (e : DiffEntry g s) (he : e ∈ diffEntries g s) : se.idxOf e < sortedD.length := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
    have hm : (diffEntries g s)[i] ∈ se :=
      List.mem_map.mpr ⟨⟨i, hi⟩, hperm.symm.subset (List.mem_finRange _), rfl⟩
    simpa only [se, decodeDiffEntries, List.length_map] using List.idxOf_lt_length_iff.mpr hm
  have hget (e : DiffEntry g s) (he : e ∈ diffEntries g s) :
      (diffEntries g s)[(sortedD[se.idxOf e]'(hidx e he)).val] = e := by
    have hi : se.idxOf e < se.length := by
      simpa only [se, decodeDiffEntries, List.length_map] using hidx e he
    simpa only [se, decodeDiffEntries, List.getElem_map] using List.getElem_idxOf hi
  rcases eq_or_lt_of_le hle with heq | hlt
  · have : e₁ = e₂ := by
      rw [← hget e₁ he₁, ← hget e₂ he₂]
      simp only [heq]
    rw [this]
  · have hlex := List.pairwise_iff_getElem.mp hpw _ _ (hidx e₁ he₁) (hidx e₂ he₂) hlt
    dsimp only [diffForms, lexLt] at hlex
    rw [hget e₁ he₁, hget e₂ he₂] at hlex
    exact hlex.elim le_of_lt (le_of_eq ·.1)

/-- All exact (unclamped) index pairs in block `(p, q)` of `Fin N × Fin N`. -/
def blockPairList (N s : ℕ) {g : ℕ} (p q : Fin g) : List (BlockPair N) :=
  let row := (List.finRange N).filter fun i =>
    decide (p.val * s ≤ i.val ∧ i.val < (p.val + 1) * s)
  let col := (List.finRange N).filter fun j =>
    decide (q.val * s ≤ j.val ∧ j.val < (q.val + 1) * s)
  row.flatMap fun i => col.map fun j => BlockPair.mk i j

/-- Membership characterization for `blockPairList`. -/
theorem mem_blockPairList {N g s : ℕ} {p q : Fin g} {pr : BlockPair N} :
    pr ∈ blockPairList N s p q ↔
      (p.val * s ≤ pr.leftIdx.val ∧ pr.leftIdx.val < (p.val + 1) * s) ∧
      (q.val * s ≤ pr.rightIdx.val ∧ pr.rightIdx.val < (q.val + 1) * s) := by
  cases pr
  simp [blockPairList]

/-- `blockPairList N s p q` has no duplicate entries. -/
theorem nodup_blockPairList {N g s : ℕ} (p q : Fin g) :
    (blockPairList N s p q).Nodup := by
  unfold blockPairList
  refine List.nodup_flatMap.mpr ⟨fun _ _ =>
    ((List.nodup_finRange N).filter _).map fun _ _ h => (BlockPair.mk.inj h).2,
    ((List.nodup_finRange N).filter _).imp fun hab => List.disjoint_left.mpr fun _ ha hb => ?_⟩
  simp only [List.mem_map] at ha hb
  grind

private lemma length_blockPairList_le {N g s : ℕ} (p q : Fin g) :
    (blockPairList N s p q).length ≤ s * s := by
  have hfilter_le (k : ℕ) : ((List.finRange N).filter fun i : Fin N =>
      decide (k * s ≤ i.val ∧ i.val < (k + 1) * s)).length ≤ s := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_finRange N).filter _),
      ← Finset.card_image_of_injective _ Fin.val_injective]
    refine (Finset.card_le_card (t := Finset.Ico (k * s) ((k + 1) * s)) fun x hx => ?_).trans
      (by simp [Nat.add_mul])
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_filter, List.mem_finRange,
      decide_eq_true_eq, true_and, Finset.mem_Ico] at hx ⊢
    grind
  simp only [blockPairList, List.length_flatMap, List.length_map, List.map_const',
    List.sum_replicate, smul_eq_mul]
  exact Nat.mul_le_mul (hfilter_le p.val) (hfilter_le q.val)

private theorem blockSumCmp_diff_step {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hN U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    {e₁ e₂ : DiffEntry g s} (he₁ : e₁ ∈ diffEntries g s) (he₂ : e₂ ∈ diffEntries g s)
    {uL uR vL vR : G}
    (hev₁ : (diffEntryForm hN U V e₁).eval x = vL - vR)
    (hev₂ : (diffEntryForm hN U V e₂).eval x = uR - uL) :
    (decide ((decodeDiffEntries g s sortedD).idxOf e₁ ≤
        (decodeDiffEntries g s sortedD).idxOf e₂) = true → uL + vL ≤ uR + vR) ∧
    (decide ((decodeDiffEntries g s sortedD).idxOf e₁ ≤
        (decodeDiffEntries g s sortedD).idxOf e₂) = false → uR + vR ≤ uL + vL) := by
  refine ⟨fun ht => ?_, fun hf => ?_⟩
  · have hle := sortedEntries_idxOf_le_imp hN U V x sortedD hpw hperm he₁ he₂
      (decide_eq_true_eq.mp ht)
    rw [hev₁, hev₂, sub_le_sub_iff, add_comm] at hle
    exact hle
  · have hle := sortedEntries_idxOf_le_imp hN U V x sortedD hpw hperm he₂ he₁
      (Nat.le_of_not_le (decide_eq_false_iff_not.mp hf))
    rw [hev₂, hev₁, sub_le_sub_iff, add_comm vL] at hle
    exact hle

/-- Soundness of `blockSumCmp` relative to true sums `(U a.leftIdx).eval x + (V a.rightIdx).eval x`
whenever coordinatewise dominance between `a` and `b` implies sum inequality. -/
theorem blockSumCmp_respects_of_dom {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] [IsOrderedAddMonoid G] (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (sortedD : List (Fin (diffEntries g s).length))
    (hpw : sortedD.Pairwise (lexLt (diffForms g s hN U V) x))
    (hperm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (p q : Fin g) {a b : BlockPair N}
    (ha : a ∈ blockPairList N s p q) (hb : b ∈ blockPairList N s p q)
    (hdom_ab : a.leftIdx.val ≤ b.leftIdx.val → a.rightIdx.val ≤ b.rightIdx.val →
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x)
    (hdom_ba : b.leftIdx.val ≤ a.leftIdx.val → b.rightIdx.val ≤ a.rightIdx.val →
      (U b.leftIdx).eval x + (V b.rightIdx).eval x ≤
        (U a.leftIdx).eval x + (V a.rightIdx).eval x) :
    (blockSumCmp (decodeDiffEntries g s sortedD) p q a b = true →
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x) ∧
    (blockSumCmp (decodeDiffEntries g s sortedD) p q a b = false →
      (U b.leftIdx).eval x + (V b.rightIdx).eval x ≤
        (U a.leftIdx).eval x + (V a.rightIdx).eval x) := by
  simp only [mem_blockPairList, Nat.add_mul, one_mul] at ha hb
  have hmk {i : Fin N} {k : ℕ} (h1 : k * s ≤ i.val) :
      (⟨min (k * s + (i.val - k * s)) (N - 1), by omega⟩ : Fin N) = i :=
    Fin.ext (by dsimp only; omega)
  let hstep {e₁ e₂} :=
    blockSumCmp_diff_step hN U V x sortedD hpw hperm (e₁ := e₁) (e₂ := e₂)
  unfold blockSumCmp
  dsimp only
  split_ifs with h1 h2 h3 h4
  · exact ⟨fun _ => hdom_ab (by omega) (by omega), False.elim⟩
  · exact ⟨False.elim, fun _ => hdom_ba (by omega) (by omega)⟩
  · exact hstep (mem_diffEntries true q (show (⟨_, _⟩ : Fin s) < ⟨_, h3.2.2.2⟩ from h3.2.1))
      (mem_diffEntries false p (show (⟨_, _⟩ : Fin s) < ⟨_, h3.2.2.1⟩ from h3.1))
      (by simp [diffEntryForm, hmk ha.2.1, hmk hb.2.1])
      (by simp [diffEntryForm, hmk hb.1.1, hmk ha.1.1])
  · rw [add_comm ((U a.leftIdx).eval x), add_comm ((U b.leftIdx).eval x)]
    exact hstep (mem_diffEntries false p (show (⟨_, _⟩ : Fin s) < ⟨_, h4.2.2.1⟩ from h4.1))
      (mem_diffEntries true q (show (⟨_, _⟩ : Fin s) < ⟨_, h4.2.2.2⟩ from h4.2.1))
      (by simp [diffEntryForm, hmk ha.1.1, hmk hb.1.1])
      (by simp [diffEntryForm, hmk hb.2.1, hmk ha.2.1])
  · omega

/-- Correctness and Fredman–Zaslavsky query bound for sorting `diffForms g s hN U V`. -/
theorem fredmanSort_diffForms_spec {n_vars r N : ℕ} (g s : ℕ) (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (S_UV : Finset (Fin n_vars))
    (hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0)
    (hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0) (x : Fin n_vars → ℝ) :
    ((fredmanSort (diffForms g s hN U V)
        (realizableLexPerms ℝ (diffForms g s hN U V))).eval (honestLinearOracle x)).Pairwise
        (lexLt (diffForms g s hN U V) x) ∧
    ((fredmanSort (diffForms g s hN U V)
        (realizableLexPerms ℝ (diffForms g s hN U V))).eval (honestLinearOracle x)).Perm
        (List.finRange (diffEntries g s).length) ∧
    (fredmanSort (diffForms g s hN U V)
        (realizableLexPerms ℝ (diffForms g s hN U V))).countQueries (honestLinearOracle x) ≤
      2 * S_UV.card * Nat.clog 2 (g * (s * (s - 1)) + 1) + 2 * (g * (s * (s - 1)) - 1) := by
  set fD := diffForms g s hN U V
  obtain ⟨hD_pw, hD_perm⟩ := eval_fredmanSort fD (realizableLexPerms ℝ fD) x
    (lexRankPerm_mem_realizableLexPerms ℝ fD x)
  have hD_q := countQueries_fredmanSort_realizable_le ℝ fD S_UV (fun _ j hj => by
    unfold fD diffForms diffEntryForm
    split_ifs <;> simp [LinearQuery.sub, hU_supp _ j hj, hV_supp _ j hj]) x
  exact ⟨hD_pw, hD_perm, by simpa only [length_diffEntries] using hD_q⟩

end DiffEntries

section StaircaseSearch

/-- Sum form `(U pr.leftIdx).add (V pr.rightIdx)` for a `BlockPair N`. -/
private def blockPairKey {n_vars r N : ℕ} (U V : Fin N → LinearQuery n_vars r) (pr : BlockPair N) :
    LinearQuery n_vars (r + r) :=
  (U pr.leftIdx).add (V pr.rightIdx)

/-- Search a single pre-sorted block `blk` for target `w`, using filtered search in `strictMode`
and plain ternary search otherwise. -/
private def searchBlock {n_vars r N : ℕ} (hs_sum : (r + r) + 1 ≤ r + r + (r + r))
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1)
    (strictMode : Bool) (good : BlockPair N → Bool) (blk : List (BlockPair N)) :
    FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool :=
  if strictMode then
    searchSortedFiltered hs_sum (blockPairKey U V) w good blk
  else
    ternarySearchSorted hs_sum (blockPairKey U V) w blk

/-- Clamped maximum index of block `p` inside `Fin N`. -/
private def blockUpperIdx {N : ℕ} (hN : 0 < N) (p s : ℕ) : Fin N :=
  ⟨min ((p + 1) * s - 1) (N - 1), by omega⟩

/-- Clamped minimum index of block `q` inside `Fin N`. -/
private def blockLowerIdx {N : ℕ} (hN : 0 < N) (q s : ℕ) : Fin N :=
  ⟨min (q * s) (N - 1), by omega⟩

/-- Staircase block walk for a single target `w : LinearQuery n_vars 1` across the `g × g`
block grid, using pre-sorted block sumsets `sortedBlock p q`. -/
private def staircaseWalk {n_vars r N g : ℕ} (s : ℕ) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (strictMode : Bool) (good : BlockPair N → Bool)
    (p q : ℕ) (hp : p < g) (hq : q < g) :
    FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool :=
  have hs_sum : (r + r) + 1 ≤ r + r + (r + r) := by omega
  searchBlock hs_sum U V w strictMode good (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩) >>= fun found =>
    if found then
      pure true
    else
      let aMax := blockUpperIdx hN p s
      let bMin := blockLowerIdx hN q s
      LinearSignQuery.askM ((((U aMax).add (V bMin)).add w).weaken hs_sum) >>= fun corner =>
        match corner with
        | .lt =>
          if hp' : p + 1 < g then
            staircaseWalk s hr hN hg U V w sortedBlock strictMode good (p + 1) q hp' hq
          else
            pure false
        | .gt =>
          if hq' : 0 < q then
            staircaseWalk s hr hN hg U V w sortedBlock strictMode good p (q - 1) hp (by omega)
          else
            pure false
        | .eq =>
          if strictMode then
            if hpq : p + 1 < g ∧ 0 < q then
              staircaseWalk s hr hN hg U V w sortedBlock strictMode good (p + 1) (q - 1) hpq.1
                (by omega)
            else
              pure false
          else
            pure true
termination_by (g - 1 - p) + q
decreasing_by all_goals omega

/-- Invariants of a pre-sorted `g × g` block grid for `staircaseWalk` and `gpSearchLoop`. -/
private structure StaircaseGrid {n_vars r N g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    (s : ℕ) (U V : Fin N → LinearQuery n_vars r) (x : Fin n_vars → G)
    (sortedBlock : Fin g → Fin g → List (BlockPair N)) (strictMode : Bool) : Prop where
  /-- `U` is monotonically non-decreasing on `x`. -/
  u_mono : ∀ i j : Fin N, i ≤ j → (U i).eval x ≤ (U j).eval x
  /-- `V` is monotonically non-decreasing on `x`. -/
  v_mono : ∀ i j : Fin N, i ≤ j → (V i).eval x ≤ (V j).eval x
  /-- Each pre-sorted block is a permutation of `blockPairList N s p q`. -/
  perm_blk : ∀ p q : Fin g, (sortedBlock p q).Perm (blockPairList N s p q)
  /-- Each pre-sorted block is sorted non-decreasingly by `U + V`. -/
  sort_blk : ∀ p q : Fin g, (sortedBlock p q).Pairwise fun a b =>
    (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
      (U b.leftIdx).eval x + (V b.rightIdx).eval x
  /-- In strict mode, both `U` and `V` are strictly increasing on `x`. -/
  strict_mono : strictMode = true →
    (∀ i j : Fin N, i < j → (U i).eval x < (U j).eval x) ∧
    (∀ i j : Fin N, i < j → (V i).eval x < (V j).eval x)

private lemma staircaseBlock_spec {n_vars r N g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : ℕ) (hs_sum : (r + r) + 1 ≤ r + r + (r + r))
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1) (x : Fin n_vars → G)
    (blk : List (BlockPair N)) (pF qF : Fin g)
    (hperm : blk.Perm (blockPairList N s pF qF))
    (hsort : blk.Pairwise fun a b =>
      (U a.leftIdx).eval x + (V a.rightIdx).eval x ≤
        (U b.leftIdx).eval x + (V b.rightIdx).eval x)
    (strictMode : Bool) (good : BlockPair N → Bool)
    (hgood_all : strictMode = false → ∀ pr, good pr = true) :
    ((searchBlock hs_sum U V w strictMode good blk).eval (honestLinearOracle x) = true ↔
      ∃ pr ∈ blockPairList N s pF qF,
        good pr = true ∧ (U pr.leftIdx).eval x + (V pr.rightIdx).eval x + w.eval x = 0) ∧
    (searchBlock hs_sum U V w strictMode good blk).countQueries (honestLinearOracle x) ≤
      Nat.log 2 (s * s) + (if strictMode then 2 else 1) := by
  have hsort_key : blk.Pairwise fun a b =>
      (blockPairKey U V a).eval x ≤ (blockPairKey U V b).eval x := by
    simpa only [blockPairKey, LinearQuery.eval_add] using hsort
  have hlog_le : Nat.log 2 blk.length ≤ Nat.log 2 (s * s) :=
    Nat.log_mono_right (hperm.length_eq ▸ length_blockPairList_le pF qF)
  cases strictMode
  · simp only [searchBlock, Bool.false_eq_true, ↓reduceIte,
      eval_ternarySearchSorted hs_sum _ _ _ _ hsort_key, blockPairKey, LinearQuery.eval_add]
    have h1 := countQueries_ternarySearchSorted_le hs_sum (blockPairKey U V) w blk x
    exact ⟨⟨fun ⟨pr, hpr, h⟩ => ⟨pr, hperm.subset hpr, hgood_all rfl pr, h⟩,
      fun ⟨pr, hpr, _, h⟩ => ⟨pr, hperm.symm.subset hpr, h⟩⟩, by split_ifs at h1 <;> omega⟩
  · simp only [searchBlock, ↓reduceIte,
      eval_searchSortedFiltered hs_sum _ _ _ _ _ hsort_key, blockPairKey, LinearQuery.eval_add]
    have h1 := countQueries_searchSortedFiltered_le hs_sum (blockPairKey U V) w good blk x
    exact ⟨⟨fun ⟨pr, hpr, h⟩ => ⟨pr, hperm.subset hpr, h⟩,
      fun ⟨pr, hpr, h⟩ => ⟨pr, hperm.symm.subset hpr, h⟩⟩, by split_ifs at h1 <;> omega⟩

private lemma staircase_row_col_elim {n_vars r N g s : ℕ} {G : Type*} [AddCommGroup G]
    [LinearOrder G] (hs : 1 ≤ s) (hN : 0 < N) (hgs_lt : (g - 1) * s < N)
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1) (x : Fin n_vars → G)
    (good : BlockPair N → Bool) {p q : ℕ} (hq : q < g)
    (hinv : ∀ i j : Fin N, (i.val < p * s ∨ (q + 1) * s ≤ j.val) →
      good (BlockPair.mk i j) = true → (U i).eval x + (V j).eval x + w.eval x ≠ 0)
    (hno_blk : ∀ i j : Fin N, p * s ≤ i.val → i.val < (p + 1) * s →
      q * s ≤ j.val → j.val < (q + 1) * s → good (BlockPair.mk i j) = true →
      (U i).eval x + (V j).eval x + w.eval x ≠ 0) :
    ((∀ i j : Fin N, i ≤ blockUpperIdx hN p s → j < blockLowerIdx hN q s →
        (U i).eval x + (V j).eval x + w.eval x < 0) →
      ∀ i j : Fin N, i.val < (p + 1) * s → good (BlockPair.mk i j) = true →
        (U i).eval x + (V j).eval x + w.eval x ≠ 0) ∧
    ((∀ i j : Fin N, blockUpperIdx hN p s < i → blockLowerIdx hN q s ≤ j →
        0 < (U i).eval x + (V j).eval x + w.eval x) →
      ∀ i j : Fin N, q * s ≤ j.val → good (BlockPair.mk i j) = true →
        (U i).eval x + (V j).eval x + w.eval x ≠ 0) := by
  have hqs_le : q * s ≤ N - 1 := by
    have := Nat.mul_le_mul_right s (by omega : q ≤ g - 1)
    omega
  have hpos_ps : 0 < (p + 1) * s := Nat.mul_pos (Nat.succ_pos p) hs
  refine ⟨fun hlt i j hi hgd => ?_, fun hgt i j hj hgd => ?_⟩
  · by_cases h : i.val < p * s ∨ (q + 1) * s ≤ j.val
    · exact hinv i j h hgd
    · by_cases hjlo : q * s ≤ j.val
      · exact hno_blk i j (by omega) hi hjlo (by omega) hgd
      · exact ne_of_lt (hlt i j (by simp [blockUpperIdx, Fin.le_def]; omega)
          (by simp [blockLowerIdx, Fin.lt_def]; omega))
  · by_cases h : i.val < p * s ∨ (q + 1) * s ≤ j.val
    · exact hinv i j h hgd
    · by_cases hilo : i.val < (p + 1) * s
      · exact hno_blk i j (by omega) hilo hj (by omega) hgd
      · exact ne_of_gt (hgt i j (by simp [blockUpperIdx, Fin.lt_def]; omega)
          (by simp [blockLowerIdx, Fin.le_def]; omega))

private lemma staircaseWalk_spec {n_vars r N g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (hNg : N ≤ g * s) (hgs_lt : (g - 1) * s < N)
    (U V : Fin N → LinearQuery n_vars r) (w : LinearQuery n_vars 1) (x : Fin n_vars → G)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (strictMode : Bool) (good : BlockPair N → Bool)
    (hgrid : StaircaseGrid s U V x sortedBlock strictMode)
    (hgood_all : strictMode = false → ∀ pr, good pr = true) :
    ∀ (p q : ℕ) (hp : p < g) (hq : q < g),
      (∀ i j : Fin N, (i.val < p * s ∨ (q + 1) * s ≤ j.val) →
        good (BlockPair.mk i j) = true → (U i).eval x + (V j).eval x + w.eval x ≠ 0) →
      ((staircaseWalk s hr hN hg U V w sortedBlock strictMode good p q hp hq).eval
          (honestLinearOracle x) = true ↔
        ∃ i j : Fin N, good (BlockPair.mk i j) = true ∧
          (U i).eval x + (V j).eval x + w.eval x = 0) ∧
      (staircaseWalk s hr hN hg U V w sortedBlock strictMode good p q hp hq).countQueries
          (honestLinearOracle x) ≤
        ((g - 1 - p) + q + 1) *
          (Nat.log 2 (s * s) + (if strictMode then 3 else 2)) := by
  have hs_sum : (r + r) + 1 ≤ r + r + (r + r) := by omega
  intro p q hp hq hinv
  induction hd : (g - 1 - p) + q using Nat.strong_induction_on generalizing p q with
  | _ d ih =>
    rw [staircaseWalk, FreeM.eval_bind, FreeM.countQueries_bind]
    set blkProg := searchBlock hs_sum U V w strictMode good (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩)
    obtain ⟨hblk_ev, hblk_q⟩ := staircaseBlock_spec s hs_sum U V w x (sortedBlock ⟨p, hp⟩ ⟨q, hq⟩)
      ⟨p, hp⟩ ⟨q, hq⟩ (hgrid.perm_blk _ _) (hgrid.sort_blk _ _) strictMode good hgood_all
    set stepQ := Nat.log 2 (s * s) + (if strictMode then 3 else 2)
    have hblk_step : blkProg.countQueries (honestLinearOracle x) + 1 ≤ stepQ := by grind
    have hstep (d' : ℕ) (hd' : d' < d) {qR : ℕ} (hqR : qR ≤ (d' + 1) * stepQ) :
        blkProg.countQueries (honestLinearOracle x) + (1 + qR) ≤ (d + 1) * stepQ := by nlinarith
    by_cases hfound : blkProg.eval (honestLinearOracle x) = true
    · simp only [hfound, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      obtain ⟨pr, _, hgd, hsum⟩ := hblk_ev.mp hfound
      exact ⟨⟨pr.leftIdx, pr.rightIdx, hgd, hsum⟩, by nlinarith⟩
    · rw [ite_eq_right hfound]
      simp only [FreeM.eval_bind, FreeM.countQueries_bind, eval_askM, countQueries_askM,
        LinearQuery.eval_weaken, LinearQuery.eval_add]
      obtain ⟨hrow_bad_of, hcol_bad_of⟩ := staircase_row_col_elim hs hN hgs_lt U V w x good hq
        hinv fun i j hi1 hi2 hj1 hj2 hgd hsum =>
          hfound (hblk_ev.mpr ⟨⟨i, j⟩, mem_blockPairList.mpr ⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hgd, hsum⟩)
      set aMax := blockUpperIdx hN p s
      set bMin := blockLowerIdx hN q s
      have hfalse (hno : ∀ i j : Fin N, good ⟨i, j⟩ = true →
          (U i).eval x + (V j).eval x + w.eval x ≠ 0) :
          ((pure false : FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool).eval
              (honestLinearOracle x) = true ↔
            ∃ i j : Fin N, good ⟨i, j⟩ = true ∧ (U i).eval x + (V j).eval x + w.eval x = 0) ∧
          blkProg.countQueries (honestLinearOracle x) +
            (1 + (pure false : FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool).countQueries
              (honestLinearOracle x)) ≤ (d + 1) * stepQ := by
        simp only [FreeM.eval_pure, FreeM.countQueries_pure, add_zero, Bool.false_eq_true,
          false_iff, not_exists]
        exact ⟨fun i j ⟨h1, h2⟩ => hno i j h1 h2, by nlinarith⟩
      rcases lt_trichotomy ((U aMax).eval x + (V bMin).eval x + w.eval x) 0 with hc | hc | hc
      · simp only [compare_lt_iff_lt.mpr hc]
        have hrow_bad := hrow_bad_of fun i j hi hj => lt_of_le_of_lt
          (add_le_add_left (add_le_add (hgrid.u_mono i aMax hi) (hgrid.v_mono j bMin hj.le)) _) hc
        split_ifs with hp'
        · exact (ih _ (by omega) (p + 1) q hp' hq (fun i j hij hgd =>
            hij.elim (fun hi => hrow_bad i j hi hgd) (fun hj => hinv i j (Or.inr hj) hgd))
            rfl).imp_right (hstep _ (by omega))
        · exact hfalse fun i j => hrow_bad i j (by grind [i.isLt])
      · simp only [compare_eq_iff_eq.mpr hc]
        cases strictMode
        · simp only [Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure,
            add_zero, true_iff]
          exact ⟨⟨aMax, bMin, hgood_all rfl _, hc⟩, by nlinarith⟩
        · obtain ⟨hU_st, hV_st⟩ := hgrid.strict_mono rfl
          have hrow_bad := hrow_bad_of fun i j hi hj => hc ▸
            add_lt_add_left (add_lt_add_of_le_of_lt (hgrid.u_mono i aMax hi) (hV_st j bMin hj)) _
          have hcol_bad := hcol_bad_of fun i j hi hj => hc ▸
            add_lt_add_left (add_lt_add_of_lt_of_le (hU_st aMax i hi) (hgrid.v_mono bMin j hj)) _
          simp only [↓reduceIte]
          split_ifs with hpq
          · exact (ih _ (by omega) (p + 1) (q - 1) hpq.1 (by omega) (fun i j hij hgd =>
              hij.elim (fun hi => hrow_bad i j hi hgd)
                (fun hj => hcol_bad i j (Nat.sub_add_cancel hpq.2 ▸ hj) hgd))
              rfl).imp_right (hstep _ (by omega))
          · exact hfalse fun i j => if hp' : p + 1 < g then hcol_bad i j (by grind)
              else hrow_bad i j (by grind [i.isLt])
      · simp only [compare_gt_iff_gt.mpr hc]
        have hcol_bad := hcol_bad_of fun i j hi hj => lt_of_lt_of_le hc
          (add_le_add_left (add_le_add (hgrid.u_mono aMax i hi.le) (hgrid.v_mono bMin j hj)) _)
        split_ifs with hq'
        · exact (ih _ (by omega) p (q - 1) hp (by omega) (fun i j hij hgd =>
            hij.elim (fun hi => hinv i j (Or.inl hi) hgd)
              (fun hj => hcol_bad i j (Nat.sub_add_cancel hq' ▸ hj) hgd))
            rfl).imp_right (hstep _ (by omega))
        · exact hfalse fun i j => hcol_bad i j (by grind)

/-- Loop over all `w ∈ W` running `staircaseWalk` from the top-right corner `(0, g - 1)`. -/
private def gpSearchLoop {n_vars r N M g : ℕ} (s : ℕ) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool) (k : ℕ) :
    FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool :=
  if hk : k < M then do
    let found ← staircaseWalk s hr hN hg U V (W ⟨k, hk⟩) sortedBlock strictMode
      (fun pr => good pr.leftIdx pr.rightIdx ⟨k, hk⟩) 0 (g - 1) hg (by omega)
    if found then return true
    else gpSearchLoop s hr hN hg U V W sortedBlock strictMode good (k + 1)
  else
    return false
termination_by M - k
decreasing_by omega

/-- Unified block-difference staircase search engine: given sorted `U, V : Fin N → LinearQuery`
and target array `W : Fin M → LinearQuery`, uses `fredmanSort` on `D_U ∪ D_V` and runs
`staircaseWalk` for each `w ∈ W` in `(4 * r)`-linear queries. -/
noncomputable def gpThreeWaySearch {n_vars r N M : ℕ} (hr : 1 ≤ r) (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (s : ℕ) (hs : 1 ≤ s) (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool) :
    FreeM (LinearSignQuery n_vars (r + r + (r + r))) Bool := do
  let g := (N + s - 1) / s
  have hg : 0 < g := Nat.div_pos (by omega) hs
  let fD := diffForms g s hN U V
  let sortedD ← fredmanSort fD (realizableLexPerms ℝ fD)
  let sortedEntries := decodeDiffEntries g s sortedD
  let sortedBlock : Fin g → Fin g → List (BlockPair N) := fun p q =>
    pureMergeSort (blockSumCmp sortedEntries p q) (blockPairList N s p q)
  gpSearchLoop s hr hN hg U V W sortedBlock strictMode good 0

private lemma gpSearchLoop_spec {n_vars r N M g : ℕ} {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] (s : ℕ) (hs : 1 ≤ s) (hr : 1 ≤ r) (hN : 0 < N) (hg : 0 < g)
    (hNg : N ≤ g * s) (hgs_lt : (g - 1) * s < N)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (sortedBlock : Fin g → Fin g → List (BlockPair N))
    (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool) (x : Fin n_vars → G)
    (hgrid : StaircaseGrid s U V x sortedBlock strictMode)
    (hgood_all : strictMode = false → ∀ i j k, good i j k = true) :
    ∀ k ≤ M,
      ((gpSearchLoop s hr hN hg U V W sortedBlock strictMode good k).eval
          (honestLinearOracle x) = true ↔
        ∃ i j : Fin N, ∃ w : Fin M, k ≤ w.val ∧ good i j w = true ∧
          (U i).eval x + (V j).eval x + (W w).eval x = 0) ∧
      (gpSearchLoop s hr hN hg U V W sortedBlock strictMode good k).countQueries
          (honestLinearOracle x) ≤
        (M - k) * ((2 * g - 1) * (Nat.log 2 (s * s) + (if strictMode then 3 else 2))) := by
  intro k hkM
  induction hrem : M - k generalizing k with
  | zero =>
    obtain rfl : k = M := by omega
    simp only [gpSearchLoop, lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure,
      zero_mul, Bool.false_eq_true, false_iff, not_exists]
    exact ⟨fun _ _ w hw => by omega, Nat.zero_le _⟩
  | succ rem ih =>
    have hk : k < M := by omega
    rw [gpSearchLoop, dite_eq_left hk, FreeM.eval_bind, FreeM.countQueries_bind]
    set wProg := staircaseWalk s hr hN hg U V (W ⟨k, hk⟩) sortedBlock strictMode
      (fun pr => good pr.leftIdx pr.rightIdx ⟨k, hk⟩) 0 (g - 1) hg (by omega)
    obtain ⟨hwalk_ev, hwalk_q⟩ := staircaseWalk_spec s hs hr hN hg hNg hgs_lt U V (W ⟨k, hk⟩) x
      sortedBlock strictMode (fun pr => good pr.leftIdx pr.rightIdx ⟨k, hk⟩) hgrid
      (fun hfalse pr => hgood_all hfalse pr.leftIdx pr.rightIdx ⟨k, hk⟩)
      0 (g - 1) hg (by omega) fun _ j hij _ => by
        rw [Nat.sub_add_cancel hg] at hij
        omega
    rw [show (g - 1 - 0) + (g - 1) + 1 = 2 * g - 1 by omega] at hwalk_q
    by_cases hf : wProg.eval (honestLinearOracle x) = true
    · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      obtain ⟨i, j, hgd, hsum⟩ := hwalk_ev.mp hf
      exact ⟨⟨i, j, ⟨k, hk⟩, le_rfl, hgd, hsum⟩, by nlinarith⟩
    · rw [ite_eq_right hf]
      obtain ⟨ih_ev, ih_q⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨ih_ev.trans ⟨fun ⟨i, j, w, hw, hgd, hsum⟩ => ⟨i, j, w, by omega, hgd, hsum⟩,
        fun ⟨i, j, w, hw, hgd, hsum⟩ => ?_⟩, by nlinarith⟩
      by_cases hwk : w.val = k
      · obtain rfl : w = ⟨k, hk⟩ := Fin.ext hwk
        exact absurd (hwalk_ev.mpr ⟨i, j, hgd, hsum⟩) hf
      · exact ⟨i, j, w, by omega, hgd, hsum⟩

/-- Correctness and query bound for the unified Grønlund–Pettie block-difference search engine
`gpThreeWaySearch`. -/
theorem gpThreeWaySearch_spec {n_vars r N M : ℕ} (hr : 1 ≤ r) (hN : 0 < N)
    (U V : Fin N → LinearQuery n_vars r) (W : Fin M → LinearQuery n_vars 1)
    (S_UV : Finset (Fin n_vars))
    (hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0)
    (hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0)
    (s : ℕ) (hs : 1 ≤ s) (strictMode : Bool) (good : Fin N → Fin N → Fin M → Bool)
    (x : Fin n_vars → ℝ)
    (hU_mono : ∀ i j : Fin N, i ≤ j → (U i).eval x ≤ (U j).eval x)
    (hV_mono : ∀ i j : Fin N, i ≤ j → (V i).eval x ≤ (V j).eval x)
    (hstrict : strictMode = true →
      (∀ i j : Fin N, i < j → (U i).eval x < (U j).eval x) ∧
      (∀ i j : Fin N, i < j → (V i).eval x < (V j).eval x))
    (hgood_all : strictMode = false → ∀ i j k, good i j k = true) :
    ((gpThreeWaySearch hr hN U V W s hs strictMode good).eval (honestLinearOracle x) = true ↔
      ∃ i j : Fin N, ∃ k : Fin M, good i j k = true ∧
        (U i).eval x + (V j).eval x + (W k).eval x = 0) ∧
    (gpThreeWaySearch hr hN U V W s hs strictMode good).countQueries (honestLinearOracle x) ≤
      2 * S_UV.card * Nat.clog 2 (((N + s - 1) / s) * (s * (s - 1)) + 1) +
        2 * (((N + s - 1) / s) * (s * (s - 1)) - 1) +
        M * ((2 * ((N + s - 1) / s) - 1) *
          (Nat.log 2 (s * s) + (if strictMode then 3 else 2))) := by
  set g := (N + s - 1) / s
  have hg : 0 < g := Nat.div_pos (by omega) hs
  have hNg : N ≤ g * s := by
    simpa only [g, Nat.ceilDiv_eq_add_pred_div] using Nat.le_ceilDiv_mul (a := N) hs
  have hgs_lt : (g - 1) * s < N := by
    have : g * s < N + s := by
      simpa only [g, Nat.ceilDiv_eq_add_pred_div] using Nat.ceilDiv_mul_lt (a := N) hs
    rw [Nat.sub_mul, one_mul]
    omega
  set fD := diffForms g s hN U V
  obtain ⟨hD_pw, hD_perm, hD_q⟩ := fredmanSort_diffForms_spec g s hN U V S_UV hU_supp hV_supp x
  set sortedD := (fredmanSort fD (realizableLexPerms ℝ fD)).eval (honestLinearOracle x)
  have hcmp (p q : Fin g) {a b : BlockPair N} (ha : a ∈ blockPairList N s p q)
      (hb : b ∈ blockPairList N s p q) :=
    blockSumCmp_respects_of_dom hN U V x sortedD hD_pw hD_perm p q ha hb
      (fun hL hR => add_le_add (hU_mono _ _ hL) (hV_mono _ _ hR))
      (fun hL hR => add_le_add (hU_mono _ _ hL) (hV_mono _ _ hR))
  obtain ⟨hl_ev, hl_q⟩ := gpSearchLoop_spec s hs hr hN hg hNg hgs_lt U V W
    (fun p q => pureMergeSort (blockSumCmp (decodeDiffEntries g s sortedD) p q)
      (blockPairList N s p q))
    strictMode good x
    ⟨hU_mono, hV_mono, fun _ _ => pureMergeSort_perm _ _, fun p q =>
      pairwise_pureMergeSort_of_strict (· ∈ blockPairList N s p q)
        (fun pr => (U pr.leftIdx).eval x + (V pr.rightIdx).eval x) _
        (fun _ _ ha hb => (hcmp p q ha hb).1) (fun _ _ ha hb => (hcmp p q ha hb).2) _
        fun _ ha => ha,
      hstrict⟩
    hgood_all 0 (Nat.zero_le M)
  unfold gpThreeWaySearch
  dsimp only
  rw [FreeM.eval_bind, FreeM.countQueries_bind]
  exact ⟨hl_ev.trans ⟨fun ⟨i, j, w, _, h⟩ => ⟨i, j, w, h⟩,
      fun ⟨i, j, w, h⟩ => ⟨i, j, w, Nat.zero_le _, h⟩⟩,
    Nat.add_le_add hD_q (by simpa only [Nat.sub_zero] using hl_q)⟩

end StaircaseSearch

end Cslib.Query.ThreeSum
