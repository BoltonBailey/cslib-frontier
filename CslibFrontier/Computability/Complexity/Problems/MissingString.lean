/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Cslib.Computability.Circuit.Boolean.Basic
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Computability.DecisionTree.Composition
public import CslibFrontier.Computability.DecisionTree.Cost
public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Log

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local algorithms for the `Missing-String` problem

This module formalizes the `Missing-String` total search problem and the local query algorithms
of [Vyas and Williams][VyasWilliams2023] (ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26):

1. **Problem specification and exact combinatorial boundaries**
   (`Cslib.Complexity.MissingString.AvoidsTable`,
   `Cslib.Complexity.MissingString.exists_avoidsTable`,
   `Cslib.Complexity.MissingString.not_exists_avoidsTable_of_surjective`,
   `Cslib.Complexity.MissingString.unique_avoidsTable_of_card_pred`):
   given a table `L : Fin M → Fin N → Bool` of `M` binary strings of length `N`, a solution is a
   string `y : Fin N → Bool` not appearing in `L`. A solution always exists when `M < 2 ^ N`,
   fails to exist when `L` is surjective (e.g. `M = 2 ^ N`), and is unique when `L` is injective
   with `M + 1 = 2 ^ N`.
2. **Adaptive bit-query decision trees** (`Cslib.DecisionTree (Fin M × Fin N) α`):
   reuses canonical `Cslib.DecisionTree` to probe individual entries `(row, col)` of
   `L : Fin M → Fin N → Bool` (uncurried as `fun p => L p.1 p.2`), with exact per-input query count
   `DecisionTree.cost` and worst-case depth `DecisionTree.depth`.
3. **Greedy minority-bit algorithm (`≤ 2 * M` probes)**
   (`Cslib.Complexity.MissingString.greedyMissingTree`):
   iterating over columns, probing all surviving strings, and keeping the minority half yields a
   missing string whenever `M < 2 ^ N` in worst-case depth at most `2 * M` (strictly `≤ 2 * M - 1`
   when `1 ≤ M`).
4. **Block-partitioned `O(K log K)`-probe local algorithm**
   (`Cslib.Complexity.MissingString.blockLen`,
   `Cslib.Complexity.MissingString.localMissingBitTree`,
   `Cslib.Complexity.MissingString.localMissingString`):
   when `M ≤ K * N` (`1 ≤ K`, `blockLen K ≤ N`), partitioning the `N` coordinates into
   `B = N / blockLen K` blocks of length `blockLen K = O(log K)` and assigning string `j` to block
   `j % B` computes any individual output bit `i : Fin N` of a single canonical missing string
   using at most `4 * K * blockLen K ≤ 8 * K * (Nat.log 2 (K + 1) + 4)` bit probes.
5. **Dyadic block variant and non-uniform lower-bound bridge**
   (`Cslib.Complexity.MissingString.dyadicBlockExp`,
   `Cslib.Complexity.MissingString.dyadicBlockLen`,
   `Cslib.Complexity.MissingString.greedyMinorityStep`,
   `Cslib.Complexity.MissingString.greedyMinorityRun`,
   `Cslib.Complexity.MissingString.exists_hard_function_of_localMissing`):
   power-of-two block parameters `2 ^ (Nat.log 2 (α + β + 2) + 2)` and pure list-level halving
   invariants consumed by `Hierarchy.AdviceTime`, together with the direct local-algorithm bridge
   producing a single family-oblivious decision-tree family
   `T : BitString n → DecisionTree (Fin M × Fin (2 ^ n)) Bool` of depth `O(K log K)` whose
   evaluation yields a Boolean function outside any `M`-element class (`M ≤ K * 2 ^ n`).

## Main definitions

* `Cslib.Complexity.MissingString.AvoidsTable`: a length-`N` bit string missing from an
  `M`-row table `L`.
* `Cslib.Complexity.MissingString.greedyMissingTree`: greedy minority-bit missing-string tree.
* `Cslib.Complexity.MissingString.blockLen`, `Cslib.Complexity.MissingString.localMissingBitTree`,
  `Cslib.Complexity.MissingString.localMissingString`: `O(K log K)`-probe local missing-string
  algorithm.
* `Cslib.Complexity.MissingString.dyadicBlockExp`, `Cslib.Complexity.MissingString.dyadicBlockLen`,
  `Cslib.Complexity.MissingString.greedyMinorityRun`: dyadic-block parameters and list-level
  greedy halving specification.

## Main results

* `Cslib.Complexity.MissingString.exists_avoidsTable`,
  `Cslib.Complexity.MissingString.not_exists_avoidsTable_of_surjective`,
  `Cslib.Complexity.MissingString.unique_avoidsTable_of_card_pred`: totality and sharp boundaries.
* `Cslib.Complexity.MissingString.greedyMissingTree_avoids`,
  `Cslib.Complexity.MissingString.greedyMissingTree_depth_le`,
  `Cslib.Complexity.MissingString.greedyMissingTree_depth_le_pred`: exact `≤ 2 * M` (`≤ 2 * M - 1`
  for `M ≥ 1`) greedy algorithm.
* `Cslib.Complexity.MissingString.two_mul_mul_blockLen_lt_two_pow`,
  `Cslib.Complexity.MissingString.localMissingString_avoids`,
  `Cslib.Complexity.MissingString.localMissingBitTree_depth_le`,
  `Cslib.Complexity.MissingString.localMissingBitTree_depth_le_log`: `O(K log K)`-probe local
  algorithm for `M ≤ K * N`.
* `Cslib.Complexity.MissingString.exists_hard_function_of_localMissing`: local `Missing-String` to
  non-uniform Boolean-function lower-bound transfer.

## References

* [N. Vyas, R. R. Williams, *On Oracles and Algorithmic Methods for Proving Lower Bounds*,
  ITCS 2023, LIPIcs vol. 251, pp. 99:1–99:26][VyasWilliams2023]
-/

public section

namespace Cslib.Complexity.MissingString

open Cslib.Circuits.Boolean

/-! ### 1. The `Missing-String` problem and exact combinatorial boundaries -/

/-- A string `y : Fin N → Bool` solves `Missing-String` on a list `L : Fin M → Fin N → Bool` when
`y` does not equal any row `L j`. -/
@[expose] def AvoidsTable {M N : ℕ} (L : Fin M → Fin N → Bool) (y : Fin N → Bool) : Prop :=
  ∀ j : Fin M, y ≠ L j

/-- Totality of `Missing-String` whenever `M < 2 ^ N` (pigeonhole principle). -/
theorem exists_avoidsTable {M N : ℕ} (L : Fin M → Fin N → Bool) (h : M < 2 ^ N) :
    ∃ y : Fin N → Bool, AvoidsTable L y := by
  by_contra hno
  have hcard := Fintype.card_le_of_surjective L fun y => by
    simpa [AvoidsTable, eq_comm] using not_exists.1 hno y
  simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hcard
  omega

/-- Exact upper boundary: if `L` is surjective onto `Fin N → Bool` (possible when `M ≥ 2 ^ N`),
no missing string exists. -/
theorem not_exists_avoidsTable_of_surjective {M N : ℕ} {L : Fin M → Fin N → Bool}
    (hsurj : Function.Surjective L) : ¬ ∃ y : Fin N → Bool, AvoidsTable L y :=
  fun ⟨y, hy⟩ => (hsurj y).elim fun j hj => hy j hj.symm

/-- Exact uniqueness boundary: if `L : Fin M → Fin N → Bool` is injective with `M + 1 = 2 ^ N`,
there is a unique missing string `y : Fin N → Bool`. -/
theorem unique_avoidsTable_of_card_pred {M N : ℕ} {L : Fin M → Fin N → Bool}
    (hinj : Function.Injective L) (hM : M + 1 = 2 ^ N) :
    ∃! y : Fin N → Bool, AvoidsTable L y := by
  classical
  obtain ⟨y, hy⟩ := exists_avoidsTable L (by omega)
  refine ⟨y, hy, fun z hz => by_contra fun hne => ?_⟩
  let img : Finset (Fin N → Bool) := Finset.univ.image L
  have himg_card : img.card = M := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hy_not : y ∉ img := by simpa [AvoidsTable, img, eq_comm] using hy
  have hz_not : z ∉ img := by simpa [AvoidsTable, img, eq_comm] using hz
  have huniv : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by simp
  finset_card [Finset.subset_univ (insert z (insert y img))]

/-! ### 2. Column-probing decision-tree subroutine over `Cslib.DecisionTree` -/

private def treeLeaves {ι β : Type*} : DecisionTree ι β → List β
  | .leaf a => [a]
  | .node _ onFalse onTrue => treeLeaves onFalse ++ treeLeaves onTrue

private theorem mem_treeLeaves_map {ι α β : Type*} {f : α → β} {t : DecisionTree ι α} {b : β}
    (hb : b ∈ treeLeaves (t.map f)) : ∃ a ∈ treeLeaves t, f a = b := by
  induction t with
  | leaf a => simp_all [DecisionTree.map, treeLeaves]
  | node _ _ _ ihF ihT =>
    simp only [DecisionTree.map, treeLeaves, List.mem_append] at hb ⊢
    grind

private theorem depth_bind_le_of_mem_treeLeaves {ι α β : Type*} (t : DecisionTree ι α)
    (k : α → DecisionTree ι β) {B : ℕ}
    (hk : ∀ a ∈ treeLeaves t, (k a).depth ≤ B) :
    (t.bind k).depth ≤ t.depth + B := by
  induction t with
  | leaf a => simpa [treeLeaves] using hk a
  | node _ _ _ ihF ihT =>
    simp only [DecisionTree.node_bind, DecisionTree.depth_node, treeLeaves, List.mem_append] at *
    grind

/-- Probe column `col` on every row in `active`, partitioning `active` into
`(zeros, ones)` in exactly `active.length` queries using canonical `Cslib.DecisionTree`. -/
@[expose] def probeColumn {M N : ℕ} (col : Fin N) :
    List (Fin M) → DecisionTree (Fin M × Fin N) (List (Fin M) × List (Fin M))
  | [] => .leaf ([], [])
  | j :: rest =>
      .node (j, col)
        ((probeColumn col rest).map fun p => (j :: p.1, p.2))
        ((probeColumn col rest).map fun p => (p.1, j :: p.2))

private theorem depth_probeColumn {M N : ℕ} (col : Fin N) (active : List (Fin M)) :
    (probeColumn col active).depth = active.length := by
  induction active <;> simp [probeColumn, *]

private theorem eval_probeColumn {M N : ℕ} (col : Fin N) (active : List (Fin M))
    (L : Fin M → Fin N → Bool) :
    (probeColumn col active).eval (fun p => L p.1 p.2) =
      (active.filter fun j => !L j col, active.filter fun j => L j col) := by
  induction active with
  | nil => rfl
  | cons j rest ih => cases h : L j col <;> simp [probeColumn, ih, h]

private theorem treeLeaves_probeColumn_length_add {M N : ℕ} (col : Fin N) (active : List (Fin M)) :
    ∀ p ∈ treeLeaves (probeColumn col active), p.1.length + p.2.length = active.length := by
  induction active with
  | nil => simp [probeColumn, treeLeaves]
  | cons j rest ih =>
    intro p hp
    simp only [probeColumn, treeLeaves, List.mem_append] at hp
    rcases hp with h | h
    all_goals
      obtain ⟨q, hq, rfl⟩ := mem_treeLeaves_map h
      have := ih q hq
      simp only [List.length_cons]
      omega

/-! ### 3. List-level greedy minority-bit halving and `≤ 2 * M`-probe tree -/

/-- One greedy minority-bit step on a list of active elements `active` with Boolean predicate `bit`:
chooses `true` iff strictly fewer active elements evaluate to `true` than to `false`, and returns
`(chosenBit, survivingActive)`. -/
@[expose] def greedyMinorityStep {α : Type*} (bit : α → Bool) (active : List α) :
    Bool × List α :=
  let zeros := active.filter fun a => !bit a
  let ones := active.filter fun a => bit a
  if ones.length < zeros.length then (true, ones) else (false, zeros)

theorem greedyMinorityStep_length_le_div_two {α : Type*} (bit : α → Bool) (active : List α) :
    (greedyMinorityStep bit active).2.length ≤ active.length / 2 := by
  have := List.length_eq_length_filter_add (l := active) (fun a => bit a)
  simp only [greedyMinorityStep]
  split_ifs <;> dsimp only <;> omega

theorem mem_greedyMinorityStep_snd_iff {α : Type*} (bit : α → Bool) (active : List α) (a : α) :
    a ∈ (greedyMinorityStep bit active).2 ↔
      a ∈ active ∧ bit a = (greedyMinorityStep bit active).1 := by
  simp only [greedyMinorityStep]
  split_ifs <;> simp [List.mem_filter]

/-- Iterated greedy minority-bit run over a sequence of predicates `bits : List (α → Bool)`,
returning `(chosenBits, finalActive)`. -/
@[expose] def greedyMinorityRun {α : Type*} :
    List (α → Bool) → List α → List Bool × List α
  | [], active => ([], active)
  | bit :: rest, active =>
      if active.isEmpty then
        (List.replicate (rest.length + 1) false, [])
      else
        let step := greedyMinorityStep bit active
        let tail := greedyMinorityRun rest step.2
        (step.1 :: tail.1, tail.2)

private theorem length_greedyMinorityRun_snd_le {α : Type*} (bits : List (α → Bool))
    (active : List α) :
    (greedyMinorityRun bits active).2.length ≤ active.length / 2 ^ bits.length := by
  induction bits generalizing active with
  | nil => simp [greedyMinorityRun]
  | cons bit rest ih =>
    simp only [greedyMinorityRun, List.length_cons, pow_succ', ← Nat.div_div_eq_div_mul]
    split_ifs
    · simp
    · exact (ih _).trans (Nat.div_le_div_right (greedyMinorityStep_length_le_div_two bit active))

private theorem mem_greedyMinorityRun_snd_of_agrees {α : Type*} (bits : List (α → Bool))
    (active : List α)
    {a : α} (ha : a ∈ active)
    (hagree : ∀ k (hk : k < bits.length),
      bits[k] a = (greedyMinorityRun bits active).1.getD k false) :
    a ∈ (greedyMinorityRun bits active).2 := by
  induction bits generalizing active with
  | nil => simpa [greedyMinorityRun] using ha
  | cons bit rest ih =>
    have hne : active.isEmpty = false := List.isEmpty_eq_false_iff.2 (List.ne_nil_of_mem ha)
    simp only [greedyMinorityRun, hne, Bool.false_eq_true, ↓reduceIte] at hagree ⊢
    refine ih _ ((mem_greedyMinorityStep_snd_iff bit active a).2
      ⟨ha, by simpa using hagree 0 (Nat.zero_lt_succ _)⟩) fun k hk => ?_
    simpa using hagree (k + 1) (Nat.succ_lt_succ hk)

/-- If `active.length < 2 ^ bits.length`, then for every `a ∈ active`, some coordinate `k` of
`greedyMinorityRun bits active` disagrees with `bits[k] a`. -/
theorem exists_disagree_greedyMinorityRun {α : Type*} (bits : List (α → Bool)) (active : List α)
    (hlt : active.length < 2 ^ bits.length) {a : α} (ha : a ∈ active) :
    ∃ (k : ℕ) (hk : k < bits.length),
      bits[k] a ≠ (greedyMinorityRun bits active).1.getD k false := by
  by_contra h
  push Not at h
  have := List.length_pos_of_mem (mem_greedyMinorityRun_snd_of_agrees bits active ha h)
  have := length_greedyMinorityRun_snd_le bits active
  have := Nat.div_eq_of_lt hlt
  omega

/-- Greedy minority-bit query tree over an explicit active row list `active` and column list
`cols`, returning the list of chosen bits (of length `cols.length`). When `active = []`, terminates
immediately with `0` probes. -/
@[expose] def greedyColsTree {M N : ℕ} :
    List (Fin N) → List (Fin M) → DecisionTree (Fin M × Fin N) (List Bool)
  | [], _ => .leaf []
  | col :: rest, active =>
      if active.isEmpty then
        .leaf (List.replicate (rest.length + 1) false)
      else
        (probeColumn col active).bind fun p =>
          let b := decide (p.2.length < p.1.length)
          let nextActive := if b then p.2 else p.1
          (greedyColsTree rest nextActive).map (b :: ·)

private theorem eval_greedyColsTree {M N : ℕ} (cols : List (Fin N)) (active : List (Fin M))
    (L : Fin M → Fin N → Bool) :
    (greedyColsTree cols active).eval (fun p => L p.1 p.2) =
      (greedyMinorityRun (cols.map fun c j => L j c) active).1 := by
  induction cols generalizing active with
  | nil => rfl
  | cons col rest ih =>
    simp only [greedyColsTree, greedyMinorityRun, List.map_cons]
    split_ifs
    · simp
    · simp only [DecisionTree.eval_bind, eval_probeColumn, DecisionTree.eval_map,
        greedyMinorityStep, decide_eq_true_eq]
      split_ifs <;> simp_all

private theorem depth_greedyColsTree_le_pred {M N : ℕ}
    (cols : List (Fin N)) (active : List (Fin M)) :
    (greedyColsTree cols active).depth ≤ 2 * active.length - 1 := by
  induction cols generalizing active with
  | nil => simp [greedyColsTree, DecisionTree.depth_leaf]
  | cons col rest ih =>
    simp only [greedyColsTree]
    split_ifs with hempty
    · simp [DecisionTree.depth_leaf]
    · refine (depth_bind_le_of_mem_treeLeaves (probeColumn col active) _
        (B := 2 * (active.length / 2) - 1) fun p hp => ?_).trans ?_
      · have := treeLeaves_probeColumn_length_add col active p hp
        simp only [DecisionTree.depth_map, decide_eq_true_eq]
        split_ifs <;> exact (ih _).trans (by omega)
      · rw [depth_probeColumn]
        have : 0 < active.length := by cases active <;> simp_all
        omega

/-- Full greedy minority-bit missing-string query tree on `M` strings of length `N`
([Vyas and Williams][VyasWilliams2023]). -/
@[expose] def greedyMissingTree (M N : ℕ) : DecisionTree (Fin M × Fin N) (Fin N → Bool) :=
  (greedyColsTree (List.finRange N) (List.finRange M)).map fun bits i => bits.getD i.val false

/-- Correctness of `greedyMissingTree`: whenever `M < 2 ^ N`, the returned string avoids `L`. -/
theorem greedyMissingTree_avoids {M N : ℕ} (L : Fin M → Fin N → Bool) (h : M < 2 ^ N) :
    AvoidsTable L ((greedyMissingTree M N).eval (fun p => L p.1 p.2)) := by
  intro j heq
  obtain ⟨k, hk, hdis⟩ := exists_disagree_greedyMinorityRun
    ((List.finRange N).map fun c j => L j c) (List.finRange M) (by simpa using h)
    (List.mem_finRange j)
  have hkN : k < N := by simpa using hk
  have hjk := congrFun heq ⟨k, hkN⟩
  simp only [greedyMissingTree, DecisionTree.eval_map, eval_greedyColsTree] at hjk
  simp only [List.getElem_map, List.getElem_finRange] at hdis
  exact hdis hjk.symm

/-- Worst-case query bound for `greedyMissingTree`: at most `2 * M` probes. -/
theorem greedyMissingTree_depth_le (M N : ℕ) :
    (greedyMissingTree M N).depth ≤ 2 * M := by
  have := depth_greedyColsTree_le_pred (List.finRange N) (List.finRange M)
  simp only [greedyMissingTree, DecisionTree.depth_map, List.length_finRange] at this ⊢
  omega

/-- Sharp worst-case query bound for `greedyMissingTree` (`M ≥ 1`): at most `2 * M - 1` probes. -/
theorem greedyMissingTree_depth_le_pred {M N : ℕ} (hM : 1 ≤ M) :
    (greedyMissingTree M N).depth ≤ 2 * M - 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hM
  simpa [greedyMissingTree, DecisionTree.depth_map] using
    depth_greedyColsTree_le_pred (List.finRange N) (List.finRange (m + 1))

/-! ### 4. Block-partitioned `O(K log K)`-probe local algorithm (`VyasWilliams2023`) -/

/-- Explicit block length `ℓ(K) = ⌊log₂(K + 1)⌋ + ⌊log₂(⌊log₂(K + 1)⌋ + 4)⌋ + 4 = O(log K)` for
the block-partitioned local `Missing-String` algorithm. -/
@[expose] def blockLen (K : ℕ) : ℕ :=
  Nat.log 2 (K + 1) + Nat.log 2 (Nat.log 2 (K + 1) + 4) + 4

private theorem blockLen_le (K : ℕ) : blockLen K ≤ 2 * (Nat.log 2 (K + 1) + 4) := by
  have := Nat.log_le_self 2 (Nat.log 2 (K + 1) + 4)
  unfold blockLen
  omega

/-- Key block-sizing inequality: `2 * K * blockLen K < 2 ^ blockLen K` for every `K : ℕ`. -/
theorem two_mul_mul_blockLen_lt_two_pow (K : ℕ) :
    2 * K * blockLen K < 2 ^ blockLen K := by
  set a := Nat.log 2 (K + 1)
  set b := Nat.log 2 (a + 4)
  have ha : K + 1 < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hb : a + 4 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hbl := blockLen_le K
  have : 2 ^ blockLen K = 4 * (2 ^ (a + 1) * 2 ^ (b + 1)) := by
    simp only [blockLen, ← pow_add]
    ring
  have := Nat.mul_le_mul ha.le hb.le
  have := Nat.mul_le_mul_left (2 * K) hbl
  nlinarith

/-- Number of full length-`blockLen K` blocks inside `N` coordinates. -/
@[expose] def numBlocks (N K : ℕ) : ℕ := N / blockLen K

/-- Rows assigned to block `g`: all `j : Fin M` with `j.val % numBlocks N K = g`. -/
@[expose] def blockGroup (M N K g : ℕ) : List (Fin M) :=
  (List.finRange M).filter fun j => j.val % numBlocks N K == g

private theorem length_filter_mod_eq_le (M B g : ℕ) :
    ((List.finRange M).filter fun j => j.val % B == g).length ≤ M / B + 1 := by
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange M).filter _)]
  refine (Finset.card_le_card_of_injOn
    (f := fun j : Fin M => (⟨j.val / B, Nat.lt_succ_of_le (Nat.div_le_div_right j.isLt.le)⟩ :
      Fin (M / B + 1)))
    (fun _ _ => Finset.mem_univ _) fun a ha b hb h => Fin.ext ?_).trans (by simp)
  simp only [Finset.mem_coe, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
    beq_iff_eq] at ha hb
  have hq : a.val / B = b.val / B := congrArg Fin.val h
  rw [← Nat.div_add_mod a.val B, ← Nat.div_add_mod b.val B, hq, ha, hb]

/-- Each block group has at most `2 * K * blockLen K` rows when `1 ≤ K`, `M ≤ K * N`, and
`blockLen K ≤ N`. -/
private theorem length_blockGroup_le {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N) (hN : blockLen K ≤ N)
    (g : ℕ) :
    (blockGroup M N K g).length ≤ 2 * K * blockLen K := by
  set ℓ := blockLen K
  set B := numBlocks N K
  have hℓ : 0 < ℓ := Nat.add_pos_right _ (by decide)
  have hB : 0 < B := Nat.div_pos hN hℓ
  have : ℓ * B + N % ℓ = N := Nat.div_add_mod N ℓ
  have := Nat.mod_lt N hℓ
  have : N < 2 * B * ℓ := by nlinarith
  have hdiv : M / B < 2 * K * ℓ := (Nat.div_lt_iff_lt_mul hB).2 (by nlinarith)
  exact (length_filter_mod_eq_le M B g).trans hdiv

/-- The `blockLen K` column coordinates belonging to block `g`. -/
@[expose] def blockCols (N K g : ℕ) (hg : (g + 1) * blockLen K ≤ N) : List (Fin N) :=
  (List.finRange (blockLen K)).map fun off =>
    ⟨g * blockLen K + off.val, by
      have hoff := off.isLt
      have : (g + 1) * blockLen K = g * blockLen K + blockLen K := by ring
      omega⟩

/-- Local bit-query algorithm for `Missing-String` ([Vyas and Williams][VyasWilliams2023]):
computes the single output bit at coordinate `i : Fin N` using only rows assigned to
block `i.val / blockLen K`. -/
@[expose] def localMissingBitTree (M N K : ℕ) (i : Fin N) :
    DecisionTree (Fin M × Fin N) Bool :=
  let ℓ := blockLen K
  let g := i.val / ℓ
  let off := i.val % ℓ
  if hg : (g + 1) * ℓ ≤ N then
    (greedyColsTree (blockCols N K g hg) (blockGroup M N K g)).map fun bits =>
      bits.getD off false
  else
    .leaf false

/-- The global `N`-bit string assembled coordinatewise from `localMissingBitTree`. -/
@[expose] def localMissingString (M N K : ℕ) (L : Fin M → Fin N → Bool) : Fin N → Bool :=
  fun i => (localMissingBitTree M N K i).eval (fun p => L p.1 p.2)

/-- Correctness of the `O(K log K)`-probe local algorithm ([Vyas and Williams][VyasWilliams2023]):
for every `1 ≤ K`, `M ≤ K * N`, and `blockLen K ≤ N`, `localMissingString M N K L`
avoids every row of `L`. -/
theorem localMissingString_avoids {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N) (hN : blockLen K ≤ N)
    (L : Fin M → Fin N → Bool) :
    AvoidsTable L (localMissingString M N K L) := by
  intro j heq
  set ℓ := blockLen K with hℓ_def
  have hℓ : 0 < ℓ := Nat.add_pos_right _ (by decide)
  have hB : 0 < numBlocks N K := Nat.div_pos hN hℓ
  set g := j.val % numBlocks N K
  have hg : (g + 1) * ℓ ≤ N :=
    (Nat.mul_le_mul_right ℓ (Nat.mod_lt j.val hB)).trans (Nat.div_mul_le_self N ℓ)
  have hgrp_lt : (blockGroup M N K g).length <
      2 ^ ((blockCols N K g hg).map fun c r => L r c).length := by
    simpa [blockCols] using (length_blockGroup_le hK hM hN g).trans_lt
      (two_mul_mul_blockLen_lt_two_pow K)
  obtain ⟨k, hk, hdis⟩ := exists_disagree_greedyMinorityRun _ _ hgrp_lt (a := j)
    (by simp [blockGroup, g])
  have hkℓ : k < ℓ := by simpa [blockCols] using hk
  let i : Fin N := ⟨g * ℓ + k, by nlinarith⟩
  have hi_div : i.val / ℓ = g := by
    simp [i, mul_comm g ℓ, Nat.mul_add_div hℓ, Nat.div_eq_of_lt hkℓ]
  have hi_mod : i.val % ℓ = k := by
    simp [i, mul_comm g ℓ, Nat.mod_eq_of_lt hkℓ]
  have hij := congrFun heq i
  simp only [localMissingString, localMissingBitTree, ← hℓ_def, hi_div, hi_mod, hg, ↓reduceDIte,
    DecisionTree.eval_map, eval_greedyColsTree] at hij
  have hget : ((blockCols N K g hg).map fun c r => L r c)[k] j = L j i := by
    rw [List.getElem_map]
    exact congrArg (L j) (Fin.ext (by simp [blockCols, i, ℓ]))
  exact hdis (hget.trans hij.symm)

/-- Exact worst-case probe bound for `localMissingBitTree`: every individual output bit `i : Fin N`
is computed using at most `4 * K * blockLen K` bit probes. -/
theorem localMissingBitTree_depth_le {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N)
    (hN : blockLen K ≤ N) (i : Fin N) :
    (localMissingBitTree M N K i).depth ≤ 4 * K * blockLen K := by
  simp only [localMissingBitTree]
  split_ifs
  · have h1 := (depth_greedyColsTree_le_pred (blockCols N K (i.val / blockLen K) ‹_›)
      (blockGroup M N K (i.val / blockLen K))).trans (Nat.sub_le _ 1)
    have h2 := length_blockGroup_le hK hM hN (i.val / blockLen K)
    simp only [DecisionTree.depth_map]
    linarith
  · simp

/-- Explicit `O(K log K)` probe bound for `localMissingBitTree`
([Vyas and Williams][VyasWilliams2023]). -/
theorem localMissingBitTree_depth_le_log {M N K : ℕ} (hK : 1 ≤ K) (hM : M ≤ K * N)
    (hN : blockLen K ≤ N) (i : Fin N) :
    (localMissingBitTree M N K i).depth ≤ 8 * K * (Nat.log 2 (K + 1) + 4) := by
  have := localMissingBitTree_depth_le hK hM hN i
  have := Nat.mul_le_mul_left (4 * K) (blockLen_le K)
  linarith

/-! ### 5. Dyadic block parameters and non-uniform lower-bound bridge -/

/-- Dyadic block exponent `r(α, β) = ⌊log₂(α + β + 2)⌋ + 2` for power-of-two blocks of length
`2 ^ r(α, β)` used in the native `MultiTapeTM` advice time hierarchy (`Hierarchy.AdviceTime`). -/
@[expose] def dyadicBlockExp (α β : ℕ) : ℕ :=
  Nat.log 2 (α + β + 2) + 2

/-- Dyadic block length `L(α, β) = 2 ^ dyadicBlockExp α β`. -/
@[expose] def dyadicBlockLen (α β : ℕ) : ℕ :=
  2 ^ dyadicBlockExp α β

/-- Every dyadic block has length strictly exceeding `α + β + 1 + dyadicBlockExp α β`, ensuring
that `2 ^ (α + β + 1 + r) < 2 ^ (2 ^ r)` candidates per block are completely eliminated by the
greedy minority-bit run. -/
theorem add_dyadicBlockExp_lt_dyadicBlockLen (α β : ℕ) :
    α + β + 1 + dyadicBlockExp α β < dyadicBlockLen α β := by
  have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (α + β + 2)
  have := Nat.log_lt_self 2 (show α + β + 2 ≠ 0 by omega)
  simp only [dyadicBlockLen, dyadicBlockExp, pow_succ] at *
  omega

/-- Linear upper bound on the dyadic block length: `2 ^ dyadicBlockExp α β ≤ 4 * (α + β + 2)`. -/
theorem dyadicBlockLen_le (α β : ℕ) : dyadicBlockLen α β ≤ 4 * (α + β + 2) := by
  have := Nat.pow_log_le_self 2 (show α + β + 2 ≠ 0 by omega)
  simp only [dyadicBlockLen, dyadicBlockExp, pow_add]
  omega

/-- **Local `Missing-String` to non-uniform Boolean-function lower-bound transfer**
([Vyas and Williams][VyasWilliams2023]): for `1 ≤ K`, `M ≤ K * 2 ^ n`, and
`blockLen K ≤ 2 ^ n`, there exists a single family-oblivious adaptive query-tree family
`T : BitString n → DecisionTree (Fin M × Fin (2 ^ n)) Bool` of depth at most
`8 * K * (Nat.log 2 (K + 1) + 4)` such that, for *every* `M`-element family
`F : Fin M → BooleanFunction n`, evaluating `T` against the truth-table oracle of `F` yields a
Boolean function `f_F : BooleanFunction n` outside `Set.range F`. -/
theorem exists_hard_function_of_localMissing {n M K : ℕ}
    (hK : 1 ≤ K) (hM : M ≤ K * 2 ^ n) (hN : blockLen K ≤ 2 ^ n) :
    ∃ T : BitString n → DecisionTree (Fin M × Fin (2 ^ n)) Bool,
      (∀ x : BitString n, (T x).depth ≤ 8 * K * (Nat.log 2 (K + 1) + 4)) ∧
      ∀ F : Fin M → BooleanFunction n,
        ∀ j : Fin M,
          (fun x => (T x).eval (fun p => F p.1 ((BitString.equivFin n).symm p.2))) ≠ F j :=
  ⟨fun x => localMissingBitTree M (2 ^ n) K (BitString.equivFin n x),
    fun x => localMissingBitTree_depth_le_log hK hM hN _,
    fun F j hfj => localMissingString_avoids hK hM hN
      (fun r i => F r ((BitString.equivFin n).symm i)) j <| funext fun i => by
      simpa [localMissingString] using congrFun hfj ((BitString.equivFin n).symm i)⟩

end Cslib.Complexity.MissingString
