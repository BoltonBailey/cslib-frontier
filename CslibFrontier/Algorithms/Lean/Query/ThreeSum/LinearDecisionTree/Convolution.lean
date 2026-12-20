/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.ThreeSum
public import CslibFrontier.Algorithms.ThreeSum.Convolution
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Bounds
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.SortSearch
import CslibFrontier.Algorithms.Lean.Query.ThreeSum.LinearDecisionTree.Staircase
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Foundations.Data.Nat.CeilDiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Deterministic 4-Linear Decision Trees for Real and Integer Convolution-3SUM

This module constructs deterministic 4-linear decision trees solving 3-array and one-array
Real and unrestricted-integer Convolution-3SUM in at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))`
ternary 4-linear queries ([GronlundPettie2018]).

## Main definitions

* `Cslib.Query.ThreeSum.HasThreeArrayConvolution`, `Cslib.Query.ThreeSum.HasRealConvolution`:
  three-array and one-array Convolution-3SUM predicates on `Fin n → G`.
* `Cslib.Query.ThreeSum.realThreeArrayConv3Sum4Linear`: deterministic 4-linear decision tree for
  3-array Real Convolution-3SUM on `concat3 A B C`.
* `Cslib.Query.ThreeSum.realConv3Sum4Linear`: deterministic 4-linear decision tree for one-array
  Real and integer Convolution-3SUM.

## Main results

* `Cslib.Query.ThreeSum.convolution_iff_hasRealConvolution`: equivalence between
  `Cslib.Algorithms.ThreeSum.Convolution` on `ℕ → ℤ` and `HasRealConvolution` on `Fin n → ℝ`.
* `Cslib.Query.ThreeSum.eval_realThreeArrayConv3Sum4Linear`,
  `Cslib.Query.ThreeSum.countQueries_realThreeArrayConv3Sum4Linear_le`: correctness and
  `≤ 20 n^{3/2} √(log₂ (n + 2))` query bound for 3-array Convolution-3SUM.
* `Cslib.Query.ThreeSum.eval_realConv3Sum4Linear`,
  `Cslib.Query.ThreeSum.eval_realConv3Sum4Linear_int`,
  `Cslib.Query.ThreeSum.countQueries_realConv3Sum4Linear_le`: correctness and
  `≤ 20 n^{3/2} √(log₂ (n + 2))` query bound for one-array Real and integer Convolution-3SUM.

## Implementation notes

On any fixed anti-diagonal `i + j = k`, two pairs `(i₁, j₁)` and `(i₂, j₂)` cannot satisfy
`i₁ ≤ i₂ ∧ j₁ ≤ j₂` unless they are equal, so `blockSumCmp` sorts every block anti-diagonal
`antiDiagPairs n s p q k` without sorting `U` or `V` first.
Each target `k` intersects at most `2 * g - 1` block pairs `(p, t - p)` and `(p, t - 1 - p)`
with `t = k / s`, each searched in at most `⌊log₂ s⌋ + 1` queries.

## References

* [Allan Grønlund and Seth Pettie,
  *Threesomes, degenerates, and love triangles*][GronlundPettie2018].
-/

public section

namespace Cslib.Query.ThreeSum

section Predicates

/-- Three-array Convolution-3SUM predicate: there exist `i, j : Fin n` with `i + j < n` and
`A i + B j = C (i + j)`. -/
@[expose] def HasThreeArrayConvolution {n : ℕ} {G : Type*} [AddCommMonoid G]
    (A B C : Fin n → G) : Prop :=
  ∃ i j : Fin n, ∃ h : i.val + j.val < n, A i + B j = C ⟨i.val + j.val, h⟩

/-- One-array Convolution-3SUM predicate on `Fin n → G`. -/
@[expose] def HasRealConvolution {n : ℕ} {G : Type*} [AddCommMonoid G] (x : Fin n → G) : Prop :=
  HasThreeArrayConvolution x x x

/-- Equivalence between `Cslib.Algorithms.ThreeSum.Convolution` on `ℕ → ℤ` and
`HasRealConvolution` on `Fin n → ℝ`. -/
theorem convolution_iff_hasRealConvolution (n : ℕ) (x : ℕ → ℤ) :
    Cslib.Algorithms.ThreeSum.Convolution n x ↔
      HasRealConvolution (fun i : Fin n => (x i.val : ℝ)) := by
  unfold Cslib.Algorithms.ThreeSum.Convolution HasRealConvolution HasThreeArrayConvolution
  constructor
  · rintro ⟨i, j, hij, hsum⟩
    exact ⟨⟨i, by omega⟩, ⟨j, by omega⟩, hij, by
      simpa only [Int.cast_add] using congrArg (Int.cast (R := ℝ)) hsum⟩
  · rintro ⟨i, j, hij, hsum⟩
    exact ⟨i.val, j.val, hij, Int.cast_injective (α := ℝ) (by simpa only [Int.cast_add] using hsum)⟩

end Predicates

section ConvEngine

/-- Anti-diagonal index pairs in block `(p, q)` summing to `k`. -/
private def antiDiagPairs (n s : ℕ) {g : ℕ} (p q : Fin g) (k : ℕ) : List (BlockPair n) :=
  (blockPairList n s p q).filter fun pr => decide (pr.leftIdx.val + pr.rightIdx.val = k)

private lemma mem_antiDiagPairs {n g s : ℕ} {p q : Fin g} {k : ℕ} {pr : BlockPair n} :
    pr ∈ antiDiagPairs n s p q k ↔
      pr ∈ blockPairList n s p q ∧ pr.leftIdx.val + pr.rightIdx.val = k := by
  simp only [antiDiagPairs, List.mem_filter, decide_eq_true_eq]

private lemma length_antiDiagPairs_le {n g s : ℕ} (p q : Fin g) (k : ℕ) :
    (antiDiagPairs n s p q k).length ≤ s := by
  have hnd : (antiDiagPairs n s p q k).Nodup := (nodup_blockPairList p q).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  have hinj : Set.InjOn (fun pr : BlockPair n => pr.leftIdx.val)
      (antiDiagPairs n s p q k).toFinset := fun ⟨_, _⟩ ha ⟨_, _⟩ hb heq => by
    simp only [Finset.mem_coe, List.mem_toFinset, mem_antiDiagPairs] at ha hb
    simp only [BlockPair.mk.injEq, Fin.ext_iff] at heq ⊢
    omega
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := Finset.Ico (p.val * s) ((p.val + 1) * s)) fun m hm => ?_).trans
    (by simp [Nat.add_mul])
  simp only [Finset.mem_image, List.mem_toFinset, mem_antiDiagPairs, mem_blockPairList,
    Finset.mem_Ico] at hm ⊢
  grind

/-- 2-linear pair-sum key for Convolution-3SUM anti-diagonal searches. -/
private def convPairKey {n_vars n : ℕ} (U V : Fin n → LinearQuery n_vars 1) (pr : BlockPair n) :
    LinearQuery n_vars 2 :=
  (U pr.leftIdx).add (V pr.rightIdx)

/-- Offline-sorted anti-diagonal in block `(pF, qF)` for target sum `k`. -/
private def sortedAntiDiag {n g s : ℕ} (sortedEntries : List (DiffEntry g s))
    (pF qF : Fin g) (k : ℕ) : List (BlockPair n) :=
  pureMergeSort (blockSumCmp sortedEntries pF qF) (antiDiagPairs n s pF qF k)

/-- Inner block-pair loop for Convolution-3SUM at fixed target index `k` with `t = k / s`:
tests anti-diagonal `(p, t - p)` and (when `p < t`) `(p, t - 1 - p)` for `p` up to `t`. -/
private def convBlockLoop {n_vars n g : ℕ} (s : ℕ)
    (U V : Fin n → LinearQuery n_vars 1) (target : LinearQuery n_vars 1)
    (sortedEntries : List (DiffEntry g s)) (k t : ℕ) (ht : t < g) (p : ℕ) :
    FreeM (LinearSignQuery n_vars 4) Bool :=
  if hp : p ≤ t then do
    let pF : Fin g := ⟨p, by omega⟩
    let q1 : Fin g := ⟨t - p, by omega⟩
    let f1 ← ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) target.neg
      (sortedAntiDiag sortedEntries pF q1 k)
    if f1 then
      return true
    else if hpt : p < t then do
      let q2 : Fin g := ⟨t - 1 - p, by omega⟩
      let f2 ← ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) target.neg
        (sortedAntiDiag sortedEntries pF q2 k)
      if f2 then return true
      else convBlockLoop s U V target sortedEntries k t ht (p + 1)
    else
      convBlockLoop s U V target sortedEntries k t ht (p + 1)
  else
    pure false
termination_by t + 1 - p
decreasing_by all_goals omega

/-- Outer loop over all target indices `k : Fin n` for Convolution-3SUM. -/
private def convOuterLoop {n_vars n g : ℕ} (s : ℕ) (hg : ∀ k < n, k / s < g)
    (U V W : Fin n → LinearQuery n_vars 1) (sortedEntries : List (DiffEntry g s)) (k : ℕ) :
    FreeM (LinearSignQuery n_vars 4) Bool :=
  if hk : k < n then do
    let found ← convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0
    if found then return true
    else convOuterLoop s hg U V W sortedEntries (k + 1)
  else
    pure false
termination_by n - k
decreasing_by omega

/-- Unified 4-linear Convolution-3SUM decision tree for any triple of 1-linear arrays `U, V, W`
without sorting `U` or `V`. -/
private noncomputable def convSearchCore {n_vars n : ℕ} (hn : 0 < n)
    (U V W : Fin n → LinearQuery n_vars 1) : FreeM (LinearSignQuery n_vars 4) Bool := do
  let s := gpBlockSize n
  have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
  let g := gpGridSize n s
  have hg : ∀ k < n, k / s < g := fun k hk =>
    Nat.div_lt_of_lt_mul (by
      rw [mul_comm]
      exact lt_of_lt_of_le hk
        (by simpa only [g, gpGridSize, Nat.ceilDiv_eq_add_pred_div] using
          Nat.le_ceilDiv_mul (a := n) hs))
  let fD := diffForms g s hn U V
  let sortedD ← fredmanSort fD (realizableLexPerms ℝ fD)
  convOuterLoop s hg U V W (decodeDiffEntries g s sortedD) 0

private lemma convDiagSearch_spec {n_vars n g s : ℕ} (hn : 0 < n)
    (U V : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedD : List (Fin (diffEntries g s).length))
    (hD_pw : sortedD.Pairwise (lexLt (diffForms g s hn U V) x))
    (hD_perm : sortedD.Perm (List.finRange (diffEntries g s).length))
    (pF qF : Fin g) (k : ℕ) (w : LinearQuery n_vars 1) :
    ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
        (sortedAntiDiag (decodeDiffEntries g s sortedD) pF qF k)).eval
        (honestLinearOracle x) = true ↔
      ∃ pr ∈ antiDiagPairs n s pF qF k,
        (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
    (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
        (sortedAntiDiag (decodeDiffEntries g s sortedD) pF qF k)).countQueries
        (honestLinearOracle x) ≤ Nat.log 2 s + 1 := by
  set diag := sortedAntiDiag (decodeDiffEntries g s sortedD) pF qF k
  have hcmp {a b : BlockPair n} (ha : a ∈ antiDiagPairs n s pF qF k)
      (hb : b ∈ antiDiagPairs n s pF qF k) := by
    obtain ⟨ha_blk, ha_sum⟩ := mem_antiDiagPairs.mp ha
    obtain ⟨hb_blk, hb_sum⟩ := mem_antiDiagPairs.mp hb
    exact blockSumCmp_respects_of_dom hn U V x sortedD hD_pw hD_perm pF qF ha_blk hb_blk
      (fun hL hR => by rw [Fin.ext (by omega : a.leftIdx.val = b.leftIdx.val),
        Fin.ext (by omega : a.rightIdx.val = b.rightIdx.val)])
      (fun hL hR => by rw [Fin.ext (by omega : b.leftIdx.val = a.leftIdx.val),
        Fin.ext (by omega : b.rightIdx.val = a.rightIdx.val)])
  have hsort :
      diag.Pairwise fun a b => (convPairKey U V a).eval x ≤ (convPairKey U V b).eval x :=
    (pairwise_pureMergeSort_of_strict (· ∈ antiDiagPairs n s pF qF k)
      (fun pr => (U pr.leftIdx).eval x + (V pr.rightIdx).eval x) _
      (fun _ _ ha hb => (hcmp ha hb).1) (fun _ _ ha hb => (hcmp ha hb).2) _ fun _ ha => ha).imp
        fun h => by simpa only [convPairKey, LinearQuery.eval_add] using h
  have hperm_d : diag.Perm (antiDiagPairs n s pF qF k) := pureMergeSort_perm _ _
  have hq := countQueries_ternarySearchSorted_le (by decide : 2 + 1 ≤ 4)
    (convPairKey U V) w.neg diag x
  have hlog : Nat.log 2 diag.length ≤ Nat.log 2 s :=
    Nat.log_mono_right (hperm_d.length_eq ▸ length_antiDiagPairs_le pF qF k)
  refine ⟨?_, by split_ifs at hq <;> omega⟩
  rw [eval_ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg diag x hsort]
  simp only [convPairKey, LinearQuery.eval_add, LinearQuery.eval_neg, add_neg_eq_zero]
  exact ⟨fun ⟨pr, hpr, h⟩ => ⟨pr, hperm_d.subset hpr, h⟩,
    fun ⟨pr, hpr, h⟩ => ⟨pr, hperm_d.symm.subset hpr, h⟩⟩

private lemma mem_antiDiagPairs_of_div {n g s k : ℕ} (hs : 1 ≤ s) (pF qF : Fin g)
    {i j : Fin n} (hadd : i.val + j.val = k) (hi : i.val / s = pF.val) (hj : j.val / s = qF.val) :
    BlockPair.mk i j ∈ antiDiagPairs n s pF qF k :=
  mem_antiDiagPairs.mpr ⟨mem_blockPairList.mpr
    ⟨⟨hi ▸ Nat.div_mul_le_self i.val s,
      hi ▸ (Nat.add_one_mul _ _).symm ▸ Nat.lt_div_mul_add hs⟩,
     ⟨hj ▸ Nat.div_mul_le_self j.val s,
      hj ▸ (Nat.add_one_mul _ _).symm ▸ Nat.lt_div_mul_add hs⟩⟩, hadd⟩

private lemma convBlockLoop_spec {n_vars n g s : ℕ} (hs : 1 ≤ s)
    (U V : Fin n → LinearQuery n_vars 1) (w : LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedEntries : List (DiffEntry g s))
    (hdiag_spec : ∀ (pF qF : Fin g) (k : ℕ),
      ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).eval (honestLinearOracle x) = true ↔
        ∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
      (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).countQueries (honestLinearOracle x) ≤
        Nat.log 2 s + 1)
    (k t : ℕ) (ht_def : t = k / s) (ht_lt : t < g) :
    ∀ p ≤ t + 1,
      ((convBlockLoop s U V w sortedEntries k t ht_lt p).eval (honestLinearOracle x) = true ↔
        ∃ i j : Fin n, i.val + j.val = k ∧ p ≤ i.val / s ∧
          (U i).eval x + (V j).eval x = w.eval x) ∧
      (convBlockLoop s U V w sortedEntries k t ht_lt p).countQueries (honestLinearOracle x) ≤
        (if p ≤ t then 2 * (t - p) + 1 else 0) * (Nat.log 2 s + 1) := by
  intro p hp_le
  induction hrem : t + 1 - p generalizing p hp_le with
  | zero =>
    unfold convBlockLoop
    simp only [show ¬ (p ≤ t) by omega, ↓reduceDIte, ↓reduceIte, FreeM.eval_pure,
      FreeM.countQueries_pure, zero_mul, Bool.false_eq_true, false_iff, not_exists]
    refine ⟨fun i _ ⟨hsum, hdiv, _⟩ => ?_, Nat.zero_le _⟩
    have := ht_def ▸ Nat.div_le_div_right (c := s) (by omega : i.val ≤ k)
    omega
  | succ rem ih =>
    have hp : p ≤ t := by omega
    unfold convBlockLoop
    simp only [hp, ↓reduceDIte, ↓reduceIte, FreeM.eval_bind, FreeM.countQueries_bind]
    set pF : Fin g := ⟨p, by omega⟩
    have hhit (qF : Fin g) : (∃ pr ∈ antiDiagPairs n s pF qF k,
        (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) →
        ∃ i j : Fin n, i.val + j.val = k ∧ p ≤ i.val / s ∧
          (U i).eval x + (V j).eval x = w.eval x := by
      rintro ⟨pr, hpr, hsum⟩
      simp only [mem_antiDiagPairs, mem_blockPairList] at hpr
      exact ⟨pr.leftIdx, pr.rightIdx, hpr.2, (Nat.le_div_iff_mul_le hs).mpr hpr.1.1.1, hsum⟩
    set q1 : Fin g := ⟨t - p, by omega⟩
    obtain ⟨hd1_ev, hd1_q⟩ := hdiag_spec pF q1 k
    by_cases hf1 : (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
        (sortedAntiDiag sortedEntries pF q1 k)).eval (honestLinearOracle x) = true
    · simp only [hf1, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      exact ⟨hhit q1 (hd1_ev.mp hf1), by nlinarith⟩
    · rw [ite_eq_right hf1]
      obtain ⟨ih_ev, ih_q⟩ := ih (p + 1) (by omega) (by omega)
      have hno_div {i j : Fin n} (hadd : i.val + j.val = k) (hidiv : i.val / s = p)
          (hsum : (U i).eval x + (V j).eval x = w.eval x) : p < t ∧ j.val / s = t - 1 - p := by
        have hdiv_add :
            t = i.val / s + j.val / s + if s ≤ i.val % s + j.val % s then 1 else 0 := by
          rw [ht_def, ← hadd, Nat.add_div hs]
        split_ifs at hdiv_add
        · lia
        · exact absurd (hd1_ev.mpr ⟨⟨i, j⟩,
            mem_antiDiagPairs_of_div hs pF q1 hadd hidiv (show j.val / s = t - p by omega),
            hsum⟩) hf1
      by_cases hpt : p < t
      · simp only [hpt, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
        set q2 : Fin g := ⟨t - 1 - p, by omega⟩
        obtain ⟨hd2_ev, hd2_q⟩ := hdiag_spec pF q2 k
        by_cases hf2 : (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
            (sortedAntiDiag sortedEntries pF q2 k)).eval (honestLinearOracle x) = true
        · simp only [hf2, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
          have : 1 ≤ t - p := by omega
          exact ⟨hhit q2 (hd2_ev.mp hf2), by nlinarith⟩
        · rw [ite_eq_right hf2]
          simp only [show p + 1 ≤ t by omega, ↓reduceIte] at ih_q
          have : 2 * (t - (p + 1)) + 3 = 2 * (t - p) + 1 := by omega
          refine ⟨ih_ev.trans ⟨fun ⟨i, j, hadd, hdiv, hsum⟩ => ⟨i, j, hadd, by omega, hsum⟩,
            fun ⟨i, j, hadd, hdiv, hsum⟩ => ?_⟩, by nlinarith⟩
          by_cases hidiv : i.val / s = p
          · exact absurd (hd2_ev.mpr ⟨⟨i, j⟩, mem_antiDiagPairs_of_div hs pF q2 hadd hidiv
              (hno_div hadd hidiv hsum).2, hsum⟩) hf2
          · exact ⟨i, j, hadd, by omega, hsum⟩
      · simp only [hpt, ↓reduceDIte]
        simp only [show ¬ (p + 1 ≤ t) by omega, ↓reduceIte, zero_mul] at ih_q
        refine ⟨ih_ev.trans ⟨fun ⟨i, j, hadd, hdiv, hsum⟩ => ⟨i, j, hadd, by omega, hsum⟩,
          fun ⟨i, j, hadd, hdiv, hsum⟩ => ?_⟩, by nlinarith⟩
        have hle_t := ht_def ▸ Nat.div_le_div_right (c := s) (by omega : i.val ≤ k)
        exact absurd (hno_div hadd (by omega) hsum).1 hpt

private lemma convOuterLoop_spec {n_vars n g s : ℕ} (hs : 1 ≤ s) (hg : ∀ k < n, k / s < g)
    (U V W : Fin n → LinearQuery n_vars 1) (x : Fin n_vars → ℝ)
    (sortedEntries : List (DiffEntry g s))
    (hdiag_spec : ∀ (pF qF : Fin g) (k : ℕ) (w : LinearQuery n_vars 1),
      ((ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).eval (honestLinearOracle x) = true ↔
        ∃ pr ∈ antiDiagPairs n s pF qF k,
          (U pr.leftIdx).eval x + (V pr.rightIdx).eval x = w.eval x) ∧
      (ternarySearchSorted (by decide : 2 + 1 ≤ 4) (convPairKey U V) w.neg
          (sortedAntiDiag sortedEntries pF qF k)).countQueries (honestLinearOracle x) ≤
        Nat.log 2 s + 1) :
    ∀ k ≤ n,
      ((convOuterLoop s hg U V W sortedEntries k).eval (honestLinearOracle x) = true ↔
        ∃ i j : Fin n, ∃ h : i.val + j.val < n, k ≤ i.val + j.val ∧
          (U i).eval x + (V j).eval x = (W ⟨i.val + j.val, h⟩).eval x) ∧
      (convOuterLoop s hg U V W sortedEntries k).countQueries (honestLinearOracle x) ≤
        (n - k) * ((2 * g - 1) * (Nat.log 2 s + 1)) := by
  intro k hkn
  induction hrem : n - k generalizing k with
  | zero =>
    obtain rfl : k = n := by omega
    simp only [convOuterLoop, lt_irrefl, ↓reduceDIte, FreeM.eval_pure, FreeM.countQueries_pure,
      zero_mul, Bool.false_eq_true, false_iff, not_exists]
    exact ⟨fun _ _ _ ⟨_, _⟩ => by omega, Nat.zero_le _⟩
  | succ rem ih =>
    have hk : k < n := by omega
    unfold convOuterLoop
    simp only [hk, ↓reduceDIte, FreeM.eval_bind, FreeM.countQueries_bind]
    obtain ⟨hb_ev, hb_q⟩ := convBlockLoop_spec hs U V (W ⟨k, hk⟩) x sortedEntries
      (fun pF qF k' => hdiag_spec pF qF k' (W ⟨k, hk⟩)) k (k / s) rfl (hg k hk) 0 (Nat.zero_le _)
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hb_q
    have hkg := hg k hk
    have hb_q' := hb_q.trans (Nat.mul_le_mul_right _ (by omega : 2 * (k / s) + 1 ≤ 2 * g - 1))
    set bProg := convBlockLoop s U V (W ⟨k, hk⟩) sortedEntries k (k / s) (hg k hk) 0
    by_cases hf : bProg.eval (honestLinearOracle x) = true
    · simp only [hf, ↓reduceIte, FreeM.eval_pure, FreeM.countQueries_pure, add_zero, true_iff]
      obtain ⟨i, j, hadd, _, hsum⟩ := hb_ev.mp hf
      exact ⟨⟨i, j, by omega, by omega, by simpa only [hadd] using hsum⟩, by nlinarith⟩
    · rw [ite_eq_right hf]
      obtain ⟨ih_ev, ih_q⟩ := ih (k + 1) (by omega)
        (by rw [← Nat.sub_sub, hrem, Nat.add_sub_cancel])
      refine ⟨ih_ev.trans ⟨fun ⟨i, j, h, hge, hsum⟩ => ⟨i, j, h, by omega, hsum⟩,
        fun ⟨i, j, h, hge, hsum⟩ => ?_⟩, by nlinarith⟩
      by_cases hkeq : i.val + j.val = k
      · exact absurd (hb_ev.mpr ⟨i, j, hkeq, Nat.zero_le _, by simpa only [hkeq] using hsum⟩) hf
      · exact ⟨i, j, h, by omega, hsum⟩

private lemma convSearchCore_spec {n_vars n : ℕ} (hn : 0 < n)
    (U V W : Fin n → LinearQuery n_vars 1) (S_UV : Finset (Fin n_vars))
    (hU_supp : ∀ i j, j ∉ S_UV → (U i).weights j = 0)
    (hV_supp : ∀ i j, j ∉ S_UV → (V i).weights j = 0)
    (x : Fin n_vars → ℝ) :
    ((convSearchCore hn U V W).eval (honestLinearOracle x) = true ↔
      ∃ i j : Fin n, ∃ h : i.val + j.val < n,
        (U i).eval x + (V j).eval x = (W ⟨i.val + j.val, h⟩).eval x) ∧
    (convSearchCore hn U V W).countQueries (honestLinearOracle x) ≤
      2 * S_UV.card * Nat.clog 2 (gpDiffCount n (gpBlockSize n) + 1) +
        2 * (gpDiffCount n (gpBlockSize n) - 1) +
        n * ((2 * gpGridSize n (gpBlockSize n) - 1) * (Nat.log 2 (gpBlockSize n) + 1)) := by
  set s := gpBlockSize n
  set g := gpGridSize n s
  have hs : 1 ≤ s := le_min hn (le_max_left 1 _)
  have hg : ∀ k < n, k / s < g := fun k hk => by
    refine Nat.div_lt_of_lt_mul (mul_comm g s ▸ lt_of_lt_of_le hk ?_)
    simpa only [g, gpGridSize, Nat.ceilDiv_eq_add_pred_div] using Nat.le_ceilDiv_mul (a := n) hs
  obtain ⟨hD_pw, hD_perm, hD_q⟩ := fredmanSort_diffForms_spec g s hn U V S_UV hU_supp hV_supp x
  obtain ⟨ho_ev, ho_q⟩ := convOuterLoop_spec hs hg U V W x _
    (fun pF qF k w => convDiagSearch_spec hn U V x _ hD_pw hD_perm pF qF k w) 0 (Nat.zero_le n)
  unfold convSearchCore
  dsimp only
  rw [FreeM.eval_bind, FreeM.countQueries_bind]
  exact ⟨ho_ev.trans ⟨fun ⟨i, j, h, _, hsum⟩ => ⟨i, j, h, hsum⟩,
      fun ⟨i, j, h, hsum⟩ => ⟨i, j, h, Nat.zero_le _, hsum⟩⟩,
    Nat.add_le_add hD_q (by simpa only [Nat.sub_zero] using ho_q)⟩

private lemma conv3Sum_real_bound_one {n_vars : ℕ}
    (U V W : Fin 1 → LinearQuery n_vars 1) (x : Fin n_vars → ℝ) :
    ((convSearchCore (by omega : 0 < 1) U V W).countQueries (honestLinearOracle x) : ℝ) ≤
      20 * ((1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 (((1 : ℕ) : ℝ) + 2)) := by
  have hq := (convSearchCore_spec (by omega : 0 < 1) U V W
    Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
    (fun _ _ h => absurd (Finset.mem_univ _) h) x).2
  have h1 : (convSearchCore (by omega : 0 < 1) U V W).countQueries (honestLinearOracle x) ≤ 20 :=
    nat_le_of_gp_one (by simp [gpGridSize, gpBlockSize_one]) hq
  simpa only [Nat.cast_ofNat] using real_le_of_le_const_sqrt (c := 20) h1

end ConvEngine

section ConvHeadlines

/-- Deterministic 4-linear decision tree for 3-array Real Convolution-3SUM on `concat3 A B C`. -/
noncomputable def realThreeArrayConv3Sum4Linear (n : ℕ) :
    FreeM (LinearSignQuery (3 * n) 4) Bool :=
  if hn : 0 < n then
    convSearchCore hn
      (fun i => LinearQuery.coord (Concat3.idxA i))
      (fun j => LinearQuery.coord (Concat3.idxB j))
      (fun k => LinearQuery.coord (Concat3.idxC k))
  else
    pure false

/-- Correctness of the 4-linear decision tree for 3-array Real Convolution-3SUM. -/
theorem eval_realThreeArrayConv3Sum4Linear (n : ℕ) (A B C : Fin n → ℝ) :
    (realThreeArrayConv3Sum4Linear n).eval (honestLinearOracle (concat3 A B C)) = true ↔
      HasThreeArrayConvolution A B C := by
  unfold realThreeArrayConv3Sum4Linear
  split_ifs with hn
  · simpa only [LinearQuery.eval_coord, Concat3.apply_idxA, Concat3.apply_idxB, Concat3.apply_idxC,
      HasThreeArrayConvolution] using (convSearchCore_spec hn
      (fun i => LinearQuery.coord (Concat3.idxA i)) (fun j => LinearQuery.coord (Concat3.idxB j))
      (fun k => LinearQuery.coord (Concat3.idxC k)) Finset.univ
      (fun _ _ h => absurd (Finset.mem_univ _) h) (fun _ _ h => absurd (Finset.mem_univ _) h)
      (concat3 A B C)).1
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [HasThreeArrayConvolution]

/-- Subquadratic query bound for 4-linear 3-array Real Convolution-3SUM:
at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realThreeArrayConv3Sum4Linear_le {n : ℕ} (A B C : Fin n → ℝ) :
    ((realThreeArrayConv3Sum4Linear n).countQueries (honestLinearOracle (concat3 A B C)) : ℝ) ≤
      20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 => simp [realThreeArrayConv3Sum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    simpa only [realThreeArrayConv3Sum4Linear, Nat.zero_lt_one, ↓reduceDIte] using
      conv3Sum_real_bound_one _ _ _ (concat3 A B C)
  | n + 2 =>
    refine conv3Sum_real_bound_core (by omega) _ ?_
    unfold realThreeArrayConv3Sum4Linear
    simp only [Nat.succ_pos, ↓reduceDIte]
    have hq := (convSearchCore_spec (Nat.succ_pos _)
      (fun i => LinearQuery.coord (Concat3.idxA i)) (fun j => LinearQuery.coord (Concat3.idxB j))
      (fun k => LinearQuery.coord (Concat3.idxC k))
      (Finset.univ.filter fun idx => idx.val < 2 * (n + 2))
      (fun _ _ => Concat3.coord_supp (by simp only [Concat3.idxA]; omega))
      (fun _ _ => Concat3.coord_supp (by simp only [Concat3.idxB]; omega)) (concat3 A B C)).2
    rw [Fin.card_filter_val_lt_of_le (by omega : 2 * (n + 2) ≤ 3 * (n + 2)),
      show 2 * (2 * (n + 2)) = 4 * (n + 2) by omega] at hq
    exact hq

/-- Deterministic 4-linear decision tree for one-array Real & Integer Convolution-3SUM. -/
noncomputable def realConv3Sum4Linear (n : ℕ) : FreeM (LinearSignQuery n 4) Bool :=
  if hn : 0 < n then
    convSearchCore hn LinearQuery.coord LinearQuery.coord LinearQuery.coord
  else
    pure false

/-- Correctness of the 4-linear decision tree for one-array Real Convolution-3SUM. -/
theorem eval_realConv3Sum4Linear (n : ℕ) (x : Fin n → ℝ) :
    (realConv3Sum4Linear n).eval (honestLinearOracle x) = true ↔ HasRealConvolution x := by
  unfold realConv3Sum4Linear
  split_ifs with hn
  · simpa only [LinearQuery.eval_coord, HasRealConvolution, HasThreeArrayConvolution] using
      (convSearchCore_spec hn LinearQuery.coord LinearQuery.coord LinearQuery.coord Finset.univ
        (fun _ _ h => absurd (Finset.mem_univ _) h) (fun _ _ h => absurd (Finset.mem_univ _) h) x).1
  · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
    simp [HasRealConvolution, HasThreeArrayConvolution]

/-- Correctness of the 4-linear decision tree for unrestricted-universe integer Convolution-3SUM
(`Cslib.Algorithms.ThreeSum.Convolution`). -/
theorem eval_realConv3Sum4Linear_int (n : ℕ) (x : ℕ → ℤ) :
    (realConv3Sum4Linear n).eval (honestLinearOracle fun i : Fin n => (x i.val : ℝ)) = true ↔
      Cslib.Algorithms.ThreeSum.Convolution n x :=
  (eval_realConv3Sum4Linear n (fun i : Fin n => (x i.val : ℝ))).trans
    (convolution_iff_hasRealConvolution n x).symm

/-- Subquadratic query bound for 4-linear one-array Real Convolution-3SUM:
at most `20 * n ^ (3 / 2) * √(log₂ (n + 2))` ternary 4-linear queries for all `n`. -/
theorem countQueries_realConv3Sum4Linear_le {n : ℕ} (x : Fin n → ℝ) :
    ((realConv3Sum4Linear n).countQueries (honestLinearOracle x) : ℝ) ≤
      20 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (Real.logb 2 ((n : ℝ) + 2)) := by
  match n with
  | 0 => simp [realConv3Sum4Linear, Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  | 1 =>
    simpa only [realConv3Sum4Linear, Nat.zero_lt_one, ↓reduceDIte] using
      conv3Sum_real_bound_one _ _ _ x
  | n + 2 =>
    refine conv3Sum_real_bound_core (by omega) _ ?_
    unfold realConv3Sum4Linear
    simp only [Nat.succ_pos, ↓reduceDIte]
    have hq := (convSearchCore_spec (Nat.succ_pos _) LinearQuery.coord LinearQuery.coord
      LinearQuery.coord Finset.univ (fun _ _ h => absurd (Finset.mem_univ _) h)
      (fun _ _ h => absurd (Finset.mem_univ _) h) x).2
    simp only [Finset.card_univ, Fintype.card_fin] at hq
    nlinarith

end ConvHeadlines

end Cslib.Query.ThreeSum
