/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.SingleMinded
public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Walrasian

/-!
# Dynamic programming optimality steps for combinatorial auction winner determination

This module formalizes the exact algorithmic optimality steps of Exercises 11.1 and 11.2 of
[BlumrosenNisan2007] (Chapter 11, p. 298); it is **not** a machine-level polynomial-time theorem
(the polynomial-time clauses of Exercises 11.1 and 11.2 remain open under issue `#7789`).

1. **Single-minded interval bidders (optimality step of Exercise 11.1, p. 298; cf. §11.2.1,
   p. 272):**
   when `m` items are linearly ordered as `Fin m` and each single-minded bidder `i : N` desires a
   nonempty consecutive interval `Finset.Icc lo hi` (`lo ≤ hi`) with value `value : ℝ`
   (`IntervalBid m`), dynamic programming over prefixes `{0, ..., t - 1}` (`intervalDP`) returns a
   compatible (`SingleMinded.IsCompatible`) set of winning bidders maximizing total social welfare
   `∑ i ∈ W, (b i).value` (`intervalDP_isCompatible`, `sum_le_intervalDP`).
2. **Explicit-vector combinatorial auctions (optimality step of Exercise 11.2, p. 298):**
   for `n` bidders (`Fin n`) and a finite item set `M` with arbitrary real valuations
   `v : Fin n → Finset M → ℝ`, subset dynamic programming (`subsetDPAllocation`) computes an
   `Allocation (Fin n) M` maximizing social welfare `CombinatorialAuction.welfare v a`
   (`welfare_le_subsetDP`, requiring neither monotonicity nor normalization).

## Main definitions

* `Cslib.Algorithms.Lean.CombinatorialAuction.IntervalBid`: a single-minded bid for a nonempty
  contiguous interval `Finset.Icc lo hi` of items in `Fin m` ([BlumrosenNisan2007], Exercise 11.1,
  p. 298).
* `Cslib.Algorithms.Lean.CombinatorialAuction.intervalDP`: prefix dynamic program for single-minded
  interval bidders.
* `Cslib.Algorithms.Lean.CombinatorialAuction.subsetDPAllocation`: subset dynamic program over
  prefixes of bidders and available item subsets ([BlumrosenNisan2007], Exercise 11.2, p. 298).

## Main results

* `Cslib.Algorithms.Lean.CombinatorialAuction.intervalDP_isCompatible`,
  `Cslib.Algorithms.Lean.CombinatorialAuction.sum_le_intervalDP`: feasibility and optimality of
  `intervalDP` over all compatible winner sets (optimality step of Exercise 11.1; polynomial time
  open under `#7789`).
* `Cslib.Algorithms.Lean.CombinatorialAuction.welfare_le_subsetDP`: optimality of
  `subsetDPAllocation` over all `Allocation (Fin n) M` (optimality step of Exercise 11.2;
  polynomial time open under `#7789`).

## References

* [L. Blumrosen and N. Nisan, *Combinatorial Auctions*][BlumrosenNisan2007], Chapter 11, §11.2.1
  (p. 272) and Exercises 11.1–11.2 (p. 298).
-/

public section

namespace Cslib.Algorithms.Lean.CombinatorialAuction

open Finset
open Cslib.GameTheory.CombinatorialAuction
open Cslib.GameTheory.CombinatorialAuction.SingleMinded

/-! ### Exercise 11.1: Single-minded interval bidders -/

section IntervalDP

/-- A single-minded bid on linearly ordered items `Fin m` whose desired bundle is the nonempty
contiguous interval `[lo, hi] = Finset.Icc lo hi` ([BlumrosenNisan2007], Exercise 11.1, p. 298). -/
@[ext]
structure IntervalBid (m : ℕ) where
  /-- Left endpoint `k_i` of the desired interval. -/
  lo : Fin m
  /-- Right endpoint `l_i` of the desired interval. -/
  hi : Fin m
  /-- Nonemptiness of the interval (`k_i ≤ l_i`). -/
  lo_le_hi : lo ≤ hi
  /-- Scalar value `v_i` for winning the interval `[lo, hi]`. -/
  value : ℝ

namespace IntervalBid

/-- View an interval bid as a `SingleMindedBid (Fin m)` with bundle `Finset.Icc lo hi`. -/
@[expose] def toSingleMindedBid {m : ℕ} (bid : IntervalBid m) : SingleMindedBid (Fin m) :=
  ⟨Finset.Icc bid.lo bid.hi, bid.value⟩

/-- Two interval bids have disjoint desired bundles iff one ends strictly before the other
starts. -/
theorem disjoint_bundle_iff {m : ℕ} (b₁ b₂ : IntervalBid m) :
    Disjoint b₁.toSingleMindedBid.bundle b₂.toSingleMindedBid.bundle ↔
      b₁.hi < b₂.lo ∨ b₂.hi < b₁.lo := by
  simp only [toSingleMindedBid, Finset.disjoint_left, Finset.mem_Icc]
  refine ⟨fun h => by_contra fun hnot => ?_, fun h x hx₁ hx₂ => by omega⟩
  push Not at hnot
  exact h (a := max b₁.lo b₂.lo)
    ⟨le_max_left _ _, max_le b₁.lo_le_hi hnot.1⟩ ⟨le_max_right _ _, max_le hnot.2 b₂.lo_le_hi⟩

end IntervalBid

variable {N : Type*} {m : ℕ}

/-- Total value of a winner set `W` under interval-bid profile `b`. -/
private def intervalWelfare (b : N → IntervalBid m) (W : Finset N) : ℝ :=
  ∑ i ∈ W, (b i).value

/-- Dynamic programming table for interval-bidder winner determination
([BlumrosenNisan2007], Exercise 11.1, p. 298). For each prefix length `t : ℕ`, `intervalDPTable b t`
is a list of length `t + 1` whose `r`-th entry (`r ≤ t`) is an optimal compatible winner set among
bidders whose intervals lie inside `{0, ..., r - 1}` (`(b i).hi.val < r`). -/
private noncomputable def intervalDPTable [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) : ℕ → List (Finset N)
  | 0 => [∅]
  | t + 1 =>
    letI := Classical.decRel (α := ℝ) (· < ·)
    let tbl := intervalDPTable b t
    let prev := tbl.getD t ∅
    let ending := (Finset.univ.toList.filter fun i => (b i).hi.val = t).map fun i =>
      insert i (tbl.getD (b i).lo.val ∅)
    tbl ++ [((prev :: ending).argmax (intervalWelfare b)).getD prev]

/-- The exact dynamic program for single-minded interval bidders ([BlumrosenNisan2007],
Exercise 11.1, p. 298): returns an optimal compatible set of winning bidders for item set
`Fin m`. -/
noncomputable def intervalDP [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) : Finset N :=
  (intervalDPTable b m).getD m ∅

private theorem length_intervalDPTable [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) (t : ℕ) :
    (intervalDPTable b t).length = t + 1 := by
  induction t <;> simp [intervalDPTable, *]

/-- Soundness and optimality invariant for every prefix entry `r ≤ t` of `intervalDPTable b t`. -/
private theorem intervalDPTable_spec [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) :
    ∀ (t r : ℕ), r ≤ t →
      let opt := (intervalDPTable b t).getD r ∅
      IsCompatible (fun i => (b i).toSingleMindedBid) opt ∧
      (∀ i ∈ opt, (b i).hi.val < r) ∧
      (∀ W : Finset N, IsCompatible (fun i => (b i).toSingleMindedBid) W →
        (∀ i ∈ W, (b i).hi.val < r) → intervalWelfare b W ≤ intervalWelfare b opt)
  | 0, r, hr => by
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    refine ⟨by simp [IsCompatible, intervalDPTable], by simp [intervalDPTable], fun W _ hW => ?_⟩
    simp [Finset.eq_empty_of_forall_notMem fun i hi => Nat.not_lt_zero _ (hW i hi),
      intervalWelfare, intervalDPTable]
  | t + 1, r, hr => by
    rcases hr.lt_or_eq with hlt | rfl
    · simpa only [intervalDPTable, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (length_intervalDPTable b t ▸ hlt)] using
        intervalDPTable_spec b t r (Nat.lt_succ_iff.1 hlt)
    · let := Classical.decRel (α := ℝ) (· < ·)
      set prev := (intervalDPTable b t).getD t ∅
      set cands := (Finset.univ.toList.filter fun i => (b i).hi.val = t).map fun i =>
        insert i ((intervalDPTable b t).getD (b i).lo.val ∅)
      rcases hbest : (prev :: cands).argmax (intervalWelfare b) with _ | best
      · exact absurd (List.argmax_eq_none.1 hbest) (List.cons_ne_nil prev cands)
      rw [intervalDPTable, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (length_intervalDPTable b t).le, length_intervalDPTable,
        Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      dsimp only
      rw [hbest, Option.getD_some]
      have hprev := intervalDPTable_spec b t t le_rfl
      have hfeas : IsCompatible (fun i => (b i).toSingleMindedBid) best ∧
          ∀ j ∈ best, (b j).hi.val < t + 1 := by
        rcases List.mem_cons.1 (List.argmax_mem hbest) with rfl | hU
        · exact ⟨hprev.1, fun j hj => Nat.lt_succ_of_lt (hprev.2.1 j hj)⟩
        · rcases List.mem_map.1 hU with ⟨i, hi_filt, rfl⟩
          have hhi : (b i).hi.val = t := of_decide_eq_true (List.mem_filter.1 hi_filt).2
          obtain ⟨hcomp_lo, hlt_lo, _⟩ :=
            intervalDPTable_spec b t (b i).lo.val (hhi ▸ (b i).lo_le_hi)
          refine ⟨fun x hx y hy hxy => ?_, fun j hj => (Finset.mem_insert.1 hj).elim
            (fun h => h ▸ hhi ▸ Nat.lt_succ_self t)
            (fun hj' => Nat.lt_succ_of_lt ((hlt_lo j hj').trans_le (hhi ▸ (b i).lo_le_hi)))⟩
          rcases Finset.mem_insert.1 hx with rfl | hx' <;>
            rcases Finset.mem_insert.1 hy with rfl | hy' <;>
            first | exact hcomp_lo hx' hy' hxy | grind [IntervalBid.disjoint_bundle_iff]
      refine ⟨hfeas.1, hfeas.2, fun W hWcomp hWlt => ?_⟩
      by_cases hex : ∃ i ∈ W, (b i).hi.val = t
      · obtain ⟨i, hiW, hhi⟩ := hex
        obtain ⟨_, hlt_lo, hopt_lo⟩ := intervalDPTable_spec b t (b i).lo.val (hhi ▸ (b i).lo_le_hi)
        have hW'_lt : ∀ j ∈ W.erase i, (b j).hi.val < (b i).lo.val := fun j hj => by
          obtain ⟨hji, hjW⟩ := Finset.mem_erase.1 hj
          have := (IntervalBid.disjoint_bundle_iff (b i) (b j)).1 (hWcomp hiW hjW hji.symm)
          grind [(b j).lo_le_hi, hWlt j hjW]
        have hopt := hopt_lo (W.erase i)
          (hWcomp.subset (Finset.coe_subset.2 (Finset.erase_subset i W))) hW'_lt
        have hcand := List.le_of_mem_argmax (List.mem_cons_of_mem _ (List.mem_map.2
          ⟨i, List.mem_filter.2
            ⟨Finset.mem_toList.2 (Finset.mem_univ i), decide_eq_true hhi⟩, rfl⟩)) hbest
        simp only [intervalWelfare,
          Finset.sum_insert (fun h => absurd (hlt_lo i h) (not_lt_of_ge (b i).lo_le_hi)),
          ← Finset.add_sum_erase W _ hiW] at hopt hcand ⊢
        linarith
      · exact (hprev.2.2 W hWcomp fun j hj => Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (hWlt j hj))
          fun h => hex ⟨j, hj, h⟩).trans (List.le_of_mem_argmax List.mem_cons_self hbest)

/-- **Feasibility of `intervalDP`** ([BlumrosenNisan2007], Exercise 11.1, p. 298): the winner set
returned by `intervalDP b` is compatible (pairwise disjoint desired intervals). -/
theorem intervalDP_isCompatible [Fintype N] [DecidableEq N] (b : N → IntervalBid m) :
    IsCompatible (fun i => (b i).toSingleMindedBid) (intervalDP b) :=
  (intervalDPTable_spec b m m le_rfl).1

/-- **Optimality of `intervalDP`** ([BlumrosenNisan2007], Exercise 11.1, p. 298): `intervalDP b`
achieves social welfare at least that of every compatible winner set `W`. -/
theorem sum_le_intervalDP [Fintype N] [DecidableEq N] (b : N → IntervalBid m)
    {W : Finset N} (hW : IsCompatible (fun i => (b i).toSingleMindedBid) W) :
    ∑ i ∈ W, (b i).value ≤ ∑ i ∈ intervalDP b, (b i).value :=
  (intervalDPTable_spec b m m le_rfl).2.2 W hW (fun i _ => (b i).hi.isLt)

end IntervalDP

/-! ### Exercise 11.2: Subset dynamic programming for explicit-vector combinatorial auctions -/

section SubsetDP

variable {M : Type*}

/-- Social welfare of a raw bundle assignment `f : Fin n → Finset M` restricted to the first `k`
bidders (`i.val < k`). -/
private def partialWelfare {n : ℕ} (k : ℕ) (v : Fin n → Finset M → ℝ)
    (f : Fin n → Finset M) : ℝ :=
  ∑ i : Fin n with i.val < k, v i (f i)

private theorem partialWelfare_full {n : ℕ} (v : Fin n → Finset M → ℝ)
    (a : Allocation (Fin n) M) : partialWelfare n v a.bundle = welfare v a := by
  simp [partialWelfare, welfare]

private theorem partialWelfare_succ {n : ℕ} {k : ℕ} (hk : k < n) (v : Fin n → Finset M → ℝ)
    (f : Fin n → Finset M) :
    partialWelfare (k + 1) v f = v ⟨k, hk⟩ (f ⟨k, hk⟩) + partialWelfare k v f := by
  rw [partialWelfare, partialWelfare,
    ← Finset.sum_insert (f := fun i => v i (f i)) (a := ⟨k, hk⟩) (by simp)]
  exact Finset.sum_congr (Finset.ext fun _ => by grind [Fin.ext_iff]) fun _ _ => rfl

/-- Subset dynamic program ([BlumrosenNisan2007], Exercise 11.2, p. 298): for `k ≤ n` and an
available item subset `S`, computes a bundle assignment `Fin n → Finset M` on the first `k`
bidders maximizing `partialWelfare k v` over all pairwise-disjoint assignments inside `S`. -/
private noncomputable def subsetDP [DecidableEq M] {n : ℕ} (v : Fin n → Finset M → ℝ) :
    (k : ℕ) → k ≤ n → Finset M → (Fin n → Finset M)
  | 0, _, _ => fun _ => ∅
  | k + 1, hk, S =>
    letI := Classical.decRel (α := ℝ) (· < ·)
    let hk_lt : k < n := Nat.lt_of_succ_le hk
    let prev := subsetDP v k hk_lt.le
    let bestT := (S.powerset.toList.argmax fun T =>
      v ⟨k, hk_lt⟩ T + partialWelfare k v (prev (S \ T))).getD ∅
    fun i =>
      if i = ⟨k, hk_lt⟩ then bestT
      else if i.val < k then prev (S \ bestT) i
      else ∅

/-- Soundness and optimality invariant for `subsetDP v k hk S`. -/
private theorem subsetDP_spec [DecidableEq M] {n : ℕ} (v : Fin n → Finset M → ℝ) :
    ∀ (k : ℕ) (hk : k ≤ n) (S : Finset M),
      let f := subsetDP v k hk S
      (∀ i : Fin n, f i ⊆ S) ∧
      Pairwise (Function.onFun Disjoint f) ∧
      (∀ g : Fin n → Finset M, (∀ i : Fin n, i.val < k → g i ⊆ S) →
        (∀ i j : Fin n, i.val < k → j.val < k → i ≠ j → Disjoint (g i) (g j)) →
        partialWelfare k v g ≤ partialWelfare k v f)
  | 0, _, S =>
    ⟨fun _ => Finset.empty_subset S, fun _ _ _ => Finset.disjoint_empty_left _,
      fun _ _ _ => by simp [partialWelfare]⟩
  | k + 1, hk, S => by
    let := Classical.decRel (α := ℝ) (· < ·)
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    set prev := subsetDP v k hk_lt.le
    set score : Finset M → ℝ := fun T => v ⟨k, hk_lt⟩ T + partialWelfare k v (prev (S \ T))
    rcases hbest : S.powerset.toList.argmax score with _ | bestT
    · exact absurd (List.argmax_eq_none.1 hbest)
        (List.ne_nil_of_mem (Finset.mem_toList.2 (Finset.empty_mem_powerset S)))
    have hbest_sub : bestT ⊆ S :=
      Finset.mem_powerset.1 (Finset.mem_toList.1 (List.argmax_mem hbest))
    obtain ⟨hprev_sub, hprev_disj, _⟩ := subsetDP_spec v k hk_lt.le (S \ bestT)
    have hf_def (i : Fin n) : subsetDP v (k + 1) hk S i =
        if i = ⟨k, hk_lt⟩ then bestT else if i.val < k then prev (S \ bestT) i else ∅ := by
      simp [subsetDP, score, hbest, prev]
    refine ⟨fun i => ?_, fun i j hij => ?_, fun g hg_sub hg_disj => ?_⟩
    · rw [hf_def]
      split_ifs <;> first
        | exact hbest_sub
        | exact (hprev_sub i).trans Finset.sdiff_subset
        | exact Finset.empty_subset S
    · dsimp only [Function.onFun]
      rw [hf_def, hf_def]
      split_ifs with hi hj
      all_goals first
        | exact (hij (hi.trans hj.symm)).elim
        | exact hprev_disj hij
        | exact Finset.disjoint_empty_left _
        | exact Finset.disjoint_empty_right _
        | exact Finset.disjoint_of_subset_left (hprev_sub _) Finset.sdiff_disjoint
        | exact (Finset.disjoint_of_subset_left (hprev_sub _) Finset.sdiff_disjoint).symm
    · rw [partialWelfare_succ hk_lt, partialWelfare_succ hk_lt]
      have hpw_g := (subsetDP_spec v k hk_lt.le (S \ g ⟨k, hk_lt⟩)).2.2 g
        (fun i hi => Finset.subset_sdiff.2 ⟨hg_sub i (Nat.lt_succ_of_lt hi),
          hg_disj i ⟨k, hk_lt⟩ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k)
            (Fin.ne_of_lt (show i < ⟨k, hk_lt⟩ from hi))⟩)
        fun i j hi hj => hg_disj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj)
      have hpw_f : partialWelfare k v (subsetDP v (k + 1) hk S) =
          partialWelfare k v (prev (S \ bestT)) :=
        Finset.sum_congr rfl fun i hi => by
          simp [hf_def, Fin.ne_of_lt (show i < ⟨k, hk_lt⟩ from (Finset.mem_filter.1 hi).2),
            (Finset.mem_filter.1 hi).2]
      have hstep := List.le_of_mem_argmax
        (Finset.mem_toList.2 (Finset.mem_powerset.2 (hg_sub ⟨k, hk_lt⟩ (Nat.lt_succ_self k)))) hbest
      simp only [hf_def, ↓reduceIte, hpw_f]
      linarith

/-- The allocation returned by `subsetDP` on all `n` bidders and all items `Finset.univ`
([BlumrosenNisan2007], Exercise 11.2, p. 298). -/
noncomputable def subsetDPAllocation [DecidableEq M] [Fintype M] {n : ℕ}
    (v : Fin n → Finset M → ℝ) : Allocation (Fin n) M where
  bundle := subsetDP v n le_rfl Finset.univ
  disjoint := by
    obtain ⟨_, hdisj, _⟩ := subsetDP_spec v n le_rfl Finset.univ
    exact hdisj

/-- **Optimality of `subsetDPAllocation`** ([BlumrosenNisan2007], Exercise 11.2, p. 298): for
arbitrary real valuations `v : Fin n → Finset M → ℝ`, `subsetDPAllocation v` maximizes social
welfare over all allocations `a : Allocation (Fin n) M`. -/
theorem welfare_le_subsetDP [DecidableEq M] [Fintype M] {n : ℕ} (v : Fin n → Finset M → ℝ)
    (a : Allocation (Fin n) M) :
    welfare v a ≤ welfare v (subsetDPAllocation v) := by
  rw [← partialWelfare_full v a, ← partialWelfare_full v (subsetDPAllocation v)]
  exact (subsetDP_spec v n le_rfl Finset.univ).2.2 a.bundle
    (fun _ _ => Finset.subset_univ _) (fun _ _ _ _ hij => a.disjoint hij)

end SubsetDP

end Cslib.Algorithms.Lean.CombinatorialAuction
