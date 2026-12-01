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
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith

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
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    have hlo : max b₁.lo b₂.lo ≤ min b₁.hi b₂.hi := by
      simp only [max_le_iff, le_min_iff]
      exact ⟨⟨b₁.lo_le_hi, hnot.1⟩, ⟨hnot.2, b₂.lo_le_hi⟩⟩
    exact h ⟨le_max_left _ _, hlo.trans (min_le_left _ _)⟩
      ⟨le_max_right _ _, hlo.trans (min_le_right _ _)⟩
  · rintro (h | h) x hx₁ hx₂
    · exact not_lt_of_ge (hx₁.2.trans (h.le.trans hx₂.1))
        (lt_of_le_of_lt hx₁.2 (lt_of_lt_of_le h hx₂.1))
    · exact not_lt_of_ge (hx₂.2.trans (h.le.trans hx₁.1))
        (lt_of_le_of_lt hx₂.2 (lt_of_lt_of_le h hx₁.1))

end IntervalBid

variable {N : Type*} {m : ℕ}

/-- Total value of a winner set `W` under interval-bid profile `b`. -/
private def intervalWelfare (b : N → IntervalBid m) (W : Finset N) : ℝ :=
  ∑ i ∈ W, (b i).value

/-- Choose the candidate winner set in `cands` maximizing `intervalWelfare b`, preferring `base` on
ties. -/
private noncomputable def pickBestWinnerSet (b : N → IntervalBid m)
    (base : Finset N) (cands : List (Finset N)) : Finset N :=
  cands.foldl (fun acc W => if intervalWelfare b acc < intervalWelfare b W then W else acc) base

private theorem intervalWelfare_base_le_pickBest (b : N → IntervalBid m)
    (base : Finset N) (cands : List (Finset N)) :
    intervalWelfare b base ≤ intervalWelfare b (pickBestWinnerSet b base cands) := by
  unfold pickBestWinnerSet
  induction cands generalizing base with
  | nil => exact le_rfl
  | cons W rest ih =>
    simp only [List.foldl_cons]
    split_ifs with h
    · exact h.le.trans (ih W)
    · exact ih base

private theorem intervalWelfare_mem_le_pickBest (b : N → IntervalBid m)
    (base : Finset N) (cands : List (Finset N)) {W : Finset N} (hW : W ∈ cands) :
    intervalWelfare b W ≤ intervalWelfare b (pickBestWinnerSet b base cands) := by
  unfold pickBestWinnerSet
  induction cands generalizing base with
  | nil => cases hW
  | cons U rest ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hW with rfl | hrest
    · split_ifs with h
      · exact intervalWelfare_base_le_pickBest b W rest
      · exact (not_lt.mp h).trans (intervalWelfare_base_le_pickBest b base rest)
    · split_ifs
      · exact ih U hrest
      · exact ih base hrest

private theorem pickBestWinnerSet_spec (b : N → IntervalBid m)
    {P : Finset N → Prop} (base : Finset N) (cands : List (Finset N))
    (hbase : P base) (hcands : ∀ W ∈ cands, P W) :
    P (pickBestWinnerSet b base cands) := by
  unfold pickBestWinnerSet
  induction cands generalizing base with
  | nil => exact hbase
  | cons W rest ih =>
    simp only [List.foldl_cons]
    have hW : P W := hcands W List.mem_cons_self
    have hrest : ∀ U ∈ rest, P U := fun U hU => hcands U (List.mem_cons_of_mem W hU)
    split_ifs
    · exact ih W hW hrest
    · exact ih base hbase hrest

/-- Dynamic programming table for interval-bidder winner determination
([BlumrosenNisan2007], Exercise 11.1, p. 298). For each prefix length `t : ℕ`, `intervalDPTable b t`
is a list of length `t + 1` whose `r`-th entry (`r ≤ t`) is an optimal compatible winner set among
bidders whose intervals lie inside `{0, ..., r - 1}` (`(b i).hi.val < r`). -/
private noncomputable def intervalDPTable [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) : ℕ → List (Finset N)
  | 0 => [∅]
  | t + 1 =>
    let tbl := intervalDPTable b t
    let prev := tbl.getD t ∅
    let ending := (Finset.univ.toList.filter fun i => (b i).hi.val = t).map fun i =>
      insert i (tbl.getD (b i).lo.val ∅)
    tbl ++ [pickBestWinnerSet b prev ending]

/-- The exact dynamic program for single-minded interval bidders ([BlumrosenNisan2007],
Exercise 11.1, p. 298): returns an optimal compatible set of winning bidders for item set
`Fin m`. -/
noncomputable def intervalDP [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) : Finset N :=
  (intervalDPTable b m).getD m ∅

private theorem length_intervalDPTable [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) (t : ℕ) :
    (intervalDPTable b t).length = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [intervalDPTable, ih]

private theorem intervalDPTable_getD_of_le [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) {r t : ℕ} (hrt : r ≤ t) :
    (intervalDPTable b (t + 1)).getD r ∅ = (intervalDPTable b t).getD r ∅ := by
  have hlt : r < (intervalDPTable b t).length := by
    rw [length_intervalDPTable]
    omega
  simp only [intervalDPTable, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]

private theorem intervalDPTable_getD_self [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) (t : ℕ) :
    (intervalDPTable b (t + 1)).getD (t + 1) ∅ =
      pickBestWinnerSet b ((intervalDPTable b t).getD t ∅)
        ((Finset.univ.toList.filter fun i => (b i).hi.val = t).map fun i =>
          insert i ((intervalDPTable b t).getD (b i).lo.val ∅)) := by
  have hlen : (intervalDPTable b t).length = t + 1 := length_intervalDPTable b t
  simp only [intervalDPTable, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  rfl

/-- Soundness and optimality invariant for every prefix entry `r ≤ t` of `intervalDPTable b t`. -/
private theorem intervalDPTable_spec [Fintype N] [DecidableEq N]
    (b : N → IntervalBid m) (t : ℕ) :
    ∀ r ≤ t,
      let opt := (intervalDPTable b t).getD r ∅
      IsCompatible (fun i => (b i).toSingleMindedBid) opt ∧
      (∀ i ∈ opt, (b i).hi.val < r) ∧
      (∀ W : Finset N, IsCompatible (fun i => (b i).toSingleMindedBid) W →
        (∀ i ∈ W, (b i).hi.val < r) → intervalWelfare b W ≤ intervalWelfare b opt) := by
  induction t with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := Nat.le_zero.mp hr
    refine ⟨by simp [IsCompatible, intervalDPTable], by simp [intervalDPTable], ?_⟩
    intro W _ hW
    have hWe : W = ∅ := Finset.eq_empty_of_forall_notMem fun i hi => Nat.not_lt_zero _ (hW i hi)
    simp [hWe, intervalWelfare, intervalDPTable]
  | succ t ih =>
    intro r hr
    rcases hr.lt_or_eq with hlt | rfl
    · have hrt : r ≤ t := Nat.lt_succ_iff.mp hlt
      simpa only [intervalDPTable_getD_of_le b hrt] using ih r hrt
    · rw [intervalDPTable_getD_self b t]
      set prev := (intervalDPTable b t).getD t ∅
      set cands := (Finset.univ.toList.filter fun i => (b i).hi.val = t).map fun i =>
        insert i ((intervalDPTable b t).getD (b i).lo.val ∅)
      have hprev := ih t le_rfl
      have hvalid : ∀ U ∈ cands,
          IsCompatible (fun i => (b i).toSingleMindedBid) U ∧
          (∀ j ∈ U, (b j).hi.val < t + 1) := by
        intro U hU
        rcases List.mem_map.mp hU with ⟨i, hi_filt, rfl⟩
        have hhi : (b i).hi.val = t := of_decide_eq_true (List.mem_filter.mp hi_filt).2
        have hlo_le : (b i).lo.val ≤ t := hhi ▸ (b i).lo_le_hi
        obtain ⟨hcomp_lo, hlt_lo, _⟩ := ih (b i).lo.val hlo_le
        refine ⟨?_, ?_⟩
        · intro x hx y hy hxy
          rcases Finset.mem_insert.mp hx with rfl | hx' <;>
            rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact (hxy rfl).elim
          · exact (IntervalBid.disjoint_bundle_iff (b x) (b y)).2 (Or.inr (hlt_lo y hy'))
          · exact (IntervalBid.disjoint_bundle_iff (b x) (b y)).2 (Or.inl (hlt_lo x hx'))
          · exact hcomp_lo hx' hy' hxy
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · omega
          · exact lt_of_lt_of_le (hlt_lo j hj') (by omega)
      refine ⟨?_, ?_, ?_⟩
      · exact pickBestWinnerSet_spec b prev cands hprev.1 (fun U hU => (hvalid U hU).1)
      · exact pickBestWinnerSet_spec b prev cands
          (fun j hj => lt_trans (hprev.2.1 j hj) (Nat.lt_succ_self t))
          (fun U hU => (hvalid U hU).2)
      · intro W hWcomp hWlt
        by_cases hex : ∃ i ∈ W, (b i).hi.val = t
        · obtain ⟨i, hiW, hhi⟩ := hex
          have hlo_le : (b i).lo.val ≤ t := hhi ▸ (b i).lo_le_hi
          have hW'_comp : IsCompatible (fun j => (b j).toSingleMindedBid) (W.erase i) :=
            hWcomp.subset (Finset.coe_subset.mpr (Finset.erase_subset i W))
          have hW'_lt : ∀ j ∈ W.erase i, (b j).hi.val < (b i).lo.val := by
            intro j hj
            have ⟨hji, hjW⟩ := Finset.mem_erase.mp hj
            have hdisj := (IntervalBid.disjoint_bundle_iff (b i) (b j)).1
              (hWcomp hiW hjW hji.symm)
            rcases hdisj with h1 | h2
            · have hj_lt : (b j).hi.val < t + 1 := hWlt j hjW
              have hj_lo_le : (b j).lo.val ≤ (b j).hi.val := (b j).lo_le_hi
              have : t < (b j).lo.val := hhi ▸ h1
              omega
            · exact h2
          obtain ⟨_, hlt_lo, hopt_lo⟩ := ih (b i).lo.val hlo_le
          set optLo := (intervalDPTable b t).getD (b i).lo.val ∅
          have hi_notMem : i ∉ optLo := by
            intro hmem
            have hlt := hlt_lo i hmem
            have : (b i).lo.val ≤ (b i).hi.val := (b i).lo_le_hi
            omega
          have hcand_mem : insert i optLo ∈ cands := by
            refine List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨?_, decide_eq_true hhi⟩, rfl⟩
            exact Finset.mem_toList.mpr (Finset.mem_univ i)
          have hW_split : intervalWelfare b W = (b i).value + intervalWelfare b (W.erase i) := by
            unfold intervalWelfare
            exact (Finset.add_sum_erase W (fun j => (b j).value) hiW).symm
          have hcand_split : intervalWelfare b (insert i optLo) =
              (b i).value + intervalWelfare b optLo := by
            unfold intervalWelfare
            exact Finset.sum_insert hi_notMem
          calc intervalWelfare b W
              = (b i).value + intervalWelfare b (W.erase i) := hW_split
            _ ≤ (b i).value + intervalWelfare b optLo :=
                add_le_add_right (hopt_lo (W.erase i) hW'_comp hW'_lt) _
            _ = intervalWelfare b (insert i optLo) := hcand_split.symm
            _ ≤ intervalWelfare b (pickBestWinnerSet b prev cands) :=
                intervalWelfare_mem_le_pickBest b prev cands hcand_mem
        · push Not at hex
          have hWlt' : ∀ j ∈ W, (b j).hi.val < t := fun j hj =>
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (hWlt j hj)) (hex j hj)
          exact (hprev.2.2 W hWcomp hWlt').trans (intervalWelfare_base_le_pickBest b prev cands)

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

private theorem partialWelfare_zero {n : ℕ} (v : Fin n → Finset M → ℝ)
    (f : Fin n → Finset M) : partialWelfare 0 v f = 0 := by
  simp [partialWelfare]

private theorem partialWelfare_full {n : ℕ} (v : Fin n → Finset M → ℝ)
    (a : Allocation (Fin n) M) : partialWelfare n v a.bundle = welfare v a := by
  unfold partialWelfare welfare
  congr 1
  ext i
  simp

private theorem partialWelfare_succ {n : ℕ} {k : ℕ} (hk : k < n) (v : Fin n → Finset M → ℝ)
    (f : Fin n → Finset M) :
    partialWelfare (k + 1) v f = v ⟨k, hk⟩ (f ⟨k, hk⟩) + partialWelfare k v f := by
  unfold partialWelfare
  have hfilt : (Finset.univ.filter fun i : Fin n => i.val < k + 1) =
      insert (⟨k, hk⟩ : Fin n) (Finset.univ.filter fun i : Fin n => i.val < k) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [hfilt, Finset.sum_insert]
  simp

/-- Choose a subset `T ⊆ S` maximizing `score T`. -/
private noncomputable def argmaxSubset (S : Finset M) (score : Finset M → ℝ) : Finset M :=
  (S.powerset.toList).foldl (fun best T => if score best < score T then T else best) ∅

private theorem argmaxSubset_subset (S : Finset M) (score : Finset M → ℝ) :
    argmaxSubset S score ⊆ S := by
  unfold argmaxSubset
  have hmem : ∀ (l : List (Finset M)) (base : Finset M), base ⊆ S → (∀ T ∈ l, T ⊆ S) →
      l.foldl (fun best T => if score best < score T then T else best) base ⊆ S := by
    intro l
    induction l with
    | nil => intro base hbase _; exact hbase
    | cons T rest ih =>
      intro base hbase hrest
      simp only [List.foldl_cons]
      split_ifs
      · exact ih T (hrest T List.mem_cons_self) fun U hU => hrest U (List.mem_cons_of_mem T hU)
      · exact ih base hbase fun U hU => hrest U (List.mem_cons_of_mem T hU)
  exact hmem _ ∅ (Finset.empty_subset S) fun T hT =>
    Finset.mem_powerset.mp (Finset.mem_toList.mp hT)

private theorem score_le_argmaxSubset (S : Finset M) (score : Finset M → ℝ)
    {T : Finset M} (hTS : T ⊆ S) :
    score T ≤ score (argmaxSubset S score) := by
  unfold argmaxSubset
  have hbase_le : ∀ (l : List (Finset M)) (base : Finset M),
      score base ≤
        score (l.foldl (fun best U => if score best < score U then U else best) base) := by
    intro l
    induction l with
    | nil => intro base; exact le_rfl
    | cons U rest ih =>
      intro base
      simp only [List.foldl_cons]
      split_ifs with h
      · exact h.le.trans (ih U)
      · exact ih base
  have hmem_le : ∀ (l : List (Finset M)) (base : Finset M), T ∈ l →
      score T ≤ score (l.foldl (fun best U => if score best < score U then U else best) base) := by
    intro l
    induction l with
    | nil => intro _ h; cases h
    | cons U rest ih =>
      intro base h
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp h with rfl | hrest
      · split_ifs with hlt
        · exact hbase_le rest T
        · exact (not_lt.mp hlt).trans (hbase_le rest base)
      · split_ifs
        · exact ih U hrest
        · exact ih base hrest
  exact hmem_le _ ∅ (Finset.mem_toList.mpr (Finset.mem_powerset.mpr hTS))

/-- Subset dynamic program ([BlumrosenNisan2007], Exercise 11.2, p. 298): for `k ≤ n` and an
available item subset `S`, computes a bundle assignment `Fin n → Finset M` on the first `k`
bidders maximizing `partialWelfare k v` over all pairwise-disjoint assignments inside `S`. -/
private noncomputable def subsetDP [DecidableEq M] {n : ℕ} (v : Fin n → Finset M → ℝ) :
    (k : ℕ) → k ≤ n → Finset M → (Fin n → Finset M)
  | 0, _, _ => fun _ => ∅
  | k + 1, hk, S =>
    let hk_lt : k < n := Nat.lt_of_succ_le hk
    let prev := subsetDP v k hk_lt.le
    let bestT := argmaxSubset S fun T =>
      v ⟨k, hk_lt⟩ T + partialWelfare k v (prev (S \ T))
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
        partialWelfare k v g ≤ partialWelfare k v f) := by
  intro k
  induction k with
  | zero =>
    intro hk S
    refine ⟨fun _ => Finset.empty_subset S, fun _ _ _ => Finset.disjoint_empty_left _, ?_⟩
    intro g _ _
    simp [partialWelfare_zero]
  | succ k ih =>
    intro hk S
    have hk_lt : k < n := Nat.lt_of_succ_le hk
    set prev := subsetDP v k hk_lt.le
    set score : Finset M → ℝ := fun T => v ⟨k, hk_lt⟩ T + partialWelfare k v (prev (S \ T))
    set bestT := argmaxSubset S score
    have hbest_sub : bestT ⊆ S := argmaxSubset_subset S score
    obtain ⟨hprev_sub, hprev_disj, hprev_opt⟩ := ih hk_lt.le (S \ bestT)
    have hf_def : subsetDP v (k + 1) hk S = fun i : Fin n =>
        if i = ⟨k, hk_lt⟩ then bestT else if i.val < k then prev (S \ bestT) i else ∅ := rfl
    have hdisj_best : ∀ i : Fin n, Disjoint (prev (S \ bestT) i) bestT := fun i =>
      Finset.disjoint_of_subset_left (hprev_sub i) Finset.sdiff_disjoint
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hf_def]
      dsimp only
      split_ifs
      · exact hbest_sub
      · exact (hprev_sub i).trans Finset.sdiff_subset
      · exact Finset.empty_subset S
    · intro i j hij
      rw [hf_def]
      dsimp only [Function.onFun]
      by_cases hi : i = ⟨k, hk_lt⟩ <;> by_cases hj : j = ⟨k, hk_lt⟩
      · exact (hij (hi.trans hj.symm)).elim
      · simp only [hi, hj, ↓reduceIte]
        split_ifs
        · exact (hdisj_best j).symm
        · exact Finset.disjoint_empty_right _
      · simp only [hi, hj, ↓reduceIte]
        split_ifs
        · exact hdisj_best i
        · exact Finset.disjoint_empty_left _
      · simp only [hi, hj, ↓reduceIte]
        split_ifs
        · exact hprev_disj hij
        · exact Finset.disjoint_empty_right _
        · exact Finset.disjoint_empty_left _
        · exact Finset.disjoint_empty_left _
    · intro g hg_sub hg_disj
      rw [partialWelfare_succ hk_lt v g, partialWelfare_succ hk_lt v (subsetDP v (k + 1) hk S)]
      have hgk_sub : g ⟨k, hk_lt⟩ ⊆ S := hg_sub ⟨k, hk_lt⟩ (Nat.lt_succ_self k)
      have hg_sdiff : ∀ i : Fin n, i.val < k → g i ⊆ S \ g ⟨k, hk_lt⟩ := by
        intro i hi
        refine Finset.subset_sdiff.mpr ⟨hg_sub i (Nat.lt_succ_of_lt hi), ?_⟩
        refine hg_disj i ⟨k, hk_lt⟩ (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self k) ?_
        intro heq
        have : i.val = k := congrArg Fin.val heq
        omega
      obtain ⟨_, _, hprev_g_opt⟩ := ih hk_lt.le (S \ g ⟨k, hk_lt⟩)
      have hpw_g : partialWelfare k v g ≤ partialWelfare k v (prev (S \ g ⟨k, hk_lt⟩)) :=
        hprev_g_opt g hg_sdiff fun i j hi hj hij =>
          hg_disj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hij
      have hpw_f : partialWelfare k v (subsetDP v (k + 1) hk S) =
          partialWelfare k v (prev (S \ bestT)) := by
        unfold partialWelfare
        refine Finset.sum_congr rfl fun i hi => ?_
        have hik : i.val < k := (Finset.mem_filter.mp hi).2
        have hne : i ≠ ⟨k, hk_lt⟩ := fun h => by
          have : i.val = k := congrArg Fin.val h
          omega
        simp [hf_def, hne, hik]
      have hf_k : subsetDP v (k + 1) hk S ⟨k, hk_lt⟩ = bestT := by simp [hf_def]
      rw [hf_k, hpw_f]
      have hstep : score (g ⟨k, hk_lt⟩) ≤ score bestT :=
        score_le_argmaxSubset S score hgk_sub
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
  obtain ⟨_, _, hopt⟩ := subsetDP_spec v n le_rfl Finset.univ
  exact hopt a.bundle
    (fun _ _ => Finset.subset_univ _)
    (fun _ _ _ _ hij => a.disjoint hij)

end SubsetDP

end Cslib.Algorithms.Lean.CombinatorialAuction
