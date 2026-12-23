/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Finset.Rank
public import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Fin
import CslibFrontier.Foundations.Data.Finset.OrderGlue

/-!
# Ranks and regular samples for Cole's parallel merge

A rank counts entries strictly below a query. The corresponding array index
is zero-based. Samples are measured from the right, as in [Cole1988], §2.
Interval counts use the difference of strict ranks, so the left endpoint
belongs to the interval and the right endpoint is excluded.

## Main results

* `rank_sample` computes a sample rank from the full rank, size and stride.
* `density_merge_sample` shows that merging two disjoint streams and sampling
  every fourth entry preserves the interval growth bound `new ≤ 2 * old + 4`.
-/

public section

namespace Cslib.Algorithms.Cole

open Finset (orderedRank orderedRank_mono orderedRank_le_card)
open ForMathlib.Finset (card_filter_lt_orderEmbOfFin)

variable {α : Type*} [LinearOrder α]

/-- A member precedes a query exactly when its rank precedes the query's rank. -/
theorem rank_lt_iff {entries : Finset α} {x y : α} (member : x ∈ entries) :
    orderedRank entries x < orderedRank entries y ↔ x < y := by
  refine ⟨fun h => lt_of_not_ge fun le => h.not_ge (entries.orderedRank_mono le), fun h => ?_⟩
  refine lt_of_le_of_ne (entries.orderedRank_mono h.le) fun eq => ?_
  exact Set.disjoint_left.mp ((Finset.orderedRank_eq_iff_disjoint_Ico h.le).mp eq)
    member ⟨le_rfl, h⟩

/-- Precisely the positions before the strict rank contain smaller entries. -/
theorem entry_lt_iff (entries : Finset α) (query : α) (i : Fin entries.card) :
    entries.orderEmbOfFin rfl i < query ↔ i.val < orderedRank entries query := by
  rw [← rank_lt_iff (Finset.orderEmbOfFin_mem entries rfl i), orderedRank,
    card_filter_lt_orderEmbOfFin]

/-- Merge ranks add when the two input arrays have distinct entries. -/
theorem rank_union {left right : Finset α} (disjoint : Disjoint left right) (query : α) :
    orderedRank (left ∪ right) query = orderedRank left query + orderedRank right query := by
  simp only [orderedRank, Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

/-- Zero-based location of a selected sample entry, indexed from the left. -/
@[expose] def sampleIndex (size stride : ℕ) (positive : 0 < stride)
    (i : Fin (size / stride)) : Fin size :=
  ⟨size - (size / stride - i.val) * stride, by
    have h := Nat.mul_pos (Nat.sub_pos_of_lt i.isLt) positive
    have sz := Nat.zero_lt_of_lt ((Nat.div_le_self size stride).trans_lt' i.isLt)
    exact Nat.sub_lt sz h⟩

private theorem sampleIndex_strictMono (size stride : ℕ) (positive : 0 < stride) :
    StrictMono (sampleIndex size stride positive) := by
  intro i j lt
  have hi := i.isLt
  have hj := j.isLt
  have h : size / stride - j.val < size / stride - i.val := by
    change i.val < j.val at lt
    omega
  have near := Nat.mul_lt_mul_of_pos_right h positive
  have bound := (Nat.mul_le_mul_right stride (Nat.sub_le (size / stride) i.val)).trans
    (Nat.div_mul_le_self size stride)
  change size - (size / stride - i.val) * stride < size - (size / stride - j.val) * stride
  omega

/-- Every stride-th entry measured from the right edge of the sorted array. -/
def sample (entries : Finset α) (stride : ℕ) (positive : 0 < stride) : Finset α :=
  Finset.univ.map ((⟨sampleIndex entries.card stride positive,
    (sampleIndex_strictMono _ _ positive).injective⟩ :
      Fin (entries.card / stride) ↪ Fin entries.card).trans (entries.orderEmbOfFin rfl).toEmbedding)

theorem sample_subset (entries : Finset α) (d : ℕ) (positive : 0 < d) :
    sample entries d positive ⊆ entries := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
  exact Finset.orderEmbOfFin_mem entries rfl (sampleIndex entries.card d positive i)

theorem sample_card (entries : Finset α) (stride : ℕ) (positive : 0 < stride) :
    (sample entries stride positive).card = entries.card / stride := by
  simp [sample]

/-- Location of a sample entry after the unsampled initial slots. -/
theorem sampleIndex_val (size stride : ℕ) (positive : 0 < stride)
    (i : Fin (size / stride)) :
    (sampleIndex size stride positive i).val =
      size - (size / stride) * stride + i.val * stride := by
  have fits := Nat.div_mul_le_self size stride
  have lt := i.isLt
  have offset := Nat.mul_le_mul_right stride lt.le
  simp only [sampleIndex, Nat.mul_sub_right_distrib]
  omega

/-- The sorted sample view reads an arithmetic progression of source slots. -/
theorem sample_entry {entries : Finset α} {size stride : ℕ} (length : entries.card = size)
    (positive : 0 < stride) (i : Fin (size / stride)) :
    (sample entries stride positive).orderEmbOfFin (by rw [sample_card, length]) i =
      entries.orderEmbOfFin length (sampleIndex size stride positive i) := by
  subst size
  have indexing : StrictMono fun j : Fin (entries.card / stride) =>
      entries.orderEmbOfFin rfl (sampleIndex entries.card stride positive j) :=
    (entries.orderEmbOfFin rfl).strictMono.comp (sampleIndex_strictMono _ _ positive)
  apply congrFun (Finset.orderEmbOfFin_unique _ ?_ indexing).symm
  intro j
  exact Finset.mem_map.mpr ⟨j, Finset.mem_univ _, rfl⟩

/-- Computing a sample rank from an original-array rank uses only word arithmetic. -/
theorem rank_sample (entries : Finset α) (stride : ℕ) (positive : 0 < stride) (query : α) :
    orderedRank (sample entries stride positive) query =
      entries.card / stride - (entries.card - orderedRank entries query) / stride := by
  let size := entries.card
  let before := orderedRank entries query
  have bound : before ≤ size := orderedRank_le_card entries query
  have index (i : Fin (size / stride)) : (sampleIndex size stride positive i).val < before ↔
      i.val < size / stride - (size - before) / stride := by
    have stored := i.isLt
    have offset : (size / stride - i.val) * stride ≤ size :=
      (Nat.mul_le_mul_right stride (Nat.sub_le _ _)).trans (Nat.div_mul_le_self _ _)
    have eq :
        (size - before) / stride < size / stride - i.val ↔
          size - before < (size / stride - i.val) * stride :=
      Nat.div_lt_iff_lt_mul positive
    change size - (size / stride - i.val) * stride < before ↔ _
    omega
  have cut : (size / stride - (size - before) / stride) ≤ size / stride := Nat.sub_le _ _
  change ((sample entries stride positive).filter (· < query)).card =
    size / stride - (size - before) / stride
  rw [sample, Finset.filter_map, Finset.card_map]
  change (Finset.univ.filter fun i =>
    entries.orderEmbOfFin rfl (sampleIndex size stride positive i) < query).card = _
  simp only [entry_lt_iff]
  change (Finset.univ.filter fun i => (sampleIndex size stride positive i).val < before).card = _
  simp only [index]
  rw [Fin.card_filter_val_lt, min_eq_right cut]

/-- The number of entries in the half-open interval from the lower query to
the upper query. -/
@[expose] def intervalCount (entries : Finset α) (low high : α) : ℕ :=
  orderedRank entries high - orderedRank entries low

theorem intervalCount_union {left right : Finset α} (disjoint : Disjoint left right)
    {low high : α} (ordered : low ≤ high) :
    intervalCount (left ∪ right) low high =
      intervalCount left low high + intervalCount right low high := by
  have hl := orderedRank_mono left ordered
  have hr := orderedRank_mono right ordered
  simp only [intervalCount, rank_union disjoint]
  omega

/-- Rescaling a regular sample's interval count differs from the full count
by at most one stride minus one, including at the ends of the array. -/
theorem intervalCount_sample (entries : Finset α) (stride : ℕ) (positive : 0 < stride)
    {low high : α} (ordered : low ≤ high) :
    stride * intervalCount (sample entries stride positive) low high ≤
      intervalCount entries low high + (stride - 1) ∧
    intervalCount entries low high ≤
      stride * intervalCount (sample entries stride positive) low high + (stride - 1) := by
  have mono := orderedRank_mono entries ordered
  have lo := orderedRank_le_card entries low
  have hi := orderedRank_le_card entries high
  let l := entries.card - orderedRank entries low
  let h := entries.card - orderedRank entries high
  have less : h ≤ l := by dsimp [l, h]; omega
  have den : l / stride ≤ entries.card / stride := Nat.div_le_div_right (Nat.sub_le _ _)
  have quo : h / stride ≤ l / stride := Nat.div_le_div_right less
  have lowEq := Nat.mod_add_div l stride
  have highEq := Nat.mod_add_div h stride
  have lowMod := Nat.mod_lt l positive
  have highMod := Nat.mod_lt h positive
  have diff : intervalCount entries low high = l - h := by dsimp [intervalCount, l, h]; omega
  have scaled : stride * intervalCount (sample entries stride positive) low high =
      stride * (l / stride) - stride * (h / stride) := by
    rw [intervalCount, rank_sample, rank_sample]
    change stride * (entries.card / stride - h / stride - (entries.card / stride - l / stride)) = _
    have eq : entries.card / stride - h / stride - (entries.card / stride - l / stride) =
        l / stride - h / stride := by omega
    rw [eq, Nat.mul_sub_left_distrib]
  rw [scaled, diff]
  omega

/-- The interval-count invariant used to advance two successive generations
of samples. It implies a constant-size search window between neighboring keys. -/
@[expose] def HasDensity (old new : Finset α) : Prop :=
  ∀ ⦃low high⦄, low ≤ high → intervalCount new low high ≤ 2 * intervalCount old low high + 4

/-- When both input sample streams grow, merging and sampling by four preserves
the interval growth bound. The additive four allows arbitrary half-open cuts. -/
theorem density_merge_sample {left right nextLeft nextRight : Finset α}
    (disjoint : Disjoint left right) (nextDisjoint : Disjoint nextLeft nextRight)
    (leftDensity : HasDensity left nextLeft) (rightDensity : HasDensity right nextRight) :
    HasDensity (sample (left ∪ right) 4 (by decide))
      (sample (nextLeft ∪ nextRight) 4 (by decide)) := by
  intro low high ordered
  have hl := leftDensity ordered
  have hr := rightDensity ordered
  have oldSample := (intervalCount_sample (left ∪ right) 4 (by decide) ordered).2
  have newSample := (intervalCount_sample (nextLeft ∪ nextRight) 4 (by decide) ordered).1
  rw [intervalCount_union disjoint ordered] at oldSample
  rw [intervalCount_union nextDisjoint ordered] at newSample
  omega

end Cslib.Algorithms.Cole
