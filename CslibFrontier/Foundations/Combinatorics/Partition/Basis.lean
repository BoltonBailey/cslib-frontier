/-
Copyright (c) 2026 Jiahao Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jiahao Zhang
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Combinatorics/Enumerative/Partition/Glaisher.lean`)

public import CslibFrontier.Foundations.Combinatorics.Young.SuccessiveRanks
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.PiTopology
import CslibFrontier.Foundations.Combinatorics.Partition.RestrictedCount
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Interval

/-!
# Basis partitions

The *rank vector* of a partition `π` of `n` is the list of its successive ranks `π_k - π'_k` for
`1 ≤ k ≤ d`, where `π'` is the conjugate partition and `d` is the side of the Durfee square
(`YoungDiagram.successiveRanks`). A partition is a *basis partition* if its size is the least among
all partitions with the same rank vector; rank vectors of different lengths are different. This is
the definition of Nolan, Savage and Wilf [NolanSavageWilf1998, §1, pp. 1–2], who follow Gupta: the
ranks run up to the side of the Durfee square, sizes are compared over partitions of every size,
and the empty partition is a basis partition. [Andrews2021, §3, p. 76] does not state a definition
and uses only the generating function; [OEISA066447] supplies the counts checked in the tests.

We show that every list of integers is the rank vector of exactly one basis partition (Gupta's
theorem, [NolanSavageWilf1998, Theorem 1, p. 2]), and that the number `B n` of basis partitions of
`n` has the generating function
$$\sum_{n \ge 0} B(n) q^n = \sum_{d \ge 0} q^{d^2} \prod_{k=1}^{d} \frac{1 + q^k}{1 - q^k}.$$
The summand for a fixed Durfee side `d` is [NolanSavageWilf1998, Corollary 2, eq. (3), p. 4], and
the sum over `d` is [Andrews2021, eq. (3.6), p. 76], which attributes it to them. They derive the
summand from a bijection of Gupta; the proof here counts differences of ranks instead. A basis
partition with Durfee side `d` is determined by the differences `δ_k = r_k - r_{k+1}` of its
consecutive ranks (with `r_{d+1} = 0`), any tuple `δ ∈ ℤ^d` occurs, and the partition has
`d² + ∑_k k |δ_k|` cells (`YoungDiagram.card_basisDiagram`). The number of `δ` with
`∑_k k |δ_k| = m` is the coefficient of `q^m` in `∏_{k ≤ d} (1 + q^k) / (1 - q^k)`.

`Cslib.ForMathlib.Nat.Partition.basisCount` computes `B n` by a recursion that the kernel can
evaluate (`Cslib.ForMathlib.Nat.Partition.card_basisPartitions`).

## Main definitions

* `Cslib.ForMathlib.Nat.Partition.rankVector`: the list of successive ranks of a partition.
* `Cslib.ForMathlib.Nat.Partition.IsBasis`: the partition is a basis partition.
* `Cslib.ForMathlib.Nat.Partition.basisPartitions`: the finset of basis partitions of `n`.
* `Cslib.ForMathlib.Nat.Partition.basisCount`: a computable count of the basis partitions of `n`.

## Main results

* `Cslib.ForMathlib.Nat.Partition.isBasis_iff`: a partition is a basis partition exactly when its
  Young diagram is `YoungDiagram.ofSuccessiveRanks` of its rank vector.
* `Cslib.ForMathlib.Nat.Partition.existsUnique_isBasis`: every rank vector has exactly one basis
  partition.
* `Cslib.ForMathlib.Nat.Partition.card_basisPartitions`: `#(basisPartitions n) = basisCount n`.
* `Cslib.ForMathlib.Nat.Partition.hasSum_basisPartitions`: the generating function of basis
  partitions.

## References

* [J. M. Nolan, C. D. Savage, H. S. Wilf, *Basis partitions*][NolanSavageWilf1998]
* [G. E. Andrews, *Partition identities for two-color partitions*][Andrews2021]
* [OEIS, *Number of basis partitions (or basic partitions) of n*][OEISA066447]
-/

public section

open Finset PowerSeries YoungDiagram Nat.Partition Cslib.ForMathlib.PowerSeries
open scoped PowerSeries.WithPiTopology

namespace Cslib.ForMathlib.Nat.Partition

variable {n : ℕ}

/-- The rank vector of `p`: the list of its successive ranks `π_k - π'_k` for `1 ≤ k ≤ d`, where
`π_k` is the `k`-th largest part of `p`, `π'_k` the `k`-th largest part of its conjugate, and `d`
the side of its Durfee square. These are the successive ranks of its Young diagram, whose rows have
the lengths `π_1 ≥ π_2 ≥ ⋯`. -/
def rankVector (p : n.Partition) : List ℤ :=
  (ofPartition p).successiveRanks

/-- `p` is a basis partition [NolanSavageWilf1998, §1, pp. 1–2]: no partition with the same rank
vector, whatever its size, is smaller. -/
def IsBasis (p : n.Partition) : Prop :=
  ∀ ⦃m : ℕ⦄ (q : m.Partition), rankVector q = rankVector p → n ≤ m

theorem length_rankVector (p : n.Partition) : (rankVector p).length = (ofPartition p).durfeeSide :=
  length_successiveRanks

theorem rankVector_toPartition {μ : YoungDiagram} (h : μ.card = n) :
    rankVector (μ.toPartition h) = μ.successiveRanks := by
  rw [rankVector, ofPartition_toPartition]

/-- A partition is a basis partition exactly when its diagram is the diagram with the fewest cells
for its rank vector. -/
theorem isBasis_iff {p : n.Partition} :
    IsBasis p ↔ ofPartition p = ofSuccessiveRanks (rankVector p) := by
  refine ⟨fun h => eq_ofSuccessiveRanks_of_card_le rfl ?_, fun h m q hq => ?_⟩
  · have := h ((ofSuccessiveRanks (rankVector p)).toPartition rfl)
      (by rw [rankVector_toPartition, successiveRanks_ofSuccessiveRanks])
    rwa [card_ofPartition]
  · have := card_ofSuccessiveRanks_le (ν := ofPartition q) hq
    rwa [← h, card_ofPartition, card_ofPartition] at this

private theorem sigma_eq_of_ofPartition_eq {m m' : ℕ} {q : m.Partition} {q' : m'.Partition}
    (h : ofPartition q = ofPartition q') : (⟨m, q⟩ : (n : ℕ) × n.Partition) = ⟨m', q'⟩ := by
  obtain rfl : m = m' := by
    have := card_ofPartition q
    rw [h, card_ofPartition] at this
    exact this.symm
  obtain rfl : q = q' := equivPartition.symm.injective (Subtype.ext h)
  rfl

/-- Every list of integers is the rank vector of exactly one basis partition. The uniqueness of the
partition of least size is Gupta's theorem [NolanSavageWilf1998, Theorem 1, p. 2]. -/
theorem existsUnique_isBasis (ρ : List ℤ) :
    ∃! p : (n : ℕ) × n.Partition, rankVector p.2 = ρ ∧ IsBasis p.2 := by
  have hρ : rankVector ((ofSuccessiveRanks ρ).toPartition rfl) = ρ := by
    rw [rankVector_toPartition, successiveRanks_ofSuccessiveRanks]
  refine ⟨⟨_, (ofSuccessiveRanks ρ).toPartition rfl⟩, ⟨hρ, isBasis_iff.mpr ?_⟩, ?_⟩
  · rw [ofPartition_toPartition, hρ]
  · rintro ⟨m, q⟩ ⟨hq, hb⟩
    have h := isBasis_iff.mp hb
    dsimp only at hq
    rw [hq] at h
    exact sigma_eq_of_ofPartition_eq (h.trans (ofPartition_toPartition rfl).symm)

open scoped Classical in
/-- The basis partitions of `n`. Their number is `Cslib.ForMathlib.Nat.Partition.basisCount n`
(`Cslib.ForMathlib.Nat.Partition.card_basisPartitions`). -/
noncomputable def basisPartitions (n : ℕ) : Finset n.Partition :=
  {p | IsBasis p}

@[simp]
theorem mem_basisPartitions {p : n.Partition} : p ∈ basisPartitions n ↔ IsBasis p := by
  simp [basisPartitions]

/-- `gapCount d m` is the number of tuples `δ ∈ ℤ^d` with `∑_{k < d} (k + 1) |δ k| = m`, the
coefficient of `q^m` in `∏_{k ≤ d} (1 + q^k) / (1 - q^k)`. The last entry contributes
`(d + 1) |δ d| = j` cells, which has one solution for `j = 0`, two when `d + 1` divides `j > 0`, and
none otherwise. -/
@[expose] def gapCount : ℕ → ℕ → ℕ
  | 0, m => if m = 0 then 1 else 0
  | d + 1, m => ∑ j ∈ range (m + 1),
      if j = 0 then gapCount d m else if (d + 1) ∣ j then 2 * gapCount d (m - j) else 0

/-- The number of basis partitions of `n` (`Cslib.ForMathlib.Nat.Partition.card_basisPartitions`):
those with Durfee side `d` have `n - d²` cells outside the Durfee square, counted by
`gapCount d (n - d²)`. -/
@[expose] def basisCount (n : ℕ) : ℕ :=
  ∑ d ∈ range (n + 1), if d * d ≤ n then gapCount d (n - d * d) else 0

/-- The tuples `δ ∈ ℤ^d` with `∑_{k < d} (k + 1) |δ k| = m` (`mem_gapTuples`). -/
private def gapTuples (d m : ℕ) : Finset (Fin d → ℤ) :=
  {δ ∈ Fintype.piFinset fun _ => Icc (-(m : ℤ)) m | ∑ k : Fin d, ((k : ℕ) + 1) * (δ k).natAbs = m}

private theorem mem_gapTuples {d m : ℕ} {δ : Fin d → ℤ} :
    δ ∈ gapTuples d m ↔ ∑ k : Fin d, ((k : ℕ) + 1) * (δ k).natAbs = m := by
  refine ⟨fun h => (mem_filter.mp h).2,
    fun h => mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, h⟩⟩
  have h1 : ((k : ℕ) + 1) * (δ k).natAbs ≤ m := by
    rw [← h]
    exact single_le_sum (f := fun k : Fin d => ((k : ℕ) + 1) * (δ k).natAbs)
      (fun _ _ => Nat.zero_le _) (mem_univ k)
  have h2 : (δ k).natAbs ≤ ((k : ℕ) + 1) * (δ k).natAbs := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  rw [mem_Icc]
  omega

private theorem sum_snoc {d : ℕ} (δ : Fin d → ℤ) (x : ℤ) :
    ∑ k : Fin (d + 1), ((k : ℕ) + 1) * ((Fin.snoc δ x : Fin (d + 1) → ℤ) k).natAbs =
      ∑ k : Fin d, ((k : ℕ) + 1) * (δ k).natAbs + (d + 1) * x.natAbs := by
  simp [Fin.sum_univ_castSucc]

private theorem card_gapTuples_succ (d m : ℕ) :
    #(gapTuples (d + 1) m) = ∑ j ∈ range (m + 1),
      #{x ∈ Icc (-(j : ℤ)) j | (d + 1) * x.natAbs = j} * #(gapTuples d (m - j)) := by
  have hw (δ : Fin (d + 1) → ℤ) := Fin.snoc_init_self δ ▸ sum_snoc (Fin.init δ) (δ (Fin.last d))
  rw [Finset.card_eq_sum_card_fiberwise (f := fun δ => (d + 1) * (δ (Fin.last d)).natAbs)
    (t := range (m + 1)) fun δ hδ => ?_]
  · refine sum_congr rfl fun j hj => ?_
    rw [← Finset.card_product]
    refine Finset.card_nbij' (fun δ => (δ (Fin.last d), Fin.init δ)) (fun p => Fin.snoc p.2 p.1)
      (fun δ hδ => ?_) (fun p hp => ?_) (fun δ _ => Fin.snoc_init_self δ) fun p _ => ?_
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_gapTuples, coe_product, Set.mem_prod,
        mem_coe, mem_Icc] at hδ ⊢
      have := hw δ
      have h2 : (δ (Fin.last d)).natAbs ≤ (d + 1) * (δ (Fin.last d)).natAbs :=
        Nat.le_mul_of_pos_left _ d.succ_pos
      omega
    · simp only [coe_filter, Set.mem_ofPred_eq, mem_gapTuples, coe_product, Set.mem_prod,
        mem_coe, mem_Icc, mem_range] at hp hj ⊢
      rw [sum_snoc, Fin.snoc_last]
      omega
    · simp
  · simp only [mem_gapTuples, coe_range, Set.mem_Iio, mem_coe] at hδ ⊢
    have := hw δ
    omega

private theorem card_natAbs_mul_eq (k j : ℕ) (hk : 0 < k) :
    #{x ∈ Icc (-(j : ℤ)) j | k * x.natAbs = j} = if j = 0 then 1 else if k ∣ j then 2 else 0 := by
  split_ifs with h0 hdvd
  · subst h0
    rw [Finset.card_eq_one]
    refine ⟨0, ext fun x => ?_⟩
    simp only [mem_filter, mem_Icc, mem_singleton, mul_eq_zero, hk.ne', false_or,
      Int.natAbs_eq_zero, CharP.cast_eq_zero, neg_zero]
    omega
  · obtain ⟨q, rfl⟩ := hdvd
    have hq : 0 < q := Nat.pos_of_ne_zero (by rintro rfl; simp at h0)
    have hqk : (q : ℤ) ≤ k * q := by exact_mod_cast Nat.le_mul_of_pos_left q hk
    rw [Finset.card_eq_two]
    refine ⟨q, -q, by omega, ext fun x => ?_⟩
    simp only [mem_filter, mem_Icc, mem_insert, mem_singleton, mul_right_inj' hk.ne',
      Nat.cast_mul]
    omega
  · exact Finset.card_eq_zero.mpr (filter_eq_empty_iff.mpr fun x _ h => hdvd ⟨_, h.symm⟩)

private theorem card_gapTuples (d m : ℕ) : #(gapTuples d m) = gapCount d m := by
  induction d generalizing m with
  | zero =>
    by_cases hm : m = 0 <;> simp [gapTuples, gapCount, hm, eq_comm]
  | succ d ih =>
    rw [card_gapTuples_succ, gapCount]
    refine sum_congr rfl fun j _ => ?_
    rw [card_natAbs_mul_eq (d + 1) j d.succ_pos, ih]
    split_ifs with h0 <;> simp [h0]

/-- The extension of a tuple `δ ∈ ℤ^d` by zeros. -/
private def extendTuple {d : ℕ} (δ : Fin d → ℤ) (k : ℕ) : ℤ :=
  if h : k < d then δ ⟨k, h⟩ else 0

private theorem sum_extendTuple {d : ℕ} (δ : Fin d → ℤ) :
    ∑ j ∈ range d, (j + 1) * (extendTuple δ j).natAbs =
      ∑ k : Fin d, ((k : ℕ) + 1) * (δ k).natAbs := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp [extendTuple]

/-- The diagram of a basis partition with Durfee side `d` is `basisDiagram d` of the differences
of its consecutive successive ranks. -/
private theorem ofPartition_eq_basisDiagram {p : n.Partition} (hp : IsBasis p) :
    ofPartition p = basisDiagram (ofPartition p).durfeeSide
      fun k => (rankVector p).getD k 0 - (rankVector p).getD (k + 1) 0 := by
  have h := isBasis_iff.mp hp
  rwa [ofSuccessiveRanks_eq, length_rankVector] at h

private theorem toPartition_eq_of_eq {μ : YoungDiagram} {p : n.Partition}
    (hμ : μ = ofPartition p) (h : μ.card = n) : μ.toPartition h = p := by
  subst hμ
  exact toPartition_ofPartition

/-- The basis partitions of `n` with Durfee side `d`, counted by the tuples of differences of their
ranks. Their generating function is `q^(d²) ∏_{k ≤ d} (1 + q^k) / (1 - q^k)`
[NolanSavageWilf1998, Corollary 2, eq. (3), p. 4]. -/
private theorem card_basis_fiber (n d : ℕ) :
    #{p ∈ basisPartitions n | (ofPartition p).durfeeSide = d} =
      if d * d ≤ n then gapCount d (n - d * d) else 0 := by
  split_ifs with hdn
  · rw [← card_gapTuples]
    have hc {δ} (hδ : δ ∈ gapTuples d (n - d * d)) : (basisDiagram d (extendTuple δ)).card = n := by
      rw [card_basisDiagram, sum_extendTuple, mem_gapTuples.mp hδ]
      omega
    refine Finset.card_bij' (fun p _ k => (rankVector p).getD k 0 - (rankVector p).getD (k + 1) 0)
      (fun δ hδ => (basisDiagram d (extendTuple δ)).toPartition (hc hδ))
      (fun p hp => ?_) (fun δ hδ => ?_) (fun p hp => ?_) fun δ hδ => ?_
    · rw [mem_filter, mem_basisPartitions] at hp
      have h := ofPartition_eq_basisDiagram hp.1
      rw [hp.2] at h
      have := card_ofPartition p
      rw [h, card_basisDiagram, ← Fin.sum_univ_eq_sum_range] at this
      exact mem_gapTuples.mpr (by omega)
    · rw [mem_filter, mem_basisPartitions, isBasis_iff, ofPartition_toPartition,
        rankVector_toPartition, ofSuccessiveRanks_successiveRanks_basisDiagram,
        durfeeSide_basisDiagram]
      exact ⟨rfl, rfl⟩
    · rw [mem_filter, mem_basisPartitions] at hp
      have h := ofPartition_eq_basisDiagram hp.1
      rw [hp.2] at h
      refine toPartition_eq_of_eq ((basisDiagram_congr d _ fun k hk => ?_).trans h.symm) _
      simp [extendTuple, hk]
    · funext k
      rw [rankVector_toPartition, getD_successiveRanks_basisDiagram,
        getD_successiveRanks_basisDiagram, sum_eq_sum_Ico_succ_bot k.is_lt, add_sub_cancel_right]
      simp [extendTuple]
  · refine Finset.card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p _ hp => hdn ?_)
    have := durfeeSide_mul_self_le_card (ofPartition p)
    rwa [hp, card_ofPartition] at this

/-- The number of basis partitions of `n` is `basisCount n`. -/
theorem card_basisPartitions (n : ℕ) : #(basisPartitions n) = basisCount n := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun p => (ofPartition p).durfeeSide)
    (t := range (n + 1)) fun p _ => ?_]
  · exact sum_congr rfl fun d _ => card_basis_fiber n d
  · have h1 := durfeeSide_mul_self_le_card (ofPartition p)
    have h2 := Nat.le_mul_self (ofPartition p).durfeeSide
    rw [card_ofPartition] at h1
    simp only [coe_range, Set.mem_Iio]
    omega

private theorem coeff_gapFactor {K : Type*} [Field K] (k j : ℕ) :
    coeff j ((1 + X ^ (k + 1)) * (1 - X ^ (k + 1))⁻¹ : K⟦X⟧) =
      if j = 0 then 1 else if (k + 1) ∣ j then 2 else 0 := by
  rw [add_mul, one_mul, map_add, coeff_X_pow_mul', coeff_inv_one_sub_X_pow k.succ_pos]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  by_cases hkj : k + 1 ≤ j
  · rw [ite_eq_left hkj, coeff_inv_one_sub_X_pow k.succ_pos]
    by_cases h : (k + 1) ∣ j
    · simp [h, hj.ne', Nat.dvd_sub h (dvd_refl _)]
      norm_num
    · have hlt : k + 1 < j := lt_of_le_of_ne hkj fun e => h (e ▸ dvd_refl _)
      simp [h, hj.ne', not_le.mpr hlt]
  · have : ¬(k + 1) ∣ j := fun h => hkj (Nat.le_of_dvd hj h)
    simp [hkj, this, hj.ne']

/-- `gapCount d m` is the coefficient of `X ^ m` in
`∏_{k < d} (1 + X ^ (k + 1)) / (1 - X ^ (k + 1))`. -/
theorem coeff_prod_gapFactor {K : Type*} [Field K] (d m : ℕ) :
    coeff m (∏ k ∈ range d, (1 + X ^ (k + 1)) * (1 - X ^ (k + 1))⁻¹ : K⟦X⟧) = gapCount d m := by
  induction d generalizing m with
  | zero => simp [gapCount, coeff_one]
  | succ d ih =>
    rw [prod_range_succ_comm, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, gapCount,
      Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only
    rw [coeff_gapFactor, ih]
    split_ifs with h0 <;> simp [h0]

/-- **Generating function of basis partitions**:
`∑ₙ B(n) qⁿ = ∑_d q^(d²) ∏_{k=1}^{d} (1 + q^k) / (1 - q^k)`, where `B(n)` is the number of basis
partitions of `n` [Andrews2021, eq. (3.6), p. 76]. The summand for each `d` is
[NolanSavageWilf1998, Corollary 2, eq. (3), p. 4]. The identity is stated coefficientwise, for
formal power series over a field. -/
theorem hasSum_basisPartitions (K : Type*) [Field K] [TopologicalSpace K] :
    HasSum (fun d => (X ^ (d ^ 2) * ∏ k ∈ range d, (1 + X ^ (k + 1)) * (1 - X ^ (k + 1))⁻¹ : K⟦X⟧))
      (PowerSeries.mk fun n => (#(basisPartitions n) : K)) := by
  rw [WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  rw [coeff_mk, card_basisPartitions, basisCount, Nat.cast_sum]
  convert hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range (n + 1))
    (f := fun d => ((if d * d ≤ n then gapCount d (n - d * d) else 0 : ℕ) : K)) ?_ using 1
  · funext d
    rw [coeff_X_pow_mul', coeff_prod_gapFactor, sq]
    split_ifs <;> simp
  · intro d hd
    rw [mem_range, not_lt] at hd
    rw [ite_eq_right (by have := Nat.le_mul_self d; omega), Nat.cast_zero]

end Cslib.ForMathlib.Nat.Partition
