/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/
module
-- upstream: candidate
public import CslibFrontier.Logics.Propositional.Algebraic.Hitting.OfNSR
public import Mathlib.Data.Nat.Size

/-!
# Integer weights: binary size, and replication of a weight

The binary size of a nonzero integer coefficient `a` is `Nat.size |a| + 1`, which is the bit size
`⌈log₂(1 + |a|)⌉ + ⌈log₂(1 + 1)⌉` of the fraction `a / 1` in Section 2.2 of
[Braulov, Filmus, Smal][BraulovFilmusSmal2026], and `0` costs nothing
(`Cslib.Logic.PL.Hitting.bitCost`). This file shows that it is subadditive and bounds the binary
size of `1` plus a sum by the binary sizes of the summands.

A term `(c, D)` of a refutation with an integer weight `c` is replaced by `|c|` copies of
`(sign c, D)` (`Cslib.Logic.PL.Hitting.unitTerms`). This preserves the weighted number of falsified
clauses and gives the passage from weighted to signed (weights `±1`) and, when no weight is
negative, to unweighted hitting refutations.

## Main definitions

* `Cslib.Logic.PL.Hitting.bitCost`: the binary size of an integer coefficient.
* `Cslib.Logic.PL.Hitting.unitTerms`: the replication of a list of integer terms.

## Main results

* `Cslib.Logic.PL.Hitting.bitCost_add_le`: `bitCost` is subadditive.
* `Cslib.Logic.PL.Hitting.IsWeightedRefutation.unitTerms`: replication preserves refutations.
* `Cslib.Logic.PL.Hitting.IsWeightedRefutation.isRefutation_of_forall_eq_one`: a refutation with
  all weights `1` is a hitting refutation.

## References

* [G. Braulov, Y. Filmus, A. V. Smal, *Hitting is Nullstellensatz in disguise*,
  arXiv:2612.37676, Section 2.2 and Theorem 3.4][BraulovFilmusSmal2026]
-/

@[expose] public section

namespace Cslib.Logic.PL.Hitting

section Costs

/-- The binary size of an integer coefficient: `Nat.size |a| + 1` for `a ≠ 0`, the bit size
`⌈log₂(1 + |a|)⌉ + ⌈log₂(1 + 1)⌉` of `a / 1` in the source, and nothing for `0`. On nonzero
integers this is the per-coefficient charge `Nat.log 2 |a| + 2` of
`Cslib.Logic.PL.Ineq.coefficientBits`, which charges `2` for `0`; the cost of the
coefficients of a Nullstellensatz refutation needs `0` to cost nothing. -/
def bitCost (a : ℤ) : ℕ := if a = 0 then 0 else Nat.size a.natAbs + 1

theorem bitCost_zero : bitCost 0 = 0 := by simp [bitCost]

theorem size_le_bitCost (a : ℤ) : Nat.size a.natAbs ≤ bitCost a := by
  unfold bitCost
  split_ifs with h
  · simp [h]
  · omega

/-- The binary size is subadditive. -/
theorem bitCost_add_le (a b : ℤ) : bitCost (a + b) ≤ bitCost a + bitCost b := by
  by_cases ha : a = 0
  · simp [ha, bitCost_zero]
  by_cases hb : b = 0
  · simp [hb, bitCost_zero]
  by_cases hab : a + b = 0
  · simp [hab, bitCost_zero]
  unfold bitCost
  simp only [ha, hb, hab, ↓reduceIte]
  have hsa : 0 < Nat.size a.natAbs := Nat.size_pos.2 (Int.natAbs_pos.2 ha)
  have hsb : 0 < Nat.size b.natAbs := Nat.size_pos.2 (Int.natAbs_pos.2 hb)
  have hx : 2 ≤ 2 ^ Nat.size a.natAbs := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hsa
  have hy : 2 ≤ 2 ^ Nat.size b.natAbs := by
    simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hsb
  have h1 := Nat.lt_size_self a.natAbs
  have h2 := Nat.lt_size_self b.natAbs
  have h3 := Int.natAbs_add_le a b
  have key : Nat.size (a + b).natAbs ≤ Nat.size a.natAbs + Nat.size b.natAbs := by
    rw [Nat.size_le, pow_add]
    calc (a + b).natAbs < 2 ^ Nat.size a.natAbs + 2 ^ Nat.size b.natAbs := by omega
      _ ≤ 2 ^ Nat.size a.natAbs * 2 ^ Nat.size b.natAbs := by nlinarith
  omega

theorem bitCost_le_of_natAbs_le {x : ℤ} {B : ℕ} (h : x.natAbs ≤ B) :
    bitCost x ≤ Nat.size B + 1 := by
  unfold bitCost
  split_ifs
  · omega
  · have := Nat.size_le_size h
    omega

private theorem one_add_sum_le_two_pow {α : Type*} (L : List α) (f : α → ℕ) :
    1 + (L.map f).sum ≤ 2 ^ (L.map fun a => Nat.size (f a)).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons, pow_add]
    have h1 : 1 + f a ≤ 2 ^ Nat.size (f a) := by
      have := Nat.lt_size_self (f a)
      omega
    have := Nat.mul_le_mul h1 ih
    nlinarith [Nat.zero_le (f a * (L.map f).sum)]

/-- The number of binary digits of one plus a sum is at most one plus the sum of the numbers of
binary digits of the summands. -/
theorem size_one_add_sum_le {α : Type*} (L : List α) (f : α → ℕ) :
    Nat.size (1 + (L.map f).sum) ≤ (L.map fun a => Nat.size (f a)).sum + 1 := by
  rw [Nat.size_le]
  exact lt_of_le_of_lt (one_add_sum_le_two_pow L f)
    (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self _))

end Costs

section Replication

variable {V : Type*}

/-- Replace each term with weight `c` by `|c|` copies of the term with the same clause and weight
`sign c`. -/
def unitTerms : List (WeightedClause ℤ V) → List (WeightedClause ℤ V)
  | [] => []
  | t :: L => List.replicate t.weight.natAbs ⟨Int.sign t.weight, t.clause⟩ ++ unitTerms L

private theorem weightSum_replicate (n : ℕ) (s : ℤ) (D : Clause V) (σ : V → Bool) :
    weightSum (List.replicate n (⟨s, D⟩ : WeightedClause ℤ V)) σ =
      n * (if D.eval σ then 0 else s) := by
  simp [weightSum, List.map_replicate, List.sum_replicate]

theorem weightSum_unitTerms (L : List (WeightedClause ℤ V)) (σ : V → Bool) :
    weightSum (unitTerms L) σ = weightSum L σ := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    rw [unitTerms, weightSum_append, ih, weightSum_replicate]
    simp only [weightSum, List.map_cons, List.sum_cons]
    have hc : (t.weight.natAbs : ℤ) * Int.sign t.weight = t.weight := by
      rw [mul_comm]
      exact Int.sign_mul_natAbs t.weight
    by_cases hD : t.clause.eval σ = true
    · simp only [hD, ↓reduceIte, mul_zero, zero_add]
    · simp only [hD, Bool.false_eq_true, ↓reduceIte, hc]

theorem length_unitTerms (L : List (WeightedClause ℤ V)) :
    (unitTerms L).length = (L.map fun t => t.weight.natAbs).sum := by
  induction L with
  | nil => rfl
  | cons t L ih => simp [unitTerms, ih]

theorem mem_unitTerms {L : List (WeightedClause ℤ V)} {t : WeightedClause ℤ V}
    (h : t ∈ unitTerms L) :
    ∃ t' ∈ L, t'.clause = t.clause ∧ t'.weight ≠ 0 ∧ t.weight = Int.sign t'.weight := by
  induction L with
  | nil => simp [unitTerms] at h
  | cons t' L ih =>
    simp only [unitTerms, List.mem_append, List.mem_replicate] at h
    rcases h with ⟨hn, rfl⟩ | h
    · exact ⟨t', List.mem_cons_self, rfl, Int.natAbs_ne_zero.1 hn, rfl⟩
    · obtain ⟨t'', ht'', hD, hc0, hw⟩ := ih h
      exact ⟨t'', List.mem_cons_of_mem _ ht'', hD, hc0, hw⟩

/-- Replication preserves weighted hitting refutations over `ℤ`. -/
theorem IsWeightedRefutation.unitTerms {φ : CNF V} {L : List (WeightedClause ℤ V)}
    (h : IsWeightedRefutation φ L) : IsWeightedRefutation φ (unitTerms L) where
  weight_ne_zero t ht := by
    obtain ⟨t', -, -, hc, hw⟩ := mem_unitTerms ht
    rw [hw]
    exact fun h0 => hc (Int.sign_eq_zero_iff_zero.1 h0)
  weakens t ht := by
    obtain ⟨t', ht', hD, -, -⟩ := mem_unitTerms ht
    rw [← hD]
    exact h.weakens t' ht'
  weightSum_eq_one σ := by rw [weightSum_unitTerms, h.weightSum_eq_one σ]

theorem unitTerms_signed {L : List (WeightedClause ℤ V)} {t : WeightedClause ℤ V}
    (ht : t ∈ unitTerms L) : t.weight = 1 ∨ t.weight = -1 := by
  obtain ⟨t', -, -, hc, hw⟩ := mem_unitTerms ht
  rw [hw]
  rcases lt_trichotomy t'.weight 0 with h | h | h
  · exact Or.inr (Int.sign_eq_neg_one_of_neg h)
  · exact absurd h hc
  · exact Or.inl (Int.sign_eq_one_of_pos h)

theorem unitTerms_eq_one {L : List (WeightedClause ℤ V)} (hnn : ∀ t ∈ L, 0 ≤ t.weight)
    {t : WeightedClause ℤ V} (ht : t ∈ unitTerms L) : t.weight = 1 := by
  obtain ⟨t', ht', -, hc, hw⟩ := mem_unitTerms ht
  rw [hw]
  exact Int.sign_eq_one_of_pos (lt_of_le_of_ne (hnn t' ht') (Ne.symm hc))

private theorem eq_map_one {L : List (WeightedClause ℤ V)} (h : ∀ t ∈ L, t.weight = 1) :
    L = (L.map WeightedClause.clause).map fun D => (⟨1, D⟩ : WeightedClause ℤ V) := by
  induction L with
  | nil => rfl
  | cons t L ih =>
    have hw := h t List.mem_cons_self
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨by rw [← hw], ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')⟩

/-- A weighted refutation over `ℤ` with all weights `1` is a hitting refutation. -/
theorem IsWeightedRefutation.isRefutation_of_forall_eq_one {φ : CNF V}
    {L : List (WeightedClause ℤ V)} (h : IsWeightedRefutation φ L)
    (h1 : ∀ t ∈ L, t.weight = 1) : IsRefutation φ (L.map WeightedClause.clause) where
  weakens D hD := by
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hD
    exact h.weakens t ht
  countP_eq_one σ := by
    have h2 := h.weightSum_eq_one σ
    rw [eq_map_one h1, weightSum_map_one] at h2
    exact_mod_cast h2

end Replication

end Cslib.Logic.PL.Hitting
