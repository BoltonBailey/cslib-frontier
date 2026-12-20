/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.Decomposition
public import CslibFrontier.Computability.Circuit.Boolean.AC0ShortPointList.TrilinearHardness
import CslibFrontier.Foundations.Data.Nat.Choose.Real
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.SumRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Free-Coordinate Geometry of Merged Random Restrictions

This module analyzes the free-coordinate geometry of the two-stage merged random restriction
`mergePA ρ₁ ρ₂` on `Fin (2 * a)`, where `ρ₁` is drawn uniformly from
`PartialAssignment.withFree (Fin (2 * a)) N` (exact-size restriction leaving `N` coordinates free)
and `ρ₂` is drawn independently from the product distribution `rpWeight p`.

It establishes negative-correlation subset inclusion bounds for `withFree`, first- and
second-moment Chebyshev concentration for the `x`- and `y`-half free sets `freeX` and `freeY`,
and a parity-class disjoint-pair union bound controlling the difference multiplicity
`diffMult (freeY (mergePA ρ₁ ρ₂)) Δ` across all positive shifts `1 ≤ Δ < a`.

## Main definitions

* `Cslib.Circuits.Boolean.AC0ShortPointList.GoodGeom`: `Prop`-valued structure packaging balanced
  `freeX`/`freeY` cardinalities around `m / 2` and bounded difference multiplicity `≤ 2 * D₀`.

## Main results

* `Cslib.Circuits.Boolean.AC0ShortPointList.joint_prob_not_goodGeom_le`:
  under uniform `ρ₁ ∈ withFree (Fin (2 * a)) N` and independent `ρ₂ ~ R_p`, the probability that
  `mergePA ρ₁ ρ₂` fails `GoodGeom (p * N) D₀` is at most `1 / 100`.

## Implementation notes

* `GoodGeom` is a `Prop`-valued `structure` rather than a nested conjunction so callers access
  its three components via named fields (`freeX_close`, `freeY_close`, `diffMult_le`).
* For a fixed shift `Δ ≥ 1`, coordinates `j : Fin a` with `j + Δ < a` are partitioned into two
  parity classes `parityClass a Δ 0` and `parityClass a Δ 1` by `(j / Δ) % 2`, ensuring that the
  associated shifted pairs `shiftPair a Δ j = {a + j, a + j + Δ}` are pairwise disjoint within each
  class so negative correlation applies directly to every `D₀`-subset union.

## References

* [N. Chukhin, X. Li, I. Mihajlin, Y. Zhong, *Breaking the Parity Barrier for Constant-Depth
  Circuits*][Chukhin2026]
* [X. Li, Y. Zhong, *Short Point Lists for CNFs and Stronger Constant-Depth Circuit
  Hardness*][LiZhong2026]
-/

public section

namespace Cslib.Circuits.Boolean.AC0ShortPointList

open Cslib.BitString Finset

/-! ### Negative-correlation subset inclusion and moment concentration -/

section SubsetInclusion

variable {M N : ℕ} {p : ℝ}

/-- Exact joint marginal probability for `S ⊆ (mergePA ρ₁ ρ₂).free` under uniform
`ρ₁ ∈ withFree (Fin M) N` and independent `ρ₂ ~ R_p`: `(N.choose #S / M.choose #S) * p ^ #S`. -/
private theorem joint_prob_subset_eq (hNM : N ≤ M) (S : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) =
      (N.choose #S : ℝ) / (M.choose #S : ℝ) * p ^ #S := by
  have hinner (ρ₁ : PartialAssignment (Fin M)) :
      (∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) =
      if S ⊆ ρ₁.free then p ^ #S else 0 := by
    have hfree (ρ₂ : PartialAssignment (Fin M)) : (mergePA ρ₁ ρ₂).free = ρ₁.free ∩ ρ₂.free := by
      ext i
      cases h : ρ₁ i <;> simp [mergePA, h]
    by_cases h1 : S ⊆ ρ₁.free
    · simp only [hfree, subset_inter_iff, h1, true_and, ↓reduceIte, ← sum_filter]
      simpa [rpProb, subset_iff] using rpProb_all_free_eq_pow p S
    · simp only [hfree, subset_inter_iff, h1, false_and, ↓reduceIte, sum_const_zero]
  simp_rw [hinner, ← sum_filter, sum_const, nsmul_eq_mul, mul_div_right_comm]
  congr 1
  by_cases hSN : #S ≤ N
  · rw [show #{ρ ∈ PartialAssignment.withFree (Fin M) N | S ⊆ ρ.free} =
        (M - #S).choose (N - #S) * 2 ^ (M - N) by
      simpa using PartialAssignment.card_filter_extensions_subset_free .empty N (by simp) hSN,
      PartialAssignment.card_withFree, Fintype.card_fin]
    push_cast
    have hmul : (M.choose N : ℝ) * (N.choose #S : ℝ) =
        (M.choose #S : ℝ) * ((M - #S).choose (N - #S) : ℝ) := by
      exact_mod_cast Nat.choose_mul (n := M) hSN
    rw [mul_div_mul_right _ _ (by positivity),
      div_eq_div_iff (Nat.cast_pos.2 (Nat.choose_pos hNM)).ne'
        (Nat.cast_pos.2 (Nat.choose_pos (by omega))).ne']
    linarith
  · rw [filter_eq_empty_iff.2 fun ρ hρ hS => by
        have hle := (card_le_card hS).trans_eq (PartialAssignment.mem_withFree.1 hρ)
        omega,
      card_empty, Nat.cast_zero, zero_div, Nat.choose_eq_zero_of_lt (by omega),
      Nat.cast_zero, zero_div]

/-- Joint marginal probability for `S ⊆ (mergePA ρ₁ ρ₂).free` under uniform `ρ₁ ∈ withFree M N`
and `ρ₂ ~ R_p`: at most `(p * N / M) ^ #S`. -/
private theorem joint_prob_subset_le (hM : 1 ≤ M) (hNM : N ≤ M) (hp0 : 0 ≤ p)
    (S : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
      ∑ ρ₂ : PartialAssignment (Fin M),
        if S ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤
      (p * (N : ℝ) / (M : ℝ)) ^ #S := by
  rw [joint_prob_subset_eq hNM S, mul_div_assoc, mul_pow, mul_comm (p ^ #S)]
  exact mul_le_mul_of_nonneg_right
    (Nat.choose_div_choose_le_pow hNM (by omega) #S
      ((card_le_univ S).trans_eq (Fintype.card_fin M)))
    (by positivity)

/-- First moment of `#(A ∩ (mergePA ρ₁ ρ₂).free)` under uniform `ρ₁ ∈ withFree M N` and
`ρ₂ ~ R_p`: exact value `#A * (p * N / M)`. -/
private theorem joint_expect_card_inter_eq (hNM : N ≤ M) (A : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) =
      (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) := by
  have hcard (ρ : PartialAssignment (Fin M)) :
      (#(A ∩ ρ.free) : ℝ) = ∑ i ∈ A, if ({i} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0 := by
    simp only [singleton_subset_iff, sum_boole, filter_mem_eq_inter]
  simp_rw [hcard]
  calc _ = ∑ i ∈ A, (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
          if ({i} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
          (#(PartialAssignment.withFree (Fin M) N) : ℝ) := by sum_ring [mul_ite, mul_one, mul_zero]
    _ = ∑ _i ∈ A, (p * (N : ℝ) / (M : ℝ)) := sum_congr rfl fun i _ => by
        simp only [joint_prob_subset_eq hNM {i}, card_singleton, Nat.choose_one_right, pow_one]
        ring
    _ = (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) := by rw [sum_const, nsmul_eq_mul]

/-- Negative-correlation second-moment bound for `#(A ∩ (mergePA ρ₁ ρ₂).free)`:
`𝔼[X²] ≤ μ + μ²`, where `μ = #A * (p * N / M)`. -/
private theorem joint_expect_card_inter_sq_le (hM : 1 ≤ M) (hNM : N ≤ M)
    (hp0 : 0 ≤ p) (A : Finset (Fin M)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤
      (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) + ((#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) ^ 2 := by
  let q : ℝ := p * (N : ℝ) / (M : ℝ)
  have hsq (ρ : PartialAssignment (Fin M)) :
      (#(A ∩ ρ.free) : ℝ) ^ 2 = ∑ i ∈ A, ∑ j ∈ A,
        if ({i, j} : Finset (Fin M)) ⊆ ρ.free then (1 : ℝ) else 0 := by
    rw [← filter_mem_eq_inter, ← sum_boole, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases hi : i ∈ ρ.free <;> by_cases hj : j ∈ ρ.free <;> simp [insert_subset_iff, hi, hj]
  simp_rw [hsq]
  calc _ = ∑ i ∈ A, ∑ j ∈ A, (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N,
          ∑ ρ₂ : PartialAssignment (Fin M),
            if ({i, j} : Finset (Fin M)) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
          (#(PartialAssignment.withFree (Fin M) N) : ℝ) := by sum_ring [mul_ite, mul_one, mul_zero]
    _ ≤ ∑ i ∈ A, ∑ j ∈ A, ((if i = j then q else 0) + q ^ 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          (joint_prob_subset_le hM hNM hp0 {i, j}).trans <| by
            by_cases hij : i = j
            · subst hij
              simpa [q] using sq_nonneg q
            · simp only [card_pair hij, hij, ↓reduceIte, zero_add]
              exact le_rfl
    _ = (#A : ℝ) * q + ((#A : ℝ) * q) ^ 2 := by
        simp only [sum_add_distrib, sum_ite_eq, sum_const, nsmul_eq_mul]
        rw [sum_congr rfl fun i hi => ite_eq_left hi, sum_const, nsmul_eq_mul]
        ring

/-- Chebyshev concentration for `#(A ∩ (mergePA ρ₁ ρ₂).free)` around `μ = #A * (p * N / M)`:
by negative correlation `Var ≤ μ`, so `Pr[|X - μ| ≥ μ / 5] ≤ 25 / μ`. -/
private theorem joint_prob_abs_card_inter_ge_le (hM : 1 ≤ M) (hNM : N ≤ M)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (A : Finset (Fin M))
    (hμ : 0 < (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin M) N, ∑ ρ₂ : PartialAssignment (Fin M),
        if (#A : ℝ) * (p * (N : ℝ) / (M : ℝ)) / 5 ≤
            |(#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))|
          then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin M) N) : ℝ) ≤
      25 / ((#A : ℝ) * (p * (N : ℝ) / (M : ℝ))) := by
  let W := PartialAssignment.withFree (Fin M) N
  let μ : ℝ := (#A : ℝ) * (p * (N : ℝ) / (M : ℝ))
  have hWpos : (0 : ℝ) < (#W : ℝ) := by
    rw [PartialAssignment.card_withFree, Fintype.card_fin]
    exact_mod_cast Nat.mul_pos (Nat.choose_pos hNM) (by positivity)
  have htot : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M), rpWeight p ρ₂) / (#W : ℝ) = 1 := by
    simp_rw [sum_rpWeight p, sum_const, nsmul_eq_mul, mul_one, div_self hWpos.ne']
  have hvar : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
      rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2) / (#W : ℝ) ≤ μ := by
    have hexp (ρ₁ ρ₂ : PartialAssignment (Fin M)) :
        rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2 =
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) ^ 2 -
          2 * μ * (rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) +
          μ ^ 2 * rpWeight p ρ₂ := by ring
    simp_rw [hexp, sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, add_div, sub_div,
      mul_div_assoc, htot]
    rw [show (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * (#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ)) / (#W : ℝ) = μ from
      joint_expect_card_inter_eq hNM A]
    linarith [joint_expect_card_inter_sq_le hM hNM hp0 A]
  have hmarkov : (μ / 5) ^ 2 *
      ((∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
          if μ / 5 ≤ |(#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ| then
            rpWeight p ρ₂ else 0) / (#W : ℝ)) ≤
      (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin M),
        rpWeight p ρ₂ * ((#(A ∩ (mergePA ρ₁ ρ₂).free) : ℝ) - μ) ^ 2) / (#W : ℝ) := by
    rw [← mul_div_assoc, Finset.mul_sum]
    refine div_le_div_of_nonneg_right (sum_le_sum fun ρ₁ _ => ?_) (Nat.cast_nonneg _)
    rw [Finset.mul_sum]
    refine sum_le_sum fun ρ₂ _ => ?_
    have hw := rpWeight_nonneg hp0 hp1 ρ₂
    split_ifs with hge
    · nlinarith [(pow_le_pow_left₀ (by positivity) hge 2).trans_eq (sq_abs _)]
    · rw [mul_zero]
      positivity
  rw [le_div_iff₀ hμ]
  nlinarith [hmarkov.trans hvar, show 0 < (μ / 5) ^ 2 by positivity]

end SubsetInclusion

/-! ### Difference multiplicity via parity classes and `GoodGeom` -/

section DiffMultAndGoodGeom

variable {a : ℕ}

/-- Indices `j : Fin a` with `j + Δ < a` in parity class `b` of `⌊j / Δ⌋`. -/
private def parityClass (a Δ b : ℕ) : Finset (Fin a) :=
  univ.filter fun j : Fin a => j.val + Δ < a ∧ (j.val / Δ) % 2 = b

/-- The shifted pair `{a + j, a + j + Δ}` inside the `y`-half of `Fin (2 * a)`. -/
private def shiftPair (a Δ : ℕ) (j : Fin a) : Finset (Fin (2 * a)) :=
  if h : j.val + Δ < a then {⟨a + j.val, by omega⟩, ⟨a + (j.val + Δ), by omega⟩} else ∅

private theorem card_shiftPair {Δ b : ℕ} (hΔ1 : 1 ≤ Δ) {j : Fin a} (hj : j ∈ parityClass a Δ b) :
    #(shiftPair a Δ j) = 2 := by
  simp only [shiftPair, dite_eq_left (mem_filter.1 hj).2.1]
  exact card_pair fun h => absurd (Nat.add_left_cancel (Fin.mk.inj h)) (by omega)

private theorem disjoint_shiftPair {Δ b : ℕ} (hΔ1 : 1 ≤ Δ) {j₁ j₂ : Fin a}
    (h1 : j₁ ∈ parityClass a Δ b) (h2 : j₂ ∈ parityClass a Δ b) (hne : j₁ ≠ j₂) :
    Disjoint (shiftPair a Δ j₁) (shiftPair a Δ j₂) := by
  obtain ⟨hlt1, hpar1⟩ := (mem_filter.1 h1).2
  obtain ⟨hlt2, hpar2⟩ := (mem_filter.1 h2).2
  have hne' (x y : ℕ) (hxy : x / Δ % 2 = y / Δ % 2) : x + Δ ≠ y := fun heq => by
    have hd := Nat.add_div_right x (by omega : 0 < Δ)
    rw [heq] at hd
    omega
  simp only [shiftPair, dite_eq_left hlt1, dite_eq_left hlt2, disjoint_left, mem_insert,
    mem_singleton]
  rintro _ (rfl | rfl) (h | h)
  · exact hne (Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
  · exact hne' j₂.val j₁.val (by omega) (Nat.add_left_cancel (Fin.mk.inj h)).symm
  · exact hne' j₁.val j₂.val (by omega) (Nat.add_left_cancel (Fin.mk.inj h))
  · exact hne (Fin.ext (Nat.add_right_cancel (Nat.add_left_cancel (Fin.mk.inj h))))

/-- If `2 * D₀ ≤ diffMult (freeY ρ) Δ`, then one of the two parity classes contains a `D₀`-subset
whose shifted pairs all lie in `ρ.free`. -/
private theorem exists_parity_subset_of_diffMult_ge {Δ D₀ : ℕ}
    (ρ : PartialAssignment (Fin (2 * a))) (hge : 2 * D₀ ≤ diffMult (freeY ρ) Δ) :
    ∃ b ∈ ({0, 1} : Finset ℕ), ∃ T ∈ (parityClass a Δ b).powersetCard D₀,
      T.biUnion (shiftPair a Δ) ⊆ ρ.free := by
  let G := (freeY ρ).filter fun j : Fin a => ∃ h : j.val + Δ < a, ⟨j.val + Δ, h⟩ ∈ freeY ρ
  have hsum : 2 * D₀ ≤ #(G ∩ parityClass a Δ 0) + #(G ∩ parityClass a Δ 1) :=
    hge.trans <| (card_le_card fun j hj => by
      simp only [mem_union, mem_inter, G, parityClass, mem_filter, mem_univ, true_and] at hj ⊢
      rcases Nat.mod_two_eq_zero_or_one (j.val / Δ) with h0 | h1
      · exact Or.inl ⟨hj, hj.2.1, h0⟩
      · exact Or.inr ⟨hj, hj.2.1, h1⟩).trans (card_union_le _ _)
  obtain ⟨b, hb, hGb⟩ : ∃ b ∈ ({0, 1} : Finset ℕ), D₀ ≤ #(G ∩ parityClass a Δ b) :=
    if h0 : D₀ ≤ #(G ∩ parityClass a Δ 0) then ⟨0, by simp, h0⟩ else ⟨1, by simp, by omega⟩
  obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hGb
  refine ⟨b, hb, T, mem_powersetCard.2 ⟨hTsub.trans inter_subset_right, hTcard⟩, fun k hk => ?_⟩
  obtain ⟨j, hjT, hkj⟩ := mem_biUnion.1 hk
  obtain ⟨hjY, hlt, hjΔY⟩ := mem_filter.1 (mem_inter.1 (hTsub hjT)).1
  simp only [shiftPair, dite_eq_left hlt, mem_insert, mem_singleton] at hkj
  rcases hkj with rfl | rfl
  · exact PartialAssignment.mem_free.2 (mem_filter.1 hjY).2
  · exact PartialAssignment.mem_free.2 (mem_filter.1 hjΔY).2

/-- For a fixed shift `1 ≤ Δ < a`, bounding `Pr[diffMult (freeY (mergePA ρ₁ ρ₂)) Δ > 2 * D₀]`
by partitioning `{j | j + Δ < a}` into two parity classes of pairwise-disjoint pairs `{j, j + Δ}`
and union-bounding over `D₀`-subsets of each class. -/
private theorem joint_prob_diffMult_ge_le {N D₀ : ℕ} {p : ℝ} (ha : 1 ≤ a) (hN : N ≤ 2 * a)
    (hD₀ : 1 ≤ D₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ))
    {Δ : ℕ} (hΔ1 : 1 ≤ Δ) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * a)) N, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin (2 * a)) N) : ℝ) ≤
      2 * (1 / 2 : ℝ) ^ D₀ := by
  let W := PartialAssignment.withFree (Fin (2 * a)) N
  have hpoint (ρ₁ ρ₂ : PartialAssignment (Fin (2 * a))) :
      (if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) ≤
      ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (parityClass a Δ b).powersetCard D₀,
        if T.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
    have hnn (T' : Finset (Fin a)) :
        0 ≤ if T'.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0 := by
      split_ifs <;> [exact rpWeight_nonneg hp0 hp1 ρ₂; exact le_rfl]
    split_ifs with hgt
    · obtain ⟨b, hb, T, hT, hsub⟩ := exists_parity_subset_of_diffMult_ge (mergePA ρ₁ ρ₂) hgt.le
      exact ((ite_eq_left hsub).symm.trans_le (single_le_sum (fun T' _ => hnn T') hT)).trans
        (single_le_sum (f := fun b => ∑ T' ∈ (parityClass a Δ b).powersetCard D₀,
          if T'.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0)
          (fun _ _ => sum_nonneg fun T' _ => hnn T') hb)
    · exact sum_nonneg fun _ _ => sum_nonneg fun T' _ => hnn T'
  have hbase : (3 * (a : ℝ) / (D₀ : ℝ)) * (p * (N : ℝ) / (2 * (a : ℝ))) ^ 2 ≤ 1 / 2 := by
    rw [div_pow, ← mul_div_mul_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [show (0 : ℝ) < a by positivity]
  calc _ ≤ (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
          ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (parityClass a Δ b).powersetCard D₀,
            if T.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then
              rpWeight p ρ₂ else 0) / (#W : ℝ) :=
        div_le_div_of_nonneg_right
          (sum_le_sum fun ρ₁ _ => sum_le_sum fun ρ₂ _ => hpoint ρ₁ ρ₂) (Nat.cast_nonneg _)
    _ = ∑ b ∈ ({0, 1} : Finset ℕ), ∑ T ∈ (parityClass a Δ b).powersetCard D₀,
          (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
            if T.biUnion (shiftPair a Δ) ⊆ (mergePA ρ₁ ρ₂).free then rpWeight p ρ₂ else 0) /
            (#W : ℝ) := by
        sum_ring
    _ ≤ ∑ b ∈ ({0, 1} : Finset ℕ), ∑ _T ∈ (parityClass a Δ b).powersetCard D₀,
          (p * (N : ℝ) / (2 * (a : ℝ))) ^ (2 * D₀) :=
        sum_le_sum fun b _ => sum_le_sum fun T hT => by
          obtain ⟨hTsub, hTcard⟩ := mem_powersetCard.1 hT
          have hcardU : #(T.biUnion (shiftPair a Δ)) = 2 * D₀ := by
            rw [card_biUnion fun j₁ hj₁ j₂ hj₂ hne =>
                disjoint_shiftPair hΔ1 (hTsub hj₁) (hTsub hj₂) hne,
              sum_congr rfl fun j hj => card_shiftPair hΔ1 (hTsub hj),
              sum_const, smul_eq_mul, hTcard, mul_comm]
          simpa only [hcardU, Nat.cast_mul, Nat.cast_ofNat] using
            joint_prob_subset_le (M := 2 * a) (N := N) (by omega) hN hp0 (T.biUnion (shiftPair a Δ))
    _ ≤ ∑ _b ∈ ({0, 1} : Finset ℕ), (1 / 2 : ℝ) ^ D₀ := sum_le_sum fun b _ => by
        rw [sum_const, card_powersetCard, nsmul_eq_mul, pow_mul]
        have hch : ((#(parityClass a Δ b)).choose D₀ : ℝ) ≤ (3 * (a : ℝ) / (D₀ : ℝ)) ^ D₀ :=
          (Nat.cast_le.2 (Nat.choose_le_choose D₀
            ((card_le_univ _).trans_eq (Fintype.card_fin a)))).trans
            (Nat.choose_le_three_mul_div_pow a D₀)
        exact (mul_le_mul_of_nonneg_right hch (by positivity)).trans
          ((mul_pow _ _ D₀).symm.trans_le (pow_le_pow_left₀ (by positivity) hbase D₀))
    _ = 2 * (1 / 2 : ℝ) ^ D₀ := by simp [two_mul]

/-- Good free-coordinate geometry for a combined restriction `ρ` on `Fin (2 * a)`: balanced `x`-
and `y`-free sets around `m / 2` and difference multiplicity at most `2 * D₀`. -/
structure GoodGeom (m : ℝ) (D₀ : ℕ) (ρ : PartialAssignment (Fin (2 * a))) : Prop where
  /-- The `x`-half free set has cardinality within `m / 5` of `m / 2`. -/
  freeX_close : |(#(freeX ρ) : ℝ) - m / 2| < m / 5
  /-- The `y`-half free set has cardinality within `m / 5` of `m / 2`. -/
  freeY_close : |(#(freeY ρ) : ℝ) - m / 2| < m / 5
  /-- Every positive shift `Δ < a` has difference multiplicity at most `2 * D₀` in `freeY ρ`. -/
  diffMult_le : ∀ Δ : ℕ, 1 ≤ Δ → Δ < a → diffMult (freeY ρ) Δ ≤ 2 * D₀

/-- Deviation bound for the free coordinates in either half (`freeX` or `freeY`) embedded via
`e : Fin a ↪ Fin (2 * a)`. -/
private theorem joint_prob_freeHalf_dev_le {N : ℕ} {p : ℝ} (ha : 1 ≤ a)
    (hN_le : N ≤ 2 * a) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ)) (e : Fin a ↪ Fin (2 * a)) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * a)) N, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if (p * (N : ℝ) / 2) / 5 ≤
            |(#(univ.filter fun i : Fin a => (mergePA ρ₁ ρ₂) (e i) = none) : ℝ) -
              p * (N : ℝ) / 2| then
          rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin (2 * a)) N) : ℝ) ≤ 1 / 400 := by
  let A : Finset (Fin (2 * a)) := univ.map e
  have hcard_eq (ρ : PartialAssignment (Fin (2 * a))) :
      #(univ.filter fun i : Fin a => ρ (e i) = none) = #(A ∩ ρ.free) := by
    rw [← card_map e]
    congr 1
    ext k
    simp only [mem_map, mem_inter, A, mem_filter, mem_univ, true_and, PartialAssignment.mem_free]
    exact ⟨fun ⟨i, hi, heq⟩ => ⟨⟨i, heq⟩, heq ▸ hi⟩, fun ⟨⟨i, heq⟩, hi⟩ => ⟨i, heq ▸ hi, heq⟩⟩
  have hμA : (#A : ℝ) * (p * (N : ℝ) / ((2 * a : ℕ) : ℝ)) = p * (N : ℝ) / 2 := by
    simp only [A, card_map, card_univ, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have h := joint_prob_abs_card_inter_ge_le (M := 2 * a) (N := N) (by omega)
    hN_le hp0 hp1 A (by linarith)
  simp only [hμA, ← hcard_eq] at h
  refine h.trans ?_
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]
  linarith

open scoped Classical in
/-- Event-2 probability bound: under uniform `ρ₁ ∈ withFree (Fin (2 * a)) N` and `ρ₂ ~ R_p`,
`Pr[¬ GoodGeom (p * N) D₀ (mergePA ρ₁ ρ₂)] ≤ 1 / 100`. -/
theorem joint_prob_not_goodGeom_le {N D₀ : ℕ} {p : ℝ} (ha : 1 ≤ a)
    (hN_le : N ≤ 2 * a) (hD₀ : 1 ≤ D₀) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hm_ge : 20000 ≤ p * (N : ℝ))
    (hmD : 3 * (p * (N : ℝ)) ^ 2 ≤ 2 * (a : ℝ) * (D₀ : ℝ))
    (hD₀_pow : 400 * a ≤ 2 ^ D₀) :
    (∑ ρ₁ ∈ PartialAssignment.withFree (Fin (2 * a)) N, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
        if ¬ GoodGeom (p * (N : ℝ)) D₀ (mergePA ρ₁ ρ₂) then rpWeight p ρ₂ else 0) /
        (#(PartialAssignment.withFree (Fin (2 * a)) N) : ℝ) ≤
      1 / 100 := by
  let W := PartialAssignment.withFree (Fin (2 * a)) N
  let m : ℝ := p * (N : ℝ)
  have hbx : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
        rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN_le hp0 hp1 hm_ge
      ⟨fun i : Fin a => ⟨i.val, by omega⟩, fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  have hby : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)),
      if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then
        rpWeight p ρ₂ else 0) / (#W : ℝ) ≤ 1 / 400 :=
    joint_prob_freeHalf_dev_le ha hN_le hp0 hp1 hm_ge
      ⟨fun j : Fin a => ⟨a + j.val, by omega⟩,
        fun _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h))⟩
  have hpoint (ρ₁ ρ₂ : PartialAssignment (Fin (2 * a))) :
      (if ¬ GoodGeom m D₀ (mergePA ρ₁ ρ₂) then rpWeight p ρ₂ else 0) ≤
      (if (m / 2) / 5 ≤ |(#(freeX (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then rpWeight p ρ₂ else 0) +
      (if (m / 2) / 5 ≤ |(#(freeY (mergePA ρ₁ ρ₂)) : ℝ) - m / 2| then rpWeight p ρ₂ else 0) +
      ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0 := by
    have hw := rpWeight_nonneg hp0 hp1 ρ₂
    have hnn (P : Prop) [Decidable P] : 0 ≤ if P then rpWeight p ρ₂ else 0 := by
      split_ifs <;> linarith
    have hnn3 : 0 ≤ ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0 :=
      sum_nonneg fun _ _ => hnn _
    by_cases hgood : GoodGeom m D₀ (mergePA ρ₁ ρ₂)
    · rw [ite_eq_right (not_not.2 hgood)]
      exact add_nonneg (add_nonneg (hnn _) (hnn _)) hnn3
    · rw [ite_eq_left hgood]
      split_ifs with hx _ hy <;> try linarith only [hw, hnn3]
      obtain ⟨Δ, hΔ, hgt⟩ : ∃ Δ ∈ Ico 1 a, 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ := by
        by_contra h
        push Not at h
        exact hgood ⟨by linarith only [not_le.1 hx, hm_ge], by linarith only [not_le.1 hy, hm_ge],
          fun Δ h1 ha => h Δ (mem_Ico.2 ⟨h1, ha⟩)⟩
      have hle := (ite_eq_left hgt).symm.trans_le <| single_le_sum (s := Ico 1 a)
        (f := fun Δ => if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0)
        (fun _ _ => hnn _) hΔ
      linarith only [hle]
  have hdiv := div_le_div_of_nonneg_right
    (sum_le_sum fun ρ₁ (_ : ρ₁ ∈ W) => sum_le_sum fun ρ₂ (_ : ρ₂ ∈ univ) => hpoint ρ₁ ρ₂)
    (Nat.cast_nonneg #W)
  simp_rw [sum_add_distrib, add_div] at hdiv
  have hΔsum : (∑ ρ₁ ∈ W, ∑ ρ₂ : PartialAssignment (Fin (2 * a)), ∑ Δ ∈ Ico 1 a,
        if 2 * D₀ < diffMult (freeY (mergePA ρ₁ ρ₂)) Δ then rpWeight p ρ₂ else 0) / (#W : ℝ) ≤
      1 / 200 := by
    simp_rw [sum_comm (s := univ) (t := Ico 1 a)]
    rw [sum_comm, sum_div]
    calc _ ≤ ∑ _Δ ∈ Ico 1 a, (1 / (200 * (a : ℝ))) := sum_le_sum fun Δ hΔ =>
            (joint_prob_diffMult_ge_le ha hN_le hD₀ hp0 hp1 hmD (mem_Ico.1 hΔ).1).trans <| by
              rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
              cast_linarith
      _ ≤ (a : ℝ) * (1 / (200 * (a : ℝ))) := by
          rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le a 1) (by positivity)
      _ = 1 / 200 := by field_simp
  linarith only [hdiv, hbx, hby, hΔsum]

end DiffMultAndGoodGeom

end Cslib.Circuits.Boolean.AC0ShortPointList
