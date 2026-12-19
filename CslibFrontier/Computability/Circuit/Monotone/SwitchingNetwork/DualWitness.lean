/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier

import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Recursive truncated Fourier dual witness for directed `s-t` connectivity

This module constructs an original recursive degree-`(r + 2)` truncated Fourier dual witness
`dualWitness r` on `nDual r = 2 ^ (r + 2) - 2` internal cut variables, inspired by [Potechin2017]
(Lemma 5.7 and Definition 5.8, preprint pp. 39:29--39:30) and [ChanPotechin2014]. It proves
mean-one normalization (`expect_dualWitness_eq_one`), low-degree orthogonality against each
cut-crossing edge indicator `dualEdgeInd r i`
(`expect_dualEdgeInd_mul_dualWitness_mul_chi_eq_zero`), and an explicit `L²` bound
(`expect_dualWitness_sq_le`).

## Main definitions

* `Cslib.Circuits.Monotone.nDual`: number of internal cut variables `2 ^ (r + 2) - 2` at level `r`.
* `Cslib.Circuits.Monotone.dualWitness`: degree-`(r + 2)` truncated Fourier dual witness.
* `Cslib.Circuits.Monotone.dualEdgeInd`: indicator of a false-to-true cut crossing at edge `i`.

## Main results

* `Cslib.Circuits.Monotone.expect_dualWitness_eq_one`,
  `Cslib.Circuits.Monotone.expect_dualEdgeInd_mul_dualWitness_mul_chi_eq_zero`,
  `Cslib.Circuits.Monotone.expect_dualWitness_sq_le`.

## References

* [A. Potechin, *Bounds on Monotone Switching Networks for Directed Connectivity*, J. ACM 64(4),
  2017][Potechin2017]
* [S. M. Chan and A. Potechin, *Tight Bounds for Monotone Switching Networks via Fourier Analysis*,
  Theory of Computing 10(15), 2014][ChanPotechin2014]
-/

public section

namespace Cslib.Circuits.Monotone

open Cslib Cslib.BitString Finset
open scoped BigOperators

/-- Number of internal cut layers `2 ^ (r + 2) - 2` for the level-`r` recursive dual witness. -/
@[expose] def nDual (r : ℕ) : ℕ := 2 ^ (r + 2) - 2

/-- Every level `r` has at least two internal cut variables. -/
theorem two_le_nDual (r : ℕ) : 2 ≤ nDual r := by
  have h1 : 4 ≤ 2 ^ (r + 2) :=
    (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [nDual]
  omega

scoped grind_pattern two_le_nDual => nDual r

@[local grind =]
private theorem nDual_succ (r : ℕ) : nDual (r + 1) = 2 * nDual r + 2 := by
  have := two_le_nDual r
  simp only [nDual, pow_succ'] at this ⊢
  omega

private def dualSL (m : ℕ) (S : Finset ℕ) : Finset ℕ := S.filter (· < m)

private def dualSR (m : ℕ) (S : Finset ℕ) : Finset ℕ :=
  (S.filter (m + 2 ≤ ·)).image (· - (m + 2))

@[local simp]
private theorem dualSL_empty (m : ℕ) : dualSL m ∅ = ∅ := by simp [dualSL]

@[local simp]
private theorem dualSR_empty (m : ℕ) : dualSR m ∅ = ∅ := by simp [dualSR]

@[local grind =]
private theorem dualSL_insert_lt {m v : ℕ} (hv : v < m) (U : Finset ℕ) :
    dualSL m (insert v U) = insert v (dualSL m U) := by
  simp [dualSL, filter_insert, hv]

@[local grind =]
private theorem dualSL_insert_ge {m v : ℕ} (hv : m ≤ v) (U : Finset ℕ) :
    dualSL m (insert v U) = dualSL m U := by
  simp [dualSL, filter_insert, not_lt.2 hv]

@[local grind =]
private theorem dualSR_insert_ge {m v : ℕ} (hv : m + 2 ≤ v) (U : Finset ℕ) :
    dualSR m (insert v U) = insert (v - (m + 2)) (dualSR m U) := by
  simp [dualSR, filter_insert, hv]

@[local grind =]
private theorem dualSR_insert_lt {m v : ℕ} (hv : v < m + 2) (U : Finset ℕ) :
    dualSR m (insert v U) = dualSR m U := by
  simp [dualSR, filter_insert, not_le.2 hv]

private theorem notMem_dualSL {m j : ℕ} {U : Finset ℕ} (h : j ∉ U) : j ∉ dualSL m U :=
  fun hj => h (mem_filter.1 hj).1

private theorem notMem_dualSR {m j : ℕ} {U : Finset ℕ} (h : m + 2 + j ∉ U) : j ∉ dualSR m U :=
  fun hj => by
    rcases mem_image.1 hj with ⟨y, hy, hyq⟩
    have hy2 := (mem_filter.1 hy).2
    exact h ((show y = m + 2 + j by omega) ▸ (mem_filter.1 hy).1)

private theorem dualSL_subset {m : ℕ} (S : Finset ℕ) : dualSL m S ⊆ range m := fun _ hx =>
  mem_range.2 (mem_filter.1 hx).2

private theorem dualSR_subset {m : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2 * m + 2)) :
    dualSR m S ⊆ range m := fun _ hx => by
  rcases mem_image.1 hx with ⟨y, hy, rfl⟩
  have := mem_range.1 (hS (mem_filter.1 hy).1)
  have := (mem_filter.1 hy).2
  exact mem_range.2 (by omega)

private theorem dualSplit_card (m : ℕ) (S : Finset ℕ) :
    #S = #(dualSL m S) + #(dualSR m S) +
      (if m ∈ S then 1 else 0) + (if m + 1 ∈ S then 1 else 0) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hL : a ∉ dualSL m S := notMem_dualSL ha
    have hR : m + 2 ≤ a → a - (m + 2) ∉ dualSR m S := fun h =>
      notMem_dualSR (by rwa [Nat.add_sub_of_le h])
    grind [card_insert_of_notMem]

private def dualCoeff : ℕ → Finset ℕ → ℤ
  | 0, S =>
    if S = ∅ then 1
    else if S = {0} then 1
    else if S = {1} then -1
    else if S = {0, 1} then 3
    else 0
  | r + 1, S =>
    let m := nDual r
    if S ⊆ range (2 * m + 2) ∧ #S ≤ r + 3 then
      let SL := dualSL m S
      let SR := dualSR m S
      let s1 : ℤ := if m ∈ S then -1 else 1
      let s2 : ℤ := if m + 1 ∈ S then -1 else 1
      dualCoeff r SR - s1 * dualCoeff r SL * dualCoeff r SR +
        s1 * s2 * (-1 : ℤ) ^ #SR * dualCoeff r SL
    else 0

private def dualFormula (r : ℕ) (SL SR : Finset ℕ) (s1 s2 : ℤ) : ℤ :=
  dualCoeff r SR - s1 * dualCoeff r SL * dualCoeff r SR +
    s1 * s2 * (-1 : ℤ) ^ #SR * dualCoeff r SL

@[local simp]
private theorem dualCoeff_empty (r : ℕ) : dualCoeff r ∅ = 1 := by
  induction r with
  | zero => simp [dualCoeff]
  | succ r ih => grind [dualCoeff, dualSL_empty, dualSR_empty]

private theorem dualCoeff_card_le (r : ℕ) {S : Finset ℕ} (h : dualCoeff r S ≠ 0) :
    #S ≤ r + 2 := by
  cases r with
  | zero =>
    simp only [dualCoeff] at h
    split_ifs at h <;> simp_all
  | succ r =>
    by_cases hcond : S ⊆ range (2 * nDual r + 2) ∧ #S ≤ r + 3
    · exact hcond.2
    · simp [dualCoeff, hcond] at h

private theorem dualCoeff_succ_eq {r : ℕ} {S : Finset ℕ}
    (hsub : S ⊆ range (nDual (r + 1))) (hcard : #S ≤ r + 3) :
    dualCoeff (r + 1) S =
      dualFormula r (dualSL (nDual r) S) (dualSR (nDual r) S)
        (if nDual r ∈ S then -1 else 1) (if nDual r + 1 ∈ S then -1 else 1) := by
  rw [nDual_succ] at hsub
  simp only [dualCoeff, dualFormula, hsub, hcard, and_self, ↓reduceIte]

private theorem dualSplit_empty_of_ge {m r : ℕ} {U : Finset ℕ} (hcard : #U ≤ r + 1) :
    (#(dualSL m U) ≥ r + 1 → dualSR m U = ∅ ∧ m ∉ U ∧ m + 1 ∉ U) ∧
    (#(dualSR m U) ≥ r + 1 → dualSL m U = ∅ ∧ m ∉ U ∧ m + 1 ∉ U) := by
  have := dualSplit_card m U
  grind [card_eq_zero]

private theorem dualFormula_left_zero {r : ℕ} {U : Finset ℕ} {k a b : ℤ} (hcard : #U ≤ r + 1)
    (hlt : #(dualSL (nDual r) U) < r + 1 → a = 0)
    (hb : b = k * (-(if nDual r ∈ U then (-1 : ℤ) else 1) * dualCoeff r (dualSR (nDual r) U) +
      (if nDual r ∈ U then (-1 : ℤ) else 1) * (if nDual r + 1 ∈ U then (-1 : ℤ) else 1) *
        (-1 : ℤ) ^ #(dualSR (nDual r) U)) * a) : b = 0 := by
  rcases Nat.lt_or_ge #(dualSL (nDual r) U) (r + 1) with h | h
  · rw [hb, hlt h, mul_zero]
  · obtain ⟨hSR0, hmU, hm1U⟩ := (dualSplit_empty_of_ge hcard).1 h
    simp [hb, hSR0, hmU, hm1U]

private theorem dualFormula_right_zero {r : ℕ} {U : Finset ℕ} {k a b : ℤ} (hcard : #U ≤ r + 1)
    (hlt : #(dualSR (nDual r) U) < r + 1 → a = 0)
    (hb : b = k * (1 - (if nDual r ∈ U then (-1 : ℤ) else 1) *
      dualCoeff r (dualSL (nDual r) U)) * a) : b = 0 := by
  rcases Nat.lt_or_ge #(dualSR (nDual r) U) (r + 1) with h | h
  · rw [hb, hlt h, mul_zero]
  · obtain ⟨hSL0, hmU, -⟩ := (dualSplit_empty_of_ge hcard).2 h
    simp [hb, hSL0, hmU]

private structure DualOrthog (r : ℕ) : Prop where
  left : ∀ U ⊆ range (nDual r), 0 ∉ U → #U ≤ r →
    dualCoeff r U - dualCoeff r (insert 0 U) = 0
  right : ∀ U ⊆ range (nDual r), nDual r - 1 ∉ U → #U ≤ r →
    dualCoeff r U + dualCoeff r (insert (nDual r - 1) U) = 0
  mid : ∀ i, 1 ≤ i → i < nDual r → ∀ U ⊆ range (nDual r), i - 1 ∉ U → i ∉ U → #U ≤ r →
    dualCoeff r U + dualCoeff r (insert (i - 1) U) -
      dualCoeff r (insert i U) - dualCoeff r (insert (i - 1) (insert i U)) = 0

private theorem dualCoeff_orthog_mid_step (r : ℕ) (ih : DualOrthog r)
    {i : ℕ} (hi1 : 1 ≤ i) (hi2 : i < nDual (r + 1)) {U : Finset ℕ}
    (hU : U ⊆ range (nDual (r + 1))) (hi1U : i - 1 ∉ U) (hiU : i ∉ U) (hcard : #U ≤ r + 1) :
    dualCoeff (r + 1) U + dualCoeff (r + 1) (insert (i - 1) U) -
      dualCoeff (r + 1) (insert i U) - dualCoeff (r + 1) (insert (i - 1) (insert i U)) = 0 := by
  have hU' : U ⊆ range (2 * nDual r + 2) := nDual_succ r ▸ hU
  have hS1 : insert (i - 1) U ⊆ range (nDual (r + 1)) := insert_subset (mem_range.2 (by omega)) hU
  have hS2 : insert i U ⊆ range (nDual (r + 1)) := insert_subset (mem_range.2 hi2) hU
  have hS12 : insert (i - 1) (insert i U) ⊆ range (nDual (r + 1)) :=
    insert_subset (mem_range.2 (by omega)) hS2
  rw [dualCoeff_succ_eq hU (by omega),
    dualCoeff_succ_eq hS1 (by grind [card_insert_le]),
    dualCoeff_succ_eq hS2 (by grind [card_insert_le]),
    dualCoeff_succ_eq hS12 (by grind [card_insert_le])]
  by_cases hi_lt : i < nDual r
  · exact dualFormula_left_zero (k := 1) hcard (fun hlt => ih.mid i hi1 hi_lt _ (dualSL_subset U)
      (notMem_dualSL hi1U) (notMem_dualSL hiU) (Nat.lt_succ_iff.1 hlt)) (by grind [dualFormula])
  · by_cases him : i = nDual r
    · subst him
      exact dualFormula_left_zero (k := 2) hcard
        (fun hlt => ih.right _ (dualSL_subset U) (notMem_dualSL hi1U) (Nat.lt_succ_iff.1 hlt))
        (by grind [dualFormula])
    · by_cases him1 : i = nDual r + 1
      · subst him1
        grind [dualFormula]
      · by_cases him2 : i = nDual r + 2
        · subst him2
          have h0SR : 0 ∉ dualSR (nDual r) U := notMem_dualSR (by simpa using hiU)
          exact dualFormula_right_zero (k := 2) hcard
            (fun hlt => ih.left _ (dualSR_subset hU') h0SR (Nat.lt_succ_iff.1 hlt))
            (by grind [dualFormula, card_insert_of_notMem h0SR, pow_succ'])
        · set j := i - (nDual r + 2)
          have hj1SR : j - 1 ∉ dualSR (nDual r) U :=
            notMem_dualSR (by rwa [show nDual r + 2 + (j - 1) = i - 1 by omega])
          have hjSR : j ∉ dualSR (nDual r) U :=
            notMem_dualSR (by rwa [show nDual r + 2 + j = i by omega])
          have hj12 : j - 1 ∉ insert j (dualSR (nDual r) U) := by
            simpa [hj1SR] using (by omega : j - 1 ≠ j)
          exact dualFormula_right_zero (k := 1) hcard
            (fun hlt => ih.mid j (by omega) (by grind) _ (dualSR_subset hU') hj1SR hjSR
              (Nat.lt_succ_iff.1 hlt))
            (by grind [dualFormula, card_insert_of_notMem hj12, card_insert_of_notMem hj1SR,
              card_insert_of_notMem hjSR, pow_succ'])

private theorem dualCoeff_orthog (r : ℕ) : DualOrthog r := by
  induction r with
  | zero =>
    refine ⟨fun U _ _ hc => by simp [card_eq_zero.1 (Nat.le_zero.1 hc), dualCoeff],
      fun U _ _ hc => by simp [card_eq_zero.1 (Nat.le_zero.1 hc), dualCoeff, nDual],
      fun i hi1 hi2 U _ _ _ hc => ?_⟩
    obtain rfl : U = ∅ := card_eq_zero.1 (Nat.le_zero.1 hc)
    obtain rfl : i = 1 := by
      simp only [nDual] at hi2
      omega
    decide
  | succ r ih =>
    refine ⟨fun U hU h0U hcard => ?_, fun U hU hrU hcard => ?_,
      fun _ hi1 hi2 _ hU hi1U hiU hcard =>
        dualCoeff_orthog_mid_step r ih hi1 hi2 hU hi1U hiU hcard⟩
    · have h0sub : insert 0 U ⊆ range (nDual (r + 1)) :=
        insert_subset (mem_range.2 (by grind)) hU
      rw [dualCoeff_succ_eq hU (by omega),
        dualCoeff_succ_eq h0sub ((card_insert_le _ _).trans (by omega))]
      exact dualFormula_left_zero (k := 1) hcard
        (fun hlt => ih.left _ (dualSL_subset U) (notMem_dualSL h0U) (by omega))
        (by grind [dualFormula])
    · have hU' : U ⊆ range (2 * nDual r + 2) := nDual_succ r ▸ hU
      have hsub : insert (nDual (r + 1) - 1) U ⊆ range (nDual (r + 1)) :=
        insert_subset (mem_range.2 (by grind)) hU
      have hrSR : nDual r - 1 ∉ dualSR (nDual r) U := notMem_dualSR
        (by rwa [show nDual r + 2 + (nDual r - 1) = nDual (r + 1) - 1 by grind])
      rw [dualCoeff_succ_eq hU (by omega),
        dualCoeff_succ_eq hsub ((card_insert_le _ _).trans (by omega))]
      exact dualFormula_right_zero (k := 1) hcard
        (fun hlt => ih.right _ (dualSR_subset hU') hrSR (by omega))
        (by grind [dualFormula, card_insert_of_notMem hrSR, pow_succ'])

private theorem one_add_natAbs_dualCoeff_le (r : ℕ) (S : Finset ℕ) :
    1 + (dualCoeff r S).natAbs ≤ 2 ^ (#S ^ 2 + 1) := by
  induction r generalizing S with
  | zero =>
    simp only [dualCoeff]
    split_ifs <;> simp_all [Nat.one_le_pow]
  | succ r ih =>
    by_cases hcond : S ⊆ range (2 * nDual r + 2) ∧ #S ≤ r + 3
    · rw [dualCoeff_succ_eq (nDual_succ r ▸ hcond.1) hcond.2]
      have hsplit := dualSplit_card (nDual r) S
      set SL := dualSL (nDual r) S
      set SR := dualSR (nDual r) S
      set s1 : ℤ := if nDual r ∈ S then -1 else 1
      set s2 : ℤ := if nDual r + 1 ∈ S then -1 else 1
      have hs (k : ℕ) : (if k ∈ S then (-1 : ℤ) else 1).natAbs = 1 := by split_ifs <;> decide
      have h2le : 2 ≤ 2 ^ (#S ^ 2 + 1) :=
        (Nat.pow_le_pow_right (by decide) (by omega) : 2 ^ 1 ≤ 2 ^ (#S ^ 2 + 1))
      by_cases h0 : (SL = ∅ ∧ nDual r ∉ S) ∨ (SR = ∅ ∧ nDual r ∉ S ∧ nDual r + 1 ∉ S)
      · have h1 : (dualFormula r SL SR s1 s2).natAbs = 1 := by
          rcases h0 with ⟨hL, hm⟩ | ⟨hR, hm, hm1⟩
          · simp only [dualFormula, hL, hm, s1, s2, ↓reduceIte, dualCoeff_empty, one_mul,
              sub_self, zero_add]
            split_ifs <;> simp [Int.natAbs_pow]
          · simp [dualFormula, hR, hm, hm1, s1, s2]
        omega
      · push Not at h0
        have htri : (dualFormula r SL SR s1 s2).natAbs ≤
            (dualCoeff r SR).natAbs + (dualCoeff r SL).natAbs * (dualCoeff r SR).natAbs +
              (dualCoeff r SL).natAbs := by
          have hp : ((-1 : ℤ) ^ #SR).natAbs = 1 := by simp [Int.natAbs_pow]
          dsimp only [dualFormula]
          refine ((Int.natAbs_add_le _ _).trans
            (Nat.add_le_add_right (Int.natAbs_sub_le _ _) _)).trans_eq ?_
          simp only [Int.natAbs_mul, s1, s2, hs, hp, one_mul]
        have hexp : #SL ^ 2 + 1 + (#SR ^ 2 + 1) ≤ #S ^ 2 + 1 := by
          by_cases hm : nDual r ∈ S ∨ nDual r + 1 ∈ S
          · have : 1 ≤ (if nDual r ∈ S then 1 else 0) + (if nDual r + 1 ∈ S then 1 else 0) := by
              rcases hm with h | h <;> simp [h]
            nlinarith
          · push Not at hm
            simp only [hm.1, hm.2, ↓reduceIte, add_zero] at hsplit
            have : 1 ≤ #SL := card_pos.2 (ne_empty_iff_nonempty.1 fun h => hm.1 (h0.1 h))
            have : 1 ≤ #SR := card_pos.2 (ne_empty_iff_nonempty.1 fun h => hm.2 (h0.2 h hm.1))
            nlinarith
        calc 1 + (dualFormula r SL SR s1 s2).natAbs
            ≤ (1 + (dualCoeff r SL).natAbs) * (1 + (dualCoeff r SR).natAbs) := by nlinarith
          _ ≤ 2 ^ (#SL ^ 2 + 1) * 2 ^ (#SR ^ 2 + 1) := Nat.mul_le_mul (ih _) (ih _)
          _ = 2 ^ (#SL ^ 2 + 1 + (#SR ^ 2 + 1)) := (pow_add 2 _ _).symm
          _ ≤ 2 ^ (#S ^ 2 + 1) := Nat.pow_le_pow_right (by decide) hexp
    · simp only [dualCoeff, hcond, ↓reduceIte, Int.natAbs_zero, add_zero]
      exact Nat.one_le_pow _ 2 (by decide)

/-- Original recursive degree-`(r + 2)` truncated dual witness on `nDual r = 2 ^ (r + 2) - 2`
internal cut variables built from `dualCoeff`, inspired by [Potechin2017] (arXiv:0911.0664v7,
Lemma 5.7 and Definition 5.8, preprint pp. 39:29--39:30). -/
noncomputable def dualWitness (r : ℕ) (x : BitString (nDual r)) : ℝ :=
  ∑ S : Finset (Fin (nDual r)), (dualCoeff r (S.map Fin.valEmbedding) : ℝ) * chi ℝ S x

private theorem fourierCoeff_dualWitness (r : ℕ) (U : Finset (Fin (nDual r))) :
    fourierCoeff (dualWitness r) U = (dualCoeff r (U.map Fin.valEmbedding) : ℝ) :=
  fourierCoeff_sum_mul_chi _ U

/-- The recursive dual witness has uniform expectation `1`. -/
theorem expect_dualWitness_eq_one (r : ℕ) :
    𝔼 x : BitString (nDual r), dualWitness r x = 1 := by
  rw [← fourierCoeff_empty, fourierCoeff_dualWitness, map_empty, dualCoeff_empty]
  norm_num

/-- Indicator of a false-to-true cut crossing at edge `i` along a layered path of length
`nDual r + 1`. -/
noncomputable def dualEdgeInd (r : ℕ) (i : Fin (nDual r + 1))
    (x : BitString (nDual r)) : ℝ :=
  if _ : i.val = 0 then
    if x ⟨0, by grind⟩ then 1 else 0
  else if _ : i.val = nDual r then
    if x ⟨nDual r - 1, by grind⟩ = false then 1 else 0
  else
    if x ⟨i.val - 1, by omega⟩ = false ∧ x ⟨i.val, by omega⟩ = true then 1 else 0

/-- At edge `0`, `dualEdgeInd` tests `x 0 = true`. -/
@[scoped grind =]
theorem dualEdgeInd_zero {r : ℕ} {i : Fin (nDual r + 1)} (hi : i.val = 0)
    (x : BitString (nDual r)) :
    dualEdgeInd r i x = if x ⟨0, by grind⟩ then 1 else 0 := by
  simp [dualEdgeInd, hi]

/-- At the final edge `nDual r`, `dualEdgeInd` tests `x (nDual r - 1) = false`. -/
@[scoped grind =]
theorem dualEdgeInd_last {r : ℕ} {i : Fin (nDual r + 1)} (hil : i.val = nDual r)
    (x : BitString (nDual r)) :
    dualEdgeInd r i x = if x ⟨nDual r - 1, by grind⟩ = false then 1 else 0 := by
  have hn0 : nDual r ≠ 0 := by grind
  simp [dualEdgeInd, hil, hn0]

/-- At an interior edge `0 < i < nDual r`, `dualEdgeInd` tests
`(x (i - 1), x i) = (false, true)`. -/
@[scoped grind =]
theorem dualEdgeInd_mid {r : ℕ} {i : Fin (nDual r + 1)} (hi0 : i.val ≠ 0)
    (hil : i.val ≠ nDual r) (x : BitString (nDual r)) :
    dualEdgeInd r i x =
      if x ⟨i.val - 1, by omega⟩ = false ∧ x ⟨i.val, by omega⟩ = true then 1 else 0 := by
  simp [dualEdgeInd, hi0, hil]

/-- The edge indicator is `{0, 1}`-valued, so its square is at most `1`. -/
theorem dualEdgeInd_sq_le_one (r : ℕ) (i : Fin (nDual r + 1)) (x : BitString (nDual r)) :
    dualEdgeInd r i x ^ 2 ≤ 1 := by
  dsimp only [dualEdgeInd]
  split_ifs <;> norm_num

private theorem chi_insert_of_notMem {n : ℕ} {a : Fin n} {U : Finset (Fin n)} (ha : a ∉ U)
    (x : BitString n) : chi ℝ (insert a U) x = chi ℝ {a} x * chi ℝ U x :=
  chi_union (disjoint_singleton_left.2 ha) x

private theorem one_add_sign_chi_mul_chi {n : ℕ} (s : ℝ) (hs : s * s = 1) (a : Fin n)
    (U : Finset (Fin n)) (x : BitString n) :
    (1 + s * chi ℝ {a} x) * chi ℝ U x =
      (if a ∈ U then s else 1) * (chi ℝ (U.erase a) x + s * chi ℝ (insert a (U.erase a)) x) := by
  by_cases ha : a ∈ U
  · have hU : chi ℝ U x = chi ℝ {a} x * chi ℝ (U.erase a) x := by
      conv_lhs => rw [← insert_erase ha]
      exact chi_insert_of_notMem (notMem_erase a U) x
    have hsq : chi ℝ {a} x * chi ℝ {a} x = 1 := chi_mul_self {a} x
    simp only [ha, ↓reduceIte, chi_insert_of_notMem (notMem_erase a U), hU]
    linear_combination (s * chi ℝ (U.erase a) x) * hsq -
      (chi ℝ {a} x * chi ℝ (U.erase a) x) * hs
  · simp only [ha, ↓reduceIte, erase_eq_of_notMem ha, chi_insert_of_notMem ha]
    ring

private theorem ite_eq_one_add_chi {n : ℕ} (b : Bool) (a : Fin n) (x : BitString n) :
    (if x a = b then (1 : ℝ) else 0) = (1 + (if b then (-1 : ℝ) else 1) * chi ℝ {a} x) / 2 := by
  cases b <;> cases hx : x a <;> simp [chi_singleton, signVal, hx]

private theorem expect_ind_dualWitness (r : ℕ) (b : Bool) (a : Fin (nDual r))
    (U : Finset (Fin (nDual r))) :
    𝔼 x : BitString (nDual r), (if x a = b then (1 : ℝ) else 0) * dualWitness r x * chi ℝ U x =
      ((if a ∈ U then (if b then (-1 : ℝ) else 1) else 1) / 2) *
        ((dualCoeff r ((U.erase a).map Fin.valEmbedding) : ℝ) +
          (if b then (-1 : ℝ) else 1) *
            (dualCoeff r (insert (a : ℕ) ((U.erase a).map Fin.valEmbedding)) : ℝ)) := by
  let s : ℝ := if b then -1 else 1
  have hs : s * s = 1 := by cases b <;> norm_num [s]
  have hpt (x : BitString (nDual r)) :
      (if x a = b then (1 : ℝ) else 0) * dualWitness r x * chi ℝ U x =
        ((if a ∈ U then s else 1) / 2) *
          (dualWitness r x * chi ℝ (U.erase a) x +
            s * (dualWitness r x * chi ℝ (insert a (U.erase a)) x)) := by
    rw [ite_eq_one_add_chi]
    linear_combination (dualWitness r x / 2) * one_add_sign_chi_mul_chi s hs a U x
  simp_rw [hpt, ← mul_expect, expect_add_distrib, ← mul_expect]
  change _ * (fourierCoeff (dualWitness r) (U.erase a) +
    s * fourierCoeff (dualWitness r) (insert a (U.erase a))) = _
  rw [fourierCoeff_dualWitness, fourierCoeff_dualWitness, map_insert, Fin.valEmbedding_apply]

private theorem map_valEmbedding_subset_range {m : ℕ} (U : Finset (Fin m)) :
    U.map Fin.valEmbedding ⊆ range m := fun _ hy => by
  rcases mem_map.1 hy with ⟨z, _, rfl⟩
  exact mem_range.2 z.isLt

private theorem notMem_map_valEmbedding {m : ℕ} {a : Fin m} {U : Finset (Fin m)} (ha : a ∉ U) :
    (a : ℕ) ∉ U.map Fin.valEmbedding := fun h => by
  rcases mem_map.1 h with ⟨z, hz, hza⟩
  exact ha ((show z = a from Fin.ext (by simpa using hza)) ▸ hz)

private theorem card_map_erase_le {m r : ℕ} {U : Finset (Fin m)} (hU : #U ≤ r) (a : Fin m) :
    #((U.erase a).map Fin.valEmbedding) ≤ r := by
  rw [card_map]
  exact card_erase_le.trans hU

/-- Orthogonality of `dualEdgeInd r i * dualWitness r` against every Fourier character of degree
at most `r`. -/
theorem expect_dualEdgeInd_mul_dualWitness_mul_chi_eq_zero (r : ℕ)
    (i : Fin (nDual r + 1)) {U : Finset (Fin (nDual r))} (hU : #U ≤ r) :
    𝔼 x : BitString (nDual r), dualEdgeInd r i x * dualWitness r x * chi ℝ U x = 0 := by
  by_cases hi0 : i.val = 0
  · let a : Fin (nDual r) := ⟨0, by grind⟩
    simp_rw [dualEdgeInd_zero hi0]
    rw [expect_ind_dualWitness r true a U]
    have hdiff : (dualCoeff r ((U.erase a).map Fin.valEmbedding) : ℝ) -
        (dualCoeff r (insert (0 : ℕ) ((U.erase a).map Fin.valEmbedding)) : ℝ) = 0 := by
      exact_mod_cast (dualCoeff_orthog r).left _ (map_valEmbedding_subset_range _)
        (notMem_map_valEmbedding (notMem_erase a U)) (card_map_erase_le hU a)
    simp only [ite_true]
    linear_combination ((if a ∈ U then (-1 : ℝ) else 1) / 2) * hdiff
  · by_cases hilast : i.val = nDual r
    · let b : Fin (nDual r) := ⟨nDual r - 1, by grind⟩
      simp_rw [dualEdgeInd_last hilast]
      rw [expect_ind_dualWitness r false b U]
      have hsum : (dualCoeff r ((U.erase b).map Fin.valEmbedding) : ℝ) +
          (dualCoeff r (insert (nDual r - 1) ((U.erase b).map Fin.valEmbedding)) : ℝ) = 0 := by
        exact_mod_cast (dualCoeff_orthog r).right _ (map_valEmbedding_subset_range _)
          (notMem_map_valEmbedding (notMem_erase b U)) (card_map_erase_le hU b)
      simp only [Bool.false_eq_true, ite_false, ite_self]
      linear_combination (1 / 2 : ℝ) * hsum
    · have hi2 : i.val < nDual r := by omega
      let a : Fin (nDual r) := ⟨i.val - 1, by omega⟩
      let b : Fin (nDual r) := ⟨i.val, hi2⟩
      let U' : Finset (Fin (nDual r)) := (U.erase b).erase a
      have hpt (x : BitString (nDual r)) :
          dualEdgeInd r i x * dualWitness r x * chi ℝ U x =
            ((if b ∈ U then (-1 : ℝ) else 1) / 2) *
              ((if x a = false then (1 : ℝ) else 0) * dualWitness r x * chi ℝ (U.erase b) x -
               (if x a = false then (1 : ℝ) else 0) * dualWitness r x *
                 chi ℝ (insert b (U.erase b)) x) := by
        have hind : dualEdgeInd r i x =
            (if x a = false then (1 : ℝ) else 0) * ((1 + (-1 : ℝ) * chi ℝ {b} x) / 2) := by
          rw [dualEdgeInd_mid hi0 hilast]
          change (if x a = false ∧ x b = true then (1 : ℝ) else 0) = _
          cases hx : x a <;> cases hy : x b <;> simp [chi_singleton, signVal, hy]
        rw [hind]
        linear_combination (dualWitness r x * (if x a = false then (1 : ℝ) else 0) / 2) *
          one_add_sign_chi_mul_chi (-1) (by ring) b U x
      have her : (insert b (U.erase b)).erase a = insert b U' := by
        ext z
        simp only [U', mem_erase, mem_insert]
        grind [Fin.ext_iff]
      simp_rw [hpt, ← mul_expect, expect_sub_distrib, expect_ind_dualWitness r false a, her,
        map_insert, Fin.valEmbedding_apply, Bool.false_eq_true, ite_false, ite_self]
      have hmid : (dualCoeff r (U'.map Fin.valEmbedding) : ℝ) +
          (dualCoeff r (insert (i.val - 1) (U'.map Fin.valEmbedding)) : ℝ) -
          (dualCoeff r (insert i.val (U'.map Fin.valEmbedding)) : ℝ) -
          (dualCoeff r (insert (i.val - 1) (insert i.val (U'.map Fin.valEmbedding))) : ℝ) = 0 := by
        exact_mod_cast (dualCoeff_orthog r).mid i.val (by omega) hi2 _
          (map_valEmbedding_subset_range U') (notMem_map_valEmbedding (notMem_erase a _))
          (notMem_map_valEmbedding fun h => notMem_erase b U (mem_of_mem_erase h))
          (card_map_erase_le (card_erase_le.trans hU) a)
      linear_combination ((if b ∈ U then (-1 : ℝ) else 1) / 4) * hmid

/-- Explicit `L²` upper bound on the level-`r` recursive dual witness. -/
theorem expect_dualWitness_sq_le (r : ℕ) :
    𝔼 x : BitString (nDual r), dualWitness r x ^ 2 ≤ (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
  rw [expect_sq_eq_sum_fourierCoeff_sq]
  simp_rw [fourierCoeff_dualWitness]
  rw [← sum_subset (filter_subset (·.card ≤ r + 2) univ) fun S _ hS => by
    have hcoeff : dualCoeff r (S.map Fin.valEmbedding) = 0 := by
      by_contra hne
      have hc := dualCoeff_card_le r hne
      rw [card_map] at hc
      exact (not_and.1 (by simpa [mem_filter] using hS) (mem_univ S)) hc
    simp [hcoeff]]
  have hterm : ∀ S ∈ univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2),
      (dualCoeff r (S.map Fin.valEmbedding) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by
    intro S hS
    have hSc : #S ≤ r + 2 := (mem_filter.1 hS).2
    have hnat : (dualCoeff r (S.map Fin.valEmbedding)).natAbs ≤ 2 ^ ((r + 2) ^ 2 + 1) := by
      have h := one_add_natAbs_dualCoeff_le r (S.map Fin.valEmbedding)
      rw [card_map] at h
      exact (Nat.le_add_left _ 1).trans (h.trans (Nat.pow_le_pow_right (by decide) (by gcongr)))
    rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast,
      show 2 * (r + 2) ^ 2 + 2 = ((r + 2) ^ 2 + 1) * 2 by ring, pow_mul]
    gcongr
    exact_mod_cast hnat
  have hcount : nDual r + 1 ≤ 2 ^ (r + 2) := by grind [nDual]
  calc ∑ S ∈ univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2),
          (dualCoeff r (S.map Fin.valEmbedding) : ℝ) ^ 2
      ≤ (#(univ.filter (fun S : Finset (Fin (nDual r)) => #S ≤ r + 2)) : ℝ) *
          (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by
        simpa [sum_const, nsmul_eq_mul] using sum_le_sum hterm
    _ ≤ ((nDual r + 1 : ℕ) : ℝ) ^ (r + 2) * (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by
        gcongr
        exact_mod_cast (by simpa [Fintype.card_fin] using
          BitString.card_filter_card_le_le_pow (ι := Fin (nDual r)) (r + 2))
    _ ≤ ((2 ^ (r + 2) : ℕ) : ℝ) ^ (r + 2) * (2 : ℝ) ^ (2 * (r + 2) ^ 2 + 2) := by gcongr
    _ = (2 : ℝ) ^ (3 * (r + 2) ^ 2 + 2) := by
        push_cast
        rw [← pow_mul, ← pow_add]
        ring_nf

end Cslib.Circuits.Monotone
