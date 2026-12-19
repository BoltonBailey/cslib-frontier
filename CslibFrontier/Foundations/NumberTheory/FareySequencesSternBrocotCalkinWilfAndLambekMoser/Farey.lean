/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Rat.Defs

import Mathlib.Data.Rat.Floor
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Farey Sequences, Cauchy Neighbors, Ford Circles, and Dirichlet–Farey Approximation

Strictly computable (`0 noncomputable`), zero-`Real`, and zero-`Complex` formalization of Farey
sequences `fareyList n` of order `n ≥ 1`, their exact Euler-totient cardinality, A.-L. Cauchy's
(1816) two-way unimodular neighbor theorem and mediant law, L. R. Ford's (1938) horocycle
disjointness and tangency theorem, and P. G. L. Dirichlet's (1842) coprime `1 / (N + 1)` rational
approximation theorem.

## Main definitions

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fareyFinset`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fareyList`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.IsFareyAdjacent`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fordCircleRadius`

## Main results

* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.fareyList_sorted_mem_and_card`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.cauchy_farey_neighbor_iff`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.farey_mediant_law`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.ford_circle_disjoint_and_tangent_iff`
* `Cslib.NumberTheory.FareySternBrocotAndCalkinWilf.dirichlet_farey_rational_approx`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.FareySternBrocotAndCalkinWilf

open scoped BigOperators

/-! ### 1. Farey sequences (1816), Cauchy neighbors, Ford circles (1938), & Dirichlet–Farey -/

/-- Computable finite set of reduced rationals `q ∈ [0, 1]` with denominator `q.den ≤ n`. -/
@[expose] def fareyFinset (n : ℕ) : Finset ℚ :=
  (Finset.Icc 1 n).biUnion fun b =>
    ((Finset.range (b + 1)).filter fun a => Nat.Coprime a b).image fun (a : ℕ) => (a : ℚ) / (b : ℚ)

/-- Computable strictly increasing Farey sequence `F_n : List ℚ` of order `n`. -/
@[expose] def fareyList (n : ℕ) : List ℚ :=
  (fareyFinset n).sort (· ≤ ·)

private lemma rat_num_den_div_of_coprime {a b : ℕ} (hb : b ≠ 0) (hcop : Nat.Coprime a b) :
    ((a : ℚ) / (b : ℚ)).num = (a : ℤ) ∧ ((a : ℚ) / (b : ℚ)).den = b := by
  let r : ℚ := { num := a, den := b, den_nz := hb, reduced := by simpa using hcop }
  have hr : (a : ℚ) / (b : ℚ) = r := by simpa [r] using Rat.num_div_den r
  rw [hr]
  exact ⟨rfl, rfl⟩

private lemma rat_num_le_den_of_le_one {q : ℚ} (hq1 : q ≤ 1) : q.num ≤ (q.den : ℤ) := by
  have h1 : (q.num : ℚ) / (q.den : ℚ) ≤ 1 := by
    rw [Rat.num_div_den]
    exact hq1
  have hd : (0 : ℚ) < (q.den : ℚ) := by positivity
  exact_mod_cast (div_le_one hd).mp h1

private lemma mem_fareyFinset_iff {n : ℕ} {q : ℚ} :
    q ∈ fareyFinset n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  simp only [fareyFinset, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨b, ⟨hb1, hbn⟩, a, ⟨hab, hcop⟩, rfl⟩
    have hnd := rat_num_den_div_of_coprime (by omega) hcop
    have hbq : (0 : ℚ) < (b : ℚ) := by positivity
    refine ⟨by positivity, (div_le_one hbq).mpr (by exact_mod_cast Nat.lt_succ_iff.mp hab), ?_⟩
    rw [hnd.right]
    exact hbn
  · rintro ⟨hq0, hq1, hqden⟩
    have hnn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
    have hle := rat_num_le_den_of_le_one hq1
    have hnat : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hnn
    refine ⟨q.den, ⟨q.den_pos, hqden⟩, q.num.natAbs, ⟨by omega, q.reduced⟩, ?_⟩
    rw [← Int.cast_natCast, hnat, Rat.num_div_den]

private lemma mem_fareyList_iff {n : ℕ} {q : ℚ} :
    q ∈ fareyList n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n := by
  rw [fareyList, Finset.mem_sort, mem_fareyFinset_iff]

private lemma fareyFinset_card {n : ℕ} (hn : 1 ≤ n) :
    (fareyFinset n).card = 1 + ∑ k ∈ Finset.Icc 1 n, Nat.totient k := by
  unfold fareyFinset
  rw [Finset.card_biUnion]
  · have hterm : ∀ b ∈ Finset.Icc 1 n,
        (((Finset.range (b + 1)).filter fun a => Nat.Coprime a b).image
          fun (a : ℕ) => (a : ℚ) / (b : ℚ)).card =
        if b = 1 then 1 + Nat.totient 1 else Nat.totient b := by
      intro b hb
      simp only [Finset.mem_Icc] at hb
      rw [Finset.card_image_of_injOn]
      · split_ifs with hb1
        · subst hb1
          decide
        · rw [Nat.totient_eq_card_coprime]
          congr 1
          ext a
          simp only [Finset.mem_filter, Finset.mem_range, Nat.coprime_comm]
          refine ⟨fun ⟨ha, hc⟩ => ⟨?_, hc⟩, fun ⟨ha, hc⟩ => ⟨by omega, hc⟩⟩
          by_contra hge
          have : a = b := by omega
          subst this
          rw [Nat.coprime_self] at hc
          exact hb1 hc
      · intro a₁ ha₁ a₂ ha₂ heq
        simp only [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
        have h1 := (rat_num_den_div_of_coprime (by omega) ha₁.right).left
        have h2 := (rat_num_den_div_of_coprime (by omega) ha₂.right).left
        exact_mod_cast (h1.symm.trans (congrArg Rat.num heq |>.trans h2))
    rw [Finset.sum_congr rfl hterm]
    have h1mem : (1 : ℕ) ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨le_rfl, hn⟩
    rw [← Finset.add_sum_erase _ _ h1mem, ← Finset.add_sum_erase _ Nat.totient h1mem]
    have hrest :
        ∑ x ∈ (Finset.Icc 1 n).erase 1, (if x = 1 then 1 + Nat.totient 1 else Nat.totient x) =
        ∑ x ∈ (Finset.Icc 1 n).erase 1, Nat.totient x :=
      Finset.sum_congr rfl fun x hx => by simp only [Finset.ne_of_mem_erase hx, ↓reduceIte]
    simp only [hrest, ↓reduceIte]
    omega
  · intro b₁ hb₁ b₂ hb₂ hne
    simp only [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [Finset.mem_image, Finset.mem_filter] at hq₁ hq₂
    rcases hq₁ with ⟨a₁, ⟨_, hc₁⟩, rfl⟩
    rcases hq₂ with ⟨a₂, ⟨_, hc₂⟩, heq⟩
    have hd₁ := (rat_num_den_div_of_coprime (by omega) hc₁).right
    have hd₂ := (rat_num_den_div_of_coprime (by omega) hc₂).right
    exact hne (hd₁.symm.trans (congrArg Rat.den heq.symm |>.trans hd₂))

/-- **Farey Sequence Membership, Strict Sorting, & Exact Euler-Totient Cardinality:** for every
`n ≥ 1`, `fareyList n` is strictly increasing, consists of all `q : ℚ` with `0 ≤ q ≤ 1` and
`q.den ≤ n`, contains `0` and `1`, and has exact length `1 + ∑_{k = 1}^n Nat.totient k`. -/
theorem fareyList_sorted_mem_and_card {n : ℕ} (hn : 1 ≤ n) :
    (fareyList n).Pairwise (· < ·) ∧
      (∀ q : ℚ, q ∈ fareyList n ↔ 0 ≤ q ∧ q ≤ 1 ∧ q.den ≤ n) ∧
      0 ∈ fareyList n ∧
      1 ∈ fareyList n ∧
      (fareyList n).length = 1 + ∑ k ∈ Finset.Icc 1 n, Nat.totient k :=
  ⟨(Finset.sortedLT_sort (fareyFinset n)).pairwise, fun _ => mem_fareyList_iff,
    mem_fareyList_iff.mpr ⟨le_rfl, zero_le_one, by simpa using hn⟩,
    mem_fareyList_iff.mpr ⟨zero_le_one, le_rfl, by simpa using hn⟩,
    by rw [fareyList, Finset.length_sort, fareyFinset_card hn]⟩

/-- Consecutive-neighbor predicate for `p < q` in `fareyList n`. -/
@[expose] def IsFareyAdjacent (n : ℕ) (p q : ℚ) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < (fareyList n).length),
    (fareyList n)[i] = p ∧ (fareyList n)[i + 1] = q

private lemma farey_gap_exclusion {p q r : ℚ}
    (hdet : q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1) (hpr : p < r) (hrq : r < q) :
    p.den + q.den ≤ r.den := by
  rw [Rat.lt_iff] at hpr hrq
  have hu : 1 ≤ r.num * (p.den : ℤ) - p.num * (r.den : ℤ) := by omega
  have hv : 1 ≤ q.num * (r.den : ℤ) - r.num * (q.den : ℤ) := by omega
  have hid :
      (q.den : ℤ) * (r.num * (p.den : ℤ) - p.num * (r.den : ℤ)) +
        (p.den : ℤ) * (q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) =
      (r.den : ℤ) * (q.num * (p.den : ℤ) - p.num * (q.den : ℤ)) := by ring
  rw [hdet, mul_one] at hid
  have h1 : (q.den : ℤ) ≤ (q.den : ℤ) * (r.num * (p.den : ℤ) - p.num * (r.den : ℤ)) := by
    nlinarith [q.den_pos]
  have h2 : (p.den : ℤ) ≤ (p.den : ℤ) * (q.num * (r.den : ℤ) - r.num * (q.den : ℤ)) := by
    nlinarith [p.den_pos]
  exact_mod_cast (by linarith : (p.den : ℤ) + (q.den : ℤ) ≤ (r.den : ℤ))

private lemma fareyList_mono_getElem {n a b : ℕ}
    (ha : a < (fareyList n).length) (hb : b < (fareyList n).length) (hab : a ≤ b) :
    (fareyList n)[a] ≤ (fareyList n)[b] := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (List.pairwise_iff_getElem.mp (Finset.sortedLT_sort (fareyFinset n)).pairwise
      a b ha hb hlt)

private lemma isFareyAdjacent_iff_no_between {n : ℕ} {p q : ℚ}
    (hp : p ∈ fareyList n) (hq : q ∈ fareyList n) (hpq : p < q) :
    IsFareyAdjacent n p q ↔ ∀ r ∈ fareyList n, ¬ (p < r ∧ r < q) := by
  have hpw : (fareyList n).Pairwise (· < ·) := (Finset.sortedLT_sort (fareyFinset n)).pairwise
  constructor
  · rintro ⟨i, hi, rfl, rfl⟩ r hr ⟨hpr, hrq⟩
    rcases List.getElem_of_mem hr with ⟨j, hj, rfl⟩
    by_cases hji : j ≤ i
    · exact not_lt_of_ge (fareyList_mono_getElem hj (by omega) hji) hpr
    · exact not_lt_of_ge (fareyList_mono_getElem hi hj (by omega)) hrq
  · intro hno
    rcases List.getElem_of_mem hp with ⟨i, hi, hip⟩
    rcases List.getElem_of_mem hq with ⟨j, hj, hjq⟩
    have hij : i < j := by
      by_contra hge
      have hle := fareyList_mono_getElem hj hi (Nat.le_of_not_lt hge)
      rw [hip, hjq] at hle
      exact not_lt_of_ge hle hpq
    have hjeq : j = i + 1 := by
      by_contra hne
      have h1 := List.pairwise_iff_getElem.mp hpw i (i + 1) hi (by omega) (Nat.lt_succ_self i)
      have h2 := List.pairwise_iff_getElem.mp hpw (i + 1) j (by omega) hj (by omega)
      rw [hip] at h1
      rw [hjq] at h2
      exact hno _ (List.getElem_mem (by omega)) ⟨h1, h2⟩
    subst hjeq
    exact ⟨i, hj, hip, hjq⟩

/-- Every `y ∈ [0, 1)` is bracketed by consecutive elements `p ≤ y < q` of `fareyList n`. -/
private lemma farey_bracket {n : ℕ} (hn : 1 ≤ n) {y : ℚ} (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∃ p q : ℚ, p ∈ fareyList n ∧ q ∈ fareyList n ∧ p ≤ y ∧ y < q ∧
      ∀ r ∈ fareyList n, ¬ (p < r ∧ r < q) := by
  let S : Finset ℚ := (fareyFinset n).filter (· ≤ y)
  have hS : S.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨mem_fareyFinset_iff.mpr ⟨le_rfl, zero_le_one, by simpa using hn⟩, hy0⟩⟩
  let T : Finset ℚ := (fareyFinset n).filter (y < ·)
  have hT : T.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨mem_fareyFinset_iff.mpr ⟨zero_le_one, le_rfl, by simpa using hn⟩, hy1⟩⟩
  refine ⟨S.max' hS, T.min' hT, ?_, ?_, (Finset.mem_filter.mp (Finset.max'_mem S hS)).right,
    (Finset.mem_filter.mp (Finset.min'_mem T hT)).right, fun r hr ⟨h1, h2⟩ => ?_⟩
  · rw [fareyList, Finset.mem_sort]
    exact (Finset.mem_filter.mp (Finset.max'_mem S hS)).left
  · rw [fareyList, Finset.mem_sort]
    exact (Finset.mem_filter.mp (Finset.min'_mem T hT)).left
  · have hr_fin : r ∈ fareyFinset n := by rwa [fareyList, Finset.mem_sort] at hr
    by_cases hry : r ≤ y
    · exact not_lt_of_ge (Finset.le_max' S r (Finset.mem_filter.mpr ⟨hr_fin, hry⟩)) h1
    · exact not_lt_of_ge (Finset.min'_le T r (Finset.mem_filter.mpr ⟨hr_fin, not_le.mp hry⟩)) h2

private lemma farey_mediant_of_unimodular {p₀ q₀ : ℚ}
    (hp₀0 : 0 ≤ p₀) (hq₀1 : q₀ ≤ 1)
    (hdet : q₀.num * (p₀.den : ℤ) - p₀.num * (q₀.den : ℤ) = 1) :
    ∃ med : ℚ, med.num = p₀.num + q₀.num ∧ med.den = p₀.den + q₀.den ∧
      0 ≤ med ∧ med ≤ 1 ∧ p₀ < med ∧ med < q₀ ∧
      med.num * (p₀.den : ℤ) - p₀.num * (med.den : ℤ) = 1 ∧
      q₀.num * (med.den : ℤ) - med.num * (q₀.den : ℤ) = 1 := by
  let a : ℤ := p₀.num + q₀.num
  let b : ℕ := p₀.den + q₀.den
  have hdetL : a * (p₀.den : ℤ) - p₀.num * (b : ℤ) = 1 := by
    dsimp only [a, b]
    push_cast
    linear_combination hdet
  have hdetR : q₀.num * (b : ℤ) - a * (q₀.den : ℤ) = 1 := by
    dsimp only [a, b]
    push_cast
    linear_combination hdet
  have hcop : Nat.Coprime a.natAbs b := by
    have hic : IsCoprime a (b : ℤ) := ⟨(p₀.den : ℤ), -p₀.num, by linear_combination hdetL⟩
    simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hic
  let med : ℚ := { num := a, den := b, den_nz := by have := p₀.den_pos; omega, reduced := hcop }
  have hp₀m : p₀ < med := by
    rw [Rat.lt_iff]
    change p₀.num * (b : ℤ) < a * (p₀.den : ℤ)
    linarith
  have hmq₀ : med < q₀ := by
    rw [Rat.lt_iff]
    change a * (q₀.den : ℤ) < q₀.num * (b : ℤ)
    linarith
  exact ⟨med, rfl, rfl, le_trans hp₀0 (le_of_lt hp₀m), le_trans (le_of_lt hmq₀) hq₀1,
    hp₀m, hmq₀, hdetL, hdetR⟩

private lemma cauchy_farey_neighbor_forward :
    ∀ n : ℕ, 1 ≤ n → ∀ p q : ℚ, p ∈ fareyList n → q ∈ fareyList n → p < q →
      (∀ r ∈ fareyList n, ¬ (p < r ∧ r < q)) →
      q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1 ∧ n < p.den + q.den := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ k ih =>
    intro _ p q hp hq hpq hno
    cases k with
    | zero =>
      have ⟨hp0, _, hpden⟩ := mem_fareyList_iff.mp hp
      have ⟨_, hq1, hqden⟩ := mem_fareyList_iff.mp hq
      have hpd : p.den = 1 := le_antisymm hpden p.den_pos
      have hqd : q.den = 1 := le_antisymm hqden q.den_pos
      have hpn := Rat.num_nonneg.mpr hp0
      have hqn := rat_num_le_den_of_le_one hq1
      rw [Rat.lt_iff, hpd, hqd] at hpq
      rw [hpd, hqd]
      omega
    | succ m =>
      have ⟨hp0, _, _⟩ := mem_fareyList_iff.mp hp
      have ⟨_, hq1, _⟩ := mem_fareyList_iff.mp hq
      rcases farey_bracket (n := m + 1) (by omega) hp0 (lt_of_lt_of_le hpq hq1) with
        ⟨p₀, q₀, hp₀, hq₀, hp₀_le, hp_lt_q₀, hno₀⟩
      have ⟨hp₀0, _, _⟩ := mem_fareyList_iff.mp hp₀
      have ⟨hq₀0, hq₀1, hq₀d⟩ := mem_fareyList_iff.mp hq₀
      have hq_le_q₀ : q ≤ q₀ := not_lt.mp fun hlt =>
        hno q₀ (mem_fareyList_iff.mpr ⟨hq₀0, hq₀1, by omega⟩) ⟨hp_lt_q₀, hlt⟩
      rcases ih (by omega) p₀ q₀ hp₀ hq₀ (lt_of_le_of_lt hp₀_le hp_lt_q₀) hno₀ with ⟨hdet, hsum⟩
      rcases lt_or_eq_of_le (Nat.succ_le_of_lt hsum) with hgt | heq
      · have hno_all : ∀ r ∈ fareyList (m + 2), ¬ (p₀ < r ∧ r < q₀) := fun r hr ⟨h1, h2⟩ => by
          have := (mem_fareyList_iff.mp hr).right.right
          have := farey_gap_exclusion hdet h1 h2
          omega
        exact (le_antisymm (not_lt.mp fun h => hno_all p hp ⟨h, hp_lt_q₀⟩) hp₀_le) ▸
          (le_antisymm hq_le_q₀ (not_lt.mp fun h => hno_all q hq ⟨lt_of_le_of_lt hp₀_le hpq, h⟩)) ▸
          ⟨hdet, hgt⟩
      · rcases farey_mediant_of_unimodular hp₀0 hq₀1 hdet with
          ⟨med, _, hmd, hm0, hm1, hp₀m, hmq₀, hdetL, hdetR⟩
        have hmed_mem : med ∈ fareyList (m + 2) := mem_fareyList_iff.mpr ⟨hm0, hm1, by omega⟩
        have hp₀_pos := p₀.den_pos
        have hq₀_pos := q₀.den_pos
        have hgap : ∀ r ∈ fareyList (m + 2), p₀ ≤ r → r ≤ q₀ → r = p₀ ∨ r = med ∨ r = q₀ :=
          fun r hr h1 h2 => by
            have hrd := (mem_fareyList_iff.mp hr).right.right
            by_contra hne
            push Not at hne
            rcases lt_or_gt_of_ne hne.2.1 with hlt | hgt
            · have := farey_gap_exclusion hdetL (lt_of_le_of_ne h1 (Ne.symm hne.1)) hlt
              omega
            · have := farey_gap_exclusion hdetR hgt (lt_of_le_of_ne h2 hne.2.2)
              omega
        have hqc := hgap q hq (le_of_lt (lt_of_le_of_lt hp₀_le hpq)) hq_le_q₀
        rcases hgap p hp hp₀_le (le_of_lt hp_lt_q₀) with rfl | rfl | rfl
        · rcases hqc with rfl | rfl | rfl
          · exact absurd hpq (lt_irrefl _)
          · exact ⟨hdetL, by omega⟩
          · exact absurd ⟨hp₀m, hmq₀⟩ (hno med hmed_mem)
        · rcases hqc with rfl | rfl | rfl
          · exact absurd hpq (not_lt_of_gt hp₀m)
          · exact absurd hpq (lt_irrefl _)
          · exact ⟨hdetR, by omega⟩
        · exact absurd hp_lt_q₀ (lt_irrefl _)

/-- **A.-L. Cauchy's Unimodular Farey Neighbor Theorem (1816, `iff`):** for every `n ≥ 1` and every
`p, q ∈ fareyList n` with `p < q`, `p` and `q` are adjacent in `fareyList n` iff
`q.num * p.den - p.num * q.den = 1` and `n < p.den + q.den`. -/
theorem cauchy_farey_neighbor_iff {n : ℕ} (hn : 1 ≤ n) {p q : ℚ}
    (hp : p ∈ fareyList n) (hq : q ∈ fareyList n) (hpq : p < q) :
    IsFareyAdjacent n p q ↔
      q.num * (p.den : ℤ) - p.num * (q.den : ℤ) = 1 ∧ n < p.den + q.den := by
  rw [isFareyAdjacent_iff_no_between hp hq hpq]
  refine ⟨cauchy_farey_neighbor_forward n hn p q hp hq hpq, fun ⟨hdet, hsum⟩ r hr ⟨hpr, hrq⟩ => ?_⟩
  have := (mem_fareyList_iff.mp hr).right.right
  have := farey_gap_exclusion hdet hpr hrq
  omega

/-- **J. Farey (1816) & A.-L. Cauchy's (1816) Mediant Law:** for every consecutive triple
`p < q < r` in `fareyList n` (`n ≥ 1`), `q = (p.num + r.num) / (p.den + r.den)`. -/
theorem farey_mediant_law {n i : ℕ} (hn : 1 ≤ n) (hi : i + 2 < (fareyList n).length) :
    let p := (fareyList n)[i]
    let q := (fareyList n)[i + 1]
    let r := (fareyList n)[i + 2]
    p < q ∧ q < r ∧ q = ((p.num + r.num : ℤ) : ℚ) / ((p.den + r.den : ℕ) : ℚ) := by
  dsimp only
  set p := (fareyList n)[i]
  set q := (fareyList n)[i + 1]
  set r := (fareyList n)[i + 2]
  have hpw : (fareyList n).Pairwise (· < ·) := (Finset.sortedLT_sort (fareyFinset n)).pairwise
  have hpq : p < q :=
    List.pairwise_iff_getElem.mp hpw i (i + 1) (by omega) (by omega) (Nat.lt_succ_self i)
  have hqr : q < r :=
    List.pairwise_iff_getElem.mp hpw (i + 1) (i + 2) (by omega) hi (Nat.lt_succ_self (i + 1))
  have hd1 := ((cauchy_farey_neighbor_iff hn (List.getElem_mem (by omega))
    (List.getElem_mem (by omega)) hpq).mp ⟨i, by omega, rfl, rfl⟩).left
  have hd2 := ((cauchy_farey_neighbor_iff hn (List.getElem_mem (by omega))
    (List.getElem_mem hi) hqr).mp ⟨i + 1, hi, rfl, rfl⟩).left
  have hden_pos : (0 : ℚ) < ((p.den + r.den : ℕ) : ℚ) := by
    have := p.den_pos
    positivity
  have hqden_pos : (0 : ℚ) < (q.den : ℚ) := by
    have := q.den_pos
    positivity
  refine ⟨hpq, hqr, ?_⟩
  rw [← Rat.num_div_den q, div_eq_div_iff (ne_of_gt hqden_pos) (ne_of_gt hden_pos)]
  exact_mod_cast (by linarith : q.num * ((p.den : ℤ) + (r.den : ℤ)) = (p.num + r.num) * (q.den : ℤ))

/-- Radius `1 / (2 q.den ^ 2)` of L. R. Ford's (1938) horocycle centered at `(q, r_q)`. -/
@[expose] def fordCircleRadius (q : ℚ) : ℚ :=
  1 / (2 * (q.den : ℚ) ^ 2)

/-- **L. R. Ford's Zero-`Real` Circle Disjointness & Tangency Theorem (1938, `iff`):** for every
pair of distinct rationals `p ≠ q`, the squared center distance `(p - q)^2 + (r_p - r_q)^2` is at
least `(r_p + r_q)^2`, with equality (external tangency) iff
`|p.num * q.den - q.num * p.den| = 1`. -/
theorem ford_circle_disjoint_and_tangent_iff {p q : ℚ} (hpq : p ≠ q) :
    (fordCircleRadius p + fordCircleRadius q) ^ 2 ≤
        (p - q) ^ 2 + (fordCircleRadius p - fordCircleRadius q) ^ 2 ∧
      ((p - q) ^ 2 + (fordCircleRadius p - fordCircleRadius q) ^ 2 =
          (fordCircleRadius p + fordCircleRadius q) ^ 2 ↔
        |p.num * (q.den : ℤ) - q.num * (p.den : ℤ)| = 1) := by
  set Δ : ℤ := p.num * (q.den : ℤ) - q.num * (p.den : ℤ)
  have hp_ne : (p.den : ℚ) ≠ 0 := by exact_mod_cast p.den_nz
  have hq_ne : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  have hdiff :
      (p - q) ^ 2 + (fordCircleRadius p - fordCircleRadius q) ^ 2 -
        (fordCircleRadius p + fordCircleRadius q) ^ 2 =
      ((Δ : ℚ) ^ 2 - 1) / ((p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2) := by
    have hsub : p - q = (Δ : ℚ) / ((p.den : ℚ) * (q.den : ℚ)) := by
      conv_lhs => rw [← Rat.num_div_den p, ← Rat.num_div_den q]
      dsimp only [Δ]
      push_cast
      field_simp
    rw [hsub, fordCircleRadius, fordCircleRadius]
    field_simp
    ring
  have hΔ_ne : Δ ≠ 0 := fun h0 => hpq <| by
    rw [← Rat.num_div_den p, ← Rat.num_div_den q, div_eq_div_iff hp_ne hq_ne]
    exact_mod_cast sub_eq_zero.mp h0
  have hden_pos : (0 : ℚ) < (p.den : ℚ) ^ 2 * (q.den : ℚ) ^ 2 := by
    have := p.den_pos
    have := q.den_pos
    positivity
  have hΔ_sq_ge : (1 : ℚ) ≤ (Δ : ℚ) ^ 2 := by
    exact_mod_cast (by nlinarith [Int.one_le_abs hΔ_ne, sq_abs Δ] : (1 : ℤ) ≤ Δ ^ 2)
  refine ⟨by linarith [div_nonneg (sub_nonneg.mpr hΔ_sq_ge) (le_of_lt hden_pos)], ?_⟩
  rw [← sub_eq_zero, hdiff, div_eq_zero_iff, or_iff_left (ne_of_gt hden_pos), sub_eq_zero]
  refine ⟨fun h => ?_, fun habs => by exact_mod_cast (by rw [← sq_abs, habs, one_pow] : Δ ^ 2 = 1)⟩
  have hsq : |Δ| ^ 2 = 1 := by
    rw [sq_abs]
    exact_mod_cast h
  nlinarith [abs_nonneg Δ]

/-- **Dirichlet–Farey Coprime Rational Approximation Theorem (1842, Zero-`Real`):** for EVERY
rational `x : ℚ` and EVERY `N ≥ 1`, there exist coprime `a : ℤ` and `1 ≤ b ≤ N` such that
`|b * x - a| * (N + 1) ≤ 1`. -/
theorem dirichlet_farey_rational_approx (x : ℚ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (a : ℤ) (b : ℕ),
      1 ≤ b ∧ b ≤ N ∧ Nat.Coprime a.natAbs b ∧
        |(b : ℚ) * x - (a : ℚ)| * ((N + 1 : ℕ) : ℚ) ≤ 1 := by
  set k : ℤ := ⌊x⌋
  set y : ℚ := x - (k : ℚ)
  rcases farey_bracket hN (sub_nonneg.mpr (Int.floor_le x))
      (by linarith [Int.lt_floor_add_one x]) with ⟨p, q, hp, hq, hpy, hyq, hno⟩
  have hpq : p < q := lt_of_le_of_lt hpy hyq
  rcases (cauchy_farey_neighbor_iff hN hp hq hpq).mp
      ((isFareyAdjacent_iff_no_between hp hq hpq).mpr hno) with ⟨hdet, hsum_lt⟩
  have hNsum : ((N + 1 : ℕ) : ℚ) ≤ ((p.den + q.den : ℕ) : ℚ) := by
    exact_mod_cast Nat.succ_le_of_lt hsum_lt
  have hsum_pos : (0 : ℚ) < ((p.den + q.den : ℕ) : ℚ) := by
    have := p.den_pos
    positivity
  have hdet_q : (q.num : ℚ) * (p.den : ℚ) - (p.num : ℚ) * (q.den : ℚ) = 1 := by exact_mod_cast hdet
  have hfinish : ∀ r : ℚ, r.den ≤ N →
      |(r.den : ℚ) * y - (r.num : ℚ)| * ((p.den + q.den : ℕ) : ℚ) ≤ 1 →
      ∃ (a : ℤ) (b : ℕ), 1 ≤ b ∧ b ≤ N ∧ Nat.Coprime a.natAbs b ∧
        |(b : ℚ) * x - (a : ℚ)| * ((N + 1 : ℕ) : ℚ) ≤ 1 := by
    intro r hrden hbd
    have hcop : Nat.Coprime (r.num + (r.den : ℤ) * k).natAbs r.den := by
      have hc : IsCoprime r.num (r.den : ℤ) :=
        Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
      simpa only [Int.natAbs_natCast, mul_comm (r.den : ℤ) k] using
        Int.isCoprime_iff_nat_coprime.mp (hc.add_mul_right_left k)
    refine ⟨r.num + (r.den : ℤ) * k, r.den, r.den_pos, hrden, hcop, ?_⟩
    have hrew : (r.den : ℚ) * x - ((r.num + (r.den : ℤ) * k : ℤ) : ℚ) =
        (r.den : ℚ) * y - (r.num : ℚ) := by
      dsimp only [y]
      push_cast
      ring
    rw [hrew]
    nlinarith [abs_nonneg ((r.den : ℚ) * y - (r.num : ℚ))]
  let med : ℚ := ((p.num + q.num : ℤ) : ℚ) / ((p.den + q.den : ℕ) : ℚ)
  by_cases hym : y ≤ med
  · refine hfinish p (mem_fareyList_iff.mp hp).right.right ?_
    have hnn : 0 ≤ (p.den : ℚ) * y - (p.num : ℚ) := by
      rw [← Rat.den_mul_eq_num p]
      nlinarith
    have h2 : ((p.den : ℚ) * med - (p.num : ℚ)) * ((p.den + q.den : ℕ) : ℚ) = 1 := by
      dsimp only [med]
      field_simp
      push_cast
      linear_combination hdet_q
    rw [abs_of_nonneg hnn]
    nlinarith [mul_le_mul_of_nonneg_left hym (Nat.cast_nonneg p.den)]
  · refine hfinish q (mem_fareyList_iff.mp hq).right.right ?_
    have hnp : (q.den : ℚ) * y - (q.num : ℚ) ≤ 0 := by
      rw [← Rat.den_mul_eq_num q]
      nlinarith
    have h2 : ((q.num : ℚ) - (q.den : ℚ) * med) * ((p.den + q.den : ℕ) : ℚ) = 1 := by
      dsimp only [med]
      field_simp
      push_cast
      linear_combination hdet_q
    rw [abs_of_nonpos hnp]
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (not_le.mp hym)) (Nat.cast_nonneg q.den)]

end Cslib.NumberTheory.FareySternBrocotAndCalkinWilf
