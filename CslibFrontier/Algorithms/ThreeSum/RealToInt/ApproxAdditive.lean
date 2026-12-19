/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Additive.Energy
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Basic Additive Combinatorics for Approximate Reals

This module formalizes Section 3.2 of [FischerPolakSchmidt2026] (pp. 13–15): approximate spacing,
approximate representation counts, approximate additive energy (bridged to Mathlib's
`Finset.addEnergy` at `Δ = 0`), the energy-to-3SUM bound (Lemma 3.4), and the Popular/Unpopular
Decomposition (Lemma 3.5).

## Main definitions

* `Cslib.Algorithms.ThreeSum.RealToInt.IsApproxSpaced`, `IsSpaced`: `(Δ, t)`-spaced and
  `Δ`-spaced finite subsets of `ℝ`.
* `Cslib.Algorithms.ThreeSum.RealToInt.approxRepAdd`, `approxRepSub`, `approxRepTriple`:
  `Δ`-approximate representation counts `r^{±Δ}_{A+B}`, `r^{±Δ}_{A-B}`, and `r^{±Δ}_{A+A-A}`.
* `Cslib.Algorithms.ThreeSum.RealToInt.approxEnergy`: `Δ`-approximate additive energy
  `E^{±Δ}(A, B)`.
* `Cslib.Algorithms.ThreeSum.RealToInt.approxThreeSumCount`: count of `Δ`-approximate 3SUM
  solutions `|a + b + c| ≤ Δ`.

## Main results

* `Cslib.Algorithms.ThreeSum.RealToInt.approxEnergy_zero_eq_addEnergy`: exact identity with
  Mathlib's `Finset.addEnergy` at `Δ = 0`.
* `Cslib.Algorithms.ThreeSum.RealToInt.IsApproxSpaced.card_ball_le`, `card_ball_mul_le`:
  arbitrary-center ball cardinality bounds `2 * t` and `(2 * m + 1) * t`.
* `Cslib.Algorithms.ThreeSum.RealToInt.approxThreeSumCount_sq_le_energy`,
  `approxThreeSumCount_le_sqrt_energy`: [FischerPolakSchmidt2026], Lemma 3.4.
* `Cslib.Algorithms.ThreeSum.RealToInt.exists_popular_unpopular_decomp`:
  [FischerPolakSchmidt2026], Lemma 3.5.

## References

* [N. Fischer, A. Polak, and J. Schmidt, *3SUM Is Really Hard: A Real-to-Integer
  Reduction*][FischerPolakSchmidt2026], arXiv:2610.10153, §3.2, pp. 13–15.
-/

public section

namespace Cslib.Algorithms.ThreeSum.RealToInt

open Finset

/-! ### Section 1: Approximate Spacing -/

/-- A finite set `A ⊆ ℝ` is `(Δ, t)`-spaced if every `a ∈ A` has at most `t` elements of `A`
within distance `Δ` ([FischerPolakSchmidt2026], §3.2, p. 13). -/
@[expose] def IsApproxSpaced (Δ : ℝ) (t : ℕ) (A : Finset ℝ) : Prop :=
  ∀ a ∈ A, #{b ∈ A | |a - b| ≤ Δ} ≤ t

/-- A finite set `A ⊆ ℝ` is `Δ`-spaced if it is `(Δ, 1)`-spaced
([FischerPolakSchmidt2026], §3.2, p. 13). -/
@[expose] def IsSpaced (Δ : ℝ) (A : Finset ℝ) : Prop :=
  IsApproxSpaced Δ 1 A

theorem IsApproxSpaced.mono_subset {Δ : ℝ} {t : ℕ} {A B : Finset ℝ}
    (hB : B ⊆ A) (hA : IsApproxSpaced Δ t A) : IsApproxSpaced Δ t B := fun a ha =>
  (Finset.card_le_card (Finset.filter_subset_filter _ hB)).trans (hA a (hB ha))

theorem IsApproxSpaced.mono_t {Δ : ℝ} {t₁ t₂ : ℕ} {A : Finset ℝ}
    (ht : t₁ ≤ t₂) (hA : IsApproxSpaced Δ t₁ A) : IsApproxSpaced Δ t₂ A := fun a ha =>
  (hA a ha).trans ht

theorem isSpaced_zero (A : Finset ℝ) : IsSpaced 0 A := fun a ha => by
  have hsub : {b ∈ A | |a - b| ≤ 0} ⊆ {a} := fun b hb => by
    have h0 : |a - b| ≤ 0 := (Finset.mem_filter.mp hb).2
    have heq : b = a := by
      have : a - b = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
      linarith
    exact Finset.mem_singleton.mpr heq
  exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])

theorem IsSpaced.eq_of_abs_sub_le {Δ : ℝ} {A : Finset ℝ} (hA : IsSpaced Δ A)
    {a b : ℝ} (ha : a ∈ A) (hb : b ∈ A) (h : |a - b| ≤ Δ) : a = b := by
  by_contra hne
  have hpair : ({a, b} : Finset ℝ) ⊆ {x ∈ A | |a - x| ≤ Δ} := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr ⟨ha, by rw [sub_self, abs_zero]; exact le_trans (abs_nonneg _) h⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨hb, h⟩
  have h2 : 2 ≤ #{x ∈ A | |a - x| ≤ Δ} := by
    calc 2 = #({a, b} : Finset ℝ) := (Finset.card_pair hne).symm
      _ ≤ #{x ∈ A | |a - x| ≤ Δ} := Finset.card_le_card hpair
  have h1 := hA a ha
  omega

/-- Any closed ball `[x - Δ, x + Δ]` centered at an arbitrary `x : ℝ` intersects a
`(Δ, t)`-spaced set `A` in at most `2 * t` elements. -/
theorem IsApproxSpaced.card_ball_le {Δ : ℝ} {t : ℕ} {A : Finset ℝ}
    (hA : IsApproxSpaced Δ t A) (x : ℝ) :
    #{b ∈ A | |b - x| ≤ Δ} ≤ 2 * t := by
  set S := {b ∈ A | |b - x| ≤ Δ}
  by_cases hS : S.Nonempty
  · set b₁ := S.min' hS
    set b₂ := S.max' hS
    have hb₁ : b₁ ∈ S := Finset.min'_mem S hS
    have hb₂ : b₂ ∈ S := Finset.max'_mem S hS
    have hsub : S ⊆ {b ∈ A | |b₁ - b| ≤ Δ} ∪ {b ∈ A | |b₂ - b| ≤ Δ} := by
      intro b hb
      have hbA : b ∈ A := (Finset.mem_filter.mp hb).1
      have h1 : b₁ ≤ b := Finset.min'_le S b hb
      have h2 : b ≤ b₂ := Finset.le_max' S b hb
      have h1x : |b₁ - x| ≤ Δ := (Finset.mem_filter.mp hb₁).2
      have h2x : |b₂ - x| ≤ Δ := (Finset.mem_filter.mp hb₂).2
      have hspan : b₂ - b₁ ≤ 2 * Δ := by rw [abs_le] at h1x h2x; linarith
      rcases le_or_gt (b - b₁) Δ with hle | hgt
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨hbA, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨hbA, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    have h1 := hA b₁ (Finset.mem_filter.mp hb₁).1
    have h2 := hA b₂ (Finset.mem_filter.mp hb₂).1
    finset_card [S, {b ∈ A | |b₁ - b| ≤ Δ}, {b ∈ A | |b₂ - b| ≤ Δ}]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le _

/-- Two reals with equal `⌊· / Δ⌋` bucket lie within distance `Δ`. -/
private theorem abs_sub_le_of_floor_div_eq {Δ : ℝ} (hΔ : 0 < Δ) {u v : ℝ}
    (h : ⌊u / Δ⌋ = ⌊v / Δ⌋) : |u - v| ≤ Δ := by
  have hlo1 := Int.floor_le (u / Δ)
  have hhi1 := Int.lt_floor_add_one (u / Δ)
  have hlo2 := Int.floor_le (v / Δ)
  have hhi2 := Int.lt_floor_add_one (v / Δ)
  rw [h] at hlo1 hhi1
  have hdiff : |(u - v) / Δ| ≤ 1 := by
    rw [sub_div, abs_le]; constructor <;> linarith
  rwa [abs_div, abs_of_pos hΔ, div_le_one hΔ] at hdiff

/-- Any ball `[x - m * Δ, x + m * Δ]` of radius `m * Δ` intersects a `(Δ, t)`-spaced set `A`
in at most `(2 * m + 1) * t` elements. -/
theorem IsApproxSpaced.card_ball_mul_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A : Finset ℝ}
    (hA : IsApproxSpaced Δ t A) (m : ℕ) (x : ℝ) :
    #{b ∈ A | |b - x| ≤ (m : ℝ) * Δ} ≤ (2 * m + 1) * t := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔpos
  · simp only [mul_zero]
    by_cases hS : ({b ∈ A | |b - x| ≤ 0}).Nonempty
    · obtain ⟨b₀, hb₀⟩ := hS
      have hb₀A : b₀ ∈ A := (Finset.mem_filter.mp hb₀).1
      have hb₀x : b₀ = x := by
        have h0 : b₀ - x = 0 := abs_eq_zero.mp (le_antisymm (Finset.mem_filter.mp hb₀).2
          (abs_nonneg _))
        linarith
      have hsub : {b ∈ A | |b - x| ≤ 0} ⊆ {b ∈ A | |b₀ - b| ≤ 0} := fun b hb =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,
          by rw [hb₀x, abs_sub_comm]; exact (Finset.mem_filter.mp hb).2⟩
      exact ((Finset.card_le_card hsub).trans (hA b₀ hb₀A)).trans
        (Nat.le_mul_of_pos_left t (by omega))
    · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]; exact Nat.zero_le _
  · let shift (b : ℝ) : ℝ := b - (x - (m : ℝ) * Δ)
    let bucket (b : ℝ) : ℕ := ⌊shift b / Δ⌋.toNat
    set S := {b ∈ A | |b - x| ≤ (m : ℝ) * Δ}
    have hnn : ∀ u ∈ S, 0 ≤ ⌊shift u / Δ⌋ := fun u hu => by
      have hu' := abs_le.mp (Finset.mem_filter.mp hu).2
      exact Int.floor_nonneg.mpr (div_nonneg (by dsimp only [shift]; linarith) hΔpos.le)
    have hmaps : ∀ b ∈ S, bucket b ∈ Finset.range (2 * m + 1) := fun b hb => by
      have hbx := abs_le.mp (Finset.mem_filter.mp hb).2
      have hhigh : shift b / Δ ≤ ((2 * m : ℕ) : ℝ) := by
        rw [div_le_iff₀ hΔpos]; dsimp only [shift]; cast_linarith
      have hfl_le : ⌊shift b / Δ⌋ ≤ (2 * m : ℤ) := by
        have h1 : ⌊shift b / Δ⌋ < ((2 * m : ℤ) + 1) := Int.floor_lt.mpr (by cast_linarith)
        omega
      have hfl_nn := hnn b hb
      have htoNat : bucket b ≤ 2 * m := by dsimp only [bucket]; omega
      exact Finset.mem_range.mpr (by omega)
    have hfib : ∀ k ∈ Finset.range (2 * m + 1), #{b ∈ S | bucket b = k} ≤ t := fun k _ => by
      by_cases hne : ({b ∈ S | bucket b = k}).Nonempty
      · obtain ⟨b₀, hb₀⟩ := hne
        have hb₀S : b₀ ∈ S := (Finset.mem_filter.mp hb₀).1
        have hb₀k : bucket b₀ = k := (Finset.mem_filter.mp hb₀).2
        have hsub : {b ∈ S | bucket b = k} ⊆ {b ∈ A | |b₀ - b| ≤ Δ} := fun b hb => by
          have hbS : b ∈ S := (Finset.mem_filter.mp hb).1
          have hbk : bucket b = k := (Finset.mem_filter.mp hb).2
          have hfl_eq : ⌊shift b₀ / Δ⌋ = ⌊shift b / Δ⌋ := by
            have h1 := hnn b hbS; have h2 := hnn b₀ hb₀S
            have h3 : bucket b₀ = bucket b := hb₀k.trans hbk.symm
            dsimp only [bucket] at h3; omega
          have hdist := abs_sub_le_of_floor_div_eq hΔpos hfl_eq
          have hrew : shift b₀ - shift b = b₀ - b := by dsimp only [shift]; ring
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hbS).1, hrew ▸ hdist⟩
        exact (Finset.card_le_card hsub).trans (hA b₀ (Finset.mem_filter.mp hb₀S).1)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    calc #S = ∑ k ∈ Finset.range (2 * m + 1), #{b ∈ S | bucket b = k} :=
          Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _k ∈ Finset.range (2 * m + 1), t := Finset.sum_le_sum hfib
      _ = (2 * m + 1) * t := by simp only [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-! ### Section 2: Approximate Representations and Additive Energy -/

/-- Number of `Δ`-approximate representations of `x` as `a + b` with `a ∈ A, b ∈ B`
(`r^{±Δ}_{A+B}(x)` in [FischerPolakSchmidt2026], §3.2, p. 13). -/
@[expose] noncomputable def approxRepAdd (Δ : ℝ) (A B : Finset ℝ) (x : ℝ) : ℕ :=
  #{p ∈ A ×ˢ B | |(p.1 + p.2) - x| ≤ Δ}

/-- Number of `Δ`-approximate representations of `x` as `a - b` with `a ∈ A, b ∈ B`
(`r^{±Δ}_{A-B}(x)` in [FischerPolakSchmidt2026], §3.2, p. 13). -/
@[expose] noncomputable def approxRepSub (Δ : ℝ) (A B : Finset ℝ) (x : ℝ) : ℕ :=
  #{p ∈ A ×ˢ B | |(p.1 - p.2) - x| ≤ Δ}

/-- Number of `Δ`-approximate representations of `x` as `a + b - c` with `a, b, c ∈ A`
(`r^{±Δ}_{A+A-A}(x)` in [FischerPolakSchmidt2026], §3.2, p. 14). -/
@[expose] noncomputable def approxRepTriple (Δ : ℝ) (A : Finset ℝ) (x : ℝ) : ℕ :=
  #((A ×ˢ (A ×ˢ A)).filter fun (a, b, c) => |(a + b - c) - x| ≤ Δ)

/-- `Δ`-approximate additive energy `E^{±Δ}(A, B)` ([FischerPolakSchmidt2026], §3.2, p. 13). -/
@[expose] noncomputable def approxEnergy (Δ : ℝ) (A B : Finset ℝ) : ℕ :=
  #(((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun ((a₁, a₂), (b₁, b₂)) => |(a₁ + b₁) - (a₂ + b₂)| ≤ Δ)

/-- Number of `Δ`-approximate 3SUM solutions `(a, b, c) ∈ A × B × C` with `|a + b + c| ≤ Δ`
([FischerPolakSchmidt2026], Lemma 3.4, p. 13). -/
@[expose] noncomputable def approxThreeSumCount (Δ : ℝ) (A B C : Finset ℝ) : ℕ :=
  #((A ×ˢ (B ×ˢ C)).filter fun (a, b, c) => |a + b + c| ≤ Δ)

/-- Reindexing `approxEnergy Δ A B` as pairs of pairs from `(A ×ˢ B) ×ˢ (A ×ˢ B)`. -/
theorem approxEnergy_eq_card_pairs (Δ : ℝ) (A B : Finset ℝ) :
    approxEnergy Δ A B =
      #(((A ×ˢ B) ×ˢ (A ×ˢ B)).filter fun ((a₁, b₁), (a₂, b₂)) => |(a₁ + b₁) - (a₂ + b₂)| ≤ Δ) := by
  classical
  rw [approxEnergy]
  refine Finset.card_nbij' (fun ((a₁, a₂), (b₁, b₂)) => ((a₁, b₁), (a₂, b₂)))
    (fun ((a₁, b₁), (a₂, b₂)) => ((a₁, a₂), (b₁, b₂))) ?_ ?_ ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp h1
    obtain ⟨hb1, hb2⟩ := Finset.mem_product.mp h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha1, hb1⟩, Finset.mem_product.mpr ⟨ha2, hb2⟩⟩, ha⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hw
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hw
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
    obtain ⟨ha1, hb1⟩ := Finset.mem_product.mp h1
    obtain ⟨ha2, hb2⟩ := Finset.mem_product.mp h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha1, ha2⟩, Finset.mem_product.mpr ⟨hb1, hb2⟩⟩, ha⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; rfl
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _; rfl

/-- At `Δ = 0`, `approxEnergy 0 A B` agrees identically with Mathlib's `Finset.addEnergy A B`. -/
theorem approxEnergy_zero_eq_addEnergy (A B : Finset ℝ) :
    approxEnergy 0 A B = Finset.addEnergy A B := by
  classical
  rw [approxEnergy_eq_card_pairs, Finset.addEnergy_eq_card_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _
  constructor
  · intro h; exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _)))
  · intro h; rw [h, sub_self, abs_zero]

theorem approxThreeSumCount_eq_sum (Δ : ℝ) (A B C : Finset ℝ) :
    approxThreeSumCount Δ A B C = ∑ c ∈ C, approxRepAdd Δ A B (-c) := by
  classical
  rw [approxThreeSumCount]
  calc #{t ∈ A ×ˢ (B ×ˢ C) | |t.1 + t.2.1 + t.2.2| ≤ Δ}
      = ∑ c ∈ C, #{t ∈ {t ∈ A ×ˢ (B ×ˢ C) | |t.1 + t.2.1 + t.2.2| ≤ Δ} | t.2.2 = c} :=
        Finset.card_eq_sum_card_fiberwise fun t ht =>
          (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2
    _ = ∑ c ∈ C, approxRepAdd Δ A B (-c) := Finset.sum_congr rfl fun c hc => by
        rw [approxRepAdd]
        refine Finset.card_nbij' (fun t => (t.1, t.2.1)) (fun p => (p.1, (p.2, c))) ?_ ?_ ?_ ?_
        · intro t ht
          obtain ⟨ht1, htc⟩ := Finset.mem_filter.mp ht
          obtain ⟨htmem, htabs⟩ := Finset.mem_filter.mp ht1
          obtain ⟨ha, hbc⟩ := Finset.mem_product.mp htmem
          obtain ⟨hb, _⟩ := Finset.mem_product.mp hbc
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩
          simpa only [sub_neg_eq_add, ← htc] using htabs
        · intro p hp
          obtain ⟨hpmem, hpabs⟩ := Finset.mem_filter.mp hp
          obtain ⟨ha, hb⟩ := Finset.mem_product.mp hpmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb, hc⟩⟩, ?_⟩, rfl⟩
          simpa only [sub_neg_eq_add] using hpabs
        · intro t ht; exact Prod.ext rfl (Prod.ext rfl (Finset.mem_filter.mp ht).2.symm)
        · intro _ _; rfl

theorem approxRepTriple_eq_sum_approxRepSub (Δ : ℝ) (A : Finset ℝ) (a : ℝ) :
    approxRepTriple Δ A a = ∑ b ∈ A, approxRepSub Δ A A (a - b) := by
  classical
  rw [approxRepTriple]
  calc #{t ∈ A ×ˢ (A ×ˢ A) | |(t.1 + t.2.1 - t.2.2) - a| ≤ Δ}
      = ∑ b ∈ A, #{t ∈ {t ∈ A ×ˢ (A ×ˢ A) | |(t.1 + t.2.1 - t.2.2) - a| ≤ Δ} | t.1 = b} :=
        Finset.card_eq_sum_card_fiberwise fun t ht =>
          (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1
    _ = ∑ b ∈ A, approxRepSub Δ A A (a - b) := Finset.sum_congr rfl fun b hb => by
        rw [approxRepSub]
        refine Finset.card_nbij' (fun t => (t.2.1, t.2.2)) (fun p => (b, (p.1, p.2))) ?_ ?_ ?_ ?_
        · intro t ht
          obtain ⟨ht1, htb⟩ := Finset.mem_filter.mp ht
          obtain ⟨htmem, htabs⟩ := Finset.mem_filter.mp ht1
          obtain ⟨_, h23⟩ := Finset.mem_product.mp htmem
          obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
          refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h3⟩, ?_⟩
          have hrew : (t.2.1 - t.2.2) - (a - b) = (t.1 + t.2.1 - t.2.2) - a := by
            rw [htb]; ring
          rwa [hrew]
        · intro p hp
          obtain ⟨hpmem, hpabs⟩ := Finset.mem_filter.mp hp
          obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpmem
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨hb, Finset.mem_product.mpr ⟨h1, h2⟩⟩, ?_⟩, rfl⟩
          have hrew : (b + p.1 - p.2) - a = (p.1 - p.2) - (a - b) := by ring
          rwa [hrew]
        · intro t ht; exact Prod.ext (Finset.mem_filter.mp ht).2.symm rfl
        · intro _ _; rfl

/-- In a `(Δ, t)`-spaced set `A`, every difference `x` has `approxRepSub Δ A A x ≤ 2 * t * #A`. -/
theorem approxRepSub_le_two_mul_card {Δ : ℝ} {t : ℕ} {A : Finset ℝ}
    (hA : IsApproxSpaced Δ t A) (x : ℝ) :
    approxRepSub Δ A A x ≤ 2 * t * A.card := by
  classical
  rw [approxRepSub]
  calc #{p ∈ A ×ˢ A | |(p.1 - p.2) - x| ≤ Δ}
      = ∑ u ∈ A, #{p ∈ {p ∈ A ×ˢ A | |(p.1 - p.2) - x| ≤ Δ} | p.1 = u} :=
        Finset.card_eq_sum_card_fiberwise fun p hp =>
          (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
    _ ≤ ∑ _u ∈ A, (2 * t) := Finset.sum_le_sum fun u _ => by
        have hle : #{p ∈ {p ∈ A ×ˢ A | |(p.1 - p.2) - x| ≤ Δ} | p.1 = u} ≤
            #{v ∈ A | |v - (u - x)| ≤ Δ} := by
          refine Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p₁ hp₁ p₂ hp₂ h => ?_)
          · obtain ⟨hp1, hpu⟩ := Finset.mem_filter.mp hp
            obtain ⟨hpmem, hpabs⟩ := Finset.mem_filter.mp hp1
            refine Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hpmem).2, ?_⟩
            have hrew : p.2 - (u - x) = -((p.1 - p.2) - x) := by rw [hpu]; ring
            rwa [hrew, abs_neg]
          · exact Prod.ext ((Finset.mem_filter.mp hp₁).2.trans (Finset.mem_filter.mp hp₂).2.symm) h
        exact hle.trans (hA.card_ball_le (u - x))
    _ = 2 * t * A.card := by simp only [Finset.sum_const, smul_eq_mul, mul_comm]

/-! ### Section 3: Energy-to-3SUM Bound (Lemma 3.4) -/

/-- Exact (`Δ = 0`) case of Lemma 3.4:
`(approxThreeSumCount 0 A B C)^2 ≤ #C * approxEnergy 0 A B`. -/
theorem approxThreeSumCount_zero_sq_le_energy (A B C : Finset ℝ) :
    (approxThreeSumCount 0 A B C) ^ 2 ≤ C.card * approxEnergy 0 A B := by
  classical
  rw [approxThreeSumCount_eq_sum]
  let fib (c : ℝ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ({p ∈ A ×ˢ B | |(p.1 + p.2) - (-c)| ≤ 0}) ×ˢ ({p ∈ A ×ˢ B | |(p.1 + p.2) - (-c)| ≤ 0})
  have hdisj : (C : Set ℝ).PairwiseDisjoint fib := fun c₁ _ c₂ _ hne => by
    change Disjoint (fib c₁) (fib c₂)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have e1 : q.1.1 + q.1.2 + c₁ = 0 := by
      have := abs_eq_zero.mp (le_antisymm (Finset.mem_filter.mp (Finset.mem_product.mp hq1).1).2
        (abs_nonneg _))
      linarith
    have e2 : q.1.1 + q.1.2 + c₂ = 0 := by
      have := abs_eq_zero.mp (le_antisymm (Finset.mem_filter.mp (Finset.mem_product.mp hq2).1).2
        (abs_nonneg _))
      linarith
    exact hne (by linarith)
  have hsub : C.biUnion fib ⊆ {q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B) | q.1.1 + q.1.2 = q.2.1 + q.2.2} := by
    intro q hq
    obtain ⟨c, _, hqc⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqc
    obtain ⟨hm1, ha1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hm2, ha2⟩ := Finset.mem_filter.mp hq2
    have e1 : q.1.1 + q.1.2 + c = 0 := by
      have := abs_eq_zero.mp (le_antisymm ha1 (abs_nonneg _)); linarith
    have e2 : q.2.1 + q.2.2 + c = 0 := by
      have := abs_eq_zero.mp (le_antisymm ha2 (abs_nonneg _)); linarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩, by linarith⟩
  have hsum_le : ∑ c ∈ C, (approxRepAdd 0 A B (-c)) ^ 2 ≤ approxEnergy 0 A B := by
    rw [approxEnergy_zero_eq_addEnergy, Finset.addEnergy_eq_card_filter]
    calc ∑ c ∈ C, (approxRepAdd 0 A B (-c)) ^ 2
        = ∑ c ∈ C, #(fib c) := Finset.sum_congr rfl fun c _ => by
          simp only [fib, approxRepAdd, Finset.card_product, sq]
      _ = #(C.biUnion fib) := (Finset.card_biUnion hdisj).symm
      _ ≤ #{q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B) | q.1.1 + q.1.2 = q.2.1 + q.2.2} := Finset.card_le_card hsub
  have hcs := sq_sum_le_card_mul_sum_sq (s := C) (f := fun c => (approxRepAdd 0 A B (-c) : ℝ))
  have hreal : ((∑ c ∈ C, approxRepAdd 0 A B (-c) : ℕ) : ℝ) ^ 2 ≤
      (C.card : ℝ) * (approxEnergy 0 A B : ℝ) := by
    push_cast
    exact hcs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le) (Nat.cast_nonneg _))
  exact_mod_cast hreal

/-- Bucketed sum-of-squares energy lower bound for `Δ > 0`: summing the squared cardinalities of
width-`Δ` floor buckets of `A × B` is bounded above by `approxEnergy Δ A B`. -/
private theorem sum_sq_floor_buckets_le_approxEnergy {Δ : ℝ} (hΔ : 0 < Δ) (A B : Finset ℝ) :
    let zAB (p : ℝ × ℝ) : ℤ := ⌊(p.1 + p.2) / Δ⌋
    ∑ m ∈ (A ×ˢ B).image zAB, #{p ∈ A ×ˢ B | zAB p = m} ^ 2 ≤ approxEnergy Δ A B := by
  classical
  intro zAB
  set ZAB := (A ×ˢ B).image zAB
  let fib (m : ℤ) : Finset ((ℝ × ℝ) × (ℝ × ℝ)) :=
    ({p ∈ A ×ˢ B | zAB p = m}) ×ˢ ({p ∈ A ×ˢ B | zAB p = m})
  have hdisj : (ZAB : Set ℤ).PairwiseDisjoint fib := fun m₁ _ m₂ _ hne => by
    change Disjoint (fib m₁) (fib m₂)
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    exact hne ((Finset.mem_filter.mp (Finset.mem_product.mp hq1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_product.mp hq2).1).2)
  have hsub : ZAB.biUnion fib ⊆
      {q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B) | |(q.1.1 + q.1.2) - (q.2.1 + q.2.2)| ≤ Δ} := by
    intro q hq
    obtain ⟨m, _, hqm⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hqm
    obtain ⟨hm1, hz1⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hm2, hz2⟩ := Finset.mem_filter.mp hq2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm1, hm2⟩,
      abs_sub_le_of_floor_div_eq hΔ (hz1.trans hz2.symm)⟩
  rw [approxEnergy_eq_card_pairs]
  calc ∑ m ∈ ZAB, #{p ∈ A ×ˢ B | zAB p = m} ^ 2
      = ∑ m ∈ ZAB, #(fib m) := Finset.sum_congr rfl fun m _ => by
        simp only [fib, Finset.card_product, sq]
    _ = #(ZAB.biUnion fib) := (Finset.card_biUnion hdisj).symm
    _ ≤ #{q ∈ (A ×ˢ B) ×ˢ (A ×ˢ B) | |(q.1.1 + q.1.2) - (q.2.1 + q.2.2)| ≤ Δ} :=
        Finset.card_le_card hsub

/-- Any `Δ`-approximate representation count `approxRepAdd Δ A B (-c)` is bounded by the sum of
three adjacent width-`Δ` floor buckets centered at `⌊-c / Δ⌋`. -/
private theorem approxRepAdd_le_three_floor_buckets {Δ : ℝ} (hΔ : 0 < Δ) (A B : Finset ℝ) (c : ℝ) :
    let zAB (p : ℝ × ℝ) : ℤ := ⌊(p.1 + p.2) / Δ⌋
    let z := ⌊-c / Δ⌋
    approxRepAdd Δ A B (-c) ≤
      #{p ∈ A ×ˢ B | zAB p = z - 1} + #{p ∈ A ×ˢ B | zAB p = z} +
        #{p ∈ A ×ˢ B | zAB p = z + 1} := by
  classical
  intro zAB z
  have hsub : {p ∈ A ×ˢ B | |(p.1 + p.2) - (-c)| ≤ Δ} ⊆
      {p ∈ A ×ˢ B | zAB p = z - 1} ∪
        ({p ∈ A ×ˢ B | zAB p = z} ∪ {p ∈ A ×ˢ B | zAB p = z + 1}) := fun p hp => by
    obtain ⟨hpAB, hpabs⟩ := Finset.mem_filter.mp hp
    rw [sub_neg_eq_add, abs_le] at hpabs
    have hlo := (le_div_iff₀ hΔ).mp (Int.floor_le (-c / Δ))
    have hhi := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (-c / Δ))
    have hfl1 : z - 1 ≤ zAB p :=
      Int.le_floor.mpr ((le_div_iff₀ hΔ).mpr (by cast_linarith))
    have hfl2 : zAB p < z + 2 :=
      Int.floor_lt.mpr ((div_lt_iff₀ hΔ).mpr (by cast_linarith))
    rcases (by omega : zAB p = z - 1 ∨ zAB p = z ∨ zAB p = z + 1) with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpAB, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hpAB, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpAB, h⟩))
  rw [approxRepAdd]
  finset_card [{p ∈ A ×ˢ B | |(p.1 + p.2) - (-c)| ≤ Δ},
    {p ∈ A ×ˢ B | zAB p = z - 1}, {p ∈ A ×ˢ B | zAB p = z}, {p ∈ A ×ˢ B | zAB p = z + 1}]

/-- **Energy-to-3SUM Bound** ([FischerPolakSchmidt2026], Lemma 3.4, p. 13):
for any `Δ ≥ 0` and any `(Δ, t)`-spaced finite set `C ⊆ ℝ`,
`(approxThreeSumCount Δ A B C)^2 ≤ 9 * t * #C * approxEnergy Δ A B`. -/
theorem approxThreeSumCount_sq_le_energy {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A B C : Finset ℝ}
    (hC : IsApproxSpaced Δ t C) :
    (approxThreeSumCount Δ A B C) ^ 2 ≤ 9 * t * C.card * approxEnergy Δ A B := by
  classical
  rcases eq_or_lt_of_le hΔ with rfl | hΔpos
  · rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
    · rw [approxThreeSumCount_eq_sum, Finset.sum_empty, zero_pow two_ne_zero]; exact Nat.zero_le _
    · have ht1 : 1 ≤ t := (Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr
        ⟨hc₀, by rw [sub_self, abs_zero]⟩⟩).trans_le (hC c₀ hc₀)
      exact (approxThreeSumCount_zero_sq_le_energy A B C).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left C.card (by omega)))
  · let zC (c : ℝ) : ℤ := ⌊-c / Δ⌋
    let zAB (p : ℝ × ℝ) : ℤ := ⌊(p.1 + p.2) / Δ⌋
    set ZC : Finset ℤ := C.image zC
    set ZAB : Finset ℤ := (A ×ˢ B).image zAB
    let cCnt (z : ℤ) : ℕ := #{c ∈ C | zC c = z}
    let sCnt (m : ℤ) : ℕ := #{p ∈ A ×ˢ B | zAB p = m}
    have hcCnt_le : ∀ z ∈ ZC, cCnt z ≤ t := fun z hz => by
      obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hz
      have hsub : {c ∈ C | zC c = zC c₀} ⊆ {c ∈ C | |c₀ - c| ≤ Δ} := fun c hc => by
        obtain ⟨hcC, hcz⟩ := Finset.mem_filter.mp hc
        have hdist := abs_sub_le_of_floor_div_eq hΔpos hcz
        have hrew : -c - -c₀ = c₀ - c := by ring
        exact Finset.mem_filter.mpr ⟨hcC, hrew ▸ hdist⟩
      exact (Finset.card_le_card hsub).trans (hC c₀ hc₀)
    have hshift_le : ∀ shift : ℤ, ∑ z ∈ ZC, (sCnt (z + shift)) ^ 2 ≤ ∑ m ∈ ZAB, (sCnt m) ^ 2 := by
      intro shift
      rw [← Finset.sum_image (f := fun m => (sCnt m) ^ 2) (g := fun z => z + shift)
        (fun _ _ _ _ h => add_right_cancel h)]
      have hsub : (ZC.image (· + shift)).filter (fun m => sCnt m ≠ 0) ⊆ ZAB := fun m hm => by
        obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (Finset.mem_filter.mp hm).2)
        exact Finset.mem_image.mpr ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩
      calc ∑ m ∈ ZC.image (· + shift), (sCnt m) ^ 2
          = ∑ m ∈ (ZC.image (· + shift)).filter (fun m => sCnt m ≠ 0), (sCnt m) ^ 2 := by
            symm
            exact Finset.sum_filter_of_ne fun m _ hne h0 => hne (by rw [h0, zero_pow two_ne_zero])
        _ ≤ ∑ m ∈ ZAB, (sCnt m) ^ 2 := Finset.sum_le_sum_of_subset hsub
    have hcount_le : approxThreeSumCount Δ A B C ≤
        ∑ z ∈ ZC, cCnt z * (sCnt (z - 1) + sCnt z + sCnt (z + 1)) := by
      rw [approxThreeSumCount_eq_sum]
      calc ∑ c ∈ C, approxRepAdd Δ A B (-c)
          ≤ ∑ c ∈ C, (sCnt (zC c - 1) + sCnt (zC c) + sCnt (zC c + 1)) :=
            Finset.sum_le_sum fun c _ => approxRepAdd_le_three_floor_buckets hΔpos A B c
        _ = ∑ z ∈ ZC, ∑ _c ∈ {c ∈ C | zC c = z}, (sCnt (z - 1) + sCnt z + sCnt (z + 1)) := by
            rw [← Finset.sum_fiberwise_of_maps_to (fun c hc => Finset.mem_image_of_mem zC hc)]
            exact Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun c hc => by
              rw [(Finset.mem_filter.mp hc).2]
        _ = ∑ z ∈ ZC, cCnt z * (sCnt (z - 1) + sCnt z + sCnt (z + 1)) :=
            Finset.sum_congr rfl fun z _ => by simp only [Finset.sum_const, smul_eq_mul, cCnt]
    have hsumC_sq : ∑ z ∈ ZC, (cCnt z) ^ 2 ≤ t * C.card := by
      calc ∑ z ∈ ZC, (cCnt z) ^ 2
          ≤ ∑ z ∈ ZC, t * cCnt z := Finset.sum_le_sum fun z hz => by
            rw [sq]; exact Nat.mul_le_mul_right _ (hcCnt_le z hz)
        _ = t * ∑ z ∈ ZC, cCnt z := (Finset.mul_sum _ _ _).symm
        _ = t * C.card := by
            rw [← Finset.card_eq_sum_card_fiberwise (fun c hc => Finset.mem_image_of_mem zC hc)]
    have hsumS_sq : ∑ z ∈ ZC, (sCnt (z - 1) + sCnt z + sCnt (z + 1)) ^ 2 ≤
        9 * approxEnergy Δ A B := by
      have htri : ∀ a b c : ℕ, (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := fun a b c => by
        zify; nlinarith [sq_nonneg ((a : ℤ) - b), sq_nonneg ((b : ℤ) - c), sq_nonneg ((a : ℤ) - c)]
      have h3sum : ∑ z ∈ ZC, ((sCnt (z - 1)) ^ 2 + (sCnt z) ^ 2 + (sCnt (z + 1)) ^ 2) ≤
          3 * ∑ m ∈ ZAB, (sCnt m) ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have h1 : ∑ z ∈ ZC, (sCnt (z - 1)) ^ 2 ≤ ∑ m ∈ ZAB, (sCnt m) ^ 2 := by
          simpa only [sub_eq_add_neg] using hshift_le (-1)
        have h2 : ∑ z ∈ ZC, (sCnt z) ^ 2 ≤ ∑ m ∈ ZAB, (sCnt m) ^ 2 := by
          simpa only [add_zero] using hshift_le 0
        have h3 := hshift_le 1
        omega
      calc ∑ z ∈ ZC, (sCnt (z - 1) + sCnt z + sCnt (z + 1)) ^ 2
          ≤ ∑ z ∈ ZC, 3 * ((sCnt (z - 1)) ^ 2 + (sCnt z) ^ 2 + (sCnt (z + 1)) ^ 2) :=
            Finset.sum_le_sum fun z _ => htri _ _ _
        _ = 3 * ∑ z ∈ ZC, ((sCnt (z - 1)) ^ 2 + (sCnt z) ^ 2 + (sCnt (z + 1)) ^ 2) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 3 * (3 * ∑ m ∈ ZAB, (sCnt m) ^ 2) := Nat.mul_le_mul_left 3 h3sum
        _ = 9 * ∑ m ∈ ZAB, (sCnt m) ^ 2 := by ring
        _ ≤ 9 * approxEnergy Δ A B :=
            Nat.mul_le_mul_left 9 (sum_sq_floor_buckets_le_approxEnergy hΔpos A B)
    have hcsNat : (∑ z ∈ ZC, cCnt z * (sCnt (z - 1) + sCnt z + sCnt (z + 1))) ^ 2 ≤
        (∑ z ∈ ZC, (cCnt z) ^ 2) * (∑ z ∈ ZC, (sCnt (z - 1) + sCnt z + sCnt (z + 1)) ^ 2) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq ZC
        (fun z => (cCnt z : ℝ)) (fun z => ((sCnt (z - 1) + sCnt z + sCnt (z + 1) : ℕ) : ℝ))
      exact_mod_cast hcs
    calc (approxThreeSumCount Δ A B C) ^ 2
        ≤ (∑ z ∈ ZC, cCnt z * (sCnt (z - 1) + sCnt z + sCnt (z + 1))) ^ 2 :=
          Nat.pow_le_pow_left hcount_le 2
      _ ≤ (∑ z ∈ ZC, (cCnt z) ^ 2) * (∑ z ∈ ZC, (sCnt (z - 1) + sCnt z + sCnt (z + 1)) ^ 2) :=
          hcsNat
      _ ≤ (t * C.card) * (9 * approxEnergy Δ A B) := Nat.mul_le_mul hsumC_sq hsumS_sq
      _ = 9 * t * C.card * approxEnergy Δ A B := by ring

/-- Square-root form of [FischerPolakSchmidt2026], Lemma 3.4:
`approxThreeSumCount Δ A B C ≤ 3 * √(t * #C * approxEnergy Δ A B)`. -/
theorem approxThreeSumCount_le_sqrt_energy {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A B C : Finset ℝ}
    (hC : IsApproxSpaced Δ t C) :
    (approxThreeSumCount Δ A B C : ℝ) ≤
      3 * Real.sqrt ((t : ℝ) * (C.card : ℝ) * (approxEnergy Δ A B : ℝ)) := by
  have hsq : (approxThreeSumCount Δ A B C : ℝ) ^ 2 ≤
      (3 * Real.sqrt ((t : ℝ) * (C.card : ℝ) * (approxEnergy Δ A B : ℝ))) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hnat : ((approxThreeSumCount Δ A B C : ℕ) : ℝ) ^ 2 ≤
        ((9 * t * C.card * approxEnergy Δ A B : ℕ) : ℝ) := by
      exact_mod_cast approxThreeSumCount_sq_le_energy hΔ hC
    cast_linarith
  exact (pow_le_pow_iff_left₀ (Nat.cast_nonneg _)
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) two_ne_zero).mp hsq

/-! ### Section 4: Popular / Unpopular Decomposition (Lemma 3.5) -/

/-- Additive quadruples in `A^4` having at least one coordinate in `U`. -/
private noncomputable def badQuadCount (Δ : ℝ) (A U : Finset ℝ) : ℕ :=
  #(((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun ((a₁, a₂), (b₁, b₂)) =>
    (a₁ ∈ U ∨ a₂ ∈ U ∨ b₁ ∈ U ∨ b₂ ∈ U) ∧ |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ)

private theorem approxEnergy_le_badQuadCount (Δ : ℝ) {A U : Finset ℝ} (hU : U ⊆ A) :
    approxEnergy Δ A U ≤ badQuadCount Δ A U := by
  classical
  rw [approxEnergy, badQuadCount]
  refine Finset.card_le_card_of_injOn (fun ((a₁, a₂), (u₁, u₂)) => ((a₁, u₁), (a₂, u₂))) ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨u₁, u₂⟩⟩ hq
    obtain ⟨hm, ha⟩ := Finset.mem_filter.mp hq
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hm
    obtain ⟨ha1, ha2⟩ := Finset.mem_product.mp h1
    obtain ⟨hu1, hu2⟩ := Finset.mem_product.mp h2
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨ha1, hU hu1⟩, Finset.mem_product.mpr ⟨ha2, hU hu2⟩⟩,
      ⟨Or.inr (Or.inl hu1), ha⟩⟩
  · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Prod.ext h.1.1 h.2.1) (Prod.ext h.1.2 h.2.2)

/-- Counting additive quadruples in `P^4` having a specified coordinate equal to `a`:
at most `4 * approxRepTriple Δ P a`. -/
private theorem card_quads_fixed_coord_le (Δ : ℝ) (P : Finset ℝ) (a : ℝ) :
    #(((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((a₁, a₂), (b₁, b₂)) =>
      (a₁ = a ∨ a₂ = a ∨ b₁ = a ∨ b₂ = a) ∧ |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ) ≤
      4 * approxRepTriple Δ P a := by
  classical
  set Q := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((a₁, a₂), (b₁, b₂)) =>
    (a₁ = a ∨ a₂ = a ∨ b₁ = a ∨ b₂ = a) ∧ |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ
  set D0 := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((a₁, a₂), (b₁, b₂)) =>
    a₁ = a ∧ |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ
  have hD0 : #D0 ≤ approxRepTriple Δ P a :=
    Finset.card_le_card_of_injOn (fun ((_, a₂), (b₁, b₂)) => (b₁, (b₂, a₂))) (by
      rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
      obtain ⟨hm, hqa, habs⟩ := Finset.mem_filter.mp hq
      obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hm
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm2).1,
          Finset.mem_product.mpr ⟨(Finset.mem_product.mp hm2).2, (Finset.mem_product.mp hm1).2⟩⟩,
          ?_⟩
      have hrew : (b₁ + b₂ - a₂) - a = -((a₁ + a₂) - (b₁ + b₂)) := by rw [hqa]; ring
      dsimp only
      rwa [hrew, abs_neg]) (by
      rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq₁ ⟨⟨_, _⟩, ⟨_, _⟩⟩ hq₂ h
      simp only [Prod.mk.injEq] at h
      have heq := (Finset.mem_filter.mp hq₁).2.1.trans (Finset.mem_filter.mp hq₂).2.1.symm
      exact Prod.ext (Prod.ext heq h.2.2) (Prod.ext h.1 h.2.1))
  have hperm : ∀ (σ : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))),
      (∀ q, σ (σ q) = q) →
      (∀ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), σ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P)) →
      (∀ q, |((σ q).1.1 + (σ q).1.2) - ((σ q).2.1 + (σ q).2.2)| =
        |(q.1.1 + q.1.2) - (q.2.1 + q.2.2)|) →
      #(Q.filter fun q => (σ q).1.1 = a) ≤ approxRepTriple Δ P a := by
    intro σ hinv hmem habs
    refine (Finset.card_le_card_of_injOn σ (fun q hq => ?_) (fun q₁ _ q₂ _ h => by
      rw [← hinv q₁, ← hinv q₂, h])).trans hD0
    obtain ⟨hqQ, hqa⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqm, _, hqd⟩ := Finset.mem_filter.mp hqQ
    exact Finset.mem_filter.mpr ⟨hmem q hqm, hqa, (habs q).le.trans hqd⟩
  let σ1 : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := id
  let σ2 : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := fun ((a₁, a₂), (b₁, b₂)) =>
    ((a₂, a₁), (b₁, b₂))
  let σ3 : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := fun ((a₁, a₂), (b₁, b₂)) =>
    ((b₁, b₂), (a₁, a₂))
  let σ4 : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ)) := fun ((a₁, a₂), (b₁, b₂)) =>
    ((b₂, b₁), (a₂, a₁))
  set D1 := Q.filter fun q => (σ1 q).1.1 = a
  set D2 := Q.filter fun q => (σ2 q).1.1 = a
  set D3 := Q.filter fun q => (σ3 q).1.1 = a
  set D4 := Q.filter fun q => (σ4 q).1.1 = a
  have hcov : Q ⊆ D1 ∪ (D2 ∪ (D3 ∪ D4)) := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    rcases (Finset.mem_filter.mp hq).2.1 with h | h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hq, h⟩)))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hq, h⟩)))
  have hD1 : #D1 ≤ approxRepTriple Δ P a :=
    hperm σ1 (fun _ => rfl) (fun _ h => h) (fun _ => rfl)
  have hD2 : #D2 ≤ approxRepTriple Δ P a := hperm σ2 (fun _ => rfl)
    (fun _ h => by simp only [σ2, Finset.mem_product] at h ⊢; tauto)
    (fun _ => by dsimp only [σ2]; rw [add_comm])
  have hD3 : #D3 ≤ approxRepTriple Δ P a := hperm σ3 (fun _ => rfl)
    (fun _ h => by simp only [σ3, Finset.mem_product] at h ⊢; tauto)
    (fun _ => by dsimp only [σ3]; exact abs_sub_comm _ _)
  have hD4 : #D4 ≤ approxRepTriple Δ P a := hperm σ4 (fun _ => rfl)
    (fun _ h => by simp only [σ4, Finset.mem_product] at h ⊢; tauto)
    (fun q => by dsimp only [σ4]; rw [abs_sub_comm]; congr 1; ring)
  finset_card [Q, D1, D2, D3, D4]

/-- Moving a single element `a ∈ P` from `P` to `U = A \ P` adds at most `4 * r^{±Δ}_{P+P-P}(a)`
new additive quadruples touching `U`. -/
private theorem badQuadCount_peel_le (Δ : ℝ) {A P : Finset ℝ} (a : ℝ) :
    badQuadCount Δ A (A \ P.erase a) ≤ badQuadCount Δ A (A \ P) + 4 * approxRepTriple Δ P a := by
  classical
  set S₁ := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun ((a₁, a₂), (b₁, b₂)) =>
    (a₁ ∈ A \ P.erase a ∨ a₂ ∈ A \ P.erase a ∨ b₁ ∈ A \ P.erase a ∨ b₂ ∈ A \ P.erase a) ∧
    |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ
  set S₀ := ((A ×ˢ A) ×ˢ (A ×ˢ A)).filter fun ((a₁, a₂), (b₁, b₂)) =>
    (a₁ ∈ A \ P ∨ a₂ ∈ A \ P ∨ b₁ ∈ A \ P ∨ b₂ ∈ A \ P) ∧
    |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ
  set Sfix := ((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((a₁, a₂), (b₁, b₂)) =>
    (a₁ = a ∨ a₂ = a ∨ b₁ = a ∨ b₂ = a) ∧ |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ
  have hsub : S₀ ⊆ S₁ := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    obtain ⟨hm, hor, habs⟩ := Finset.mem_filter.mp hq
    have hs : A \ P ⊆ A \ P.erase a :=
      Finset.sdiff_subset_sdiff Subset.rfl (Finset.erase_subset a P)
    refine Finset.mem_filter.mpr ⟨hm, ?_, habs⟩
    rcases hor with h | h | h | h
    · exact Or.inl (hs h)
    · exact Or.inr (Or.inl (hs h))
    · exact Or.inr (Or.inr (Or.inl (hs h)))
    · exact Or.inr (Or.inr (Or.inr (hs h)))
  have hdiff_sub : S₁ \ S₀ ⊆ Sfix := by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    obtain ⟨hq1, hnq0⟩ := Finset.mem_sdiff.mp hq
    obtain ⟨hm, hor, habs⟩ := Finset.mem_filter.mp hq1
    obtain ⟨hm1, hm2⟩ := Finset.mem_product.mp hm
    obtain ⟨hx1, hx2⟩ := Finset.mem_product.mp hm1
    obtain ⟨hy1, hy2⟩ := Finset.mem_product.mp hm2
    have hnotU : ∀ x ∈ A, x ∉ A \ P → x ∈ P := fun x hxA hnu => by
      by_contra hnp; exact hnu (Finset.mem_sdiff.mpr ⟨hxA, hnp⟩)
    have hno : ¬(a₁ ∈ A \ P ∨ a₂ ∈ A \ P ∨ b₁ ∈ A \ P ∨ b₂ ∈ A \ P) := fun h =>
      hnq0 (Finset.mem_filter.mpr ⟨hm, h, habs⟩)
    push Not at hno
    have hp1 := hnotU _ hx1 hno.1
    have hp2 := hnotU _ hx2 hno.2.1
    have hp3 := hnotU _ hy1 hno.2.2.1
    have hp4 := hnotU _ hy2 hno.2.2.2
    have hmem_eq : ∀ x ∈ P, x ∈ A \ P.erase a → x = a := fun x hxP hxU => by
      by_contra hxa; exact (Finset.mem_sdiff.mp hxU).2 (Finset.mem_erase.mpr ⟨hxa, hxP⟩)
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, Finset.mem_product.mpr ⟨hp3, hp4⟩⟩, ?_, habs⟩
    rcases hor with h | h | h | h
    · exact Or.inl (hmem_eq _ hp1 h)
    · exact Or.inr (Or.inl (hmem_eq _ hp2 h))
    · exact Or.inr (Or.inr (Or.inl (hmem_eq _ hp3 h)))
    · exact Or.inr (Or.inr (Or.inr (hmem_eq _ hp4 h)))
  have hfix : #Sfix ≤ 4 * approxRepTriple Δ P a := card_quads_fixed_coord_le Δ P a
  change #S₁ ≤ #S₀ + 4 * approxRepTriple Δ P a
  finset_card [S₁, S₀, Sfix]

/-- Inductive peeling invariant for Lemma 3.5. -/
private theorem exists_popular_peel_aux (Δ : ℝ) (A : Finset ℝ) (K : ℕ) :
    ∀ (m : ℕ) (P : Finset ℝ), P.card = m → P ⊆ A →
      K * badQuadCount Δ A (A \ P) ≤ (A.card - P.card) * A.card ^ 2 →
      (A.card - P.card > 0 → K * badQuadCount Δ A (A \ P) < (A.card - P.card) * A.card ^ 2) →
      ∃ P' ⊆ P,
        (∀ a ∈ P', A.card ^ 2 ≤ 4 * K * approxRepTriple Δ P' a) ∧
        K * badQuadCount Δ A (A \ P') ≤ A.card ^ 3 ∧
        (A.Nonempty → K * badQuadCount Δ A (A \ P') < A.card ^ 3) := by
  intro m
  induction m with
  | zero =>
    intro P hPcard _ hle hlt
    have hP0 : P = ∅ := Finset.card_eq_zero.mp hPcard
    subst hP0
    refine ⟨∅, Subset.rfl, fun _ h => absurd h (Finset.notMem_empty _), ?_, fun hne => ?_⟩
    · simpa only [Finset.card_empty, Nat.sub_zero, pow_succ'] using hle
    · have hpos : 0 < A.card := Finset.card_pos.mpr hne
      simpa only [Finset.card_empty, Nat.sub_zero, pow_succ'] using hlt (by omega)
  | succ m ih =>
    intro P hPcard hPsub hle _
    by_cases hpop : ∀ a ∈ P, A.card ^ 2 ≤ 4 * K * approxRepTriple Δ P a
    · refine ⟨P, Subset.rfl, hpop, ?_, fun hne => ?_⟩
      · calc K * badQuadCount Δ A (A \ P)
            ≤ (A.card - P.card) * A.card ^ 2 := hle
          _ ≤ A.card * A.card ^ 2 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          _ = A.card ^ 3 := by ring
      · have hpos : 0 < A.card := Finset.card_pos.mpr hne
        have hPA : P.card ≤ A.card := Finset.card_le_card hPsub
        have hlt_card : A.card - P.card < A.card := by omega
        calc K * badQuadCount Δ A (A \ P)
            ≤ (A.card - P.card) * A.card ^ 2 := hle
          _ < A.card * A.card ^ 2 := Nat.mul_lt_mul_of_pos_right hlt_card (Nat.pow_pos hpos)
          _ = A.card ^ 3 := by ring
    · push Not at hpop
      obtain ⟨a, haP, haSmall⟩ := hpop
      set P₁ := P.erase a
      have hP₁_card : P₁.card = m := by finset_card
      have hP₁_sub : P₁ ⊆ A := (Finset.erase_subset a P).trans hPsub
      have hdiff : A.card - P₁.card = (A.card - P.card) + 1 := by finset_card
      have hstep_lt : K * badQuadCount Δ A (A \ P₁) < (A.card - P₁.card) * A.card ^ 2 := by
        rw [hdiff, add_mul, one_mul]
        have h1 : K * badQuadCount Δ A (A \ P₁) ≤
            K * badQuadCount Δ A (A \ P) + 4 * K * approxRepTriple Δ P a := by
          calc K * badQuadCount Δ A (A \ P₁)
              ≤ K * (badQuadCount Δ A (A \ P) + 4 * approxRepTriple Δ P a) :=
                Nat.mul_le_mul_left K (badQuadCount_peel_le Δ a)
            _ = K * badQuadCount Δ A (A \ P) + 4 * K * approxRepTriple Δ P a := by ring
        omega
      obtain ⟨P', hP'sub, hP'pop, hP'le, hP'lt⟩ :=
        ih P₁ hP₁_card hP₁_sub hstep_lt.le (fun _ => hstep_lt)
      exact ⟨P', hP'sub.trans (Finset.erase_subset a P), hP'pop, hP'le, hP'lt⟩

/-- **Popular / Unpopular Decomposition** ([FischerPolakSchmidt2026], Lemma 3.5, p. 14):
for any `Δ : ℝ`, `K : ℕ`, and finite set `A ⊆ ℝ`, there exists `P ⊆ A` (with `U = A \ P`) such
that every `a ∈ P` satisfies `A.card ^ 2 ≤ 4 * K * approxRepTriple Δ P a`, and
`K * approxEnergy Δ A U ≤ A.card ^ 3` (strictly `< A.card ^ 3` whenever `A` is nonempty). -/
theorem exists_popular_unpopular_decomp (Δ : ℝ) (A : Finset ℝ) (K : ℕ) :
    ∃ P ⊆ A,
      (∀ a ∈ P, A.card ^ 2 ≤ 4 * K * approxRepTriple Δ P a) ∧
      K * approxEnergy Δ A (A \ P) ≤ A.card ^ 3 ∧
      (A.Nonempty → K * approxEnergy Δ A (A \ P) < A.card ^ 3) := by
  have h0 : badQuadCount Δ A (A \ A) = 0 := by
    rw [Finset.sdiff_self, badQuadCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro q _; simp only [Finset.notMem_empty, or_self, false_and, not_false_eq_true]
  obtain ⟨P, hPsub, hpop, hle, hlt⟩ :=
    exists_popular_peel_aux Δ A K A.card A rfl Subset.rfl
      (by rw [h0, mul_zero]; exact Nat.zero_le _) (fun h => by omega)
  have hene : approxEnergy Δ A (A \ P) ≤ badQuadCount Δ A (A \ P) :=
    approxEnergy_le_badQuadCount Δ Finset.sdiff_subset
  exact ⟨P, hPsub, hpop, (Nat.mul_le_mul_left K hene).trans hle,
    fun hne => lt_of_le_of_lt (Nat.mul_le_mul_left K hene) (hlt hne)⟩

/-! ### Non-vacuity and boundary witnesses -/

private example : IsSpaced 1 ({0, 2, 4} : Finset ℝ) := by
  intro a ha
  have hsub : {b ∈ ({0, 2, 4} : Finset ℝ) | |a - b| ≤ 1} ⊆ {a} := by
    intro b hb
    obtain ⟨hbA, hdist⟩ := Finset.mem_filter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hbA ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hbA with rfl | rfl | rfl <;>
      first | rfl | (exfalso; norm_num at hdist)
  exact (Finset.card_le_card hsub).trans (by simp only [Finset.card_singleton, le_refl])

private example : ¬IsSpaced 1 ({0, 1} : Finset ℝ) := by
  intro h
  have h01 := h.eq_of_abs_sub_le (a := 0) (b := 1) (Finset.mem_insert_self 0 _)
    (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)) (by norm_num)
  norm_num at h01

private example :
    ∃ P ⊆ ({0, 1, 2} : Finset ℝ),
      (∀ a ∈ P, 9 ≤ 4 * 2 * approxRepTriple 0 P a) ∧
      2 * approxEnergy 0 ({0, 1, 2} : Finset ℝ) (({0, 1, 2} : Finset ℝ) \ P) < 27 := by
  obtain ⟨P, hPA, hpop, -, hlt⟩ := exists_popular_unpopular_decomp 0 ({0, 1, 2} : Finset ℝ) 2
  have hcard : ({0, 1, 2} : Finset ℝ).card = 3 := by
    rw [Finset.card_insert_of_notMem (by norm_num),
      Finset.card_insert_of_notMem (by norm_num), Finset.card_singleton]
  have hne : ({0, 1, 2} : Finset ℝ).Nonempty := ⟨0, Finset.mem_insert_self 0 _⟩
  refine ⟨P, hPA, fun a ha => ?_, ?_⟩
  · have h := hpop a ha; rw [hcard] at h; simpa only [Nat.reducePow] using h
  · have h := hlt hne; rw [hcard] at h; simpa only [Nat.reducePow] using h

end Cslib.Algorithms.ThreeSum.RealToInt
