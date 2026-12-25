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
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.Order.Chebyshev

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

theorem isSpaced_zero (A : Finset ℝ) : IsSpaced 0 A := fun a _ =>
  (Finset.card_le_card (t := {a}) fun b hb => Finset.mem_singleton.mpr <| by
    have := abs_nonpos_iff.mp (Finset.mem_filter.mp hb).2
    linarith).trans_eq (Finset.card_singleton a)

theorem IsSpaced.eq_of_abs_sub_le {Δ : ℝ} {A : Finset ℝ} (hA : IsSpaced Δ A)
    {a b : ℝ} (ha : a ∈ A) (hb : b ∈ A) (h : |a - b| ≤ Δ) : a = b := by
  by_contra hne
  have hpair : ({a, b} : Finset ℝ) ⊆ {x ∈ A | |a - x| ≤ Δ} := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Finset.mem_filter.mpr
        ⟨ha, by simpa only [sub_self, abs_zero] using (abs_nonneg _).trans h⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_filter.mpr ⟨hb, h⟩
  have := (Finset.card_pair hne).symm.trans_le ((Finset.card_le_card hpair).trans (hA a ha))
  omega

/-- Any closed ball `[x - Δ, x + Δ]` centered at an arbitrary `x : ℝ` intersects a
`(Δ, t)`-spaced set `A` in at most `2 * t` elements. -/
theorem IsApproxSpaced.card_ball_le {Δ : ℝ} {t : ℕ} {A : Finset ℝ}
    (hA : IsApproxSpaced Δ t A) (x : ℝ) :
    #{b ∈ A | |b - x| ≤ Δ} ≤ 2 * t := by
  set S := {b ∈ A | |b - x| ≤ Δ}
  rcases S.eq_empty_or_nonempty with hS | hS
  · rw [hS, Finset.card_empty]
    exact Nat.zero_le _
  · set b₁ := S.min' hS
    set b₂ := S.max' hS
    obtain ⟨hb₁A, h1x⟩ := Finset.mem_filter.mp (Finset.min'_mem S hS)
    obtain ⟨hb₂A, h2x⟩ := Finset.mem_filter.mp (Finset.max'_mem S hS)
    have hsub : S ⊆ {b ∈ A | |b₁ - b| ≤ Δ} ∪ {b ∈ A | |b₂ - b| ≤ Δ} := fun b hb => by
      have hbA := (Finset.mem_filter.mp hb).1
      have h1 := Finset.min'_le S b hb
      have h2 := Finset.le_max' S b hb
      rw [abs_le] at h1x h2x
      rcases le_or_gt (b - b₁) Δ with hle | hgt
      · exact Finset.mem_union_left _
          (Finset.mem_filter.mpr ⟨hbA, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
      · exact Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hbA, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have := hA b₁ hb₁A
    have := hA b₂ hb₂A
    omega

/-- Two reals with equal `⌊· / Δ⌋` bucket lie within distance `Δ`. -/
private theorem abs_sub_le_of_floor_div_eq {Δ : ℝ} (hΔ : 0 < Δ) {u v : ℝ}
    (h : ⌊u / Δ⌋ = ⌊v / Δ⌋) : |u - v| ≤ Δ := by
  have hlo1 := Int.floor_le (u / Δ)
  have hhi1 := Int.lt_floor_add_one (u / Δ)
  have hlo2 := Int.floor_le (v / Δ)
  have hhi2 := Int.lt_floor_add_one (v / Δ)
  rw [h] at hlo1 hhi1
  have hdiff : |(u - v) / Δ| ≤ 1 := by
    rw [sub_div, abs_le]
    constructor <;> linarith
  rwa [abs_div, abs_of_pos hΔ, div_le_one hΔ] at hdiff

/-- Any ball `[x - m * Δ, x + m * Δ]` of radius `m * Δ` intersects a `(Δ, t)`-spaced set `A`
in at most `(2 * m + 1) * t` elements. -/
theorem IsApproxSpaced.card_ball_mul_le {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A : Finset ℝ}
    (hA : IsApproxSpaced Δ t A) (m : ℕ) (x : ℝ) :
    #{b ∈ A | |b - x| ≤ (m : ℝ) * Δ} ≤ (2 * m + 1) * t := by
  rcases eq_or_lt_of_le hΔ with rfl | hΔpos
  · simp only [mul_zero]
    rcases ({b ∈ A | |b - x| ≤ 0}).eq_empty_or_nonempty with hS | ⟨b₀, hb₀⟩
    · rw [hS, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨hb₀A, h0⟩ := Finset.mem_filter.mp hb₀
      have hb₀x : b₀ = x := sub_eq_zero.mp (abs_nonpos_iff.mp h0)
      have hsub : {b ∈ A | |b - x| ≤ 0} ⊆ {b ∈ A | |b₀ - b| ≤ 0} := fun b hb =>
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hb).1,
          by simpa only [hb₀x, abs_sub_comm] using (Finset.mem_filter.mp hb).2⟩
      exact ((Finset.card_le_card hsub).trans (hA b₀ hb₀A)).trans
        (Nat.le_mul_of_pos_left t (Nat.succ_pos _))
  · let shift (b : ℝ) : ℝ := b - (x - (m : ℝ) * Δ)
    let bucket (b : ℝ) : ℕ := ⌊shift b / Δ⌋.toNat
    set S := {b ∈ A | |b - x| ≤ (m : ℝ) * Δ}
    have hnn : ∀ u ∈ S, 0 ≤ ⌊shift u / Δ⌋ := fun u hu => by
      have := abs_le.mp (Finset.mem_filter.mp hu).2
      exact Int.floor_nonneg.mpr (div_nonneg (by linarith) hΔpos.le)
    have hmaps : ∀ b ∈ S, bucket b ∈ Finset.range (2 * m + 1) := fun b hb => by
      have := abs_le.mp (Finset.mem_filter.mp hb).2
      have hlt : ⌊shift b / Δ⌋ < (2 * m : ℤ) + 1 :=
        Int.floor_lt.mpr ((div_lt_iff₀ hΔpos).mpr (by cast_linarith))
      have := hnn b hb
      refine Finset.mem_range.mpr ?_
      dsimp only [bucket]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine (Finset.sum_le_card_nsmul _ _ t fun k _ => ?_).trans_eq
      (by rw [Finset.card_range, smul_eq_mul])
    rcases ({b ∈ S | bucket b = k}).eq_empty_or_nonempty with hne | ⟨b₀, hb₀⟩
    · rw [hne, Finset.card_empty]
      exact Nat.zero_le _
    · obtain ⟨hb₀S, hb₀k⟩ := Finset.mem_filter.mp hb₀
      refine (Finset.card_le_card fun b hb => ?_).trans (hA b₀ (Finset.mem_filter.mp hb₀S).1)
      obtain ⟨hbS, hbk⟩ := Finset.mem_filter.mp hb
      have hfl : ⌊shift b₀ / Δ⌋ = ⌊shift b / Δ⌋ := by
        have := hnn b hbS
        have := hnn b₀ hb₀S
        have : bucket b₀ = bucket b := hb₀k.trans hbk.symm
        dsimp only [bucket] at this
        omega
      have hrew : shift b₀ - shift b = b₀ - b := by ring
      exact Finset.mem_filter.mpr
        ⟨(Finset.mem_filter.mp hbS).1, hrew ▸ abs_sub_le_of_floor_div_eq hΔpos hfl⟩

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
  refine Finset.card_nbij' (fun ((a₁, a₂), (b₁, b₂)) => ((a₁, b₁), (a₂, b₂)))
    (fun ((a₁, b₁), (a₂, b₂)) => ((a₁, a₂), (b₁, b₂))) ?_ ?_
    (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => rfl) (fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ _ => rfl)
  · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, hq.2⟩
  · rintro ⟨⟨a₁, b₁⟩, ⟨a₂, b₂⟩⟩ hw
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hw ⊢
    exact ⟨⟨⟨hw.1.1.1, hw.1.2.1⟩, ⟨hw.1.1.2, hw.1.2.2⟩⟩, hw.2⟩

/-- At `Δ = 0`, `approxEnergy 0 A B` agrees identically with Mathlib's `Finset.addEnergy A B`. -/
theorem approxEnergy_zero_eq_addEnergy (A B : Finset ℝ) :
    approxEnergy 0 A B = Finset.addEnergy A B := by
  classical
  rw [approxEnergy_eq_card_pairs, Finset.addEnergy_eq_card_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, abs_nonpos_iff, sub_eq_zero]

theorem approxThreeSumCount_eq_sum (Δ : ℝ) (A B C : Finset ℝ) :
    approxThreeSumCount Δ A B C = ∑ c ∈ C, approxRepAdd Δ A B (-c) := by
  classical
  rw [approxThreeSumCount, Finset.card_eq_sum_card_fiberwise (f := fun t => t.2.2) (t := C)
    fun t ht => (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).2).2]
  refine Finset.sum_congr rfl fun c hc => Finset.card_nbij' (fun t => (t.1, t.2.1))
    (fun p => (p.1, (p.2, c))) ?_ ?_
    (fun t ht => Prod.ext rfl (Prod.ext rfl (Finset.mem_filter.mp ht).2.symm)) (fun _ _ => rfl)
  · rintro ⟨a, b, c'⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
    exact ⟨⟨ht.1.1.1, ht.1.1.2.1⟩, by simpa only [sub_neg_eq_add, ← ht.2] using ht.1.2⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨⟨hp.1.1, hp.1.2, hc⟩, by simpa only [sub_neg_eq_add] using hp.2⟩, trivial⟩

theorem approxRepTriple_eq_sum_approxRepSub (Δ : ℝ) (A : Finset ℝ) (a : ℝ) :
    approxRepTriple Δ A a = ∑ b ∈ A, approxRepSub Δ A A (a - b) := by
  classical
  rw [approxRepTriple, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
    fun t ht => (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1]
  refine Finset.sum_congr rfl fun b hb => Finset.card_nbij' (fun t => (t.2.1, t.2.2))
    (fun p => (b, (p.1, p.2))) ?_ ?_
    (fun t ht => Prod.ext (Finset.mem_filter.mp ht).2.symm rfl) (fun _ _ => rfl)
  · rintro ⟨b', c, d⟩ ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at ht ⊢
    refine ⟨ht.1.1.2, ?_⟩
    have hrew : c - d - (a - b) = b' + c - d - a := by
      rw [ht.2]
      ring
    rw [hrew]
    exact ht.1.2
  · rintro ⟨c, d⟩ hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨⟨hb, hp.1⟩, by simpa only [show b + c - d - a = c - d - (a - b) by ring] using hp.2⟩,
      trivial⟩

/-- In a `(Δ, t)`-spaced set `A`, every difference `x` has `approxRepSub Δ A A x ≤ 2 * t * #A`. -/
theorem approxRepSub_le_two_mul_card {Δ : ℝ} {t : ℕ} {A : Finset ℝ}
    (hA : IsApproxSpaced Δ t A) (x : ℝ) :
    approxRepSub Δ A A x ≤ 2 * t * A.card := by
  classical
  rw [approxRepSub, Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := A)
    fun p hp => (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1]
  refine (Finset.sum_le_card_nsmul A _ (2 * t) fun u _ => ?_).trans_eq
    (by rw [smul_eq_mul, mul_comm])
  refine (Finset.card_le_card_of_injOn Prod.snd (fun p hp => ?_)
    (fun _ h₁ _ h₂ h => Prod.ext ((Finset.mem_filter.mp h₁).2.trans
      (Finset.mem_filter.mp h₂).2.symm) h)).trans (hA.card_ball_le (u - x))
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
  refine ⟨hp.1.1.2, ?_⟩
  have hrew : p.2 - (u - x) = -(p.1 - p.2 - x) := by
    rw [hp.2]
    ring
  rw [hrew, abs_neg]
  exact hp.1.2

/-! ### Section 3: Energy-to-3SUM Bound (Lemma 3.4) -/

/-- Disjoint buckets of `A ×ˢ B` whose pairwise sums lie within `Δ` contribute at most
`approxEnergy Δ A B` in squared cardinality. -/
private theorem sum_sq_disjoint_le_approxEnergy {ι : Type*} {Δ : ℝ} {A B : Finset ℝ}
    {I : Finset ι} {S : ι → Finset (ℝ × ℝ)}
    (hdisj : (I : Set ι).PairwiseDisjoint S)
    (hsub : ∀ i ∈ I, S i ⊆ A ×ˢ B)
    (hclose : ∀ i ∈ I, ∀ p ∈ S i, ∀ q ∈ S i, |(p.1 + p.2) - (q.1 + q.2)| ≤ Δ) :
    ∑ i ∈ I, #(S i) ^ 2 ≤ approxEnergy Δ A B := by
  classical
  rw [approxEnergy_eq_card_pairs]
  have hpd : (I : Set ι).PairwiseDisjoint fun i => S i ×ˢ S i := fun i hi j hj hne =>
    Finset.disjoint_left.mpr fun _ h1 h2 =>
      Finset.disjoint_left.mp (hdisj hi hj hne) (Finset.mem_product.mp h1).1
        (Finset.mem_product.mp h2).1
  calc ∑ i ∈ I, #(S i) ^ 2
      = #(I.biUnion fun i => S i ×ˢ S i) := by
        rw [Finset.card_biUnion hpd]
        exact Finset.sum_congr rfl fun i _ => by simp only [Finset.card_product, sq]
    _ ≤ _ := Finset.card_le_card fun q hq => by
        obtain ⟨i, hi, hqi⟩ := Finset.mem_biUnion.mp hq
        obtain ⟨h1, h2⟩ := Finset.mem_product.mp hqi
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hsub i hi h1, hsub i hi h2⟩, hclose i hi _ h1 _ h2⟩

/-- Exact (`Δ = 0`) case of Lemma 3.4:
`(approxThreeSumCount 0 A B C)^2 ≤ #C * approxEnergy 0 A B`. -/
theorem approxThreeSumCount_zero_sq_le_energy (A B C : Finset ℝ) :
    (approxThreeSumCount 0 A B C) ^ 2 ≤ C.card * approxEnergy 0 A B := by
  classical
  rw [approxThreeSumCount_eq_sum]
  have hsum_le : ∑ c ∈ C, (approxRepAdd 0 A B (-c)) ^ 2 ≤ approxEnergy 0 A B :=
    sum_sq_disjoint_le_approxEnergy
      (fun c₁ _ c₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
        have e1 := abs_nonpos_iff.mp (Finset.mem_filter.mp h1).2
        have e2 := abs_nonpos_iff.mp (Finset.mem_filter.mp h2).2
        exact hne (by linarith))
      (fun _ _ => Finset.filter_subset _ _)
      (fun _ _ p hp q hq => by
        have e1 := abs_nonpos_iff.mp (Finset.mem_filter.mp hp).2
        have e2 := abs_nonpos_iff.mp (Finset.mem_filter.mp hq).2
        rw [show p.1 + p.2 - (q.1 + q.2) = 0 by linarith, abs_zero])
  have hcs := sq_sum_le_card_mul_sum_sq (s := C) (f := fun c => (approxRepAdd 0 A B (-c) : ℝ))
  have hreal : ((∑ c ∈ C, approxRepAdd 0 A B (-c) : ℕ) : ℝ) ^ 2 ≤
      (C.card : ℝ) * (approxEnergy 0 A B : ℝ) := by
    push_cast
    exact hcs.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hsum_le) (Nat.cast_nonneg _))
  exact_mod_cast hreal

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
    have := (le_div_iff₀ hΔ).mp (Int.floor_le (-c / Δ))
    have := (div_lt_iff₀ hΔ).mp (Int.lt_floor_add_one (-c / Δ))
    have : z - 1 ≤ zAB p := Int.le_floor.mpr ((le_div_iff₀ hΔ).mpr (by cast_linarith))
    have : zAB p < z + 2 := Int.floor_lt.mpr ((div_lt_iff₀ hΔ).mpr (by cast_linarith))
    simp only [Finset.mem_union, Finset.mem_filter, hpAB, true_and]
    omega
  have := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  dsimp only [approxRepAdd]
  omega

/-- **Energy-to-3SUM Bound** ([FischerPolakSchmidt2026], Lemma 3.4, p. 13):
for any `Δ ≥ 0` and any `(Δ, t)`-spaced finite set `C ⊆ ℝ`,
`(approxThreeSumCount Δ A B C)^2 ≤ 9 * t * #C * approxEnergy Δ A B`. -/
theorem approxThreeSumCount_sq_le_energy {Δ : ℝ} (hΔ : 0 ≤ Δ) {t : ℕ} {A B C : Finset ℝ}
    (hC : IsApproxSpaced Δ t C) :
    (approxThreeSumCount Δ A B C) ^ 2 ≤ 9 * t * C.card * approxEnergy Δ A B := by
  classical
  rcases eq_or_lt_of_le hΔ with rfl | hΔpos
  · rcases C.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
    · simp only [approxThreeSumCount_eq_sum, Finset.sum_empty, zero_pow two_ne_zero, Nat.zero_le]
    · have := (Finset.card_pos.mpr ⟨c₀, Finset.mem_filter.mpr
        ⟨hc₀, by rw [sub_self, abs_zero]⟩⟩).trans_le (hC c₀ hc₀)
      exact (approxThreeSumCount_zero_sq_le_energy A B C).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left C.card (by omega)))
  · let zC (c : ℝ) : ℤ := ⌊-c / Δ⌋
    let zAB (p : ℝ × ℝ) : ℤ := ⌊(p.1 + p.2) / Δ⌋
    set ZC : Finset ℤ := C.image zC
    let cCnt (z : ℤ) : ℕ := #{c ∈ C | zC c = z}
    let sCnt (m : ℤ) : ℕ := #{p ∈ A ×ˢ B | zAB p = m}
    let tCnt (z : ℤ) : ℕ := sCnt (z - 1) + sCnt z + sCnt (z + 1)
    have hshift_le (shift : ℤ) : ∑ z ∈ ZC, sCnt (z + shift) ^ 2 ≤ approxEnergy Δ A B :=
      ((Finset.sum_image (f := fun m => sCnt m ^ 2) (g := (· + shift))
        fun _ _ _ _ h => add_right_cancel h).symm.trans_le <|
        (Finset.sum_filter_of_ne (p := fun m => sCnt m ≠ 0) fun _ _ hne h0 =>
          hne (by rw [h0, zero_pow two_ne_zero])).symm.trans_le <| Finset.sum_le_sum_of_subset
          fun _ hm => by
            obtain ⟨p, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (Finset.mem_filter.mp hm).2)
            exact Finset.mem_image.mpr
              ⟨p, (Finset.mem_filter.mp hp).1, (Finset.mem_filter.mp hp).2⟩).trans <|
        sum_sq_disjoint_le_approxEnergy
          (fun _ _ _ _ hne => Finset.disjoint_left.mpr fun _ h1 h2 =>
            hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
          (fun _ _ => Finset.filter_subset _ _) fun _ _ _ h1 _ h2 =>
            abs_sub_le_of_floor_div_eq hΔpos
              ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
    have hcount_le : approxThreeSumCount Δ A B C ≤ ∑ z ∈ ZC, cCnt z * tCnt z :=
      approxThreeSumCount_eq_sum Δ A B C ▸ (Finset.sum_le_sum (g := fun c => tCnt (zC c))
        fun c _ => approxRepAdd_le_three_floor_buckets hΔpos A B c).trans_eq <|
        (Finset.sum_fiberwise_of_maps_to
          (fun c hc => Finset.mem_image_of_mem zC hc) _).symm.trans <|
          Finset.sum_congr rfl fun z _ => by
            rw [Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2],
              Finset.sum_const, smul_eq_mul]
    have hsumS_sq : ∑ z ∈ ZC, tCnt z ^ 2 ≤ 9 * approxEnergy Δ A B := by
      have hsq := Finset.sum_le_sum (s := ZC) (f := fun z => tCnt z ^ 2)
        (g := fun z => 3 * (sCnt (z + -1) ^ 2 + sCnt (z + 0) ^ 2 + sCnt (z + 1) ^ 2))
        fun z _ => by
          simp only [tCnt, ← sub_eq_add_neg, add_zero]
          zify
          linarith [sq_nonneg ((sCnt (z - 1) : ℤ) - sCnt z),
            sq_nonneg ((sCnt z : ℤ) - sCnt (z + 1)), sq_nonneg ((sCnt (z - 1) : ℤ) - sCnt (z + 1))]
      simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsq
      linarith [hsq, hshift_le (-1), hshift_le 0, hshift_le 1]
    exact (((Nat.pow_le_pow_left hcount_le 2).trans <| by
      exact_mod_cast Finset.sum_mul_sq_le_sq_mul_sq ZC (fun z => (cCnt z : ℝ))
        (fun z => (tCnt z : ℝ))).trans <|
      Nat.mul_le_mul ((Finset.sum_le_sum (g := fun z => t * cCnt z) fun z hz => by
        obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hz
        exact (sq (cCnt (zC c₀))).symm ▸ Nat.mul_le_mul_right _ ((Finset.card_le_card fun c hc =>
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hc).1, (show -c - -c₀ = c₀ - c by ring) ▸
            abs_sub_le_of_floor_div_eq hΔpos (Finset.mem_filter.mp hc).2⟩).trans
          (hC c₀ hc₀))).trans_eq
        (by rw [← Finset.mul_sum,
          ← Finset.card_eq_sum_card_fiberwise fun c hc => Finset.mem_image_of_mem zC hc]))
        hsumS_sq).trans_eq (by ring)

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
  refine Finset.card_le_card_of_injOn (fun ((a₁, a₂), (u₁, u₂)) => ((a₁, u₁), (a₂, u₂))) ?_ ?_
  · rintro ⟨⟨a₁, a₂⟩, ⟨u₁, u₂⟩⟩ hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨⟨hq.1.1.1, hU hq.1.2.1⟩, hq.1.1.2, hU hq.1.2.2⟩, Or.inr (Or.inl hq.1.2.1), hq.2⟩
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
  have hD0 : #(((P ×ˢ P) ×ˢ (P ×ˢ P)).filter fun ((a₁, a₂), (b₁, b₂)) =>
      a₁ = a ∧ |(a₁ + a₂) - (b₁ + b₂)| ≤ Δ) ≤ approxRepTriple Δ P a := by
    refine Finset.card_le_card_of_injOn (fun ((_, a₂), (b₁, b₂)) => (b₁, (b₂, a₂))) ?_ ?_
    · rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hq ⊢
      refine ⟨⟨hq.1.2.1, hq.1.2.2, hq.1.1.2⟩, ?_⟩
      rw [show b₁ + b₂ - a₂ - a = -(a₁ + a₂ - (b₁ + b₂)) by linarith [hq.2.1], abs_neg]
      exact hq.2.2
    · rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₁ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h₂ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext
        (Prod.ext ((Finset.mem_filter.mp h₁).2.1.trans (Finset.mem_filter.mp h₂).2.1.symm) h.2.2)
        (Prod.ext h.1 h.2.1)
  have hperm (σ : ((ℝ × ℝ) × (ℝ × ℝ)) → ((ℝ × ℝ) × (ℝ × ℝ))) (hinv : ∀ q, σ (σ q) = q)
      (hmem : ∀ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P), σ q ∈ (P ×ˢ P) ×ˢ (P ×ˢ P))
      (habs : ∀ q, |((σ q).1.1 + (σ q).1.2) - ((σ q).2.1 + (σ q).2.2)| =
        |(q.1.1 + q.1.2) - (q.2.1 + q.2.2)|) :
      #(Q.filter fun q => (σ q).1.1 = a) ≤ approxRepTriple Δ P a :=
    (Finset.card_le_card_of_injOn σ
      (fun q hq => by
        obtain ⟨hqQ, hqa⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqm, _, hqd⟩ := Finset.mem_filter.mp hqQ
        exact Finset.mem_filter.mpr ⟨hmem q hqm, hqa, (habs q).le.trans hqd⟩)
      (fun q₁ _ q₂ _ h => by rw [← hinv q₁, ← hinv q₂, h])).trans hD0
  have hcov : Q ⊆ (Q.filter fun q => q.1.1 = a) ∪ ((Q.filter fun q => q.1.2 = a) ∪
      ((Q.filter fun q => q.2.1 = a) ∪ (Q.filter fun q => q.2.2 = a))) := fun q hq => by
    simpa only [Finset.mem_union, Finset.mem_filter, hq, true_and] using
      (Finset.mem_filter.mp hq).2.1
  have hswap {α : Type} {S : Finset α} {p : α × α} (h : p ∈ S ×ˢ S) : (p.2, p.1) ∈ S ×ˢ S :=
    Finset.mem_product.mpr (Finset.mem_product.mp h).symm
  have h1 := hperm (fun q => q) (fun _ => rfl) (fun _ h => h) (fun _ => rfl)
  have h2 := hperm (fun q => ((q.1.2, q.1.1), q.2)) (fun _ => rfl)
    (fun _ h => Finset.mem_product.mpr ⟨hswap (Finset.mem_product.mp h).1,
      (Finset.mem_product.mp h).2⟩) (fun _ => by rw [add_comm])
  have h3 := hperm (fun q => (q.2, q.1)) (fun _ => rfl)
    (fun _ => hswap) (fun _ => abs_sub_comm _ _)
  have h4 := hperm (fun q => ((q.2.2, q.2.1), (q.1.2, q.1.1))) (fun _ => rfl)
    (fun _ h => Finset.mem_product.mpr ⟨hswap (Finset.mem_product.mp h).2,
      hswap (Finset.mem_product.mp h).1⟩) fun q => by
        rw [abs_sub_comm, add_comm q.2.2 q.2.1, add_comm q.1.2 q.1.1]
  have hcard := (Finset.card_le_card hcov).trans <|
    (Finset.card_union_le _ _).trans <| Nat.add_le_add_left
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)) _
  dsimp only at h2 h3 h4
  omega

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
  have hsub : S₁ ⊆ S₀ ∪ Sfix := fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ hq => by
    simp only [S₁, S₀, Sfix, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_sdiff, Finset.mem_erase] at hq ⊢
    obtain ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, hor, hΔ⟩ := hq
    by_cases hP : a₁ ∈ P ∧ a₂ ∈ P ∧ b₁ ∈ P ∧ b₂ ∈ P
    · refine Or.inr ⟨⟨⟨hP.1, hP.2.1⟩, ⟨hP.2.2.1, hP.2.2.2⟩⟩, ?_, hΔ⟩
      have f {x : ℝ} (hxP : x ∈ P) (h : x ∈ A ∧ ¬(x ≠ a ∧ x ∈ P)) : x = a :=
        not_ne_iff.mp fun hne => h.2 ⟨hne, hxP⟩
      exact hor.imp (f hP.1) (Or.imp (f hP.2.1) (Or.imp (f hP.2.2.1) (f hP.2.2.2)))
    · refine Or.inl ⟨⟨⟨ha₁, ha₂⟩, ⟨hb₁, hb₂⟩⟩, ?_, hΔ⟩
      simp only [not_and_or] at hP
      exact hP.imp (And.intro ha₁) (Or.imp (And.intro ha₂)
        (Or.imp (And.intro hb₁) (And.intro hb₂)))
  exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_left (card_quads_fixed_coord_le Δ P a) _)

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
    obtain rfl : P = ∅ := Finset.card_eq_zero.mp hPcard
    refine ⟨∅, Subset.rfl, fun _ h => absurd h (Finset.notMem_empty _),
      by simpa only [Finset.card_empty, Nat.sub_zero, pow_succ'] using hle, fun hne => ?_⟩
    have := Finset.card_pos.mpr hne
    simpa only [Finset.card_empty, Nat.sub_zero, pow_succ'] using hlt (by omega)
  | succ m ih =>
    intro P hPcard hPsub hle _
    by_cases hpop : ∀ a ∈ P, A.card ^ 2 ≤ 4 * K * approxRepTriple Δ P a
    · refine ⟨P, Subset.rfl, hpop,
        hle.trans ((Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans_eq (by ring)), fun hne => ?_⟩
      have hpos := Finset.card_pos.mpr hne
      have hPA := Finset.card_le_card hPsub
      exact hle.trans_lt ((Nat.mul_lt_mul_of_pos_right (show A.card - P.card < A.card by omega)
        (Nat.pow_pos hpos)).trans_eq (by ring))
    · push Not at hpop
      obtain ⟨a, haP, haSmall⟩ := hpop
      set P₁ := P.erase a
      have hP₁_card : P₁.card = m := by
        rw [Finset.card_erase_of_mem haP, hPcard]
        rfl
      have hPA := Finset.card_le_card hPsub
      have hstep_lt : K * badQuadCount Δ A (A \ P₁) < (A.card - P₁.card) * A.card ^ 2 := by
        rw [show A.card - P₁.card = (A.card - P.card) + 1 by omega, add_mul, one_mul]
        have h1 : K * badQuadCount Δ A (A \ P₁) ≤
            K * badQuadCount Δ A (A \ P) + 4 * K * approxRepTriple Δ P a :=
          (Nat.mul_le_mul_left K (badQuadCount_peel_le Δ a)).trans_eq (by ring)
        omega
      obtain ⟨P', hP'sub, hP'pop, hP'le, hP'lt⟩ :=
        ih P₁ hP₁_card ((Finset.erase_subset a P).trans hPsub) hstep_lt.le (fun _ => hstep_lt)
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
    intro _ _
    simp only [Finset.notMem_empty, or_self, false_and, not_false_eq_true]
  obtain ⟨P, hPsub, hpop, hle, hlt⟩ :=
    exists_popular_peel_aux Δ A K A.card A rfl Subset.rfl
      (by simp only [h0, mul_zero, Nat.zero_le]) (fun _ => by omega)
  have hene := approxEnergy_le_badQuadCount Δ (U := A \ P) Finset.sdiff_subset
  exact ⟨P, hPsub, hpop, (Nat.mul_le_mul_left K hene).trans hle,
    fun hne => lt_of_le_of_lt (Nat.mul_le_mul_left K hene) (hlt hne)⟩

/-! ### Non-vacuity and boundary witnesses -/

private example : IsSpaced 1 ({0, 2, 4} : Finset ℝ) := fun a ha =>
  (Finset.card_le_card (t := {a}) fun b hb => by
    obtain ⟨hbA, hdist⟩ := Finset.mem_filter.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hbA ⊢
    rcases ha with rfl | rfl | rfl <;> rcases hbA with rfl | rfl | rfl <;>
      first | rfl | norm_num at hdist).trans_eq (Finset.card_singleton a)

private example : ¬IsSpaced 1 ({0, 1} : Finset ℝ) := fun h => by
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
  · simpa only [hcard, Nat.reducePow] using hpop a ha
  · simpa only [hcard, Nat.reducePow] using hlt hne

end Cslib.Algorithms.ThreeSum.RealToInt
