/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Spread
public import CslibFrontier.Foundations.Probability.FinDist
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Partition.Finpartition

import CslibFrontier.Foundations.Combinatorics.Sunflower.LowerBound
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Method-of-Moments Spread Lemma and Derandomized Robust Sunflowers

Formalizes Section 2 of Cavalar, Fabris, Mukhopadhyay, Srinivasan, and Yehudayoff
[CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026] (`arXiv:2611.23109v1`, Section 2, pp. 9–17):
a spread lemma and derandomized robust sunflower lemma for `(t, ε)`-pseudo-independent and
`t`-wise independent distributions over general finite ground types `[Fintype α] [DecidableEq α]`,
represented purely inside `Foundations/` via `Cslib.Probability.FinDist ℝ (α → Bool)`.

Two subtleties from the informal proof are made rigorous:
1. In Lemma 2.9, a convex mixture of product distributions is factored inside each product
   component via `momentBound` before averaging over the mixture.
2. In Theorem 2.3, component-internal overlaps equal global sequential overlaps and every
   `2k`-tuple satisfies `k ≤ c₁(A) + ∑ j, tupleOverlap A j`, enabling direct summation over
   overlap vectors with explicit constants `γ = 1 / 512`, `c = 1 / 2048`, `θ₀ = 1 / 4096`.
   This yields `(1 / 2) ^ (2 * k)` unconditionally and `exp(-c * min(t/w, rq/w))` on `2 * w ≤ t`
   and `2 * w ≤ γ * (r * q)` (automatic in Corollary 2.11 for `δ ≤ 1 / 2`).

## Main definitions

* `Cslib.SetFamily.bernoulliDist`, `Cslib.SetFamily.productBernoulliDist`,
  `Cslib.SetFamily.coordMarginal`: finite Bernoulli/product distributions and coordinate marginals.
* `Cslib.SetFamily.IsPseudoIndependent`, `Cslib.SetFamily.IsKWiseIndependent`: `(t, ε)`-pseudo-
  independence (Def. 2.2) and `t`-wise independence with marginal `q`.
* `Cslib.SetFamily.dnfSatisfies`, `Cslib.SetFamily.termIndicator`,
  `Cslib.SetFamily.IsDistRobustSunflower`: DNFs, term indicators, and robust sunflowers (Def. 2.10);
  reuses `Cslib.IsSpread` (`CslibFrontier.Foundations.Combinatorics.Spread`) for `r`-spreadness
  (Def. 2.1).
* `Cslib.SetFamily.depGraph`, `Cslib.SetFamily.tupleOverlap`, `Cslib.SetFamily.momentBound`:
  dependency graph (Def. 2.5), sequential overlaps, and uniform moment bound.
* `Cslib.SetFamily.pseudoIndepEpsConst`, `Cslib.SetFamily.spreadExpConst`,
  `Cslib.SetFamily.sunflowerExpConst`: explicit constants `1 / 512`, `1 / 2048`, `1 / 4096`.

## Main results

* `Cslib.SetFamily.IsKWiseIndependent.toPseudoIndependent_zero`,
  `Cslib.SetFamily.exists_maximal_realSpread_link`.
* `Cslib.SetFamily.abs_expect_prod_centered_le_of_pseudoIndependent` (Lemma 2.6),
  `Cslib.SetFamily.sum_connected_momentBound_le` (Lemma 2.7),
  `Cslib.SetFamily.sum_consistent_abs_expect_prod_le` (Lemma 2.9).
* `Cslib.SetFamily.spread_miss_prob_le_half_pow`,
  `Cslib.SetFamily.spread_miss_prob_le_of_pseudoIndependent`,
  `Cslib.SetFamily.spread_miss_prob_le_of_kWiseIndependent` (Theorem 2.3).
* `Cslib.SetFamily.exists_distRobustSunflower_of_pseudoIndependent`,
  `Cslib.SetFamily.exists_distRobustSunflower_of_kWiseIndependent` (Corollary 2.11 / Theorem 1.1).

## References

* [B. Cavalar, T. B. Fabris, P. Mukhopadhyay, S. Srinivasan, A. Yehudayoff,
  *Derandomized Sunflowers and Radical Lower Bounds*, arXiv:2611.23109v1,
  Section 2][CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026]
-/

public section

namespace Cslib.SetFamily

open Finset Cslib.Probability
open Real hiding pi
open scoped BigOperators

/-! ### 1. Bernoulli Product Distributions, Pseudo-Independence, and `k`-Wise Independence -/

/-- Bernoulli distribution on `Bool` returning `true` with probability `p ∈ [0, 1]`. -/
@[expose] def bernoulliDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist ℝ Bool where
  pmf b := if b then p else 1 - p
  nonneg b := by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  sum_eq_one := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    ring

/-- The mass of `true` under `bernoulliDist p` is `p`. -/
@[simp, scoped grind =]
theorem bernoulliDist_pmf_true (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliDist p hp0 hp1).pmf true = p := rfl

/-- The mass of `false` under `bernoulliDist p` is `1 - p`. -/
@[simp, scoped grind =]
theorem bernoulliDist_pmf_false (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliDist p hp0 hp1).pmf false = 1 - p := rfl

/-- Product Bernoulli distribution on `ι → Bool` with coordinate probabilities `p : ι → ℝ`. -/
@[expose] def productBernoulliDist {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) : FinDist ℝ (ι → Bool) :=
  FinDist.pi fun i => bernoulliDist (p i) (hp0 i) (hp1 i)

/-- Point mass of `productBernoulliDist`. -/
@[simp]
theorem productBernoulliDist_pmf {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ)
    (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (z : ι → Bool) :
    (productBernoulliDist p hp0 hp1).pmf z = ∏ i : ι, if z i then p i else 1 - p i := by
  rw [productBernoulliDist, FinDist.pi_pmf]
  rfl

/-- Coordinate marginal of `D : FinDist ℝ (α → Bool)` on a finite subset `S : Finset α`. -/
@[expose] def coordMarginal {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (D : FinDist ℝ (α → Bool)) : FinDist ℝ (S → Bool) :=
  D.map fun x (i : S) => x i.val

/-- Expectation under `coordMarginal S D` pulls back directly to `D`. -/
@[simp, scoped grind =]
theorem coordMarginal_expect {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (D : FinDist ℝ (α → Bool)) (g : (S → Bool) → ℝ) :
    (coordMarginal S D).expect g = D.expect fun x => g fun i : S => x i.val :=
  D.expect_map (fun x (i : S) => x i.val) g

/-- Restricting a full product Bernoulli distribution to `S` gives `productBernoulliDist` on `S`. -/
theorem coordMarginal_productBernoulliDist {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1) (S : Finset α) :
    coordMarginal S (productBernoulliDist p hp0 hp1) =
      productBernoulliDist (fun i : S => p i.val) (fun i => hp0 i.val) (fun i => hp1 i.val) := by
  let e : (α → Bool) ≃ (S → Bool) × ({a : α // a ∉ S} → Bool) :=
    Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ => Bool)
  let D₁ :=
    productBernoulliDist (fun i : S => p i.val) (fun i => hp0 i.val) (fun i => hp1 i.val)
  let D₂ := productBernoulliDist (fun j : {a : α // a ∉ S} => p j.val)
    (fun j => hp0 j.val) (fun j => hp1 j.val)
  ext z
  rw [coordMarginal, FinDist.map_pmf, sum_filter,
    ← Fintype.sum_equiv e.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
  have hterm : ∀ z' y, (if (fun i : S => e.symm (z', y) i.val) = z then
      (productBernoulliDist p hp0 hp1).pmf (e.symm (z', y)) else 0) =
      if z' = z then D₁.pmf z' * D₂.pmf y else 0 := fun z' y => by
    have h1 : (fun i : S => e.symm (z', y) i.val) = z' := funext fun i => by
      simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, i.property, ↓reduceDIte]
    have h2 : (fun j : {a : α // a ∉ S} => e.symm (z', y) j.val) = y := funext fun j => by
      simp only [e, Equiv.piEquivPiSubtypeProd_symm_apply, j.property, ↓reduceDIte]
    rw [h1]
    refine if_congr Iff.rfl ?_ rfl
    simp only [productBernoulliDist_pmf, D₁, D₂]
    rw [← Fintype.prod_subtype_mul_prod_subtype (· ∈ S)]
    exact congrArg₂ (· * ·)
      (prod_congr (by
          ext x
          simp only [mem_univ])
        fun i _ => by rw [congrFun h1 i])
      (prod_congr rfl fun j _ => by rw [congrFun h2 j])
  simp_rw [hterm]
  simp_rw [show ∀ z', (∑ y, if z' = z then D₁.pmf z' * D₂.pmf y else 0) =
      if z' = z then D₁.pmf z' else 0 from fun z' => by
    split_ifs <;> simp only [sum_const_zero, ← mul_sum, D₂.sum_eq_one, mul_one]]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, D₁]

/-- Restricted term indicator on `S → Bool`: `1` iff every coordinate in `A ∩ S` is `true`. -/
@[expose] def restrictTermIndicator {α : Type*} [DecidableEq α] (S A : Finset α) (z : S → Bool) :
    ℝ := if ∀ i : S, i.val ∈ A → z i = true then 1 else 0

/-- Under a product Bernoulli distribution on `S`, the expectation of `restrictTermIndicator S A`
is `∏ i ∈ univ.filter (·.val ∈ A), p i`. -/
theorem productBernoulliDist_expect_conj {α : Type*} [DecidableEq α] (S : Finset α)
    (p : S → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1) (A : Finset α) :
    (productBernoulliDist p hp0 hp1).expect (restrictTermIndicator S A) =
      ∏ i ∈ (univ : Finset S).filter (fun i => i.val ∈ A), p i := by
  let g : S → Bool → ℝ := fun i b => if i.val ∈ A then (if b then (1 : ℝ) else 0) else 1
  have hind : restrictTermIndicator S A = fun z => ∏ i : S, g i (z i) := funext fun z => by
    unfold restrictTermIndicator
    by_cases h : ∀ i : S, i.val ∈ A → z i = true
    · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
      exact (prod_eq_one fun i _ => by
        by_cases hi : i.val ∈ A <;> simp only [g, hi, ↓reduceIte]
        simp only [h i hi, ↓reduceIte]).symm
    · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
      push Not at h
      obtain ⟨i, hiA, hiz⟩ := h
      exact (prod_eq_zero (mem_univ i) (by
        simp only [g, hiA, Bool.eq_false_iff.mpr hiz, ↓reduceIte, Bool.false_eq_true])).symm
  rw [hind, productBernoulliDist, FinDist.expect_pi_prod,
    prod_congr rfl fun i _ => show (bernoulliDist (p i) (hp0 i) (hp1 i)).expect (g i) =
      if i.val ∈ A then p i else 1 by
      by_cases hi : i.val ∈ A
      · simp only [g, hi, ↓reduceIte, FinDist.expect, Fintype.sum_bool, bernoulliDist_pmf_true,
          bernoulliDist_pmf_false, Bool.false_eq_true, mul_one, mul_zero, add_zero]
      · simp only [hi, ↓reduceIte, show g i = fun _ => (1 : ℝ) from
          funext fun _ => by simp only [g, hi, ↓reduceIte], FinDist.expect_const],
    prod_ite, prod_const_one, mul_one]

/-- **`(t, ε)`-pseudo-independence with marginal probability `q`**
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Definition 2.2): every marginal on at most
`t` coordinates is a convex combination of product Bernoulli distributions in `[q(1-ε), q(1+ε)]`. -/
@[expose] def IsPseudoIndependent {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinDist ℝ (α → Bool)) (t : ℕ) (ε q : ℝ) : Prop :=
  ∀ S : Finset α, S.card ≤ t →
    ∃ (m : ℕ) (μ : FinDist ℝ (Fin m)) (p : Fin m → S → ℝ)
      (hp0 : ∀ k i, 0 ≤ p k i) (hp1 : ∀ k i, p k i ≤ 1),
      (∀ k i, q * (1 - ε) ≤ p k i ∧ p k i ≤ q * (1 + ε)) ∧
      coordMarginal S D = μ.bind (fun k => productBernoulliDist (p k) (hp0 k) (hp1 k))

/-- Convex mixtures preserve `(t, ε)`-pseudo-independence. -/
theorem IsPseudoIndependent.mix {α : Type*} [Fintype α] [DecidableEq α]
    {D₁ D₂ : FinDist ℝ (α → Bool)} {t : ℕ} {ε q lam : ℝ}
    (h₁ : IsPseudoIndependent D₁ t ε q) (h₂ : IsPseudoIndependent D₂ t ε q)
    (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    IsPseudoIndependent (D₁.mix D₂ lam h0 h1) t ε q := fun S hS => by
  obtain ⟨m₁, μ₁, p₁, hp₁0, hp₁1, hb₁, heq₁⟩ := h₁ S hS
  obtain ⟨m₂, μ₂, p₂, hp₂0, hp₂1, hb₂, heq₂⟩ := h₂ S hS
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let w : Fin m₁ ⊕ Fin m₂ → ℝ :=
    Sum.elim (fun k => lam * μ₁.pmf k) (fun k => (1 - lam) * μ₂.pmf k)
  let p : Fin m₁ ⊕ Fin m₂ → S → ℝ := Sum.elim p₁ p₂
  have hp0 : ∀ x i, 0 ≤ p x i := Sum.rec hp₁0 hp₂0
  have hp1 : ∀ x i, p x i ≤ 1 := Sum.rec hp₁1 hp₂1
  have hb : ∀ x i, q * (1 - ε) ≤ p x i ∧ p x i ≤ q * (1 + ε) := Sum.rec hb₁ hb₂
  let μ : FinDist ℝ (Fin (m₁ + m₂)) :=
    { pmf := fun k => w (e.symm k)
      nonneg := fun k => Sum.rec (fun i => mul_nonneg h0 (μ₁.nonneg i))
        (fun j => mul_nonneg (sub_nonneg.mpr h1) (μ₂.nonneg j)) (e.symm k)
      sum_eq_one := by
        rw [← Fintype.sum_equiv e w _ (fun x => by simp only [Equiv.symm_apply_apply]),
          Fintype.sum_sum_type]
        simp only [w, Sum.elim_inl, Sum.elim_inr, ← mul_sum, μ₁.sum_eq_one, μ₂.sum_eq_one]
        ring }
  refine ⟨m₁ + m₂, μ, fun k => p (e.symm k), fun k => hp0 (e.symm k),
    fun k => hp1 (e.symm k), fun k => hb (e.symm k), ?_⟩
  ext z
  have hm : (coordMarginal S (D₁.mix D₂ lam h0 h1)).pmf z =
      lam * (coordMarginal S D₁).pmf z + (1 - lam) * (coordMarginal S D₂).pmf z := by
    simp only [coordMarginal, FinDist.map_pmf, FinDist.mix_pmf, sum_add_distrib, ← mul_sum]
  rw [hm, heq₁, heq₂]
  simp only [FinDist.bind_pmf]
  rw [← Fintype.sum_equiv e (fun x => w x * (productBernoulliDist (p x) (hp0 x) (hp1 x)).pmf z) _
    (fun x => by simp only [μ, Equiv.symm_apply_apply, productBernoulliDist_pmf]),
    Fintype.sum_sum_type]
  simp only [w, p, Sum.elim_inl, Sum.elim_inr, mul_sum]
  congr 1 <;> exact sum_congr rfl fun _ _ => by
    simp only [productBernoulliDist_pmf]
    ring

/-- **`t`-wise independence with marginal probability `q`**: `q ∈ [0, 1]` and every marginal on at
most `t` coordinates is i.i.d. `Bernoulli(q)`. -/
@[expose] def IsKWiseIndependent {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinDist ℝ (α → Bool)) (t : ℕ) (q : ℝ) : Prop :=
  ∃ (hq0 : 0 ≤ q) (hq1 : q ≤ 1),
    ∀ S : Finset α, S.card ≤ t →
      coordMarginal S D = productBernoulliDist (fun _ : S => q) (fun _ => hq0) (fun _ => hq1)

/-- Pointwise probability characterization of `t`-wise independence. -/
theorem isKWiseIndependent_iff_prob {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinDist ℝ (α → Bool)) (t : ℕ) (q : ℝ) :
    IsKWiseIndependent D t q ↔
      0 ≤ q ∧ q ≤ 1 ∧ ∀ S : Finset α, S.card ≤ t → ∀ z : S → Bool,
        D.prob (fun x => ∀ i : S, x i.val = z i) = ∏ i : S, if z i then q else 1 - q := by
  have hpeq : ∀ (S : Finset α) (z : S → Bool),
      D.prob (fun x => ∀ i : S, x i.val = z i) = (coordMarginal S D).pmf z := fun S z => by
    classical
    simp only [FinDist.prob, coordMarginal, FinDist.map_pmf, sum_filter]
    exact sum_congr rfl fun x _ => by
      simp only [show (∀ i : S, x i.val = z i) ↔ (fun i : S => x i.val) = z from funext_iff.symm]
  exact ⟨fun ⟨hq0, hq1, h⟩ =>
      ⟨hq0, hq1, fun S hS z => by rw [hpeq S z, h S hS, productBernoulliDist_pmf]⟩,
    fun ⟨hq0, hq1, h⟩ =>
      ⟨hq0, hq1, fun S hS => by
        ext z
        rw [← hpeq S z, h S hS z, productBernoulliDist_pmf]⟩⟩

private theorem bind_point_zero {β : Type*} [Fintype β] (f : Fin 1 → FinDist ℝ β) :
    (FinDist.point (0 : Fin 1)).bind f = f 0 := by
  ext z
  simp only [FinDist.bind_pmf, univ_unique, Fin.default_eq_zero,
    sum_singleton, FinDist.point_pmf, ↓reduceIte, one_mul]

/-- Every `t`-wise independent distribution with marginal `q` is `(t, 0)`-pseudo-independent. -/
theorem IsKWiseIndependent.toPseudoIndependent_zero {α : Type*} [Fintype α] [DecidableEq α]
    {D : FinDist ℝ (α → Bool)} {t : ℕ} {q : ℝ} (h : IsKWiseIndependent D t q) :
    IsPseudoIndependent D t 0 q := by
  obtain ⟨hq0, hq1, hmarg⟩ := h
  exact fun S hS => ⟨1, FinDist.point 0, fun _ _ => q, fun _ _ => hq0, fun _ _ => hq1,
    fun _ _ => by
      ring_nf
      exact ⟨le_rfl, le_rfl⟩,
    by rw [bind_point_zero, hmarg S hS]⟩

/-- The full i.i.d. `Bernoulli(q)` product distribution is `t`-wise independent for every `t`. -/
theorem isKWiseIndependent_productBernoulli {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (t : ℕ) :
    IsKWiseIndependent (productBernoulliDist (fun _ : α => q) (fun _ => hq0) (fun _ => hq1)) t q :=
  ⟨hq0, hq1, fun S _ => coordMarginal_productBernoulliDist _ _ _ S⟩

/-- Every full product Bernoulli distribution with coordinates in `[q(1-ε), q(1+ε)]` is
`(t, ε)`-pseudo-independent for every `t`. -/
theorem isPseudoIndependent_productBernoulli {α : Type*} [Fintype α] [DecidableEq α]
    (p : α → ℝ) (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∀ a, p a ≤ 1)
    {ε q : ℝ} (hb : ∀ a, q * (1 - ε) ≤ p a ∧ p a ≤ q * (1 + ε)) (t : ℕ) :
    IsPseudoIndependent (productBernoulliDist p hp0 hp1) t ε q := fun S _ =>
  ⟨1, FinDist.point 0, fun _ i => p i.val, fun _ i => hp0 i.val, fun _ i => hp1 i.val,
    fun _ i => hb i.val, by rw [bind_point_zero, coordMarginal_productBernoulliDist]⟩

/-! ### 2. Monotone DNFs, Spread Families, and Distribution-Relative Robust Sunflowers -/

/-- Monotone DNF acceptance: some term `S ∈ F` has all coordinates set to `true`. -/
@[expose] def dnfSatisfies {α : Type*} (F : Finset (Finset α)) (x : α → Bool) : Prop :=
  ∃ S ∈ F, ∀ a ∈ S, x a = true

/-- The empty DNF satisfies no assignment. -/
@[simp]
theorem not_dnfSatisfies_empty {α : Type*} (x : α → Bool) :
    ¬ dnfSatisfies (∅ : Finset (Finset α)) x := fun ⟨S, hS, _⟩ => notMem_empty S hS

/-- A singleton DNF `{S}` accepts `x` iff all coordinates of `S` are `true`. -/
@[simp, scoped grind =]
theorem dnfSatisfies_singleton {α : Type*} (S : Finset α) (x : α → Bool) :
    dnfSatisfies ({S} : Finset (Finset α)) x ↔ ∀ a ∈ S, x a = true := by
  simp only [dnfSatisfies, mem_singleton, exists_eq_left]

/-- Inserting a term into a DNF takes the disjunction. -/
@[simp, scoped grind =]
theorem dnfSatisfies_insert {α : Type*} [DecidableEq α] (S : Finset α) (F : Finset (Finset α))
    (x : α → Bool) : dnfSatisfies (insert S F) x ↔ (∀ a ∈ S, x a = true) ∨ dnfSatisfies F x := by
  simp only [dnfSatisfies, mem_insert, exists_eq_or_imp]

/-- Real-valued `{0, 1}` indicator of the monotone term `S` on `x : α → Bool`. -/
@[expose] def termIndicator {α : Type*} (S : Finset α) (x : α → Bool) : ℝ :=
  if ∀ a ∈ S, x a = true then 1 else 0

/-- The empty term indicator is identically `1`. -/
@[simp, scoped grind =]
theorem termIndicator_empty {α : Type*} (x : α → Bool) : termIndicator (∅ : Finset α) x = 1 := by
  simp only [termIndicator, notMem_empty, IsEmpty.forall_iff, implies_true, ↓reduceIte]

/-- `termIndicator S x = 1` whenever every coordinate in `S` is `true`. -/
@[scoped grind =]
theorem termIndicator_eq_one_of_forall {α : Type*} {S : Finset α} {x : α → Bool}
    (h : ∀ a ∈ S, x a = true) : termIndicator S x = 1 :=
  ite_eq_left_iff.mpr fun h' => absurd h h'

/-- `termIndicator S x = 0` whenever some coordinate in `S` is not `true`. -/
@[scoped grind =]
theorem termIndicator_eq_zero_of_not_forall {α : Type*} {S : Finset α} {x : α → Bool}
    (h : ¬ ∀ a ∈ S, x a = true) : termIndicator S x = 0 :=
  ite_eq_right_iff.mpr fun h' => absurd h' h

/-- `termIndicator` is always nonnegative. -/
theorem termIndicator_nonneg {α : Type*} (S : Finset α) (x : α → Bool) : 0 ≤ termIndicator S x := by
  unfold termIndicator
  split_ifs <;> norm_num

scoped grind_pattern termIndicator_nonneg => termIndicator S x

/-- `termIndicator` is always at most `1`. -/
theorem termIndicator_le_one {α : Type*} (S : Finset α) (x : α → Bool) : termIndicator S x ≤ 1 := by
  unfold termIndicator
  split_ifs <;> norm_num

scoped grind_pattern termIndicator_le_one => termIndicator S x

private theorem restrictTermIndicator_comp {α : Type*} [DecidableEq α] {S A : Finset α}
    (hAS : A ⊆ S) (x : α → Bool) :
    restrictTermIndicator S A (fun i : S => x i.val) = termIndicator A x := by
  unfold restrictTermIndicator termIndicator
  simp only [show (∀ i : S, i.val ∈ A → x i.val = true) ↔ ∀ a ∈ A, x a = true from
    ⟨fun h a ha => h ⟨a, hAS ha⟩ ha, fun h i hi => h i.val hi⟩]

private theorem restrictTermIndicator_biUnion {α ι : Type*} [DecidableEq α]
    (S : Finset α) (T : Finset ι) (A : ι → Finset α) (z : S → Bool) :
    ∏ j ∈ T, restrictTermIndicator S (A j) z = restrictTermIndicator S (T.biUnion A) z := by
  unfold restrictTermIndicator
  by_cases h : ∀ i : S, i.val ∈ T.biUnion A → z i = true
  · rw [ite_eq_left_iff.mpr fun hn => absurd h hn]
    exact prod_eq_one fun j hj => ite_eq_left_iff.mpr fun hn =>
      (hn fun i hi => h i (mem_biUnion.mpr ⟨j, hj, hi⟩)).elim
  · rw [ite_eq_right_iff.mpr fun hp => absurd hp h]
    push Not at h
    obtain ⟨i, hiU, hiz⟩ := h
    obtain ⟨j, hjT, hij⟩ := mem_biUnion.mp hiU
    exact prod_eq_zero hjT (ite_eq_right_iff.mpr fun hall => (hiz (hall i hij)).elim)

private theorem prod_sub_restrictTermIndicator_eq {α ι : Type*} [DecidableEq α]
    (S : Finset α) (I : Finset ι) (A : ι → Finset α) (c : ℝ) (z : S → Bool) :
    ∏ j ∈ I, (restrictTermIndicator S (A j) z - c) =
      ∑ T ∈ I.powerset, (-c) ^ (I.card - T.card) * restrictTermIndicator S (T.biUnion A) z := by
  classical
  simp_rw [sub_eq_add_neg]
  rw [prod_add]
  exact sum_congr rfl fun T hT => by
    rw [prod_const, card_sdiff_of_subset (mem_powerset.mp hT), mul_comm,
      restrictTermIndicator_biUnion]

private theorem productBernoulliDist_expect_prod_sub_disjoint {α ι κ : Type*} [DecidableEq α]
    (S : Finset α) (p : S → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (I : Finset ι) (B : ι → Finset κ) (A : κ → Finset α) (c : ℝ)
    (hdisj : (I : Set ι).PairwiseDisjoint fun k => (B k).biUnion A) :
    (productBernoulliDist p hp0 hp1).expect
        (fun z => ∏ k ∈ I, ∏ j ∈ B k, (restrictTermIndicator S (A j) z - c)) =
      ∏ k ∈ I, (productBernoulliDist p hp0 hp1).expect
        (fun z => ∏ j ∈ B k, (restrictTermIndicator S (A j) z - c)) := by
  classical
  simp_rw [prod_sub_restrictTermIndicator_eq, FinDist.expect_sum, FinDist.expect_const_mul,
    prod_sum]
  rw [FinDist.expect_sum]
  refine sum_congr rfl fun f hf => ?_
  simp_rw [prod_mul_distrib]
  rw [FinDist.expect_const_mul]
  congr 1
  simp_rw [restrictTermIndicator_biUnion, productBernoulliDist_expect_conj]
  rw [show (univ : Finset S).filter (fun i => i.val ∈ I.attach.biUnion
        fun k => (f k.val k.property).biUnion A) =
      I.attach.biUnion fun k => (univ : Finset S).filter
        (fun i => i.val ∈ (f k.val k.property).biUnion A) by
      ext i
      simp only [mem_filter, mem_univ, true_and, mem_biUnion],
    prod_biUnion]
  intro k₁ _ k₂ _ hne
  exact disjoint_left.mpr fun i h₁ h₂ => disjoint_left.mp
    ((hdisj k₁.property k₂.property fun h => hne (Subtype.ext h)).mono
      (biUnion_subset_biUnion_of_subset_left A (mem_powerset.mp (mem_pi.mp hf k₁.val k₁.property)))
      (biUnion_subset_biUnion_of_subset_left A (mem_powerset.mp (mem_pi.mp hf k₂.val k₂.property))))
    (mem_filter.mp h₁).right (mem_filter.mp h₂).right

/-- A `(D, δ)`-robust sunflower with exact common core `K`
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Definition 2.10). -/
@[expose] def IsDistRobustSunflower {α : Type*} [Fintype α] [DecidableEq α]
    (D : FinDist ℝ (α → Bool)) (δ : ℝ) (S : Finset (Finset α)) (K : Finset α) : Prop :=
  S.Nonempty ∧ (∀ a, a ∈ K ↔ ∀ A ∈ S, a ∈ A) ∧ K ∉ S ∧
    1 - δ < D.prob (dnfSatisfies (S.image (· \ K)))

/-- **Maximal `r`-spread link extraction** over `ℝ`: every `w`-uniform family `F` (`1 ≤ w`) of
size at least `r ^ w` (`1 < r`) has a link `S = F.filter (K ⊆ ·)` with exact core `K`
(`K.card < w`, `K ∉ S`) whose petals `S.image (· \ K)` are `(w - K.card)`-uniform and `r`-spread. -/
theorem exists_maximal_realSpread_link {α : Type*} [DecidableEq α] {w : ℕ}
    {F : Finset (Finset α)} (hw : 1 ≤ w) (hunif : ∀ A ∈ F, A.card = w)
    {r : ℝ} (hr : 1 < r) (hlarge : r ^ w ≤ (F.card : ℝ)) :
    ∃ K : Finset α, let S := F.filter (K ⊆ ·)
      K.card < w ∧ S.Nonempty ∧ (∀ a, a ∈ K ↔ ∀ A ∈ S, a ∈ A) ∧ K ∉ S ∧
        (∀ B ∈ S.image (· \ K), B.card = w - K.card) ∧ Cslib.IsSpread r (S.image (· \ K)) := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let Φ : Finset α → ℝ := fun K => r ^ K.card * ((F.filter (K ⊆ ·)).card : ℝ)
  let U : Finset α := F.biUnion id
  have h0dom : (∅ : Finset α) ∈ U.powerset.filter fun K : Finset α => K.card < w :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by
      rw [card_empty]
      omega⟩
  obtain ⟨K, hKdom, hKmax⟩ := exists_max_image _ Φ ⟨∅, h0dom⟩
  have hKlt : K.card < w := (mem_filter.mp hKdom).right
  have hΦ_ge : r ^ w ≤ Φ K := hlarge.trans <| (show Φ ∅ = (F.card : ℝ) by
    simp only [Φ, card_empty, pow_zero, one_mul,
      show F.filter (∅ ⊆ ·) = F by exact filter_true_of_mem fun _ _ => empty_subset _]) ▸
    hKmax ∅ h0dom
  have hΦ_pos : 0 < Φ K := (pow_pos hr0 w).trans_le hΦ_ge
  set S : Finset (Finset α) := F.filter (K ⊆ ·)
  have hSne : S.Nonempty := by
    by_contra h
    linarith [show Φ K = 0 by
      simp only [Φ, S, card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h), Nat.cast_zero, mul_zero]]
  have hΦ_le_all : ∀ L : Finset α, Φ L ≤ Φ K := fun L => by
    rcases (F.filter (L ⊆ ·)).eq_empty_or_nonempty with hemp | ⟨A₀, hA₀⟩
    · simp only [Φ, hemp, card_empty, Nat.cast_zero, mul_zero]
      exact hΦ_pos.le
    · obtain ⟨hA₀F, hLA₀⟩ := mem_filter.mp hA₀
      rcases lt_or_eq_of_le ((card_le_card hLA₀).trans_eq (hunif A₀ hA₀F)) with hLlt | hLeq
      · exact hKmax L <|
          mem_filter.mpr ⟨mem_powerset.mpr (hLA₀.trans (subset_biUnion_of_mem id hA₀F)), hLlt⟩
      · have hle1 : ((F.filter (L ⊆ ·)).card : ℝ) ≤ 1 := by
          exact_mod_cast card_le_one.mpr fun A hA B hB =>
            (eq_of_subset_of_card_le (mem_filter.mp hA).right
              (by rw [hunif A (mem_filter.mp hA).left, hLeq])).symm.trans
            (eq_of_subset_of_card_le (mem_filter.mp hB).right
              (by rw [hunif B (mem_filter.mp hB).left, hLeq]))
        refine le_trans ?_ hΦ_ge
        simp only [Φ, hLeq]
        nlinarith [pow_pos hr0 w]
  have hKiff : ∀ a, a ∈ K ↔ ∀ A ∈ S, a ∈ A := fun a =>
    ⟨fun ha A hA => (mem_filter.mp hA).right ha, fun hall => by
      by_contra haK
      have hflt : F.filter (insert a K ⊆ ·) = S := filter_congr fun A hAF =>
        ⟨fun h => (subset_insert a K).trans h,
          fun h => insert_subset (hall A (mem_filter.mpr ⟨hAF, h⟩)) h⟩
      have hΦ_ins : Φ (insert a K) = r * Φ K := by
        simp only [Φ, hflt, S, card_insert_of_notMem haK, pow_succ']
        ring
      nlinarith [hΦ_le_all (insert a K)]⟩
  have hinj : Set.InjOn (· \ K) S := fun A hA B hB heq => by
    dsimp only at heq
    rw [← sdiff_union_of_subset (mem_filter.mp hA).right,
      ← sdiff_union_of_subset (mem_filter.mp hB).right, heq]
  refine ⟨K, hKlt, hSne, hKiff,
    fun hK => by
      have := hunif K (mem_filter.mp hK).left
      omega,
    fun B hB => by
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
      rw [card_sdiff_of_subset (mem_filter.mp hA).right, hunif A (mem_filter.mp hA).left],
    fun T => ?_⟩
  rw [card_image_of_injOn hinj]
  by_cases hdisj : Disjoint T K
  · have hle : ((S.image (· \ K)).filter (T ⊆ ·)).card ≤ (F.filter (K ∪ T ⊆ ·)).card :=
      card_le_card_of_injOn (· ∪ K)
        (fun B hB => by
          obtain ⟨hBimg, hTB⟩ := mem_filter.mp hB
          obtain ⟨A, hAS, rfl⟩ := mem_image.mp hBimg
          dsimp only
          rw [sdiff_union_of_subset (mem_filter.mp hAS).right]
          exact mem_filter.mpr ⟨(mem_filter.mp hAS).left,
            union_subset (mem_filter.mp hAS).right (hTB.trans sdiff_subset)⟩)
        fun B₁ hB₁ B₂ hB₂ heq => by
          obtain ⟨A₁, hA₁, rfl⟩ := mem_image.mp (mem_filter.mp hB₁).left
          obtain ⟨A₂, hA₂, rfl⟩ := mem_image.mp (mem_filter.mp hB₂).left
          dsimp only at heq
          rw [sdiff_union_of_subset (mem_filter.mp hA₁).right,
            sdiff_union_of_subset (mem_filter.mp hA₂).right] at heq
          exact congrArg (· \ K) heq
    refine le_of_mul_le_mul_left (le_trans ?_ (hΦ_le_all (K ∪ T))) (pow_pos hr0 K.card)
    simp only [Φ, card_union_of_disjoint hdisj.symm, pow_add]
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hle) (by positivity)
  · rw [filter_eq_empty_iff.mpr fun B hB hTB => by
      obtain ⟨A, -, rfl⟩ := mem_image.mp hB
      exact hdisj (disjoint_sdiff_self_left.mono_left hTB),
      card_empty, Nat.cast_zero, mul_zero]
    exact Nat.cast_nonneg _

section Moments

/-! ### 3. Dependency Graphs, Sequential Overlaps, and Method-of-Moments Lemmas -/

variable {α : Type*} [DecidableEq α]

/-- Dependency graph `G(A)` of `A : Fin s → Finset α`
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Definition 2.5). -/
@[expose] def depGraph {s : ℕ} (A : Fin s → Finset α) : SimpleGraph (Fin s) where
  Adj u v := u ≠ v ∧ (A u ∩ A v).Nonempty
  symm := ⟨fun _ _ h => ⟨h.left.symm, by
    rw [inter_comm]
    exact h.right⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Adjacency characterization of `depGraph`. -/
@[simp, scoped grind =]
theorem depGraph_adj {s : ℕ} (A : Fin s → Finset α) (u v : Fin s) :
    (depGraph A).Adj u v ↔ u ≠ v ∧ (A u ∩ A v).Nonempty := Iff.rfl

/-- Sequential overlap count `|A j ∩ ⋃_{i < j} A i|` for a tuple `A : Fin s → Finset α`. -/
@[expose] def tupleOverlap {s : ℕ} (A : Fin s → Finset α) (j : Fin s) : ℕ :=
  (A j ∩ (univ.filter (· < j)).biUnion A).card

/-- The first term in a tuple has zero overlap with preceding terms. -/
@[simp, scoped grind =]
theorem tupleOverlap_zero {s : ℕ} (A : Fin (s + 1) → Finset α) : tupleOverlap A 0 = 0 := by
  rw [tupleOverlap, filter_eq_empty_iff.mpr fun i _ => Fin.not_lt_zero i,
    biUnion_empty, inter_empty, card_empty]

/-- Each overlap count is bounded by the size of the corresponding term. -/
theorem tupleOverlap_le_card {s : ℕ} (A : Fin s → Finset α) (j : Fin s) :
    tupleOverlap A j ≤ (A j).card := card_le_card inter_subset_left

scoped grind_pattern tupleOverlap_le_card => tupleOverlap A j

private theorem tupleOverlap_castSucc {s : ℕ} (A : Fin (s + 1) → Finset α) (j : Fin s) :
    tupleOverlap (fun i : Fin s => A i.castSucc) j = tupleOverlap A j.castSucc := by
  unfold tupleOverlap
  congr 2
  ext x
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hij, hx⟩ => ⟨i.castSucc, Fin.castSucc_lt_castSucc_iff.mpr hij, hx⟩,
    fun ⟨i, hij, hx⟩ =>
      ⟨⟨i.val, lt_trans hij j.isLt⟩, hij, by simpa only [Fin.castSucc_mk] using hx⟩⟩

private theorem tupleOverlap_last {s : ℕ} (A : Fin (s + 1) → Finset α) :
    tupleOverlap A (Fin.last s) =
      (A (Fin.last s) ∩ (univ : Finset (Fin s)).biUnion (fun i => A i.castSucc)).card := by
  unfold tupleOverlap
  congr 2
  ext x
  simp only [mem_biUnion, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, hx⟩ => ⟨⟨i.val, hi⟩, by simpa only [Fin.castSucc_mk] using hx⟩,
    fun ⟨i, hx⟩ => ⟨i.castSucc, Fin.castSucc_lt_last i, hx⟩⟩

/-- Uniform deterministic moment upper bound (Lemma 2.6 of
[CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026]). -/
@[expose] noncomputable def momentBound (w : ℕ) (q ε : ℝ) {s : ℕ} (A : Fin s → Finset α) : ℝ :=
  if s = 1 then q ^ w * (2 * ε * w)
  else (q ^ w) ^ s * 4 ^ s * (q⁻¹) ^ (∑ j : Fin s, tupleOverlap A j)

/-- Singleton case of `momentBound`. -/
@[scoped grind =]
theorem momentBound_one (w : ℕ) (q ε : ℝ) (A : Fin 1 → Finset α) :
    momentBound w q ε A = q ^ w * (2 * ε * w) := by simp only [momentBound, ↓reduceIte]

/-- Non-singleton case of `momentBound`. -/
@[scoped grind =]
theorem momentBound_of_ne_one (w : ℕ) (q ε : ℝ) {s : ℕ} (hs : s ≠ 1) (A : Fin s → Finset α) :
    momentBound w q ε A = (q ^ w) ^ s * 4 ^ s * (q⁻¹) ^ (∑ j : Fin s, tupleOverlap A j) := by
  simp only [momentBound, hs, ↓reduceIte]

/-- `momentBound` is nonnegative when `0 ≤ q` and `0 ≤ ε`. -/
theorem momentBound_nonneg (w : ℕ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) {s : ℕ}
    (A : Fin s → Finset α) : 0 ≤ momentBound w q ε A := by
  unfold momentBound
  split_ifs <;> positivity

scoped grind_pattern momentBound_nonneg => momentBound w q ε A

/-! #### Elementary Helpers -/

private theorem abs_expect_le_expect_abs {β : Type*} [Fintype β] (D : FinDist ℝ β) (f : β → ℝ) :
    |D.expect f| ≤ D.expect fun x => |f x| :=
  (abs_sum_le_sum_abs _ _).trans_eq
    (sum_congr rfl fun k _ => by rw [abs_mul, abs_of_nonneg (D.nonneg k)])

private theorem sum_half_pow_fin_prod_le (s w : ℕ) :
    ∑ u : Fin s → Fin (w + 1), ∏ j : Fin s, (1 / 2 : ℝ) ^ (u j).val ≤ (2 : ℝ) ^ s :=
  ((Fintype.prod_sum fun (_ : Fin s) (k : Fin (w + 1)) => (1 / 2 : ℝ) ^ k.val).symm.le.trans
    (prod_le_prod₀ (g := fun _ => (2 : ℝ)) (fun _ _ => by positivity) fun _ _ => by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (w + 1) := by positivity
      linarith [show ((1 / 2 : ℝ) ^ (w + 1) - 1) / (1 / 2 - 1) =
        2 - 2 * (1 / 2 : ℝ) ^ (w + 1) by ring])).trans_eq
    (by rw [prod_const, card_univ, Fintype.card_fin])

private theorem sum_card_le_card_biUnion_add_sum_tupleOverlap {s : ℕ} (A : Fin s → Finset α)
    (T : Finset (Fin s)) :
    ∑ j ∈ T, (A j).card ≤ (T.biUnion A).card + ∑ j ∈ T, tupleOverlap A j := by
  induction T using induction_on_max with
  | empty => simp only [sum_empty, biUnion_empty, card_empty, add_zero, le_refl]
  | insert m T' hmax ih =>
    have hm : m ∉ T' := fun h => lt_irrefl m (hmax m h)
    rw [sum_insert hm, biUnion_insert, sum_insert hm]
    have hinter : (A m ∩ T'.biUnion A).card ≤ tupleOverlap A m := card_le_card <|
      inter_subset_inter_left fun x hx => by
        obtain ⟨k, hk, hxk⟩ := mem_biUnion.mp hx
        exact mem_biUnion.mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hmax k hk⟩, hxk⟩
    have hunion := card_union_add_card_inter (A m) (T'.biUnion A)
    linarith

private theorem card_filter_mem_eq_of_subset {S A : Finset α} (hAS : A ⊆ S) :
    ((univ : Finset S).filter (fun i => i.val ∈ A)).card = A.card :=
  card_bij (fun i _ => i.val) (fun _ hi => (mem_filter.mp hi).right)
    (fun _ _ _ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, hAS ha⟩, mem_filter.mpr ⟨mem_univ _, ha⟩, rfl⟩)

private theorem abs_expect_prod_centered_le_of_product_bound [Fintype α]
    {D : FinDist ℝ (α → Bool)} {t w s : ℕ} {q ε B : ℝ} (hD : IsPseudoIndependent D t ε q)
    (hsw : s * w ≤ t) (A : Fin s → Finset α) (hunif : ∀ j, (A j).card = w)
    (hprod : ∀ (S : Finset α), (∀ j, A j ⊆ S) → ∀ (p : S → ℝ) (hp0 : ∀ i, 0 ≤ p i)
      (hp1 : ∀ i, p i ≤ 1), (∀ i, q * (1 - ε) ≤ p i ∧ p i ≤ q * (1 + ε)) →
        |(productBernoulliDist p hp0 hp1).expect
          (fun z => ∏ j : Fin s, (restrictTermIndicator S (A j) z - q ^ w))| ≤ B) :
    |D.expect (fun x => ∏ j : Fin s, (termIndicator (A j) x - q ^ w))| ≤ B := by
  set S : Finset α := univ.biUnion A
  have hScard : S.card ≤ t := (card_biUnion_le_card_mul _ A w fun j _ => (hunif j).le).trans
    (by
      rw [card_univ, Fintype.card_fin]
      exact hsw)
  have hAS : ∀ j : Fin s, A j ⊆ S := fun j => subset_biUnion_of_mem A (mem_univ j)
  obtain ⟨m, μ, p, hp0, hp1, hbounds, hmarg⟩ := hD S hScard
  rw [show D.expect (fun x => ∏ j : Fin s, (termIndicator (A j) x - q ^ w)) =
      (coordMarginal S D).expect
        (fun z => ∏ j : Fin s, (restrictTermIndicator S (A j) z - q ^ w)) from by
        rw [coordMarginal_expect]
        exact D.expect_congr fun x => prod_congr rfl fun j _ => by
          rw [restrictTermIndicator_comp (hAS j)],
    hmarg, FinDist.expect_bind]
  exact (abs_expect_le_expect_abs μ _).trans
    ((μ.expect_mono fun k => hprod S hAS (p k) (hp0 k) (hp1 k) (hbounds k)).trans_eq
      (μ.expect_const _))

/-! #### Lemma 2.6: Product-Distribution and Pseudo-Independent Moment Bounds -/

/-- **Lemma 2.6 (Product-distribution version)**
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Lemma 2.6). -/
theorem abs_expect_prod_centered_le_productBernoulli {w s : ℕ} {q ε : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hεw : ε * (w : ℝ) ≤ 1 / 2)
    (S : Finset α) (p : S → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∀ i, p i ≤ 1)
    (hbounds : ∀ i, q * (1 - ε) ≤ p i ∧ p i ≤ q * (1 + ε))
    (A : Fin s → Finset α) (hunif : ∀ j, (A j).card = w) (hAS : ∀ j, A j ⊆ S) :
    |(productBernoulliDist p hp0 hp1).expect
        (fun z => ∏ j : Fin s, (restrictTermIndicator S (A j) z - q ^ w))| ≤
      momentBound w q ε A := by
  have h1plus_w : (1 + ε) ^ w ≤ 1 + 2 * ε * (w : ℝ) :=
    ((pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp ε]) w).trans_eq
      (exp_natCast_mul w ε).symm).trans <| le_of_mul_le_mul_right (a := 1 - (w : ℝ) * ε)
        ((mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-((w : ℝ) * ε))] :
          1 - (w : ℝ) * ε ≤ exp (-((w : ℝ) * ε))) (exp_pos _).le).trans <| by
          rw [← exp_add, add_neg_cancel, exp_zero]
          nlinarith [show 0 ≤ (w : ℝ) * ε by positivity])
        (by linarith)
  by_cases hs1 : s = 1
  · subst hs1
    rw [momentBound_one]
    simp only [univ_unique, Fin.default_eq_zero, prod_singleton,
      FinDist.expect_sub, FinDist.expect_const, productBernoulliDist_expect_conj]
    have hcard : ((univ : Finset S).filter (fun i => i.val ∈ A 0)).card = w :=
      (card_filter_mem_eq_of_subset (hAS 0)).trans (hunif 0)
    rcases eq_or_ne w 0 with rfl | hwne
    · rw [card_eq_zero.mp hcard, prod_empty, pow_zero, sub_self, abs_zero,
        Nat.cast_zero, mul_zero, mul_zero]
    · have hε1 : ε ≤ 1 := by
        nlinarith [show (1 : ℝ) ≤ w by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hwne]
      have hprod_le : ∏ i ∈ (univ : Finset S).filter (fun i => i.val ∈ A 0), p i ≤
          q ^ w * (1 + ε) ^ w := by
        rw [← mul_pow, ← hcard, ← prod_const]
        exact prod_le_prod₀ (fun i _ => hp0 i) (fun i _ => (hbounds i).right)
      have hprod_ge : q ^ w * (1 - ε) ^ w ≤
          ∏ i ∈ (univ : Finset S).filter (fun i => i.val ∈ A 0), p i := by
        rw [← mul_pow, ← hcard, ← prod_const]
        exact prod_le_prod₀ (fun _ _ => mul_nonneg hq0.le (by linarith))
          (fun i _ => (hbounds i).left)
      have hbern : 1 - 2 * ε * (w : ℝ) ≤ (1 - ε) ^ w := by
        have h := one_add_mul_le_pow (a := -ε) (by linarith) w
        rw [show (1 : ℝ) + -ε = 1 - ε by ring] at h
        nlinarith [Nat.cast_nonneg (α := ℝ) w]
      exact abs_le.mpr ⟨by linarith [mul_le_mul_of_nonneg_left hbern (pow_nonneg hq0.le w)],
        by linarith [mul_le_mul_of_nonneg_left h1plus_w (pow_nonneg hq0.le w)]⟩
  · rw [momentBound_of_ne_one w q ε hs1]
    set αq : ℝ := q ^ w
    have hα_pos : 0 < αq := pow_pos hq0 w
    rw [FinDist.expect_congr _ fun z => by
        simpa only [card_univ, Fintype.card_fin] using
          prod_sub_restrictTermIndicator_eq S (univ : Finset (Fin s)) A αq z,
      FinDist.expect_sum]
    have hterm : ∀ T ∈ (univ : Finset (Fin s)).powerset,
        |(productBernoulliDist p hp0 hp1).expect
            (fun z => (-αq) ^ (s - T.card) * restrictTermIndicator S (T.biUnion A) z)| ≤
          2 ^ s * αq ^ s * (q⁻¹) ^ (∑ j : Fin s, tupleOverlap A j) := fun T _ => by
      rw [FinDist.expect_const_mul, productBernoulliDist_expect_conj, abs_mul, abs_pow, abs_neg,
        abs_of_pos hα_pos, abs_of_nonneg (prod_nonneg fun i _ => hp0 i)]
      have hU_sub : T.biUnion A ⊆ S := fun a ha => by
        obtain ⟨j, -, haj⟩ := mem_biUnion.mp ha
        exact hAS j haj
      have hU_le_sw : (T.biUnion A).card ≤ s * w :=
        (card_biUnion_le_card_mul T A w fun j _ => (hunif j).le).trans <|
          Nat.mul_le_mul_right w (by simpa only [card_univ, Fintype.card_fin] using card_le_univ T)
      have hprod_le : ∏ i ∈ (univ : Finset S).filter (fun i => i.val ∈ T.biUnion A), p i ≤
          2 ^ s * q ^ (T.biUnion A).card := by
        refine (prod_le_prod₀ (fun i _ => hp0 i) (fun i _ => (hbounds i).right)).trans ?_
        rw [prod_const, card_filter_mem_eq_of_subset hU_sub, mul_pow, mul_comm]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact ((pow_le_pow_right₀ (by linarith) hU_le_sw).trans_eq
          (by rw [Nat.mul_comm s w, pow_mul])).trans (pow_le_pow_left₀ (by positivity)
            (by linarith) s)
      have hq_lb : q ^ (T.biUnion A).card ≤
          αq ^ T.card * (q⁻¹) ^ (∑ j : Fin s, tupleOverlap A j) := by
        have hTw : T.card * w ≤ (T.biUnion A).card + ∑ j : Fin s, tupleOverlap A j :=
          ((by rw [← smul_eq_mul, ← sum_const, ← sum_congr rfl fun j _ => hunif j] :
            T.card * w = ∑ j ∈ T, (A j).card).trans_le
              (sum_card_le_card_biUnion_add_sum_tupleOverlap A T)).trans
            (Nat.add_le_add_left (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) _)
        rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hq0 _), ← pow_add,
          show αq ^ T.card = q ^ (T.card * w) by rw [Nat.mul_comm T.card w, pow_mul]]
        exact pow_le_pow_of_le_one hq0.le hq1 hTw
      exact (mul_le_mul_of_nonneg_left
        (hprod_le.trans (mul_le_mul_of_nonneg_left hq_lb (by positivity)))
        (by positivity)).trans_eq (by
          rw [show αq ^ s = αq ^ (s - T.card) * αq ^ T.card by
            rw [← pow_add, Nat.sub_add_cancel
              (by simpa only [card_univ, Fintype.card_fin] using card_le_univ T)]]
          ring)
    exact (abs_sum_le_sum_abs _ _).trans <| (sum_le_sum hterm).trans_eq <| by
      rw [sum_const, card_powerset, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat,
        show (4 : ℝ) ^ s = 2 ^ s * 2 ^ s by
          rw [← mul_pow]
          norm_num]
      ring

/-- **Lemma 2.6 (`(t, ε)`-pseudo-independent version)**
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Lemma 2.6). -/
theorem abs_expect_prod_centered_le_of_pseudoIndependent [Fintype α]
    {D : FinDist ℝ (α → Bool)} {t w s : ℕ} {q ε : ℝ} (hD : IsPseudoIndependent D t ε q)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hεw : ε * (w : ℝ) ≤ 1 / 2) (hsw : s * w ≤ t)
    (A : Fin s → Finset α) (hunif : ∀ j, (A j).card = w) :
    |D.expect (fun x => ∏ j : Fin s, (termIndicator (A j) x - q ^ w))| ≤ momentBound w q ε A :=
  abs_expect_prod_centered_le_of_product_bound hD hsw A hunif fun S hAS p hp0 hp1 hb =>
    abs_expect_prod_centered_le_productBernoulli hq0 hq1 hε0 hεw S p hp0 hp1 hb A hunif hAS

/-! #### Connected Overlap Lower Bound, Overlap-Tilt Engine, and Lemma 2.7 -/

/-- For any connected dependency graph `depGraph A`, the total overlap is at least `s - 1`. -/
theorem sub_one_le_sum_tupleOverlap_of_connected {s : ℕ} {A : Fin s → Finset α}
    (hconn : (depGraph A).Connected) : s - 1 ≤ ∑ j : Fin s, tupleOverlap A j := by
  let good : Finset (Finset (Fin s)) := univ.filter fun T =>
    T.Nonempty ∧ (T.biUnion A).card + (T.card - 1) ≤ ∑ j ∈ T, (A j).card
  obtain ⟨j₀⟩ := hconn.nonempty
  have h0 : {j₀} ∈ good := mem_filter.mpr ⟨mem_univ _, singleton_nonempty j₀, by
    simp only [singleton_biUnion, card_singleton, Nat.sub_self, add_zero, sum_singleton, le_refl]⟩
  obtain ⟨T, hT, hTmax⟩ := exists_max_image good card ⟨{j₀}, h0⟩
  obtain ⟨⟨u₀, hu₀⟩, hTineq⟩ := (mem_filter.mp hT).right
  have hTun : T = univ := by
    by_contra hne
    have ⟨v₀, hv₀⟩ : ∃ v : Fin s, v ∉ T := by
      by_contra h
      push Not at h
      exact hne (eq_univ_iff_forall.mpr h)
    obtain ⟨q⟩ := hconn u₀ v₀
    have hex_edge : ∀ {a b : Fin s}, (depGraph A).Walk a b → a ∈ T → b ∉ T →
        ∃ u ∈ T, ∃ v ∉ T, (depGraph A).Adj u v := by
      intro a b p
      induction p with
      | nil =>
        intro ha hna
        exact absurd ha hna
      | @cons a b' c hadj p ih =>
        intro ha hc
        exact if hb' : b' ∈ T then ih hb' hc else ⟨a, ha, b', hb', hadj⟩
    obtain ⟨u, huT, v, hvT, hadj⟩ := hex_edge q hu₀ hv₀
    have hinter : 1 ≤ (A v ∩ T.biUnion A).card := card_pos.mpr <| by
      obtain ⟨x, hx⟩ := hadj.right
      exact ⟨x, mem_inter.mpr
        ⟨(mem_inter.mp hx).right, mem_biUnion.mpr ⟨u, huT, (mem_inter.mp hx).left⟩⟩⟩
    have hunion := card_union_add_card_inter (A v) (T.biUnion A)
    have hT' : insert v T ∈ good := mem_filter.mpr ⟨mem_univ _, insert_nonempty v T, by
      have hT1 := Nat.sub_add_cancel (card_pos.mpr ⟨u₀, hu₀⟩)
      rw [biUnion_insert, card_insert_of_notMem hvT, sum_insert hvT, Nat.add_sub_cancel]
      linarith⟩
    have hle := hTmax (insert v T) hT'
    rw [card_insert_of_notMem hvT] at hle
    linarith
  have htot := sum_card_le_card_biUnion_add_sum_tupleOverlap A univ
  rw [hTun, card_univ, Fintype.card_fin] at hTineq
  linarith

private theorem card_tuples_with_overlap_le {w : ℕ} {r : ℝ} {F : Finset (Finset α)}
    (hr0 : 0 < r) (hunif : ∀ S ∈ F, S.card = w) (hsp : Cslib.IsSpread r F) :
    ∀ {k : ℕ} (v : Fin k → ℕ),
      (((univ : Finset (Fin k → ↥F)).filter
        (fun A => ∀ j : Fin k, tupleOverlap (fun i => (A i).val) j = v j)).card : ℝ) ≤
      (F.card : ℝ) ^ k * ∏ j : Fin k, ((j.val * w : ℝ) ^ (v j) / r ^ (v j))
  | 0, _ => by
    simp only [pow_zero, univ_eq_empty, prod_empty, mul_one]
    exact_mod_cast (card_le_univ _).trans_eq (by simp only [Fintype.card_unique])
  | k + 1, v => by
    let v' : Fin k → ℕ := fun j => v j.castSucc
    have ih := card_tuples_with_overlap_le hr0 hunif hsp v'
    let P : Finset (Fin (k + 1) → ↥F) :=
      univ.filter fun A => ∀ j, tupleOverlap (fun i => (A i).val) j = v j
    let P' : Finset (Fin k → ↥F) :=
      univ.filter fun A' => ∀ j, tupleOverlap (fun i => (A' i).val) j = v' j
    have hfiber : P.card ≤ ∑ A' ∈ P',
        (F.filter fun S => (S ∩ (univ : Finset (Fin k)).biUnion (fun i => (A' i).val)).card =
          v (Fin.last k)).card := by
      rw [card_eq_sum_card_fiberwise (s := P) (t := P')
        (f := fun A : Fin (k + 1) → ↥F => fun j : Fin k => A j.castSucc) fun A hA =>
          mem_filter.mpr ⟨mem_univ _, fun j =>
            (tupleOverlap_castSucc (fun i => (A i).val) j).trans
              ((mem_filter.mp hA).right j.castSucc)⟩]
      refine sum_le_sum fun A' _ => card_le_card_of_injOn (fun A => (A (Fin.last k)).val)
        (fun A hA => by
          obtain ⟨hAP, hres⟩ := mem_filter.mp hA
          have hlast := (mem_filter.mp hAP).right (Fin.last k)
          rw [tupleOverlap_last (fun i => (A i).val),
            show (fun i : Fin k => (A i.castSucc).val) = fun i => (A' i).val from
              funext fun i => congrArg Subtype.val (congrFun hres i)] at hlast
          exact mem_filter.mpr ⟨(A (Fin.last k)).property, hlast⟩)
        (fun A₁ hA₁ A₂ hA₂ heq => funext (Fin.lastCases (Subtype.ext heq) fun i =>
          (congrFun (mem_filter.mp hA₁).right i).trans
            (congrFun (mem_filter.mp hA₂).right i).symm))
    have hstep : ∀ A' ∈ P',
        ((F.filter fun S => (S ∩ (univ : Finset (Fin k)).biUnion (fun i => (A' i).val)).card =
          v (Fin.last k)).card : ℝ) ≤
        (F.card : ℝ) * ((k * w : ℝ) ^ (v (Fin.last k)) / r ^ (v (Fin.last k))) := fun A' _ => by
      set U := (univ : Finset (Fin k)).biUnion (fun i => (A' i).val)
      set ell := v (Fin.last k)
      have hcard_le : ((F.filter (fun S => (S ∩ U).card = ell)).card : ℝ) ≤
          ∑ T ∈ U.powersetCard ell, ((F.filter (T ⊆ ·)).card : ℝ) := by
        exact_mod_cast (card_le_card fun S hS =>
          mem_biUnion.mpr ⟨S ∩ U,
            mem_powersetCard.mpr ⟨inter_subset_right, (mem_filter.mp hS).right⟩,
            mem_filter.mpr ⟨(mem_filter.mp hS).left, inter_subset_left⟩⟩).trans card_biUnion_le
      have hch_nat : U.card.choose ell ≤ (k * w) ^ ell :=
        ((Nat.le_mul_of_pos_left _ (Nat.factorial_pos ell)).trans_eq
          (Nat.descFactorial_eq_factorial_mul_choose U.card ell).symm).trans <|
          (Nat.descFactorial_le_pow U.card ell).trans (Nat.pow_le_pow_left
            ((card_biUnion_le_card_mul _ _ w fun i _ =>
              (hunif (A' i).val (A' i).property).le).trans_eq
                (by rw [card_univ, Fintype.card_fin])) ell)
      rw [← mul_div_assoc]
      refine (le_div_iff₀ (pow_pos hr0 ell)).mpr ?_
      rw [mul_comm _ (r ^ ell)]
      refine (mul_le_mul_of_nonneg_left hcard_le (by positivity)).trans ?_
      rw [mul_sum]
      refine (sum_le_sum (g := fun _ => (F.card : ℝ)) fun T hT => by
        rw [← (mem_powersetCard.mp hT).right]
        exact hsp T).trans ?_
      rw [sum_const, card_powersetCard, nsmul_eq_mul, mul_comm (F.card : ℝ)]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hch_nat) (Nat.cast_nonneg _)
    refine (((by exact_mod_cast hfiber : (P.card : ℝ) ≤ ∑ A' ∈ P', _).trans
      ((sum_le_sum hstep).trans_eq (by rw [sum_const, nsmul_eq_mul]))).trans
      (mul_le_mul_of_nonneg_right ih (by positivity))).trans_eq ?_
    rw [Fin.prod_univ_castSucc, Fin.val_last, pow_succ]
    simp only [Fin.val_castSucc, v']
    ring

private theorem sum_overlap_weight_le {w m : ℕ} {r q : ℝ} {F : Finset (Finset α)}
    (hr0 : 0 < r) (hq0 : 0 < q) (hunif : ∀ S ∈ F, S.card = w) (hsp : Cslib.IsSpread r F)
    (U : Finset (Fin m → ↥F)) (g : ℕ → ℝ) (hg0 : ∀ L, 0 ≤ g L) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ v : Fin m → Fin (w + 1),
      (∃ A ∈ U, ∀ j, tupleOverlap (fun i => (A i).val) j = (v j).val) →
      g (∑ j, (v j).val) * (2 * ((m * w : ℝ) / (q * r))) ^ (∑ j, (v j).val) ≤ M) :
    ∑ A ∈ U, g (∑ j, tupleOverlap (fun i => (A i).val) j) *
        (q⁻¹) ^ (∑ j, tupleOverlap (fun i => (A i).val) j) ≤
      (F.card : ℝ) ^ m * 2 ^ m * M := by
  have hqr : 0 < q * r := mul_pos hq0 hr0
  set ρ : ℝ := (m * w : ℝ) / (q * r)
  let pat : (Fin m → ↥F) → (Fin m → Fin (w + 1)) := fun A j =>
    ⟨tupleOverlap (fun i => (A i).val) j, by
      have := hunif (A j).val (A j).property
      grind⟩
  rw [← sum_fiberwise U pat]
  have hfib : ∀ v : Fin m → Fin (w + 1),
      ∑ A ∈ U.filter (fun A => pat A = v),
        g (∑ j, tupleOverlap (fun i => (A i).val) j) *
          (q⁻¹) ^ (∑ j, tupleOverlap (fun i => (A i).val) j) ≤
      (F.card : ℝ) ^ m * M * ∏ j : Fin m, (1 / 2 : ℝ) ^ (v j).val := fun v => by
    rcases (U.filter (fun A => pat A = v)).eq_empty_or_nonempty with hemp | ⟨A₀, hA₀⟩
    · rw [hemp, sum_empty]
      positivity
    · set L := ∑ j : Fin m, (v j).val
      have hcard : ((U.filter (fun A => pat A = v)).card : ℝ) ≤
          (F.card : ℝ) ^ m * ∏ j : Fin m, ((j.val * w : ℝ) ^ (v j).val / r ^ (v j).val) :=
        (show ((U.filter (fun A => pat A = v)).card : ℝ) ≤
            (((univ : Finset (Fin m → ↥F)).filter fun A =>
              ∀ j, tupleOverlap (fun i => (A i).val) j = (v j).val).card : ℝ) by
          exact_mod_cast card_le_card fun A hA => mem_filter.mpr ⟨mem_univ _, fun j =>
            congrArg Fin.val (congrFun (mem_filter.mp hA).right j)⟩).trans
          (card_tuples_with_overlap_le hr0 hunif hsp (fun j => (v j).val))
      have hprod : (∏ j : Fin m, ((j.val * w : ℝ) ^ (v j).val / r ^ (v j).val)) *
          (q⁻¹) ^ L ≤ ρ ^ L := by
        rw [← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun j _ => by
          rw [← div_pow, ← mul_pow, show ((j.val * w : ℝ) / r) * q⁻¹ = (j.val * w : ℝ) / (q * r) by
            field_simp [hr0.ne', hq0.ne']]
          exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right
            (by exact_mod_cast Nat.mul_le_mul_right w j.isLt.le) hqr.le) _
      rw [(sum_congr rfl fun A hA => by
          rw [show ∑ j, tupleOverlap (fun i => (A i).val) j = L from sum_congr rfl fun j _ =>
            congrArg Fin.val (congrFun (mem_filter.mp hA).right j)]).trans
          (by rw [sum_const, nsmul_eq_mul])]
      have htilt : g L * ρ ^ L ≤ M * ∏ j : Fin m, (1 / 2 : ℝ) ^ (v j).val := by
        rw [show ρ ^ L = (2 * ρ) ^ L * (1 / 2 : ℝ) ^ L by
              rw [← mul_pow]
              congr 1
              ring,
          ← mul_assoc, prod_pow_eq_pow_sum]
        exact mul_le_mul_of_nonneg_right (hM v ⟨A₀, (mem_filter.mp hA₀).left, fun j =>
          congrArg Fin.val (congrFun (mem_filter.mp hA₀).right j)⟩) (by positivity)
      have h1 := mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (hg0 L) (by positivity : 0 ≤ (q⁻¹) ^ L))
      have h2 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hprod (hg0 L)).trans htilt)
        (by positivity : 0 ≤ (F.card : ℝ) ^ m)
      linarith
  exact (((sum_le_sum fun v _ => hfib v).trans_eq (mul_sum _ _ _).symm).trans
    (mul_le_mul_of_nonneg_left (sum_half_pow_fin_prod_le m w) (by positivity))).trans_eq (by ring)

private theorem sum_overlap_one_le {w m d : ℕ} {r q : ℝ} {F : Finset (Finset α)}
    (hr0 : 0 < r) (hq0 : 0 < q) (hd : d ≤ m) (hspread : 2 * (m * w : ℝ) ≤ q * r)
    (hunif : ∀ S ∈ F, S.card = w) (hsp : Cslib.IsSpread r F) (U : Finset (Fin m → ↥F))
    (hge : ∀ A ∈ U, d ≤ ∑ j : Fin m, tupleOverlap (fun i => (A i).val) j) :
    ((q ^ w) ^ m * 4 ^ m) * ∑ A ∈ U, (q⁻¹) ^ (∑ j : Fin m, tupleOverlap (fun i => (A i).val) j) ≤
      ((F.card : ℝ) * q ^ w) ^ m * 16 ^ m * (((m * w : ℝ) / (q * r)) ^ d) := by
  set ρ : ℝ := (m * w : ℝ) / (q * r)
  have h2ρ : 2 * ρ ≤ 1 := by
    rw [show 2 * ρ = (2 * (m * w : ℝ)) / (q * r) by ring]
    exact (div_le_one (mul_pos hq0 hr0)).mpr hspread
  have hsum := sum_overlap_weight_le hr0 hq0 hunif hsp U (fun _ => 1) (fun _ => zero_le_one)
    ((2 * ρ) ^ d) (by positivity) fun v ⟨A, hA, hAv⟩ => by
      rw [one_mul]
      exact pow_le_pow_of_le_one (by positivity) h2ρ (by simpa only [hAv] using hge A hA)
  simp_rw [one_mul] at hsum
  have h16 : (4 : ℝ) ^ m * 2 ^ m * 2 ^ d ≤ 16 ^ m := by
    rw [show (16 : ℝ) ^ m = 4 ^ m * 2 ^ m * 2 ^ m by
      rw [← mul_pow, ← mul_pow]
      norm_num]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hd) (by positivity)
  have hmul : ((q ^ w) ^ m * 4 ^ m) * ∑ A ∈ U,
      (q⁻¹) ^ (∑ j : Fin m, tupleOverlap (fun i => (A i).val) j) ≤
      ((F.card : ℝ) * q ^ w) ^ m * (4 ^ m * 2 ^ m * 2 ^ d) * ρ ^ d :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by
      rw [mul_pow, mul_pow]
      ring)
  exact hmul.trans (by gcongr)

/-- **Lemma 2.7 (`s = 1` case)**
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Lemma 2.7). -/
theorem sum_momentBound_one (w : ℕ) (q ε : ℝ) (F : Finset (Finset α)) :
    ∑ A : Fin 1 → ↥F, momentBound w q ε (fun j => (A j).val) =
      ((F.card : ℝ) * q ^ w) * (2 * ε * (w : ℝ)) := by
  simp_rw [momentBound_one]
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
    pow_one, nsmul_eq_mul]
  ring

open scoped Classical in
/-- **Lemma 2.7 (`s ≥ 2` case)**
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Lemma 2.7). -/
theorem sum_connected_momentBound_le {w s : ℕ} {r q ε : ℝ} {F : Finset (Finset α)}
    (hs : 2 ≤ s) (hr0 : 0 < r) (hq0 : 0 < q) (hspread_ratio : 2 * (s * w : ℝ) ≤ q * r)
    (hunif : ∀ S ∈ F, S.card = w) (hsp : Cslib.IsSpread r F) :
    ∑ A ∈ (univ : Finset (Fin s → ↥F)).filter (fun A => (depGraph (fun j => (A j).val)).Connected),
      momentBound w q ε (fun j => (A j).val) ≤
      ((F.card : ℝ) * q ^ w) ^ s * 16 ^ s * (((s * w : ℝ) / (q * r)) ^ (s - 1)) := by
  refine (show _ = ((q ^ w) ^ s * 4 ^ s) * _ by
    rw [mul_sum]
    exact sum_congr rfl fun A _ => momentBound_of_ne_one w q ε (by omega) _).trans_le
    (sum_overlap_one_le hr0 hq0 (Nat.sub_le s 1) hspread_ratio hunif hsp _ fun A hA =>
      sub_one_le_sum_tupleOverlap_of_connected (mem_filter.mp hA).right)

/-! #### Lemma 2.9: Dependency-Component Partition & Consistent Tuples -/

private theorem disjoint_of_ne_connectedComponent {s : ℕ} (A : Fin s → Finset α) {u v : Fin s}
    (hne : (depGraph A).connectedComponentMk u ≠ (depGraph A).connectedComponentMk v) :
    Disjoint (A u) (A v) := by
  rw [disjoint_iff_inter_eq_empty]
  by_contra hemp
  exact hne (SimpleGraph.ConnectedComponent.eq.mpr
    (SimpleGraph.Adj.reachable ⟨by grind, ne_empty_iff_nonempty.mp hemp⟩))

open Classical in
/-- The partition of `Fin p` into connected components of `depGraph A`
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Definition 2.8). -/
@[expose] noncomputable def depPartition {p : ℕ} (A : Fin p → Finset α) :
    Finpartition (univ : Finset (Fin p)) :=
  let G := depGraph A
  let compSet : G.ConnectedComponent → Finset (Fin p) :=
    fun c => univ.filter fun j => G.connectedComponentMk j = c
  Finpartition.ofErase ((univ : Finset G.ConnectedComponent).image compSet)
    (supIndep_iff_pairwiseDisjoint.mpr fun B₁ hB₁ B₂ hB₂ hne => by
      obtain ⟨c₁, -, rfl⟩ := mem_image.mp hB₁
      obtain ⟨c₂, -, rfl⟩ := mem_image.mp hB₂
      exact disjoint_left.mpr fun j h₁ h₂ =>
        hne (by rw [(mem_filter.mp h₁).right.symm.trans (mem_filter.mp h₂).right]))
    (by
      ext j
      simp only [mem_sup, mem_image, mem_univ, true_and, id_eq, iff_true]
      exact ⟨compSet (G.connectedComponentMk j), ⟨G.connectedComponentMk j, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, rfl⟩⟩)

/-- Restrict a tuple `A : Fin p → Finset α` to a subset `B : Finset (Fin p)` in increasing order. -/
@[expose] noncomputable def restrictTuple {p : ℕ} (A : Fin p → Finset α) (B : Finset (Fin p)) :
    Fin B.card → Finset α := fun r => A (B.orderIsoOfFin rfl r).val

private theorem depPartition_mem_iff {p : ℕ} (A : Fin p → Finset α) {B : Finset (Fin p)} :
    B ∈ (depPartition A).parts ↔ ∃ c : (depGraph A).ConnectedComponent,
      ∀ j : Fin p, j ∈ B ↔ (depGraph A).connectedComponentMk j = c := by
  classical
  simp only [depPartition, Finpartition.ofErase_parts, mem_erase, mem_image, mem_univ, true_and]
  exact ⟨fun ⟨_, c, hB⟩ => ⟨c, fun j => by
        rw [← hB]
        simp only [mem_filter, mem_univ, true_and]⟩,
    fun ⟨c, hc⟩ => by
      obtain ⟨j, rfl⟩ := Quot.exists_rep c
      exact ⟨ne_empty_of_mem ((hc j).mpr rfl), (depGraph A).connectedComponentMk j, by
        ext k
        simp only [mem_filter, mem_univ, true_and]
        exact (hc k).symm⟩⟩

/-- Every block of `depPartition A` induces a connected dependency graph. -/
theorem depGraph_restrictTuple_connected {p : ℕ} (A : Fin p → Finset α) {B : Finset (Fin p)}
    (hB : B ∈ (depPartition A).parts) : (depGraph (restrictTuple A B)).Connected := by
  obtain ⟨c, hBc⟩ := (depPartition_mem_iff A).mp hB
  let e : Fin B.card ≃o ↥B := B.orderIsoOfFin rfl
  have hwalk : ∀ {u v : Fin p} (q : (depGraph A).Walk u v) (hu : u ∈ B) (hv : v ∈ B),
      (depGraph (restrictTuple A B)).Reachable (e.symm ⟨u, hu⟩) (e.symm ⟨v, hv⟩) := by
    intro u v q
    induction q with
    | nil =>
      intro _ _
      exact SimpleGraph.Reachable.refl _
    | @cons a b d hadj q ih =>
      intro haB hdB
      have hbB : b ∈ B := (hBc b).mpr
        ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans ((hBc a).mp haB))
      have hadjB : (depGraph (restrictTuple A B)).Adj (e.symm ⟨a, haB⟩) (e.symm ⟨b, hbB⟩) :=
        ⟨fun heq => hadj.left (by
          simpa only [OrderIso.apply_symm_apply] using congrArg (fun r => (e r).val) heq),
         by simpa only [restrictTuple, e, OrderIso.apply_symm_apply] using hadj.right⟩
      exact hadjB.reachable.trans (ih hbB hdB)
  have : Nonempty (Fin B.card) := ⟨⟨0, card_pos.mpr ((depPartition A).nonempty_of_mem_parts hB)⟩⟩
  refine ⟨fun r₁ r₂ => ?_⟩
  obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.eq.mp
    (((hBc (e r₁).val).mp (e r₁).property).trans ((hBc (e r₂).val).mp (e r₂).property).symm)
  rw [← e.symm_apply_apply r₁, ← e.symm_apply_apply r₂]
  exact hwalk q (e r₁).property (e r₂).property

private theorem depPartition_biUnion {p : ℕ} (A : Fin p → Finset α) :
    (depPartition A).parts.biUnion id = univ := by
  rw [← sup_eq_biUnion]
  exact (depPartition A).sup_parts

private theorem sum_tupleOverlap_depPartition {p : ℕ} (A : Fin p → Finset α) :
    ∑ B ∈ (depPartition A).parts, ∑ r : Fin B.card, tupleOverlap (restrictTuple A B) r =
      ∑ j : Fin p, tupleOverlap A j := by
  conv_rhs => rw [← depPartition_biUnion A]
  rw [sum_biUnion (supIndep_iff_pairwiseDisjoint.mp (depPartition A).supIndep)]
  refine sum_congr rfl fun B hB => ?_
  obtain ⟨c, hBc⟩ := (depPartition_mem_iff A).mp hB
  let e : Fin B.card ≃o ↥B := B.orderIsoOfFin rfl
  rw [show ∑ j ∈ id B, tupleOverlap A j = ∑ r : Fin B.card, tupleOverlap A (e r).val from by
    rw [show id B = B from rfl, ← sum_attach B (fun j => tupleOverlap A j)]
    exact (Fintype.sum_equiv e.toEquiv (fun r => tupleOverlap A (e r).val)
      (fun j : ↥B => tupleOverlap A j.val) (fun _ => rfl)).symm]
  refine sum_congr rfl fun r _ => ?_
  unfold tupleOverlap
  congr 1
  ext x
  simp only [mem_inter, mem_biUnion, mem_filter, mem_univ, true_and, restrictTuple]
  refine and_congr_right fun hx =>
    ⟨fun ⟨r', hr', hxr'⟩ => ⟨(e r').val, e.lt_iff_lt.mpr hr', hxr'⟩, fun ⟨i, hi, hxi⟩ => ?_⟩
  have hiB : i ∈ B := (hBc i).mpr <| by
    by_contra hne
    exact disjoint_left.mp (disjoint_of_ne_connectedComponent A (by
      rw [(hBc (e r).val).mp (e r).property]
      exact Ne.symm hne)) hx hxi
  refine ⟨e.symm ⟨i, hiB⟩, e.lt_iff_lt.mp (by
      have hlt : (⟨i, hiB⟩ : ↥B) < e r := hi
      simpa only [OrderIso.apply_symm_apply] using hlt),
    by simpa only [e, OrderIso.apply_symm_apply] using hxi⟩

/-- Component-product moment bound (Lemma 2.9 factorization inside each product component of a
convex mixture): `|E_D[∏ X_{A j}]| ≤ ∏ B ∈ (depPartition A).parts, momentBound w q ε …`. -/
theorem abs_expect_prod_centered_le_prod_momentBound [Fintype α]
    {D : FinDist ℝ (α → Bool)} {t w p : ℕ} {q ε : ℝ} (hD : IsPseudoIndependent D t ε q)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hεw : ε * (w : ℝ) ≤ 1 / 2) (hpw : p * w ≤ t)
    (A : Fin p → Finset α) (hunif : ∀ j, (A j).card = w) :
    |D.expect (fun x => ∏ j : Fin p, (termIndicator (A j) x - q ^ w))| ≤
      ∏ B ∈ (depPartition A).parts, momentBound w q ε (restrictTuple A B) := by
  classical
  refine abs_expect_prod_centered_le_of_product_bound hD hpw A hunif fun S hAS prob hp0 hp1 hb => ?_
  have hV_disj : ((depPartition A).parts : Set (Finset (Fin p))).PairwiseDisjoint
      (fun B => B.biUnion A) := fun B₁ hB₁ B₂ hB₂ hne => by
    obtain ⟨c₁, h₁⟩ := (depPartition_mem_iff A).mp hB₁
    obtain ⟨c₂, h₂⟩ := (depPartition_mem_iff A).mp hB₂
    refine disjoint_left.mpr fun x hx₁ hx₂ => ?_
    obtain ⟨u, hu, hxu⟩ := mem_biUnion.mp hx₁
    obtain ⟨v, hv, hxv⟩ := mem_biUnion.mp hx₂
    exact disjoint_left.mp (disjoint_of_ne_connectedComponent A (by
      rw [(h₁ u).mp hu, (h₂ v).mp hv]
      exact fun h => hne (by
        ext j
        rw [h₁ j, h₂ j, h]))) hxu hxv
  rw [FinDist.expect_congr _ (g₂ := fun z =>
        ∏ B ∈ (depPartition A).parts, ∏ j ∈ B, (restrictTermIndicator S (A j) z - q ^ w))
      fun z => by
        conv_lhs => rw [← depPartition_biUnion A]
        exact prod_biUnion (supIndep_iff_pairwiseDisjoint.mp (depPartition A).supIndep),
    productBernoulliDist_expect_prod_sub_disjoint S prob hp0 hp1
      (depPartition A).parts (fun B => B) A (q ^ w) hV_disj, abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun B _ => ?_
  let e : Fin B.card ≃o ↥B := B.orderIsoOfFin rfl
  rw [show (fun z => ∏ j ∈ B, (restrictTermIndicator S (A j) z - q ^ w)) =
      fun z => ∏ r : Fin B.card, (restrictTermIndicator S (restrictTuple A B r) z - q ^ w) from
    funext fun z => by
      rw [← prod_attach B (fun j => restrictTermIndicator S (A j) z - q ^ w)]
      exact (Fintype.prod_equiv e.toEquiv _ _ (fun _ => rfl)).symm]
  exact abs_expect_prod_centered_le_productBernoulli hq0 hq1 hε0 hεw S prob hp0 hp1
    hb (restrictTuple A B) (fun r => hunif (e r).val) (fun r => hAS (e r).val)

private theorem depPartition_overlap_bounds [Fintype α]
    {D : FinDist ℝ (α → Bool)} {t w p : ℕ} {q ε : ℝ} (hD : IsPseudoIndependent D t ε q)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε) (hεw : ε * (w : ℝ) ≤ 1 / 2) (hpw : p * w ≤ t)
    (A : Fin p → Finset α) (hunif : ∀ j, (A j).card = w) :
    p - (depPartition A).parts.card ≤ ∑ j : Fin p, tupleOverlap A j ∧
      |D.expect (fun x => ∏ j : Fin p, (termIndicator (A j) x - q ^ w))| ≤
        (q ^ w) ^ p * 4 ^ p *
          (ε * (w : ℝ)) ^ ((depPartition A).parts.filter fun B => B.card = 1).card *
          (q⁻¹) ^ (∑ j : Fin p, tupleOverlap A j) := by
  classical
  set P := depPartition A
  have hsum_c : ∑ B ∈ P.parts, B.card = p := by
    simpa only [card_univ, Fintype.card_fin] using P.sum_card_parts
  have hsub1 : ∑ B ∈ P.parts, (B.card - 1) = p - P.parts.card := by
    have : (∑ B ∈ P.parts, (B.card - 1)) + P.parts.card = ∑ B ∈ P.parts, B.card := by
      rw [show P.parts.card = ∑ _B ∈ P.parts, 1 by rw [sum_const, smul_eq_mul, mul_one],
        ← sum_add_distrib]
      exact sum_congr rfl fun B hB => Nat.sub_add_cancel (card_pos.mpr (P.nonempty_of_mem_parts hB))
    omega
  refine ⟨by
      rw [← hsub1, ← sum_tupleOverlap_depPartition A]
      exact sum_le_sum fun B hB =>
        sub_one_le_sum_tupleOverlap_of_connected (depGraph_restrictTuple_connected A hB),
    (abs_expect_prod_centered_le_prod_momentBound hD hq0 hq1 hε0 hεw hpw A hunif).trans ?_⟩
  have hB_le : ∀ B ∈ P.parts, momentBound w q ε (restrictTuple A B) ≤
      (q ^ w) ^ B.card * 4 ^ B.card * (if B.card = 1 then ε * (w : ℝ) else 1) *
        (q⁻¹) ^ (∑ r : Fin B.card, tupleOverlap (restrictTuple A B) r) := fun B _ => by
    by_cases hB1 : B.card = 1
    · have hov0 : ∑ r : Fin B.card, tupleOverlap (restrictTuple A B) r = 0 :=
        sum_eq_zero fun r _ => by
          rw [tupleOverlap, filter_eq_empty_iff.mpr fun i _ hi => by
              have := Fin.lt_def.mp hi
              have := r.isLt
              omega,
            biUnion_empty, inter_empty, card_empty]
      simp only [momentBound, hB1, ↓reduceIte, hov0, pow_one, pow_zero, mul_one]
      nlinarith [show 0 ≤ q ^ w * (ε * (w : ℝ)) by positivity]
    · rw [momentBound_of_ne_one w q ε hB1, ite_eq_right_iff.mpr fun hp => absurd hp hB1, mul_one]
  exact (prod_le_prod₀ (fun _ _ => by grind) hB_le).trans_eq (by
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, hsum_c,
      prod_ite, prod_const_one, mul_one, prod_const, ← mul_pow]
    rw [show ∑ i ∈ P.parts, ∑ r : Fin i.card, tupleOverlap (restrictTuple A i) r =
      ∑ j : Fin p, tupleOverlap A j from sum_tupleOverlap_depPartition A])

/-- **Lemma 2.9** ([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Lemma 2.9): sum of
`|E[∏_j X_{A j}]|` over all `P`-consistent tuples `A : Fin p → ↥F`. -/
theorem sum_consistent_abs_expect_prod_le [Fintype α]
    {D : FinDist ℝ (α → Bool)} {t w p : ℕ} {r q ε : ℝ} {F : Finset (Finset α)}
    (hD : IsPseudoIndependent D t ε q) (hr0 : 0 < r) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hε0 : 0 ≤ ε) (hεw : ε * (w : ℝ) ≤ 1 / 2) (hpw : p * w ≤ t)
    (hspread_ratio : 2 * (p * w : ℝ) ≤ q * r) (hunif : ∀ S ∈ F, S.card = w)
    (hsp : Cslib.IsSpread r F) (P : Finpartition (univ : Finset (Fin p))) :
    ∑ A ∈ (univ : Finset (Fin p → ↥F)).filter (fun A => depPartition (fun j => (A j).val) = P),
      |D.expect (fun x => ∏ j : Fin p, (termIndicator (A j).val x - q ^ w))| ≤
    ((F.card : ℝ) * q ^ w) ^ p * 16 ^ p *
      (ε * (w : ℝ)) ^ (P.parts.filter fun B => B.card = 1).card *
      ((p * w : ℝ) / (q * r)) ^ (p - P.parts.card) := by
  classical
  let CP := (univ : Finset (Fin p → ↥F)).filter fun A => depPartition (fun j => (A j).val) = P
  have hbound : ∑ A ∈ CP, |D.expect (fun x => ∏ j : Fin p, (termIndicator (A j).val x - q ^ w))| ≤
      (ε * (w : ℝ)) ^ (P.parts.filter fun B => B.card = 1).card * (((q ^ w) ^ p * 4 ^ p) *
        ∑ A ∈ CP, (q⁻¹) ^ (∑ j : Fin p, tupleOverlap (fun i => (A i).val) j)) := by
    rw [← mul_assoc, mul_sum]
    refine sum_le_sum fun A hA => ?_
    have hb := (depPartition_overlap_bounds hD hq0 hq1 hε0 hεw hpw
      (fun j => (A j).val) (fun j => hunif (A j).val (A j).property)).right
    rw [(mem_filter.mp hA).right] at hb
    exact hb.trans_eq (by ring)
  exact (hbound.trans (mul_le_mul_of_nonneg_left (sum_overlap_one_le hr0 hq0 (Nat.sub_le p _)
    hspread_ratio hunif hsp CP fun A hA => by
      have hge := (depPartition_overlap_bounds hD hq0 hq1 hε0 hεw hpw
        (fun j => (A j).val) (fun j => hunif (A j).val (A j).property)).left
      rwa [(mem_filter.mp hA).right] at hge) (by positivity))).trans_eq (by ring)

end Moments

section MainTheorems

/-! ### 4. Even-Moment Markov Inequality, Theorem 2.3, and Corollary 2.11 -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Explicit error constant `γ = 1 / 512` for `(t, ε)`-pseudo-independence (`ε ≤ γ / w`). -/
@[expose] noncomputable def pseudoIndepEpsConst : ℝ := 1 / 512

/-- Explicit exponent constant `c = 1 / 2048` in Theorem 2.3. -/
@[expose] noncomputable def spreadExpConst : ℝ := 1 / 2048

/-- Explicit exponent constant `θ₀ = 1 / 4096` in Corollary 2.11 / Theorem 1.1. -/
@[expose] noncomputable def sunflowerExpConst : ℝ := 1 / 4096

/-- `pseudoIndepEpsConst` is strictly positive. -/
theorem pseudoIndepEpsConst_pos : 0 < pseudoIndepEpsConst := by
  unfold pseudoIndepEpsConst
  norm_num

/-- `spreadExpConst` is strictly positive. -/
theorem spreadExpConst_pos : 0 < spreadExpConst := by
  unfold spreadExpConst
  norm_num

/-- `sunflowerExpConst` is strictly positive. -/
theorem sunflowerExpConst_pos : 0 < sunflowerExpConst := by
  unfold sunflowerExpConst
  norm_num

/-- **Even-moment Markov inequality** ([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026],
Section 2.2, Eq. (6), p. 15). -/
theorem prob_not_dnfSatisfies_le_expect_pow_div (D : FinDist ℝ (α → Bool))
    {F : Finset (Finset α)} (hFne : F.Nonempty) (w k : ℕ) {q : ℝ} (hq0 : 0 < q) :
    D.prob (fun x => ¬ dnfSatisfies F x) ≤
      D.expect (fun x => (∑ S ∈ F, (termIndicator S x - q ^ w)) ^ (2 * k)) /
        ((F.card : ℝ) * q ^ w) ^ (2 * k) := by
  set μ : ℝ := (F.card : ℝ) * q ^ w
  have hμp : 0 < μ ^ (2 * k) :=
    pow_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hFne)) (pow_pos hq0 w)) (2 * k)
  refine (D.prob_mono fun x hx => ?_).trans
    (D.markov_le (fun x => by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) k) hμp)
  rw [sum_congr rfl fun S hSF => by
      rw [termIndicator_eq_zero_of_not_forall fun hall => hx ⟨S, hSF, hall⟩, zero_sub],
    sum_const, nsmul_eq_mul,
    show (F.card : ℝ) * -q ^ w = -μ by
      simp only [μ]
      ring,
    pow_mul, pow_mul, neg_sq]

private theorem card_singletons_ge {p : ℕ} (P : Finpartition (univ : Finset (Fin p))) :
    2 * P.parts.card - p ≤ (P.parts.filter fun B => B.card = 1).card := by
  classical
  have hsum : ∑ B ∈ P.parts, B.card = p := by
    simpa only [card_univ, Fintype.card_fin] using P.sum_card_parts
  have hsplit := (sum_filter_add_sum_filter_not P.parts (fun B => B.card = 1) card).symm
  have h1 : ∑ B ∈ P.parts.filter (·.card = 1), B.card = (P.parts.filter (·.card = 1)).card := by
    rw [sum_congr rfl fun B hB => (mem_filter.mp hB).right, sum_const, smul_eq_mul, mul_one]
  have h2 : 2 * (P.parts.filter (¬ ·.card = 1)).card ≤
      ∑ B ∈ P.parts.filter (¬ ·.card = 1), B.card :=
    (by rw [sum_const, smul_eq_mul, mul_comm] : 2 * _ = _).trans_le <| sum_le_sum fun B hB => by
      have hpos := card_pos.mpr (P.nonempty_of_mem_parts (mem_filter.mp hB).left)
      have hne := (mem_filter.mp hB).right
      omega
  have hcs := card_filter_add_card_filter_not (s := P.parts) (fun B => B.card = 1)
  omega

/-- **Theorem 2.3 (even-moment master form)**: for any `k` with `2 * k * w ≤ t`,
`2 * k * w ≤ pseudoIndepEpsConst * (q * r)`, and `ε * w ≤ pseudoIndepEpsConst`,
`Pr_D[¬ dnfSatisfies F] ≤ (1 / 2) ^ (2 * k)`. -/
theorem spread_miss_prob_le_half_pow
    {D : FinDist ℝ (α → Bool)} {t w k : ℕ} {r q ε : ℝ} {F : Finset (Finset α)}
    (hFne : F.Nonempty) (hunif : ∀ S ∈ F, S.card = w) (hsp : Cslib.IsSpread r F)
    (hD : IsPseudoIndependent D t ε q) (hr0 : 0 < r) (hq0 : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε)
    (hεw : ε * (w : ℝ) ≤ pseudoIndepEpsConst) (hpw : 2 * k * w ≤ t)
    (hratio : (2 * k * w : ℝ) ≤ pseudoIndepEpsConst * (q * r)) :
    D.prob (fun x => ¬ dnfSatisfies F x) ≤ (1 / 2 : ℝ) ^ (2 * k) := by
  classical
  set p : ℕ := 2 * k
  set η : ℝ := pseudoIndepEpsConst
  set ρ : ℝ := (p * w : ℝ) / (q * r)
  have hη_pos : 0 < η := pseudoIndepEpsConst_pos
  have h2η : 2 * η ≤ 1 := by
    unfold η pseudoIndepEpsConst
    norm_num
  have hρ_le : ρ ≤ η := (div_le_iff₀ (mul_pos hq0 hr0)).mpr
    (by simpa only [p, Nat.cast_mul, Nat.cast_ofNat] using hratio)
  have hsum := sum_overlap_weight_le hr0 hq0 hunif hsp (univ : Finset (Fin p → ↥F))
    (fun L => η ^ (k - L)) (fun _ => by positivity) ((2 * η) ^ k) (by positivity) fun v _ => by
      set L := ∑ j : Fin p, (v j).val
      rcases le_or_gt L k with hLk | hkL
      · refine ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
          (by linarith : 2 * ρ ≤ 2 * η) L) (by positivity)).trans_eq (by
            rw [mul_pow, ← mul_assoc, mul_comm (η ^ (k - L)), mul_assoc, ← pow_add,
              Nat.sub_add_cancel hLk])).trans ?_
        exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hLk)
          (by positivity)).trans_eq (mul_pow 2 η k).symm
      · rw [Nat.sub_eq_zero_of_le hkL.le, pow_zero, one_mul]
        exact (pow_le_pow_left₀ (by positivity) (by linarith : 2 * ρ ≤ 2 * η) L).trans
          (pow_le_pow_of_le_one (by positivity) h2η hkL.le)
  have hexpect : D.expect (fun x => (∑ S ∈ F, (termIndicator S x - q ^ w)) ^ p) ≤
      ((F.card : ℝ) * q ^ w) ^ p * (1 / 2 : ℝ) ^ p :=
    calc
      D.expect (fun x => (∑ S ∈ F, (termIndicator S x - q ^ w)) ^ p)
        = ∑ A : Fin p → ↥F,
            D.expect (fun x => ∏ j : Fin p, (termIndicator (A j).val x - q ^ w)) := by
          rw [D.expect_congr (g₂ := fun x => ∑ A : Fin p → ↥F,
              ∏ j : Fin p, (termIndicator (A j).val x - q ^ w)) fun x => by
              rw [← sum_coe_sort F (fun S => termIndicator S x - q ^ w)]
              simpa only [prod_const, card_univ, Fintype.card_fin] using
                Fintype.prod_sum (fun (_ : Fin p) (S : ↥F) => termIndicator S.val x - q ^ w),
            D.expect_sum]
      _ ≤ ((q ^ w) ^ p * 4 ^ p) * ∑ A : Fin p → ↥F,
            η ^ (k - ∑ j, tupleOverlap (fun i => (A i).val) j) *
              (q⁻¹) ^ (∑ j, tupleOverlap (fun i => (A i).val) j) := by
          rw [mul_sum]
          refine sum_le_sum fun A _ => (le_abs_self _).trans ?_
          obtain ⟨hL_ge, hb⟩ := depPartition_overlap_bounds hD hq0 hq1 hε0 (hεw.trans (by linarith))
            hpw (fun j => (A j).val) (fun j => hunif (A j).val (A j).property)
          have heps := (pow_le_pow_left₀ (by positivity) hεw
            ((depPartition (fun j => (A j).val)).parts.filter fun B => B.card = 1).card).trans
            (pow_le_pow_of_le_one hη_pos.le (by linarith) (by
              have := card_singletons_ge (depPartition (fun j => (A j).val))
              omega : k - ∑ j, tupleOverlap (fun i => (A i).val) j ≤ _))
          rw [← mul_assoc]
          exact hb.trans (by gcongr)
      _ ≤ ((q ^ w) ^ p * 4 ^ p) * ((F.card : ℝ) ^ p * 2 ^ p * (2 * η) ^ k) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = ((F.card : ℝ) * q ^ w) ^ p * (128 * η) ^ k := by
          simp only [p, pow_mul, mul_pow]
          rw [show (128 : ℝ) ^ k = (4 ^ 2) ^ k * (2 ^ 2) ^ k * 2 ^ k by
            rw [← mul_pow, ← mul_pow]
            norm_num]
          ring
      _ ≤ ((F.card : ℝ) * q ^ w) ^ p * (1 / 4 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
            (by
              unfold η pseudoIndepEpsConst
              norm_num) k) (by positivity)
      _ = ((F.card : ℝ) * q ^ w) ^ p * (1 / 2 : ℝ) ^ p := by
          simp only [p, pow_mul]
          norm_num
  have hμp : 0 < ((F.card : ℝ) * q ^ w) ^ p :=
    pow_pos (mul_pos (Nat.cast_pos.mpr (card_pos.mpr hFne)) (pow_pos hq0 w)) p
  exact (prob_not_dnfSatisfies_le_expect_pow_div D hFne w k hq0).trans
    ((div_le_div_of_nonneg_right hexpect hμp.le).trans_eq (mul_div_cancel_left₀ _ hμp.ne'))

/-- **Theorem 2.3 (Spread lemma for pseudo-independent distributions)**
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Theorem 2.3): on `2 * w ≤ t` and
`2 * w ≤ pseudoIndepEpsConst * (r * q)`,
`Pr_{x ∼ D}[¬ dnfSatisfies F x] ≤ Real.exp (-spreadExpConst * min (t / w) (r * q / w))`. -/
theorem spread_miss_prob_le_of_pseudoIndependent
    {D : FinDist ℝ (α → Bool)} {t w : ℕ} {r q ε : ℝ} {F : Finset (Finset α)}
    (hFne : F.Nonempty) (hw : 1 ≤ w) (hunif : ∀ S ∈ F, S.card = w) (hsp : Cslib.IsSpread r F)
    (hD : IsPseudoIndependent D t ε q) (hq0 : 0 < q) (hq1 : q ≤ 1) (hε0 : 0 ≤ ε)
    (hε : ε ≤ pseudoIndepEpsConst / (w : ℝ))
    (hwt : 2 * w ≤ t) (hrq : 2 * (w : ℝ) ≤ pseudoIndepEpsConst * (r * q)) :
    D.prob (fun x => ¬ dnfSatisfies F x) ≤
      exp (-spreadExpConst * min ((t : ℝ) / (w : ℝ)) (r * q / (w : ℝ))) := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr : 1 < r := by
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
    have hrq_ge : (1024 : ℝ) ≤ r * q := by
      unfold pseudoIndepEpsConst at hrq
      linarith
    nlinarith
  have hr0 : 0 < r := zero_lt_one.trans hr
  set M := min ((t : ℝ) / (w : ℝ)) (pseudoIndepEpsConst * (r * q / (w : ℝ)))
  set k : ℕ := ⌊M / 2⌋₊
  have hM2 : 2 ≤ M := le_min ((le_div_iff₀ hw_pos).mpr (by exact_mod_cast hwt))
    (by
      rw [mul_div_assoc', le_div_iff₀ hw_pos]
      exact hrq)
  have h2k_le : (2 * k : ℝ) ≤ M := by linarith [Nat.floor_le (by linarith : 0 ≤ M / 2)]
  have hpw : 2 * k * w ≤ t := by
    exact_mod_cast (le_div_iff₀ hw_pos).mp (h2k_le.trans (min_le_left _ _))
  have hratio : (2 * k * w : ℝ) ≤ pseudoIndepEpsConst * (q * r) := by
    have h1 := mul_le_mul_of_nonneg_right (h2k_le.trans (min_le_right _ _)) hw_pos.le
    linarith [show pseudoIndepEpsConst * (r * q / (w : ℝ)) * (w : ℝ) =
      pseudoIndepEpsConst * (q * r) by rw [mul_assoc, div_mul_cancel₀ _ hw_pos.ne', mul_comm r q]]
  have h2k_ge : M / 2 ≤ 2 * (k : ℝ) := by
    by_cases hM4 : M < 4
    · linarith [show (1 : ℝ) ≤ (k : ℝ) by
        exact_mod_cast Nat.le_floor (by
          norm_num
          linarith : ((1 : ℕ) : ℝ) ≤ M / 2)]
    · linarith [Nat.lt_floor_add_one (M / 2)]
  have hlog2 : (1 / 2 : ℝ) < log 2 := by linarith [Real.log_two_gt_d9]
  have hmin0 : 0 ≤ min ((t : ℝ) / (w : ℝ)) (r * q / (w : ℝ)) :=
    le_min (by positivity) (by positivity)
  have hmin_le : pseudoIndepEpsConst * min ((t : ℝ) / (w : ℝ)) (r * q / (w : ℝ)) ≤ M :=
    le_min ((mul_le_mul_of_nonneg_right
      (by
        unfold pseudoIndepEpsConst
        norm_num : pseudoIndepEpsConst ≤ 1) hmin0).trans
      (by linarith [min_le_left ((t : ℝ) / (w : ℝ)) (r * q / (w : ℝ))]))
      (mul_le_mul_of_nonneg_left (min_le_right _ _) pseudoIndepEpsConst_pos.le)
  have h1 := ((mul_le_mul_of_nonneg_right
    (by
      unfold spreadExpConst pseudoIndepEpsConst
      linarith : spreadExpConst ≤ (log 2 / 2) * pseudoIndepEpsConst) hmin0).trans_eq
    (by ring)).trans (mul_le_mul_of_nonneg_left hmin_le (by linarith : 0 ≤ log 2 / 2))
  have h2 := mul_le_mul_of_nonneg_left h2k_ge (by linarith : 0 ≤ log 2)
  refine (spread_miss_prob_le_half_pow hFne hunif hsp hD hr0 hq0 hq1 hε0
    ((le_div_iff₀ hw_pos).mp hε) hpw hratio).trans ?_
  rw [show (1 / 2 : ℝ) = exp (-log 2) by
      rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 2), one_div], ← exp_natCast_mul]
  exact exp_le_exp.mpr (by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith)

/-- **Theorem 2.3 (`t`-wise independent specialization)**. -/
theorem spread_miss_prob_le_of_kWiseIndependent
    {D : FinDist ℝ (α → Bool)} {t w : ℕ} {r q : ℝ} {F : Finset (Finset α)}
    (hFne : F.Nonempty) (hw : 1 ≤ w) (hunif : ∀ S ∈ F, S.card = w) (hsp : Cslib.IsSpread r F)
    (hD : IsKWiseIndependent D t q)
    (hwt : 2 * w ≤ t) (hrq : 2 * (w : ℝ) ≤ pseudoIndepEpsConst * (r * q)) :
    D.prob (fun x => ¬ dnfSatisfies F x) ≤
      exp (-spreadExpConst * min ((t : ℝ) / (w : ℝ)) (r * q / (w : ℝ))) := by
  have ⟨hq_nn, hq1, _⟩ := hD
  have hq0 : 0 < q := lt_of_le_of_ne hq_nn fun hq => by
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
    rw [← hq, mul_zero, mul_zero] at hrq
    linarith
  exact spread_miss_prob_le_of_pseudoIndependent hFne hw hunif hsp hD.toPseudoIndependent_zero
    hq0 hq1 le_rfl (div_nonneg pseudoIndepEpsConst_pos.le (Nat.cast_nonneg w)) hwt hrq

/-- **Corollary 2.11 / Theorem 1.1 (Derandomized Robust Sunflower Lemma for Pseudo-Independent
Distributions)** ([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Cor. 2.11, Thm. 1.1;
for `0 < δ ≤ 1 / 2`). -/
theorem exists_distRobustSunflower_of_pseudoIndependent
    {D : FinDist ℝ (α → Bool)} {t w : ℕ} {r q ε δ : ℝ} {F : Finset (Finset α)}
    (hw : 1 ≤ w) (hunif : ∀ A ∈ F, A.card = w) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_exp : exp (-sunflowerExpConst * (r * q / (w : ℝ))) ≤ δ)
    (ht : (w : ℝ) * log (1 / δ) / sunflowerExpConst ≤ (t : ℝ))
    (hε0 : 0 ≤ ε) (hε : ε ≤ pseudoIndepEpsConst / (w : ℝ))
    (hD : IsPseudoIndependent D t ε q) (hlarge : r ^ w ≤ (F.card : ℝ)) :
    ∃ S ⊆ F, ∃ K : Finset α, IsDistRobustSunflower D δ S K := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < sunflowerExpConst := sunflowerExpConst_pos
  have hlog_ge : (1 / 2 : ℝ) < log (1 / δ) := by
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 2)
      ((le_div_iff₀ hδ0).mpr (by linarith : (2 : ℝ) * δ ≤ 1)), Real.log_two_gt_d9]
  have hrq_lb : log (1 / δ) / sunflowerExpConst ≤ r * q / (w : ℝ) := by
    have hle := Real.log_le_log (exp_pos _) hδ_exp
    rw [Real.log_exp] at hle
    rw [div_le_iff₀ hθ_pos, one_div, Real.log_inv]
    linarith
  have ht_lb : log (1 / δ) / sunflowerExpConst ≤ (t : ℝ) / (w : ℝ) := by
    rw [le_div_iff₀ hw_pos, div_mul_eq_mul_div, mul_comm (log (1 / δ))]
    exact ht
  have hbig : (2048 : ℝ) < log (1 / δ) / sunflowerExpConst := by
    rw [lt_div_iff₀ hθ_pos]
    unfold sunflowerExpConst
    linarith
  have hrq_gt : 2048 * (w : ℝ) < r * q := (lt_div_iff₀ hw_pos).mp (hbig.trans_le hrq_lb)
  have hr : 1 < r := by
    have hw1 : (1 : ℝ) ≤ (w : ℝ) := Nat.one_le_cast.mpr hw
    nlinarith
  obtain ⟨K, hKlt, hSne, hKiff, hKnot, hpet_unif, hpet_sp⟩ :=
    exists_maximal_realSpread_link hw hunif hr hlarge
  set S := F.filter (K ⊆ ·)
  set P := S.image (· \ K)
  set w' := w - K.card
  have hw'_pos : (0 : ℝ) < (w' : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw'_le : (w' : ℝ) ≤ (w : ℝ) := Nat.cast_le.mpr (Nat.sub_le w K.card)
  have hmiss := spread_miss_prob_le_of_pseudoIndependent (hSne.image (· \ K)) (by omega) hpet_unif
    hpet_sp hD hq0 hq1 hε0
    (hε.trans (div_le_div_of_nonneg_left pseudoIndepEpsConst_pos.le hw'_pos hw'_le))
    (by exact_mod_cast (by
      linarith [(le_div_iff₀ hw_pos).mp (by linarith : (2 : ℝ) ≤ (t : ℝ) / (w : ℝ))] :
      (2 * w' : ℝ) ≤ (t : ℝ)))
    (by
      unfold pseudoIndepEpsConst
      linarith)
  have hexp_le : exp (-spreadExpConst * min ((t : ℝ) / (w' : ℝ)) (r * q / (w' : ℝ))) ≤ δ ^ 2 := by
    have hmin_ge : log (1 / δ) / sunflowerExpConst ≤ min ((t : ℝ) / (w' : ℝ)) (r * q / (w' : ℝ)) :=
      le_min (ht_lb.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg t) hw'_pos hw'_le))
        (hrq_lb.trans (div_le_div_of_nonneg_left (mul_nonneg (zero_lt_one.trans hr).le hq0.le)
          hw'_pos hw'_le))
    rw [show δ ^ 2 = exp (-(2 * log (1 / δ))) by
      rw [show -(2 * log (1 / δ)) = ((2 : ℕ) : ℝ) * (-log (1 / δ)) by
          push_cast
          ring,
        exp_natCast_mul, exp_neg, exp_log (one_div_pos.mpr hδ0), one_div, inv_inv]]
    have hmul := mul_le_mul_of_nonneg_left hmin_ge spreadExpConst_pos.le
    rw [show spreadExpConst * (log (1 / δ) / sunflowerExpConst) = 2 * log (1 / δ) by
      rw [show spreadExpConst = 2 * sunflowerExpConst by
        unfold spreadExpConst sunflowerExpConst
        norm_num]
      field_simp [hθ_pos.ne']] at hmul
    exact exp_le_exp.mpr (by linarith)
  exact ⟨S, filter_subset _ F, K, hSne, hKiff, hKnot,
    by linarith [(hmiss.trans hexp_le).trans_lt (by nlinarith : δ ^ 2 < δ),
      D.prob_compl (dnfSatisfies P)]⟩

/-- **Corollary 2.11 (`t`-wise independent specialization)**
([CavalarFabrisMukhopadhyaySrinivasanYehudayoff2026], Cor. 2.11, Thm. 1.1; for `0 < δ ≤ 1 / 2`). -/
theorem exists_distRobustSunflower_of_kWiseIndependent
    {D : FinDist ℝ (α → Bool)} {t w : ℕ} {r q δ : ℝ} {F : Finset (Finset α)}
    (hw : 1 ≤ w) (hunif : ∀ A ∈ F, A.card = w)
    (hδ0 : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hδ_exp : exp (-sunflowerExpConst * (r * q / (w : ℝ))) ≤ δ)
    (ht : (w : ℝ) * log (1 / δ) / sunflowerExpConst ≤ (t : ℝ))
    (hD : IsKWiseIndependent D t q) (hlarge : r ^ w ≤ (F.card : ℝ)) :
    ∃ S ⊆ F, ∃ K : Finset α, IsDistRobustSunflower D δ S K := by
  have ⟨hq_nn, hq1, _⟩ := hD
  have hq0 : 0 < q := lt_of_le_of_ne hq_nn fun hq => by
    rw [← hq, mul_zero, zero_div, mul_zero, exp_zero] at hδ_exp
    linarith
  exact exists_distRobustSunflower_of_pseudoIndependent hw hunif hq0 hq1 hδ0 hδ_half hδ_exp ht
    le_rfl (div_nonneg pseudoIndepEpsConst_pos.le (Nat.cast_nonneg w))
    hD.toPseudoIndependent_zero hlarge

end MainTheorems

/-! ### 5. Automation API and Asymptotic Non-Vacuity Witnesses -/

section NonVacuityAndAPI

open scoped Cslib.SetFamily

private example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (D : FinDist ℝ (α → Bool)) (g : (S → Bool) → ℝ) :
    (bernoulliDist p hp0 hp1).pmf true = p ∧
      (bernoulliDist p hp0 hp1).pmf false = 1 - p ∧
      (coordMarginal S D).expect g = D.expect fun x => g fun i : S => x i.val := by
  simp

private example {α : Type*} [DecidableEq α] {s : ℕ} (S T : Finset α) (x : α → Bool)
    (A : Fin (s + 1) → Finset α) (u v : Fin (s + 1)) :
    ¬ dnfSatisfies (∅ : Finset (Finset α)) x ∧
      (dnfSatisfies ({S} : Finset (Finset α)) x ↔ ∀ a ∈ S, x a = true) ∧
      (dnfSatisfies (insert T {S}) x ↔ (∀ a ∈ T, x a = true) ∨ ∀ a ∈ S, x a = true) ∧
      termIndicator (∅ : Finset α) x = 1 ∧
      ((depGraph A).Adj u v ↔ u ≠ v ∧ (A u ∩ A v).Nonempty) ∧
      tupleOverlap A 0 = 0 := by
  simp

private example (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliDist p hp0 hp1).pmf true + (bernoulliDist p hp0 hp1).pmf false = 1 := by
  grind

private example {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α)
    (D : FinDist ℝ (α → Bool)) (g : (S → Bool) → ℝ) :
    (coordMarginal S D).expect g = D.expect fun x => g fun i : S => x i.val := by
  grind

private example {α : Type*} [DecidableEq α] (S T : Finset α) (x : α → Bool)
    (h : ∀ a ∈ S, x a = true) :
    dnfSatisfies ({S} : Finset (Finset α)) x ∧ dnfSatisfies (insert T {S}) x := by
  grind

private example {α : Type*} (S : Finset α) (x : α → Bool) (h : ∀ a ∈ S, x a = true) :
    termIndicator (∅ : Finset α) x = 1 ∧ termIndicator S x = 1 ∧
      0 ≤ termIndicator S x ∧ termIndicator S x ≤ 1 := by
  grind

private example {α : Type*} (S : Finset α) (x : α → Bool) (h : ¬ ∀ a ∈ S, x a = true) :
    termIndicator S x = 0 := by
  grind

private example {α : Type*} [DecidableEq α] {s : ℕ} (A : Fin (s + 1) → Finset α)
    (u v j : Fin (s + 1)) (huv : u ≠ v) (hne : (A u ∩ A v).Nonempty) :
    (depGraph A).Adj u v ∧ tupleOverlap A 0 = 0 ∧ tupleOverlap A j ≤ (A j).card := by
  grind

private example {α : Type*} [DecidableEq α] (w : ℕ) {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε)
    (A₁ : Fin 1 → Finset α) (A₂ : Fin 2 → Finset α) :
    momentBound w q ε A₁ = q ^ w * (2 * ε * w) ∧
      momentBound w q ε A₂ = (q ^ w) ^ 2 * 4 ^ 2 * (q⁻¹) ^ (∑ j : Fin 2, tupleOverlap A₂ j) ∧
      0 ≤ momentBound w q ε A₁ ∧ 0 ≤ momentBound w q ε A₂ := by
  grind

private theorem isSpread_graphFamily {w M : ℕ} (hM : 0 < M) :
    Cslib.IsSpread (M : ℝ) (Cslib.Sunflower.graphFamily (Fin w) (Fin M)) := by
  intro T
  rw [Cslib.Sunflower.card_graphFamily, Fintype.card_fin, Fintype.card_fin]
  by_cases hfunc : Set.InjOn (Prod.fst : Fin w × Fin M → Fin w) T
  · set S : Finset (Fin w) := T.image Prod.fst
    have hST : S.card = T.card := card_image_of_injOn hfunc
    have hTle : T.card ≤ w := hST ▸ (card_le_univ S).trans_eq (Fintype.card_fin w)
    let rest : Finset (Fin w) := univ \ S
    have hrest : rest.card = w - T.card := by
      rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hST]
    have hcard_le : ((Cslib.Sunflower.graphFamily (Fin w) (Fin M)).filter (T ⊆ ·)).card ≤
        M ^ (w - T.card) := by
      have hfin : Fintype.card (rest → Fin M) = M ^ (w - T.card) := by
        rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hrest]
      rw [← hfin, ← card_univ]
      classical
      let φ : Finset (Fin w × Fin M) → (rest → Fin M) := fun A i =>
        if h : ∃ f : Fin w → Fin M, Cslib.Sunflower.functionGraph f = A then
          Classical.choose h i.val
        else ⟨0, hM⟩
      refine card_le_card_of_injOn φ (fun _ _ => mem_univ _) fun A₁ hA₁ A₂ hA₂ heq => ?_
      obtain ⟨hA₁F, hTA₁⟩ := mem_filter.mp hA₁
      obtain ⟨hA₂F, hTA₂⟩ := mem_filter.mp hA₂
      have hex₁ := Cslib.Sunflower.mem_graphFamily.mp hA₁F
      have hex₂ := Cslib.Sunflower.mem_graphFamily.mp hA₂F
      rw [← Classical.choose_spec hex₁, ← Classical.choose_spec hex₂]
      refine congrArg Cslib.Sunflower.functionGraph (funext fun i => ?_)
      by_cases hiS : i ∈ S
      · obtain ⟨p, hpT, rfl⟩ := mem_image.mp hiS
        have hp₁ := Cslib.Sunflower.mem_functionGraph.mp
          ((Classical.choose_spec hex₁).symm ▸ hTA₁ hpT)
        have hp₂ := Cslib.Sunflower.mem_functionGraph.mp
          ((Classical.choose_spec hex₂).symm ▸ hTA₂ hpT)
        exact hp₁.trans hp₂.symm
      · have hval := congrFun heq ⟨i, mem_sdiff.mpr ⟨mem_univ i, hiS⟩⟩
        simp only [φ, hex₁, hex₂, ↓reduceDIte] at hval
        exact hval
    exact_mod_cast (Nat.mul_le_mul_left (M ^ T.card) hcard_le).trans_eq
      (by rw [← pow_add, Nat.add_sub_of_le hTle])
  · rw [filter_eq_empty_iff.mpr fun A hAF hTA => by
        obtain ⟨f, rfl⟩ := Cslib.Sunflower.mem_graphFamily.mp hAF
        exact hfunc fun p hp q hq hfst =>
          Prod.ext hfst ((Cslib.Sunflower.mem_functionGraph.mp (hTA hp)).symm.trans
            ((congrArg f hfst).trans (Cslib.Sunflower.mem_functionGraph.mp (hTA hq)))),
      card_empty, Nat.cast_zero, mul_zero]
    positivity

private noncomputable def perturbedMixDist (w M : ℕ) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    FinDist ℝ (Fin w × Fin M → Bool) :=
  let Dlo := productBernoulliDist (fun _ : Fin w × Fin M => (1 / 2 : ℝ) * (1 - ε))
    (fun _ => by nlinarith) (fun _ => by nlinarith)
  let Dhi := productBernoulliDist (fun _ : Fin w × Fin M => (1 / 2 : ℝ) * (1 + ε))
    (fun _ => by nlinarith) (fun _ => by nlinarith)
  Dlo.mix Dhi (1 / 2) (by norm_num) (by norm_num)

private theorem isPseudoIndependent_perturbedMixDist (w M t : ℕ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsPseudoIndependent (perturbedMixDist w M ε hε0 hε1) t ε (1 / 2) :=
  (isPseudoIndependent_productBernoulli _ _ _ (fun _ => ⟨le_rfl, by linarith⟩) t).mix
    (isPseudoIndependent_productBernoulli _ _ _ (fun _ => ⟨by linarith, le_rfl⟩) t)
    (by norm_num) (by norm_num)

private theorem not_isKWiseIndependent_two_perturbedMixDist {w M : ℕ} (hw : 1 ≤ w) (hM : 2 ≤ M)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ IsKWiseIndependent (perturbedMixDist w M ε hε0.le hε1) 2 (1 / 2) := by
  intro hkw
  let a : Fin w × Fin M := (⟨0, by omega⟩, ⟨0, by omega⟩)
  let b : Fin w × Fin M := (⟨0, by omega⟩, ⟨1, by omega⟩)
  have hab : a ≠ b := fun h =>
    Nat.zero_ne_one (congrArg (fun p : Fin w × Fin M => p.2.val) h)
  let S : Finset (Fin w × Fin M) := {a, b}
  have hScard : S.card = 2 := card_pair hab
  have hprob_kw : (perturbedMixDist w M ε hε0.le hε1).prob (fun x => ∀ i : S, x i.val = true) =
      (1 / 4 : ℝ) := by
    have h :=
      ((isKWiseIndependent_iff_prob _ 2 (1 / 2)).mp hkw).right.right S hScard.le (fun _ => true)
    simp only [↓reduceIte, prod_const, card_univ, Fintype.card_coe, hScard] at h
    linarith [show ((1 / 2 : ℝ) ^ 2) = 1 / 4 by norm_num]
  have hprob_eq_expect : ∀ D : FinDist ℝ (Fin w × Fin M → Bool),
      D.prob (fun x => ∀ i : S, x i.val = true) =
        (coordMarginal S D).expect (restrictTermIndicator S S) := fun D => by
    classical
    rw [coordMarginal_expect, FinDist.prob, FinDist.expect]
    refine sum_congr rfl fun x _ => ?_
    simp only [restrictTermIndicator, mul_ite, mul_one, mul_zero]
    exact ite_congr (propext ⟨fun h i _ => h i, fun h i => h i i.property⟩)
      (fun _ => rfl) (fun _ => rfl)
  have hprod_val : ∀ (c : ℝ) {hc0 : 0 ≤ c} {hc1 : c ≤ 1},
      (coordMarginal S (productBernoulliDist (fun _ : Fin w × Fin M => c) (fun _ => hc0)
        (fun _ => hc1))).expect (restrictTermIndicator S S) = c ^ 2 := fun c _ _ => by
    rw [coordMarginal_productBernoulliDist, productBernoulliDist_expect_conj]
    have hall : (univ : Finset S).filter (fun i => i.val ∈ S) = univ :=
      filter_true_of_mem fun i _ => i.property
    rw [hall, prod_const, card_univ, Fintype.card_coe, hScard]
  have hprob_mix : (perturbedMixDist w M ε hε0.le hε1).prob (fun x => ∀ i : S, x i.val = true) =
      (1 / 4 : ℝ) * (1 + ε ^ 2) := by
    rw [hprob_eq_expect, coordMarginal_expect]
    unfold perturbedMixDist
    rw [FinDist.expect_mix, ← coordMarginal_expect, ← coordMarginal_expect,
      hprod_val ((1 / 2 : ℝ) * (1 - ε)) (hc0 := by nlinarith) (hc1 := by nlinarith),
      hprod_val ((1 / 2 : ℝ) * (1 + ε)) (hc0 := by nlinarith) (hc1 := by nlinarith)]
    ring
  nlinarith [sq_pos_of_pos hε0]

private theorem nonvacuity_sunflower_params {w : ℕ} (hw : 1 ≤ w) :
    let M : ℕ := 2 ^ 16 * w
    let t : ℕ := 2 ^ 14 * w
    let ε : ℝ := pseudoIndepEpsConst / (w : ℝ)
    (Cslib.Sunflower.graphFamily (Fin w) (Fin M)).Nonempty ∧
      (∀ A ∈ Cslib.Sunflower.graphFamily (Fin w) (Fin M), A.card = w) ∧
      2 ≤ M ∧
      2 * w ≤ t ∧
      0 < ε ∧
      ε ≤ 1 ∧
      2 * (w : ℝ) ≤ pseudoIndepEpsConst * ((M : ℝ) * (1 / 2)) ∧
      exp (-sunflowerExpConst * ((M : ℝ) * (1 / 2) / (w : ℝ))) ≤ (1 / 4 : ℝ) ∧
      (w : ℝ) * log (1 / (1 / 4 : ℝ)) / sunflowerExpConst ≤ (t : ℝ) ∧
      (M : ℝ) ^ w ≤ ((Cslib.Sunflower.graphFamily (Fin w) (Fin M)).card : ℝ) := by
  intro M t ε
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM2 : 2 ≤ M := by
    dsimp only [M]
    omega
  have hwt : 2 * w ≤ t := by
    dsimp only [t]
    omega
  have hMcast : (M : ℝ) = 65536 * (w : ℝ) := by
    dsimp only [M]
    push_cast
    ring
  have htcast : (t : ℝ) = 16384 * (w : ℝ) := by
    dsimp only [t]
    push_cast
    ring
  refine ⟨card_pos.mp ?_, fun A hA => ?_, hM2, hwt,
    div_pos pseudoIndepEpsConst_pos hw_pos,
    (div_le_one hw_pos).mpr ((by
        unfold pseudoIndepEpsConst
        norm_num : pseudoIndepEpsConst ≤ 1).trans (Nat.one_le_cast.mpr hw)),
    by
      rw [hMcast]
      unfold pseudoIndepEpsConst
      linarith,
    ?_, ?_, ?_⟩
  · rw [Cslib.Sunflower.card_graphFamily, Fintype.card_fin, Fintype.card_fin]
    exact pow_pos (by omega) w
  · simpa only [Fintype.card_fin] using Cslib.Sunflower.card_of_mem_graphFamily hA
  · have hexp_arg : -sunflowerExpConst * ((M : ℝ) * (1 / 2) / (w : ℝ)) = -8 := by
      rw [hMcast]
      unfold sunflowerExpConst
      field_simp [hw_pos.ne']
      norm_num
    rw [hexp_arg, exp_neg, show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [add_one_le_exp (8 : ℝ)])
  · have hlog4 : log (1 / (1 / 4 : ℝ)) ≤ 2 := by
      rw [show (1 / (1 / 4 : ℝ)) = (2 : ℝ) ^ (2 : ℕ) by norm_num, log_pow, Nat.cast_ofNat]
      linarith [Real.log_two_lt_d9]
    rw [htcast]
    unfold sunflowerExpConst
    linarith [mul_le_mul_of_nonneg_left hlog4 hw_pos.le]
  · rw [Cslib.Sunflower.card_graphFamily, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast le_rfl

/-- Asymptotic non-vacuity of Theorem 2.3 (`spread_miss_prob_le_of_pseudoIndependent`) on a
genuinely non-`2`-wise-independent `(t, ε)`-pseudo-independent distribution for every `w ≥ 1`. -/
private example (w : ℕ) (hw : 1 ≤ w) :
    let M : ℕ := 2 ^ 16 * w
    let t : ℕ := 2 ^ 14 * w
    let ε : ℝ := pseudoIndepEpsConst / (w : ℝ)
    ∃ (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1),
      ¬ IsKWiseIndependent (perturbedMixDist w M ε hε0 hε1) 2 (1 / 2) ∧
      (perturbedMixDist w M ε hε0 hε1).prob
        (fun x => ¬ dnfSatisfies (Cslib.Sunflower.graphFamily (Fin w) (Fin M)) x) ≤
        exp (-spreadExpConst * min ((t : ℝ) / (w : ℝ)) ((M : ℝ) * (1 / 2) / (w : ℝ))) := by
  intro M t ε
  obtain ⟨hFne, hunif, hM2, hwt, hε0_pos, hε1, hrq, -, -, -⟩ := nonvacuity_sunflower_params hw
  exact ⟨hε0_pos.le, hε1,
    not_isKWiseIndependent_two_perturbedMixDist hw hM2 hε0_pos hε1,
    spread_miss_prob_le_of_pseudoIndependent hFne hw hunif
      (isSpread_graphFamily (by omega))
      (isPseudoIndependent_perturbedMixDist w M t hε0_pos.le hε1) (by norm_num) (by norm_num)
      hε0_pos.le le_rfl hwt hrq⟩

/-- Asymptotic non-vacuity of Theorem 2.3 (`spread_miss_prob_le_of_kWiseIndependent`) under the
uniform product distribution for every `w ≥ 1`. -/
private example (w : ℕ) (hw : 1 ≤ w) :
    let M : ℕ := 2 ^ 16 * w
    let t : ℕ := 2 ^ 14 * w
    (productBernoulliDist (fun _ : Fin w × Fin M => (1 / 2 : ℝ))
      (fun _ => by norm_num) (fun _ => by norm_num)).prob
      (fun x => ¬ dnfSatisfies (Cslib.Sunflower.graphFamily (Fin w) (Fin M)) x) ≤
      exp (-spreadExpConst * min ((t : ℝ) / (w : ℝ)) ((M : ℝ) * (1 / 2) / (w : ℝ))) := by
  intro M t
  obtain ⟨hFne, hunif, hM2, hwt, -, -, hrq, -, -, -⟩ := nonvacuity_sunflower_params hw
  exact spread_miss_prob_le_of_kWiseIndependent hFne hw hunif
    (isSpread_graphFamily (by omega))
    (isKWiseIndependent_productBernoulli (1 / 2) (by norm_num) (by norm_num) t) hwt hrq

/-- Asymptotic non-vacuity of Corollary 2.11 (`exists_distRobustSunflower_of_pseudoIndependent`)
on a genuinely non-`2`-wise-independent distribution with `δ = 1 / 4` for every `w ≥ 1`. -/
private example (w : ℕ) (hw : 1 ≤ w) :
    let M : ℕ := 2 ^ 16 * w
    let ε : ℝ := pseudoIndepEpsConst / (w : ℝ)
    ∃ (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (S : Finset (Finset (Fin w × Fin M)))
      (K : Finset (Fin w × Fin M)),
      ¬ IsKWiseIndependent (perturbedMixDist w M ε hε0 hε1) 2 (1 / 2) ∧
      S ⊆ Cslib.Sunflower.graphFamily (Fin w) (Fin M) ∧
        IsDistRobustSunflower (perturbedMixDist w M ε hε0 hε1) (1 / 4) S K := by
  intro M ε
  obtain ⟨-, hunif, hM2, -, hε0_pos, hε1, -, hδ_exp, ht, hlarge⟩ :=
    nonvacuity_sunflower_params hw
  obtain ⟨S, hSF, K, hRS⟩ := exists_distRobustSunflower_of_pseudoIndependent hw hunif
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hδ_exp ht hε0_pos.le le_rfl
    (isPseudoIndependent_perturbedMixDist w M (2 ^ 14 * w) hε0_pos.le hε1) hlarge
  exact ⟨hε0_pos.le, hε1, S, K,
    not_isKWiseIndependent_two_perturbedMixDist hw hM2 hε0_pos hε1, hSF, hRS⟩

/-- Asymptotic non-vacuity of Corollary 2.11 (`exists_distRobustSunflower_of_kWiseIndependent`)
under the uniform product distribution with `δ = 1 / 4` for every `w ≥ 1`. -/
private example (w : ℕ) (hw : 1 ≤ w) :
    let M : ℕ := 2 ^ 16 * w
    ∃ S ⊆ Cslib.Sunflower.graphFamily (Fin w) (Fin M), ∃ K : Finset (Fin w × Fin M),
      IsDistRobustSunflower
        (productBernoulliDist (fun _ : Fin w × Fin M => (1 / 2 : ℝ))
          (fun _ => by norm_num) (fun _ => by norm_num))
        (1 / 4) S K := by
  intro M
  obtain ⟨-, hunif, -, -, -, -, -, hδ_exp, ht, hlarge⟩ := nonvacuity_sunflower_params hw
  exact exists_distRobustSunflower_of_kWiseIndependent hw hunif
    (by norm_num) (by norm_num) hδ_exp ht
    (isKWiseIndependent_productBernoulli (1 / 2) (by norm_num) (by norm_num) (2 ^ 14 * w)) hlarge

end NonVacuityAndAPI

end Cslib.SetFamily
