/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (addition to `Cslib/Probability/PMF.lean`)

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.SupportTsum

/-!
# Boolean distributions and Boolean predicates

The masses of `true` and `false` under a Boolean distribution sum to one
(`apply_true_add_apply_false`, and `toReal_true_add_toReal_false` in real-valued units), so its
`true`-mass determines the law (`ext_bool`). Pushing a distribution forward along Boolean
predicates (`PMF.map`), the `true`-mass is monotone under pointwise implication on the support
(`map_true_mono`), satisfies union bounds
(`map_true_le_add`, and `map_true_le_sum` over a finite index set with its `List.range` instance
`map_any_range_true_le_sum`), is the expectation of the predicate's indicator (`map_apply_true`),
is complemented by negation (`map_not_true`), and the probability that the predicate disagrees with
its value at a point is the distance from that value (`toReal_toOuterMeasure_setOf_ne`).

## Main results

* `Cslib.Probability.PMF.apply_true_add_apply_false`,
  `Cslib.Probability.PMF.toReal_true_add_toReal_false`,
  `Cslib.Probability.PMF.toReal_false_eq_one_sub`,
  `Cslib.Probability.PMF.toReal_true_eq_one_sub`: Boolean outcome masses.
* `Cslib.Probability.PMF.ext_bool`: a Boolean law is determined by its `true`-mass.
* `Cslib.Probability.PMF.map_true_mono`, `Cslib.Probability.PMF.map_true_le_add`,
  `Cslib.Probability.PMF.map_true_le_sum`, `Cslib.Probability.PMF.map_any_range_true_le_sum`,
  `Cslib.Probability.PMF.map_apply_true`, `Cslib.Probability.PMF.map_not_true`: monotonicity,
  union bounds, indicator expectations and complementation for Boolean predicates pushed forward
  along `PMF.map`.
* `Cslib.Probability.PMF.toReal_toOuterMeasure_setOf_ne`: the probability of disagreeing with the
  value at a point, as a distance.
* `Cslib.Probability.PMF.bind_and_apply_true`, `Cslib.Probability.PMF.bind_bind_and_apply`:
  product probability of two independent Boolean predicates (optionally conjoined with a fixed
  Boolean condition).
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

variable {α : Type*}

/-- The probabilities of `true` and `false` under a Boolean distribution sum to one. -/
theorem apply_true_add_apply_false (p : PMF Bool) : p true + p false = 1 := by
  rw [add_comm, ← tsum_bool, p.tsum_coe]

/-- The real-valued probabilities of `true` and `false` under a Boolean distribution sum to one. -/
theorem toReal_true_add_toReal_false (p : PMF Bool) :
    (p true).toReal + (p false).toReal = 1 := by
  simpa only [Fintype.sum_bool] using sum_toReal p

/-- The real-valued probability of `false` under a Boolean distribution is one minus the
probability of `true`. -/
theorem toReal_false_eq_one_sub (p : PMF Bool) :
    (p false).toReal = 1 - (p true).toReal :=
  eq_sub_of_add_eq' (toReal_true_add_toReal_false p)

/-- The real-valued probability of `true` under a Boolean distribution is one minus the
probability of `false`. -/
theorem toReal_true_eq_one_sub (p : PMF Bool) :
    (p true).toReal = 1 - (p false).toReal :=
  eq_sub_of_add_eq (toReal_true_add_toReal_false p)

/-- A Boolean probability mass function is determined by its mass at `true`. -/
theorem ext_bool {p q : PMF Bool} (h : p true = q true) : p = q := by
  apply PMF.ext
  intro b
  cases b
  · apply (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp
    rw [toReal_false_eq_one_sub, toReal_false_eq_one_sub, h]
  · exact h

/-- The `true`-mass of a Boolean predicate pushed forward along `p.map` is the expectation of its
indicator. -/
theorem map_apply_true (p : PMF α) (E : α → Bool) :
    (p.map E) true = ∑' a, p a * (if E a then 1 else 0) := by
  rw [PMF.map_apply]
  refine tsum_congr fun a => ?_
  cases E a <;> simp

/-- Pointwise implication on the support makes the mapped `true`-mass monotone. -/
theorem map_true_mono (p : PMF α) {E F : α → Bool}
    (h : ∀ a ∈ p.support, E a = true → F a = true) :
    (p.map E) true ≤ (p.map F) true := by
  simp only [map_apply_true]
  refine tsum_mul_mono_support p fun a ha => ?_
  by_cases hE : E a = true
  · simp [hE, h a ha hE]
  · simp [hE]

/-- Union bound for two Boolean predicates pushed forward along `p.map`. -/
theorem map_true_le_add (p : PMF α) {E A B : α → Bool}
    (h : ∀ a ∈ p.support, E a = true → A a = true ∨ B a = true) :
    (p.map E) true ≤ (p.map A) true + (p.map B) true := by
  simp only [map_apply_true, ← tsum_add, ← mul_add]
  refine tsum_mul_mono_support p fun a ha => ?_
  by_cases hE : E a = true
  · rcases h a ha hE with hA | hB
    · rw [ite_eq_left hE, ite_eq_left hA]
      exact le_self_add
    · rw [ite_eq_left hE, ite_eq_left hB]
      exact le_add_self
  · simp [hE]

/-- Union bound over a finite family of Boolean predicates pushed forward along `p.map`: if every
possible outcome satisfying `E` satisfies some `F i` with `i ∈ s`, the `true`-mass of `E` is at most
the sum of the `true`-masses of the `F i`. -/
theorem map_true_le_sum {ι : Type*} (p : PMF α) (s : Finset ι) {E : α → Bool} {F : ι → α → Bool}
    (h : ∀ a ∈ p.support, E a = true → ∃ i ∈ s, F i a = true) :
    (p.map E) true ≤ ∑ i ∈ s, (p.map (F i)) true := by
  classical
  induction s using Finset.induction_on generalizing E with
  | empty =>
    refine (map_true_mono p (F := fun _ => false) fun a ha hE => ?_).trans (by simp [PMF.map_apply])
    obtain ⟨i, hi, -⟩ := h a ha hE
    exact absurd hi (Finset.notMem_empty i)
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    refine (map_true_le_add p (A := F j) (B := fun a => decide (∃ i ∈ s, F i a = true))
      fun a ha hE => ?_).trans
      (add_le_add le_rfl (ih (E := fun a => decide (∃ i ∈ s, F i a = true)) fun a _ hs => by
        simpa using hs))
    obtain ⟨i, hi, hF⟩ := h a ha hE
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact Or.inl hF
    · exact Or.inr (decide_eq_true ⟨i, hi, hF⟩)

/-- Union bound for `List.any` over `List.range K` pushed forward along `p.map`: the
`List.range` instance of `map_true_le_sum`. -/
theorem map_any_range_true_le_sum (p : PMF α) (K : ℕ) (F : ℕ → α → Bool) :
    (p.map (fun a => (List.range K).any (fun j => F j a))) true ≤
      ∑ j ∈ Finset.range K, (p.map (F j)) true :=
  map_true_le_sum p _ fun a _ ha => by simpa using ha

/-- Negating a Boolean predicate complements its `true`-mass in `ℝ≥0∞`. -/
theorem map_not_true (p : PMF α) (E : α → Bool) :
    (p.map (fun a => !E a)) true = 1 - (p.map E) true := by
  have hsum : (p.map (fun a => !E a)) true + (p.map E) true = 1 := by
    have h := (p.map E).tsum_coe
    rw [tsum_bool] at h
    have hnot : (p.map (fun a => !E a)) true = (p.map E) false := by
      rw [PMF.map_apply, PMF.map_apply]
      congr 1 with a : 1
      cases E a <;> simp
    rwa [hnot]
  exact ENNReal.eq_sub_of_add_eq
    (((PMF.coe_le_one _ _).trans_lt ENNReal.one_lt_top).ne) hsum

/-- The probability that a Boolean predicate `f` disagrees with its value at `w` is the distance
between the `true`-mass of `f` and the indicator of `f w`. -/
theorem toReal_toOuterMeasure_setOf_ne (p : PMF α) (f : α → Bool) (w : α) :
    (p.toOuterMeasure {a | f a ≠ f w}).toReal =
      |((p.map f) true).toReal - (if f w then 1 else 0)| := by
  have hset : {a | f a ≠ f w} = f ⁻¹' {!f w} := by
    ext a
    cases f w <;> simp
  rw [hset, ← PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply_singleton]
  cases f w
  · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, sub_zero]
    exact (abs_of_nonneg ENNReal.toReal_nonneg).symm
  · simp only [Bool.not_true, ↓reduceIte]
    rw [toReal_true_eq_one_sub, sub_sub_cancel_left, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]

/-- Two independent Boolean outcomes are both true with the product of their `true`-masses. -/
theorem bind_and_apply_true {α β : Type} (p : PMF α) (q : PMF β)
    (f : α → Bool) (g : β → Bool) :
    (p.bind fun a => q.bind fun b => PMF.pure (f a && g b)) true =
      (p.map f) true * (q.map g) true := by
  have hmap : (p.bind fun a => q.bind fun b => PMF.pure (f a && g b)) =
      (p.map f).bind fun u => (q.map g).bind fun v => PMF.pure (u && v) := by
    simp only [PMF.bind_map, Function.comp_def]
  rw [hmap]
  simp only [PMF.bind_apply, tsum_bool, PMF.pure_apply, Bool.and_false, Bool.and_true,
    Bool.true_eq_false, ite_false, ite_true, mul_zero, zero_add, mul_one]

/-- Two independent Boolean outcomes are both true, together with a fixed Boolean condition `d`,
with the product of their `true`-masses when `d = true` and `0` otherwise. -/
theorem bind_bind_and_apply {α β : Type} (p : PMF α) (q : PMF β)
    (f : α → Bool) (g : β → Bool) (d : Bool) :
    (p.bind fun a => q.bind fun b => PMF.pure (f a && g b && d)) true =
      if d then (p.map f) true * (q.map g) true else 0 := by
  cases d
  · simp only [Bool.and_false, PMF.bind_const, PMF.pure_apply, Bool.true_eq_false,
      Bool.false_eq_true, ite_false]
  · simpa only [Bool.and_true, ite_true] using bind_and_apply_true p q f g

end Cslib.Probability.PMF
