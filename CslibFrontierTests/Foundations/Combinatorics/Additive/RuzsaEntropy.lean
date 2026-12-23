/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Combinatorics.Additive.BalogSzemerediGowers
import CslibFrontier.Foundations.Combinatorics.Additive.RuzsaEntropy
-- `import all` so `#print axioms` resolves Mathlib's private `dist_nonneg'` leaked through
-- `PseudoMetricSpace.edist` under `backward.privateInPublic` in Lean 4.38.
import all Mathlib.Topology.MetricSpace.Pseudo.Defs -- shake: keep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Downstream tests for `RuzsaEntropy`

Plain-`import` client tests exercising
`CslibFrontier.Foundations.Combinatorics.Additive.RuzsaEntropy`:

* Subgroup `{0, 2} ⊆ ZMod 4`: exact additive energy `8`, Gowers `U²` fourth power `1 / 8`,
  and combinatorial Ruzsa distance `0`;
* Non-subgroup `{0, 1} ⊆ ZMod 5`: exact additive energy `6 < 8`, exact entropic Ruzsa distance
  `1 / 2`, exact combinatorial Ruzsa distance `log₂(3 / 2) > 0`, and strict double separation
  `log₂(4 / 3) < 1 / 2 = d[U_A; U_A] < log₂(3 / 2) = d(A, A)`;
* Concrete `Fin 2 → ZMod 2` witnesses for the combinatorial Ruzsa triangle inequality and
  combinatorial/entropic translation invariance;
* Singleton and empty-set boundary witnesses (`d({a}, {b}) = 0`, `E[∅, A] = 0`, `d(∅, A) = 0`);
* `#guard_msgs` standard-axiom (`propext`, `Classical.choice`, `Quot.sound`) checks.
-/

namespace CslibFrontierTests.Foundations.Combinatorics.Additive.RuzsaEntropy

open Cslib.Combinatorics.Additive Cslib.Fourier Finset
open Cslib.Probability.PMF (entropy entropy_eq_sum uniformOfFinset collisionProbability)
open Cslib.Probability.RuzsaTriangle (ruzsaDist)
open scoped Pointwise _root_.Combinatorics.Additive

/-! ### 1. Subgroup witness `{0, 2} ⊆ ZMod 4` and Gowers `U²` identity -/

private def z4Even : Finset (ZMod 4) := {0, 2}

private def z4EvenSub : AddSubgroup (ZMod 4) where
  carrier := {x : ZMod 4 | x = 0 ∨ x = 2}
  zero_mem' := Or.inl rfl
  add_mem' := by
    intro a b ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  neg_mem' := by
    intro a ha
    rcases ha with rfl | rfl <;> decide

private lemma z4Even_coe_eq : (z4Even : Set (ZMod 4)) = (z4EvenSub : Set (ZMod 4)) := by
  ext x
  simp [z4Even, z4EvenSub]

example : E[z4Even, z4Even] = 8 := by
  rw [addEnergy_subgroup z4EvenSub z4Even_coe_eq]
  decide

example : combRuzsaDist z4Even z4Even = 0 :=
  combRuzsaDist_subgroup z4EvenSub z4Even_coe_eq

example : gowersNorm 2 (Set.indicator (z4Even : Set (ZMod 4)) 1) ^ 4 = (1 : ℝ) / 8 := by
  rw [gowersNorm_two_indicator_pow_four, addEnergy_subgroup z4EvenSub z4Even_coe_eq]
  have hcard : z4Even.card = 2 := by decide
  have hG : Fintype.card (ZMod 4) = 4 := ZMod.card 4
  rw [hcard, hG]
  norm_num

example : (8 : ℂ) =
    (64 : ℂ) * gowersNormPow 2 (Set.indicator (z4Even : Set (ZMod 4)) 1) := by
  have hE : E[z4Even, z4Even] = 8 := by
    rw [addEnergy_subgroup z4EvenSub z4Even_coe_eq]
    decide
  have h := addEnergy_eq_card_cube_mul_gowersNormPow_two z4Even
  rw [hE, ZMod.card 4] at h
  norm_num at h ⊢
  exact h

/-! ### 2. Non-subgroup `{0, 1} ⊆ ZMod 5` and strict double separation -/

private def z5Pair : Finset (ZMod 5) := {0, 1}

private lemma z5Pair_nonempty : z5Pair.Nonempty := ⟨0, by decide⟩

private lemma z5Pair_energy : E[z5Pair, z5Pair] = 6 := by
  rw [Cslib.addEnergy_eq_sum_sub_sq]
  decide

example : E[z5Pair, z5Pair] < z5Pair.card ^ 3 := by
  rw [z5Pair_energy]
  decide

private lemma z5Pair_combRuzsaDist :
    combRuzsaDist z5Pair z5Pair = Real.logb 2 ((3 : ℝ) / 2) := by
  have hsub : (z5Pair - z5Pair).card = 3 := by decide
  have hcard : z5Pair.card = 2 := by decide
  rw [combRuzsaDist_eq, hsub, hcard]
  have hsq : Real.sqrt ((2 : ℝ) * 2) = 2 := by
    rw [Real.sqrt_mul_self (by norm_num)]
  rw [show ((2 : ℕ) : ℝ) = (2 : ℝ) by norm_num, show ((3 : ℕ) : ℝ) = (3 : ℝ) by norm_num, hsq]

example : 0 < combRuzsaDist z5Pair z5Pair := by
  rw [z5Pair_combRuzsaDist]
  exact Real.logb_pos (by norm_num) (by norm_num)

private lemma z5Pair_convSub_apply (z : ZMod 5) :
    (convSub (uniformOfFinset z5Pair z5Pair_nonempty)
        (uniformOfFinset z5Pair z5Pair_nonempty) z).toReal =
      if z = 0 then (1 : ℝ) / 2 else if z = 1 ∨ z = 4 then (1 : ℝ) / 4 else 0 := by
  rw [convSub_uniformOfFinset_apply z5Pair_nonempty z5Pair_nonempty z,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hcard : z5Pair.card = 2 := by decide
  rw [hcard]
  have hz : z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
    revert z
    decide
  rcases hz with rfl | rfl | rfl | rfl | rfl
  · have hc : #{p ∈ z5Pair ×ˢ z5Pair | p.1 - p.2 = (0 : ZMod 5)} = 2 := by decide
    rw [hc]
    norm_num
  · have hc : #{p ∈ z5Pair ×ˢ z5Pair | p.1 - p.2 = (1 : ZMod 5)} = 1 := by decide
    rw [hc, ite_eq_right (by decide), ite_eq_left (Or.inl rfl)]
    norm_num
  · have hc : #{p ∈ z5Pair ×ˢ z5Pair | p.1 - p.2 = (2 : ZMod 5)} = 0 := by decide
    rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)]
    norm_num
  · have hc : #{p ∈ z5Pair ×ˢ z5Pair | p.1 - p.2 = (3 : ZMod 5)} = 0 := by decide
    rw [hc, ite_eq_right (by decide), ite_eq_right (by decide)]
    norm_num
  · have hc : #{p ∈ z5Pair ×ˢ z5Pair | p.1 - p.2 = (4 : ZMod 5)} = 1 := by decide
    rw [hc, ite_eq_right (by decide), ite_eq_left (Or.inr rfl)]
    norm_num

private lemma zmod5_univ : (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} := by
  decide

private lemma entropy_z5Pair : entropy (uniformOfFinset z5Pair z5Pair_nonempty) = 1 := by
  rw [entropy_eq_sum]
  have hcard : z5Pair.card = 2 := by decide
  have hval : ∀ a : ZMod 5, (uniformOfFinset z5Pair z5Pair_nonempty a).toReal =
      if a ∈ z5Pair then (1 : ℝ) / 2 else 0 := fun a => by
    rw [Cslib.Probability.PMF.uniformOfFinset_apply, hcard]
    split_ifs <;> norm_num
  have hsum :
      (∑ a : ZMod 5, Real.negMulLog (uniformOfFinset z5Pair z5Pair_nonempty a).toReal) =
        Real.log 2 := by
    simp_rw [hval]
    rw [zmod5_univ]
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ZMod 5) ∈ z5Pair by decide, show (1 : ZMod 5) ∈ z5Pair by decide,
      show (2 : ZMod 5) ∉ z5Pair by decide, show (3 : ZMod 5) ∉ z5Pair by decide,
      show (4 : ZMod 5) ∉ z5Pair by decide,
      show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
      show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
      show (1 : ZMod 5) ≠ 2 by decide, show (1 : ZMod 5) ≠ 3 by decide,
      show (1 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide,
      show (2 : ZMod 5) ≠ 4 by decide, show (3 : ZMod 5) ≠ 4 by decide,
      or_self, not_false_eq_true, ↓reduceIte,
      Real.negMulLog, Real.log_zero, mul_zero, neg_zero, add_zero, one_div, Real.log_inv]
    ring
  rw [hsum, div_self (Real.log_pos (by norm_num)).ne']

private lemma z5Pair_ruzsaDist :
    ruzsaDist (uniformOfFinset z5Pair z5Pair_nonempty)
      (uniformOfFinset z5Pair z5Pair_nonempty) = (1 : ℝ) / 2 := by
  rw [ruzsaDist, ← convSub_eq_map_prod]
  have hH_conv :
      entropy (convSub (uniformOfFinset z5Pair z5Pair_nonempty)
        (uniformOfFinset z5Pair z5Pair_nonempty)) = (3 : ℝ) / 2 := by
    rw [entropy_eq_sum]
    have hsum :
        (∑ a : ZMod 5, Real.negMulLog (convSub (uniformOfFinset z5Pair z5Pair_nonempty)
            (uniformOfFinset z5Pair z5Pair_nonempty) a).toReal) =
          ((3 : ℝ) / 2) * Real.log 2 := by
      simp_rw [z5Pair_convSub_apply]
      rw [zmod5_univ]
      have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
        norm_num
      simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
        show (0 : ZMod 5) ≠ 1 by decide, show (0 : ZMod 5) ≠ 2 by decide,
        show (0 : ZMod 5) ≠ 3 by decide, show (0 : ZMod 5) ≠ 4 by decide,
        show (1 : ZMod 5) ≠ 0 by decide, show (1 : ZMod 5) ≠ 2 by decide,
        show (1 : ZMod 5) ≠ 3 by decide, show (1 : ZMod 5) ≠ 4 by decide,
        show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide,
        show (2 : ZMod 5) ≠ 3 by decide, show (2 : ZMod 5) ≠ 4 by decide,
        show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
        show (3 : ZMod 5) ≠ 4 by decide, show (4 : ZMod 5) ≠ 0 by decide,
        or_self, not_false_eq_true, true_or, or_true, ↓reduceIte,
        Real.negMulLog, Real.log_zero, mul_zero, neg_zero, one_div, Real.log_inv, hlog4]
      ring
    rw [hsum, mul_div_cancel_right₀ _ (Real.log_pos (by norm_num)).ne']
  rw [hH_conv, entropy_z5Pair]
  ring

/-- Strict separation `d[U_A; U_A] < d(A, A)` on `A = {0, 1} ⊆ ZMod 5`. -/
example :
    ruzsaDist (uniformOfFinset z5Pair z5Pair_nonempty)
      (uniformOfFinset z5Pair z5Pair_nonempty) < combRuzsaDist z5Pair z5Pair := by
  rw [z5Pair_ruzsaDist, z5Pair_combRuzsaDist,
    Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)]
  have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 < ((3 : ℝ) / 2) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]

/-- Strict separation on the Gowers `U²` lower bound on `A = {0, 1} ⊆ ZMod 5`:
`log₂((|A|/|G|)³ / ‖1_A‖_{U²}⁴) = log₂(4/3) < 1/2 = d[U_A; U_A]`. -/
example :
    Real.logb 2 (((z5Pair.card : ℝ) / (Fintype.card (ZMod 5) : ℝ)) ^ 3 /
        gowersNorm 2 (Set.indicator (z5Pair : Set (ZMod 5)) 1) ^ 4) <
      ruzsaDist (uniformOfFinset z5Pair z5Pair_nonempty)
        (uniformOfFinset z5Pair z5Pair_nonempty) := by
  rw [z5Pair_ruzsaDist, gowersNorm_two_indicator_pow_four, z5Pair_energy]
  have hcard : z5Pair.card = 2 := by decide
  have hG : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  rw [hcard, hG]
  have hsimp : (((2 : ℕ) : ℝ) / ((5 : ℕ) : ℝ)) ^ 3 / (((6 : ℕ) : ℝ) / ((5 : ℕ) : ℝ) ^ 3) =
      (4 : ℝ) / 3 := by
    norm_num
  rw [hsimp, Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  have hsq : ((4 : ℝ) / 3) ^ 2 < ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 2)), ← Real.rpow_mul (by norm_num)]
    norm_num
  nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) ((1 : ℝ) / 2)]

example :
    collisionProbability (convSub (uniformOfFinset z5Pair z5Pair_nonempty)
        (uniformOfFinset z5Pair z5Pair_nonempty)) = (3 : ℝ) / 8 := by
  rw [collisionProbability_convSub_uniformOfFinset z5Pair_nonempty z5Pair_nonempty, z5Pair_energy]
  have hcard : z5Pair.card = 2 := by decide
  rw [hcard]
  norm_num

/-! ### 3. Boolean group `Fin 2 → ZMod 2` triangle inequality and translation invariance -/

private abbrev V2 := Fin 2 → ZMod 2

private def vA : Finset V2 := {![0, 0], ![1, 0]}
private def vB : Finset V2 := {![0, 0], ![0, 1], ![1, 0]}
private def vC : Finset V2 := {![0, 1], ![1, 1]}

private lemma vA_ne : vA.Nonempty := ⟨![0, 0], by decide⟩
private lemma vB_ne : vB.Nonempty := ⟨![0, 0], by decide⟩
private lemma vC_ne : vC.Nonempty := ⟨![0, 1], by decide⟩

example : combRuzsaDist vA vC ≤ combRuzsaDist vA vB + combRuzsaDist vB vC :=
  combRuzsaDist_triangle vA_ne vB_ne vC_ne

example : combRuzsaDist ((![1, 1] : V2) +ᵥ vA) ((![0, 1] : V2) +ᵥ vB) = combRuzsaDist vA vB :=
  combRuzsaDist_vadd ![1, 1] ![0, 1] vA vB

example :
    ruzsaDist ((uniformOfFinset vA vA_ne).map ((![1, 1] : V2) + ·))
        ((uniformOfFinset vB vB_ne).map ((![0, 1] : V2) + ·)) =
      ruzsaDist (uniformOfFinset vA vA_ne) (uniformOfFinset vB vB_ne) :=
  ruzsaDist_translate _ _ ![1, 1] ![0, 1]

/-! ### 4. Singleton and empty-set boundaries -/

example : combRuzsaDist ({1} : Finset (ZMod 5)) ({3} : Finset (ZMod 5)) = 0 :=
  combRuzsaDist_singleton_singleton (1 : ZMod 5) (3 : ZMod 5)

example : combRuzsaDist ({0} : Finset (ZMod 5)) z5Pair = (1 : ℝ) / 2 := by
  rw [combRuzsaDist_singleton_left 0 z5Pair_nonempty]
  have hcard : z5Pair.card = 2 := by decide
  rw [hcard]
  norm_num

example : E[(∅ : Finset (ZMod 4)), z4Even] = 0 := Finset.addEnergy_empty_left z4Even

example : combRuzsaDist (∅ : Finset (ZMod 4)) z4Even = 0 := by
  rw [combRuzsaDist_eq]
  simp

/-! ### 5. Axiom audits (std-3 only) -/

/-- info: 'Cslib.addEnergy_eq_sum_sub_sq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.addEnergy_eq_sum_sub_sq

/-- info: 'Cslib.Combinatorics.Additive.addEnergy_le_card_mul_card_mul_min' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.addEnergy_le_card_mul_card_mul_min

/-- info: 'Cslib.Combinatorics.Additive.le_card_sub_mul_addEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.le_card_sub_mul_addEnergy

/-- info: 'Cslib.Combinatorics.Additive.addEnergy_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.addEnergy_subgroup

/-- info: 'Cslib.Combinatorics.Additive.addEnergy_eq_card_cube_mul_gowersNormPow_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.addEnergy_eq_card_cube_mul_gowersNormPow_two

/-- info: 'Cslib.Combinatorics.Additive.gowersNorm_two_indicator_pow_four' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.gowersNorm_two_indicator_pow_four

/-- info: 'Cslib.Combinatorics.Additive.combRuzsaDist_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.combRuzsaDist_triangle

/-- info: 'Cslib.Combinatorics.Additive.combRuzsaDist_subgroup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.combRuzsaDist_subgroup

/-- info: 'Cslib.Combinatorics.Additive.neg_logb_collisionProbability_le_entropy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.neg_logb_collisionProbability_le_entropy

/-- info: 'Cslib.Combinatorics.Additive.ruzsaDist_uniformOfFinset_le_combRuzsaDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.ruzsaDist_uniformOfFinset_le_combRuzsaDist

/-- info: 'Cslib.Combinatorics.Additive.logb_addEnergy_le_ruzsaDist_uniformOfFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.logb_addEnergy_le_ruzsaDist_uniformOfFinset

/-- info: 'Cslib.Combinatorics.Additive.logb_gowersNorm_two_le_ruzsaDist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Combinatorics.Additive.logb_gowersNorm_two_le_ruzsaDist

end CslibFrontierTests.Foundations.Combinatorics.Additive.RuzsaEntropy
