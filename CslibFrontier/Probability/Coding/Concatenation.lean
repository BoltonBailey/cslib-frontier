/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Code.Concatenation
public import CslibFrontier.Probability.Product
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Probability.Product.Event
import CslibFrontier.Probability.Product.Reindex
import CslibFrontier.Probability.Product.Resample
import CslibFrontier.Probability.Product.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Error bounds for concatenated codes on a memoryless channel

Given a transmitted word and a target message, the decoder first decodes the blocks independently
and then applies an outer decoder. The proofs use a union bound over sets of erroneous blocks.
Different transmitted symbols may have different error probabilities.

These steps toward [Roth2006], §12.5, pp. 378–381 assume an inner error bound and an
outer correction guarantee for a fixed transmitted word. Constructing codes that meet
these premises uniformly and proving the rate and complexity claims remain open (#5194).

## Main definitions

* `Cslib.Code.memorylessError` measures decoder failure for a fixed word and target.

## Main results

* `Cslib.Code.memorylessError_pure_eq_zero_iff` characterizes noiseless success.
* `Cslib.Code.memorylessError_concat_le_of_correct` counts sets of erroneous blocks.
* `Cslib.Code.memorylessError_concat_le_of_inner_exponent` transfers an inner error estimate.

## References

* [R. M. Roth, *Introduction to Coding Theory*][Roth2006], §12.5, pp. 378–381.
-/

public section

namespace Cslib.Code

open Cslib.Probability Finset

variable {ι κ A B Y M : Type*} [Fintype ι] [Fintype κ] [Finite Y]

/-- Probability of a wrong decision when sending the fixed word `c` through independent
uses of a channel with transition law `W`, and decoding with `D` to recover `m`. -/
@[expose] noncomputable def memorylessError (W : B → PMF Y) (c : ι → B) (D : (ι → Y) → M)
    (m : M) : ℝ :=
  ((PMF.pi (W ∘ c)).toOuterMeasure {y | D y ≠ m}).toReal

/-- The noiseless channel (crossover zero) has zero decoding error exactly when the
decoder returns the target on the uncorrupted word. -/
theorem memorylessError_pure_eq_zero_iff [Finite B] (c : ι → B) (D : (ι → B) → M) (m : M) :
    memorylessError PMF.pure c D m = 0 ↔ D c = m := by
  classical
  rw [memorylessError, Function.comp_def, PMF.pi_pure, PMF.toOuterMeasure_pure_apply]
  by_cases h : D c = m <;> simp [h]

variable [DecidableEq A] (W : B → PMF Y) (inner : A → κ → B) (c : ι → A)
    (D : (κ → Y) → A) (outer : (ι → A) → M) (m : M)

/-- Conditional step toward [Roth2006], (12.13), p. 380. If the outer decoder corrects
strictly fewer than `τ` wrong symbols, every failure contains some set of `τ` incorrectly
decoded blocks. A union bound over such sets uses just a common upper bound on each
block's error conditional on the transmitted word. -/
theorem memorylessError_concat_le_of_correct {τ : ℕ} {P : ℝ}
    (hinner : ∀ i, memorylessError W (inner (c i)) D (c i) ≤ P)
    (houter : ∀ z, hammingDist z c < τ → outer z = m) :
    memorylessError W (concat inner c) (fun y => outer (D ∘ Function.curry y)) m ≤
      (Fintype.card ι).choose τ * P ^ τ := by
  classical
  let μ (i : ι) := PMF.pi (W ∘ inner (c i))
  let bad (i : ι) := {y | D y ≠ c i}
  let fail := {y : ι → κ → Y | outer (D ∘ y) ≠ m}
  have hblocks : memorylessError W (concat inner c) (fun y => outer (D ∘ Function.curry y)) m =
      ((PMF.pi μ).toOuterMeasure fail).toReal := by
    have h := PMF.pi_map_curry (W ∘ concat inner c)
    change _ = PMF.pi μ at h
    rw [← h, PMF.toOuterMeasure_map_apply]
    rfl
  rw [hblocks, ← card_univ, ← card_powersetCard]
  refine PMF.toOuterMeasure_toReal_le_card_mul _ _ (fun (s : Finset ι) =>
    {y : ι → κ → Y | ∀ i : s, y i.val ∈ bad i.val}) ?_ ?_
  · intro y hy
    have h : τ ≤ hammingDist (D ∘ y) c := le_of_not_gt fun ht => hy (houter _ ht)
    obtain ⟨s, hsub, hcard⟩ := exists_subset_card_eq h
    exact ⟨s, mem_powersetCard.mpr ⟨subset_univ _, hcard⟩,
      fun i => (mem_filter.mp (hsub i.property)).2⟩
  · intro s hs
    have hcard := (mem_powersetCard.mp hs).2
    change ((PMF.pi μ).toOuterMeasure ((fun (y : ι → κ → Y) (i : s) => y i.val) ⁻¹'
      {z : s → κ → Y | ∀ i : s, z i ∈ bad i.val})).toReal ≤ _
    rw [← PMF.toOuterMeasure_map_apply, PMF.pi_map_comp_injective μ Subtype.val_injective,
      PMF.toOuterMeasure_pi_forall, ENNReal.toReal_prod, ← hcard, ← Fintype.card_coe,
      ← Finset.card_univ, ← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ => ENNReal.toReal_nonneg) fun i _ => hinner i

/-- Conditional step toward [Roth2006], (12.13), p. 380. We assume the inner error estimate
and correction of fewer than `δ N / 2` errors by the outer decoder. The non-strict bound
here is for one word. Roth takes the maximum over codewords and obtains a strict bound
from a strict inner estimate, with alphabet size `q` and inner exponent `E_q(p,r)`. -/
theorem memorylessError_concat_le_of_inner_exponent {q E δ : ℝ} (hq : 0 < q)
    (hδ : δ ∈ Set.Icc 0 1)
    (hinner : ∀ i, memorylessError W (inner (c i)) D (c i) ≤
      4 * q ^ (-(Fintype.card κ : ℝ) * E))
    (houter : ∀ z, (hammingDist z c : ℝ) < δ * Fintype.card ι / 2 → outer z = m) :
    memorylessError W (concat inner c) (fun y => outer (D ∘ Function.curry y)) m ≤
      4 ^ Fintype.card ι * q ^ (-(Fintype.card κ : ℝ) * Fintype.card ι * E * δ / 2) := by
  let n := Fintype.card κ
  let N := Fintype.card ι
  let t := δ * N / 2
  let P := min 1 (4 * q ^ (-(n : ℝ) * E))
  have hP : 0 < P := by
    unfold P
    positivity
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hδ.1 (Nat.cast_nonneg _)) (by norm_num)
  have hpow : P ^ ⌈t⌉₊ ≤ 2 ^ N * q ^ (-(n : ℝ) * N * E * δ / 2) := by
    calc
      _ ≤ P ^ t := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hP (min_le_left ..) (Nat.le_ceil t)
      _ ≤ (4 * q ^ (-(n : ℝ) * E)) ^ t := Real.rpow_le_rpow hP.le (min_le_right ..) ht
      _ = 2 ^ (2 * t) * q ^ (-(n : ℝ) * N * E * δ / 2) := by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hq.le,
          Real.rpow_mul (show (0 : ℝ) ≤ 2 by norm_num) 2 t]
        rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
        unfold t
        congr 2
        ring
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        unfold t
        linarith [mul_le_mul_of_nonneg_right hδ.2 (Nat.cast_nonneg (α := ℝ) N)]
  calc
    _ ≤ (N.choose ⌈t⌉₊ : ℝ) * P ^ ⌈t⌉₊ :=
      memorylessError_concat_le_of_correct W inner c D outer m
        (fun i => le_min (PMF.toOuterMeasure_toReal_le_one _ _) (hinner i))
        (fun z hz => houter z (Nat.lt_ceil.mp hz))
    _ ≤ 2 ^ N * (2 ^ N * q ^ (-(n : ℝ) * N * E * δ / 2)) :=
      mul_le_mul (by exact_mod_cast Nat.choose_le_two_pow N ⌈t⌉₊) hpow
        (by positivity) (by positivity)
    _ = _ := by
      rw [← mul_assoc, ← mul_pow]
      norm_num [N, n]

-- Send three copies of false and take a majority vote. Each received bit is
-- independently true with probability 1/4, so two errors cost at most 3/16.
private example :
    let W := fun _ : Bool => PMF.coin ⟨1 / 4, by norm_num, by norm_num⟩
    let vote := fun y : Fin 3 → Bool => (y 0 && y 1) || (y 0 && y 2) || (y 1 && y 2)
    memorylessError W (fun _ : Fin 3 × Unit => false)
      (fun y => vote fun i => y (i, ())) false ≤ 3 / 16 := by
  intro W vote
  have hi : ∀ _ : Fin 3, memorylessError W (fun _ : Unit => false) (fun y => y ()) false ≤
      1 / 4 := by
    intro _
    rw [memorylessError, show {y : Unit → Bool | y () ≠ false} = {y | y () = true} by
      ext y; simp, PMF.toOuterMeasure_pi_eq]
    norm_num [W, PMF.coin_apply_toReal]
  have ho : ∀ z : Fin 3 → Bool, hammingDist z (fun _ => false) < 2 → vote z = false := by
    unfold vote
    decide
  have h := memorylessError_concat_le_of_correct W (fun b _ => b)
    (fun _ : Fin 3 => false) (fun y : Unit → Bool => y ()) vote false hi ho
  norm_num [Nat.choose] at h
  exact h

end Cslib.Code
