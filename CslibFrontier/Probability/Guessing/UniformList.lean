/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.BitString
import CslibFrontier.Foundations.Data.BitString.WordsOfLength
import CslibFrontier.Probability.Guessing.Leakage
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Guessing bounds for uniform bit strings

Bounds the probability of guessing a uniform `n`-bit word from a `d`-bit hint, specializing
`Cslib.Probability.PMF.tsum_mul_apply_le_card_mul` to `BitString.uniformList`.

## Main results

* `Cslib.Probability.PMF.tsum_uniformList_mul_apply_le`: guessing a uniform `n`-bit word `w` from a
  `d`-bit hint `hint w` succeeds with probability at most `(2 : ℝ≥0∞) ^ d * (1 / 2 ^ n)`.
* `Cslib.Probability.PMF.bind_uniformList_apply_true_le_of_unique`: if a continuation can output
  `true` for at most one `n`-bit word `target x`, running `dist` followed by
  `BitString.uniformList n` outputs `true` with probability at most `1 / 2 ^ n`.
* `Cslib.Probability.PMF.toOuterMeasure_uniformList_mem_list_le`: a uniform `n`-bit string lands in
  a target list `targets` with probability at most `targets.length * (1 / 2 ^ n)`.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Guessing a uniform `n`-bit word `w` from a `d`-bit hint `hint w` succeeds with probability at
most `2 ^ d / 2 ^ n` in `ℝ≥0∞`. -/
theorem tsum_uniformList_mul_apply_le {n d : ℕ} (hint : List Bool → List Bool)
    (hhint : ∀ w : List Bool, w.length = n → (hint w).length = d)
    (guess : List Bool → PMF (List Bool)) :
    ∑' w, BitString.uniformList n w * guess (hint w) w ≤ (2 : ℝ≥0∞) ^ d * (1 / 2 ^ n) := by
  let hint' (w : List Bool) : List Bool := if w.length = n then hint w else List.replicate d false
  have hsum :
      ∑' w, BitString.uniformList n w * guess (hint w) w =
        ∑' w, BitString.uniformList n w * guess (hint' w) w := by
    refine tsum_congr fun w => ?_
    by_cases hw : BitString.uniformList n w = 0
    · simp [hw]
    · have hmem : w ∈ (BitString.uniformList n).support := hw
      simp only [hint', BitString.length_of_mem_support_uniformList hmem, ↓reduceIte]
  rw [hsum]
  refine (PMF.tsum_mul_apply_le_card_mul (BitString.uniformList n)
    (BitString.uniformList_apply_le n) hint' (BitString.wordsOfLength d) (fun w => ?_)
    guess).trans ?_
  · dsimp only [hint']
    split_ifs with hw
    · exact BitString.mem_wordsOfLength.mpr (hhint w hw)
    · exact BitString.mem_wordsOfLength.mpr List.length_replicate
  · gcongr
    exact_mod_cast (BitString.card_wordsOfLength d).le

/-- If a continuation `f x k` outputs `true` for at most one `n`-bit word `k = target x` across
every first-stage outcome `x`, then sampling `dist` followed by `BitString.uniformList n` outputs
`true` with probability at most `(1 : ℝ≥0∞) / 2 ^ n`. -/
theorem bind_uniformList_apply_true_le_of_unique {α : Type*} (dist : PMF α) (n : ℕ)
    (f : α → List Bool → PMF Bool) (target : α → List Bool)
    (huniq : ∀ x ∈ dist.support, ∀ k ∈ (BitString.uniformList n).support,
      k ≠ target x → f x k true = 0) :
    (dist.bind fun x => (BitString.uniformList n).bind (f x)) true ≤ (1 : ℝ≥0∞) / 2 ^ n := by
  refine bind_apply_le_on_support dist fun x hx => ?_
  refine (bind_apply_mono_on_support (BitString.uniformList n)
    (g := fun k => PMF.pure (decide (target x = k))) true fun k hk => ?_).trans ?_
  · by_cases heq : target x = k
    · simpa [heq] using PMF.coe_le_one (f x k) true
    · simp only [huniq x hx k hk (Ne.symm heq), heq, decide_false, PMF.pure_apply]
      exact zero_le
  · rw [bind_pure_decide_eq_apply_true]
    exact BitString.uniformList_apply_le n (target x)

/-- **Preimage / target-hitting union bound**: a uniform `n`-bit string lands in a list `targets`
of candidate strings with probability at most `targets.length * (1 / 2 ^ n)`. -/
theorem toOuterMeasure_uniformList_mem_list_le (n : ℕ) (targets : List (List Bool)) :
    (BitString.uniformList n).toOuterMeasure {y | y ∈ targets} ≤
      (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
  calc (BitString.uniformList n).toOuterMeasure {y | y ∈ targets}
      ≤ (BitString.uniformList n).toOuterMeasure (targets.toFinset : Set (List Bool)) :=
        (BitString.uniformList n).toOuterMeasure.mono fun _ hy => List.mem_toFinset.mpr hy
    _ ≤ (targets.toFinset.card : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) :=
        BitString.toOuterMeasure_uniformList_finset_le n targets.toFinset
    _ ≤ (targets.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / 2 ^ n) := by
        gcongr
        exact_mod_cast List.toFinset_card_le targets

end Cslib.Probability.PMF
