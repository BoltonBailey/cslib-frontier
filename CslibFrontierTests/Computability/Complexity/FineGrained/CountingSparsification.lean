/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.FineGrained.CountingSparsification
public import CslibFrontierTests.Computability.Complexity.FineGrained.CountingSparsifyPolyTime

/-!
# Tests for depth-first counting-sparsification search

Concrete execution trace and edge-case tests for `Cslib.Complexity.CountingSparsify` and
`Cslib.Logic.PL.ClauseSet.Sparsification.CountingBranchingRule`:
* Step-by-step stack and accumulator trace of `CountingSparsify.step` on `flowerWithTautology`
  (showing the `2 ^ (n - ψ.numVars)` unused-variable weighting on the unit heart leaf
  `[[(0, true)]]` contributing `2 ^ (3 - 1) * 1 = 4` and the 3-unit petal/negated-heart leaf
  contributing `2 ^ (3 - 3) * 1 = 1` for a total of `5 = flowerWithTautology.modelCount`);
* Full `CountingSparsify.search` evaluation on `flowerWithTautology`, the empty formula `[]` (at
  `k = 0` and `k = 2`), the empty-clause formula `[[]]`, and formulas exceeding width `k`.
-/

public section

namespace Cslib.Complexity.Tests

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification

/-! ### 1. Step-by-step trace of `CountingSparsify.step` on `flowerWithTautology` -/

/-- Step-by-step trace on `flowerWithTautology`: initial state (`n = 3` declared variables, stack
containing the nontautological normal form of the 2-clause flower, accumulator `0`), step 1
(popping the non-sparse flower into its `false` and `true` children), step 2 (popping the sparse
`false` child weighted by `2 ^ (3 - 1) * 1 = 4`), and step 3 (popping the sparse `true` child
weighted by `2 ^ (3 - 3) * 1 = 1` for a total of `5`). -/
example :
    CountingSparsify.init 2 flowerWithTautology =
      (3, ([[[(0, true), (1, true)], [(0, true), (2, false)]]], 0)) ∧
    CountingSparsify.step 2 2 CNF.modelCount (CountingSparsify.init 2 flowerWithTautology) =
      (3, ([[[(0, true)]], [[(1, true)], [(2, false)], [(0, false)]]], 0)) ∧
    (CountingSparsify.step 2 2 CNF.modelCount)^[2]
        (CountingSparsify.init 2 flowerWithTautology) =
      (3, ([[[(1, true)], [(2, false)], [(0, false)]]], 4)) ∧
    (CountingSparsify.step 2 2 CNF.modelCount)^[3]
        (CountingSparsify.init 2 flowerWithTautology) =
      (3, ([], 5)) :=
  ⟨by decide, by decide, by decide, by decide⟩

/-! ### 2. Full `CountingSparsify.search` evaluation and edge cases -/

/-- `CountingSparsify.search` recovers all `5` satisfying assignments of `flowerWithTautology` on
its `3` occurring variables, handles `[]` at `k = 0` and `k = 2` and `[[]]`, and rejects a 3-CNF
clause under the `k = 2` width guard. -/
example :
    CountingSparsify.search 2 2 2 2 CNF.modelCount flowerWithTautology = 5 ∧
    CountingSparsify.search 2 2 2 2 CNF.modelCount flowerWithTautology =
      flowerWithTautology.modelCount ∧
    CountingSparsify.search 2 2 0 1 CNF.modelCount ([] : CNF ℕ) = 1 ∧
    CountingSparsify.search 2 2 2 1 CNF.modelCount ([] : CNF ℕ) = 1 ∧
    CountingSparsify.search 2 2 2 1 CNF.modelCount ([[]] : CNF ℕ) = 0 ∧
    CountingSparsify.search 2 2 2 1 CNF.modelCount [[(0, true), (1, true), (2, true)]] = 0 := by
  decide

/-! ### 3. Non-vacuity witness for `CountingTreeBound` at width `K = 1` -/

/-- At width `K = 1`, every `CountingNormalized 1` formula is already sparse because no clause of
width `≤ 1` can strictly contain a nonempty heart (`1 ≤ H.card < c ≤ 1`). Consequently the only leaf
word is `[]`, witnessing `CountingTreeBound M 1 B L_coeff` unconditionally. -/
theorem countingTreeBound_one {M : ℕ} (hM : 1 ≤ M) (B L_coeff : ℕ) :
    CountingSparsify.CountingTreeBound M 1 B L_coeff hM le_rfl := by
  intro ψ declared _
  have hsparse : ClauseSet.Sparsification.Sparse (countingThreshold M) ψ.val.toClauseSet := by
    intro c H hH
    obtain ⟨D, hD⟩ := hH.flower_nonempty (one_le_countingThreshold hM)
    have hDcard : D.card ≤ 1 :=
        ψ.property.card_le D (ClauseSet.Sparsification.flower_subset _ _ _ hD)
    have hDc : D.card = c := (ClauseSet.Sparsification.mem_flower.mp hD).2.1
    have := hH.1
    have := hH.2.1
    omega
  refine ⟨fun w hw => ?_, fun W hW => ?_⟩
  · cases w with
    | nil => simp
    | cons b u => exact absurd hsparse hw.1
  · have hsub : W ⊆ {[]} := fun w hw => by
      rw [Finset.mem_singleton]
      cases w with
      | nil => rfl
      | cons b u => exact absurd hsparse (hW _ hw).1
    calc W.card ≤ ({[]} : Finset (List Bool)).card := Finset.card_le_card hsub
      _ = 1 := Finset.card_singleton []
      _ ≤ 2 ^ (declared.card / B + 1) := Nat.one_le_two_pow

example (φ : CNF ℕ) (hφ : ∀ c ∈ φ, c.length ≤ 1) :
    CountingSparsify.search 2 1 1 1 CNF.modelCount φ = φ.modelCount :=
  CountingSparsify.search_eq_modelCount (by omega) (by omega) (by omega) le_rfl
    (countingTreeBound_one (by omega) 1 1) (fun _ _ _ => rfl) hφ

/-- The shared width follows the encoding of the leaf. The empty leaf gives an incorrect
answer exactly on the two-bit prefix `[false, false]`. -/
example :
    let width (ψ : CNF ℕ) := (encCNF ψ).length + 2
    let V (p : CNF ℕ × List Bool) :=
      if p.1 = [] then (p.2.any id).toNat else p.1.modelCount
    let n := CountingSparsify.nodeBound 1 1 [] + 2
    (acceptCount (fun p => decide (0 < CountingSparsify.search 2 1 1 1
      (fun ψ => V (ψ, p.2.take (width ψ))) p.1) != decide (0 < p.1.modelCount)) [] n : ℝ) ≤
      (1 / 2 : ℝ) * (2 : ℝ) ^ n := by
  intro width V n
  have h := CountingSparsify.acceptCount_search_pos_error_le (M := 2) (K := 1)
    (φ := []) (B := 1) (L_coeff := 1) (by decide) le_rfl le_rfl le_rfl
    (countingTreeBound_one (by decide) 1 1) (by simp) V width n
    (ε := 1 / 4) (by norm_num) (fun ψ _ _ _ _ _ henc => ⟨Nat.add_le_add_right henc 2, by
      by_cases hψ : ψ = []
      · subst ψ
        have hc : acceptCount (fun p => decide (0 < V p) != decide (0 < p.1.modelCount))
            [] (width []) = 1 := by decide
        have hw : width [] = 2 := by decide
        rw [hc, hw]
        norm_num
      · have hz : acceptCount (fun p => decide (0 < V p) != decide (0 < p.1.modelCount))
            ψ (width ψ) = 0 := acceptCount_eq_zero_iff.mpr fun _ => by simp [V, hψ]
        rw [hz, Nat.cast_zero]
        positivity⟩)
  convert h using 1
  change (1 / 2 : ℝ) * (2 : ℝ) ^ n = (2 : ℝ) ^ (1 : ℕ) * ((1 / 4 : ℝ) * (2 : ℝ) ^ n)
  ring

-- On the all-false two-bit prefix, the leaf counter overestimates by one.
example :
    let φ : CNF ℕ := [[(0, true)]]
    let V (p : CNF ℕ × List Bool) :=
      if p.2.any id then p.1.modelCount else p.1.modelCount + 1
    (acceptCount (fun p => CountingSparsify.search 2 1 1 2
      (fun ψ => V (ψ, p.2.take 2)) p.1 != p.1.modelCount) φ 3 : ℝ) ≤ 4 := by
  intro φ V
  let bad (p : CNF ℕ × List Bool) := !(p.2.any id)
  have hbad : acceptCount bad [] 2 = 1 := by decide
  have hleaf (ψ : CNF ℕ) : acceptCount (fun p => V p != p.1.modelCount) ψ 2 = 1 := by
    rw [acceptCount_congr (W := bad) (fun w => ?_) 2]
    · exact hbad
    · change ((if w.any id then ψ.modelCount else ψ.modelCount + 1) != ψ.modelCount) =
        !(w.any id)
      cases w.any id <;> simp
  have h := CountingSparsify.acceptCount_search_error_le (M := 2) (K := 1)
    (φ := φ) (B := 2) (L_coeff := 1) (by decide) le_rfl le_rfl le_rfl
    (countingTreeBound_one (by decide) 2 1) (by simp [φ]) V (fun _ => 2) 3
    (ε := 1 / 4) (by norm_num) (fun ψ _ _ _ _ _ _ => ⟨by decide, by
      rw [hleaf]
      norm_num⟩)
  have hvars : φ.numVars = 1 := by decide
  norm_num [hvars] at h
  exact_mod_cast h

end Cslib.Complexity.Tests
