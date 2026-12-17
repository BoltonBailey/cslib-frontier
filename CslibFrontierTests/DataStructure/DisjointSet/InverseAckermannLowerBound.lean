/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.DataStructure.DisjointSet.InverseAckermannLowerBound

/-!
# Regression and Non-Vacuity Tests for `DisjointSet.LowerBound`

Kernel-checked, strictly zero-`Real` / zero-`Complex` / zero-`noncomputable` tests exercising:
1. Concrete path-compression, path-halving, and path-splitting parent maps and validity witnesses;
2. Pointwise coarsened-coloring star-lift (`colorCrossings_coarse_add_one_le`) on a concrete chain;
3. Multi-token `exists_validForestExec_hardSchedule` (including non-token cross-color pointers) and
   Tarjan–van Leeuwen lower bounds;
4. Two-sided `Nat.inverseAckermannTwo` sandwich, concrete `UnionFind.run` pincer, superlinearity,
   and linear pure-query contrast (`runSameList_total_le_linear`).
-/

assert_not_exists Real
assert_not_exists Complex

public section

namespace CslibFrontierTests.DataStructure.DisjointSet.InverseAckermannLowerBound

open Cslib.DataStructure Cslib.DataStructure.DisjointSet
open Cslib.DataStructure.DisjointSet.LowerBound

/-! ### 1. Concrete Chain Compressions and Star-Lift Witnesses -/

-- Depth-4 chain `0 → 1 → 2 → 3 → 4 → 4` on `Fin 5`: exact compression parent maps and validity.
example :
    let F : ColoredPointerForest 5 5 :=
      { parent := fun v => ⟨min (v.val + 1) 4, by omega⟩
        col := id
        acyclic := by decide }
    rootChain F 5 0 = [0, 1, 2, 3, 4] ∧
    colorCrossings F.col (rootChain F 5 0) = 4 ∧
    (List.finRange 5).map (fullCompressParent F 0) = [4, 4, 4, 4, 4] ∧
    (List.finRange 5).map (pathHalveChain F.parent (rootChain F 5 0)) = [2, 2, 4, 4, 4] ∧
    (List.finRange 5).map (pathSplitParent F 0) = [2, 3, 4, 4, 4] ∧
    ((∃ F', F'.parent = fullCompressParent F 0 ∧ IsValidPathRewire F F' 0) ∧
     (∃ F', F'.parent = pathHalveChain F.parent (rootChain F 5 0) ∧ IsValidPathRewire F F' 0) ∧
     (∃ F', F'.parent = pathSplitParent F 0 ∧ IsValidPathRewire F F' 0)) :=
  ⟨by decide, by decide, by decide, by decide, by decide, exists_standardCompressions_valid _ 0⟩

-- Concrete 2-block × 2-color star-lift witness: `0 → 1 → 2 → 2` has 1 coarse crossing and 2 fine.
example :
    let F : ColoredPointerForest (2 * 2) 3 :=
      { parent := fun v => ⟨min (v.val + 1) 2, by omega⟩
        col := fun v => ⟨v.val, by omega⟩
        acyclic := by decide }
    let coarseCol : Fin 3 → Fin 2 := fun u =>
      ⟨(F.col u).val / 2, Nat.div_lt_of_lt_mul (F.col u).isLt⟩
    colorCrossings coarseCol (rootChain F 3 0) = 1 ∧
    colorCrossings F.col (rootChain F 3 0) = 2 ∧
    colorCrossings coarseCol (rootChain F 3 0) + 1 ≤ colorCrossings F.col (rootChain F 3 0) :=
  ⟨by decide, by decide,
    colorCrossings_coarse_add_one_le _ 0 (by decide) (by decide)⟩

/-! ### 2. Schedule Parameters, Multi-Token Hard Execution, and Halving/Splitting -/

-- Concrete values of `hardRank` and `hardFindCount` at levels `k = 1, 2`.
example :
    hardRank 0 5 = 0 ∧
    hardRank 1 3 = 6 ∧
    hardRank 2 0 = 2 ∧
    hardRank 2 1 = 4 ∧
    hardRank 2 2 = 12 ∧
    hardFindCount 1 2 = 32 ∧
    hardFindCount 2 1 = 4 ∧
    hardFindCount 2 2 = 2048 := by
  have h20 : hardRank 2 0 = 2 := by rw [hardRank]
  have h21 : hardRank 2 1 = 4 := by
    rw [hardRank, h20]
    dsimp only
    rw [hardRank]
  have h22 : hardRank 2 2 = 12 := by
    rw [hardRank, h21]
    dsimp only
    rw [hardRank]
  refine ⟨by rw [hardRank], by rw [hardRank], h20, h21, h22, ?_, ?_, ?_⟩
  · simp only [hardFindCount, show hardRank 1 2 = 4 from by rw [hardRank]]
  · simp only [hardFindCount, h21]
  · simp only [hardFindCount, h22]

-- Multi-token instantiation (`V = 2 * N`, two physical nodes per color, with cross-color parent
-- pointers on non-token nodes) at `(k, d) = (2, 1)`, forcing `8 ≤ crossSteps` across `4` finds.
example :
    let N := 2 ^ hardRank 2 1
    let p₀ : Fin (2 * N) → Fin (2 * N) := fun u =>
      if u.val < N then u else ⟨0, Nat.mul_pos (by decide) (Nat.pow_pos (by decide))⟩
    let F₀ : ColoredPointerForest N (2 * N) :=
      { parent := p₀
        col := fun u => ⟨u.val % N, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
        acyclic := fun v => by
          have hNpos : 0 < N := Nat.pow_pos (by decide)
          have hidem : ∀ u : Fin (2 * N), p₀ (p₀ u) = p₀ u := fun u => by
            dsimp only [p₀]
            by_cases hu : u.val < N
            · simp only [hu, ↓reduceIte]
            · simp only [hu, ↓reduceIte, hNpos]
          have hiter : ∀ k : ℕ, 1 ≤ k → p₀^[k] v = p₀ v := fun k hk => by
            obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
            rw [Function.iterate_succ_apply, Function.iterate_fixed (hidem v)]
          rw [hiter (2 * N) (by omega)]
          exact hidem v }
    let pol : AdversaryPolicy N (2 * N) :=
      { firstWins := fun _ r₁ r₂ => decide (r₁.val < r₂.val)
        rewire := fun F _ => F
        valid_rewire := fun F v => IsValidPathRewire.refl F v }
    ∃ (F₁ : ColoredPointerForest N (2 * N)) (grk₁ : Fin (2 * N) → ℕ) (crossSteps : ℕ),
      IsValidForestExec pol F₀ F₁ (2 ^ hardRank 2 1 - 1) (hardFindCount 2 1) crossSteps ∧
      IsValidRankedForestExec pol F₀ (fun _ => 0) F₁ grk₁ (2 ^ hardRank 2 1 - 1)
        (hardFindCount 2 1) crossSteps ∧
      2 * hardFindCount 2 1 ≤ crossSteps :=
  let N := 2 ^ hardRank 2 1
  have hmod : ∀ c : Fin N, c.val % N = c.val := fun c => Nat.mod_eq_of_lt c.isLt
  exists_validForestExec_hardSchedule (by decide) 1 _ _
    (fun c => ⟨c.val, Nat.lt_of_lt_of_le c.isLt (Nat.le_mul_of_pos_left N (by decide))⟩)
    (fun c => Fin.ext (hmod c))
    (fun c => by simp only [c.isLt, ↓reduceIte])

-- The lower bound applies at a size that no hard instance `hardSize k q` equals (`n = 1000` is not
-- a power of two), for path halving under an arbitrary memoryless linking rule.
example (firstWins : (Fin 1000 → Fin 1000) → Fin 1000 → Fin 1000 → Bool) :
    ∃ (pol : AdversaryPolicy 1000 1000) (F₁ : ColoredPointerForest 1000 1000)
        (grk₁ : Fin 1000 → ℕ) (nl q c : ℕ),
      pol.firstWins = firstWins ∧
      (∀ F v, (pol.rewire F v).parent = pathHalveChain F.parent (rootChain F 1000 v)) ∧
      IsValidRankedForestExec pol (ColoredPointerForest.discrete 1000) (fun _ => 0) F₁ grk₁
        nl q c ∧
      nl + q = 2500 ∧ 2500 * Nat.inverseAckermannTwo 2500 1000 ≤ 8 * (q + c) :=
  (pathHalving_and_pathSplitting_omega_inverseAckermann (by decide) (by decide) firstWins).1

/-! ### 3. Two-Parameter Pincer, Superlinearity, and Pure-Query Contrast -/

-- Concrete sandwich check `5 ≤ α(m, N) ≤ 6` at `(k, q) = (4, 3)`, so the pincer at this size is
-- beyond the constant-`α` regime.
example :
    let N := hardSize 4 3
    let m := hardOpCount 4 3
    5 ≤ Nat.inverseAckermannTwo m N ∧ Nat.inverseAckermannTwo m N ≤ 6 ∧
    ∃ client : (spec N).Client PUnit,
      let steps := total id (UnionFind.run (UnionFind.init N) client).traces
      ((spec N).clientHistory (Partition.discrete N) client).length = m ∧
      m * 5 ≤ 8 * steps ∧ steps ≤ m * 32 := by
  have hdiv := hardParams_div 4 3
  have hlo := le_inverseAckermannTwo_hardParams (k := 4) (q := 3) (by decide) (by decide)
  have hhi : Nat.inverseAckermannTwo (hardOpCount 4 3) (hardSize 4 3) ≤ 6 :=
    inverseAckermannTwo_le_of_log_le (k := 4)
      (by rw [hdiv, Nat.log_pow (by decide)])
  obtain ⟨client, hlen, hlb, hub⟩ :=
    unionFind_twoParam_inverseAckermann_pincer (n := hardSize 4 3) (m := hardOpCount 4 3)
      (Nat.one_le_pow _ 2 (by decide))
      ((Nat.le_mul_of_pos_left _ (by decide)).trans (Nat.le_add_left _ _))
  exact ⟨hlo, hhi, client, hlen, (Nat.mul_le_mul_left _ hlo).trans hlb,
    hub.trans (Nat.mul_le_mul_left _ (by omega))⟩

-- Boundary checks for `inverseAckermannTwo_le_of_log_le` at `k = 0` and at `m < n` (`m / n = 0`),
-- and for `hardSchedule_blocks` at `d = 0` (both `k = 1` and `k = 2`).
example (pol₁ : AdversaryPolicy 1 1) (pol₄ : AdversaryPolicy 4 4) :
    Nat.inverseAckermannTwo 0 1 ≤ 2 ∧
    Nat.inverseAckermannTwo 3 4 ≤ 4 ∧
    (∃ F₁ grk₁ qs c,
      ForestTrace pol₁ (fun _ => True) (ColoredPointerForest.discrete 1) (fun _ => 0) F₁ grk₁
        0 qs c ∧ qs.length = 0 ∧ 1 * qs.length ≤ c) ∧
    (∃ F₁ grk₁ qs c,
      ForestTrace pol₄ (fun _ => True) (ColoredPointerForest.discrete 4) (fun _ => 0) F₁ grk₁
        3 qs c ∧ qs.length = 0 ∧ 2 * qs.length ≤ c) := by
  refine ⟨inverseAckermannTwo_le_of_log_le (k := 0) (by simp),
    inverseAckermannTwo_le_of_log_le (k := 2) (by
      rw [show (3 : ℕ) / 4 = 0 from rfl, Nat.mul_zero, hardRank_succ_succ_zero,
        show (4 : ℕ) = 2 ^ 2 from rfl, Nat.log_pow (by decide)]), ?_, ?_⟩
  · simpa [hardRank_one, hardFindCount] using
      hardSchedule_blocks (k := 1) (d := 0) (K := 1) (by decide) (by simp [hardRank_one]) pol₁
  · simpa [hardRank_succ_succ_zero, hardFindCount] using
      hardSchedule_blocks (k := 2) (d := 0) (K := 1) (by decide)
        (by simp [hardRank_succ_succ_zero]) pol₄

-- Concrete superlinearity instantiation at density `q = 2`: no bound `100 * m` holds universally.
example :
    ∃ (n : ℕ) (client : (spec n).Client PUnit),
      let m := ((spec n).clientHistory (Partition.discrete n) client).length
      2 * n ≤ m ∧ 100 * m < total id (UnionFind.run (UnionFind.init n) client).traces := by
  have hnot := not_exists_linear_bound_unionFind 2
  by_contra hall
  refine hnot ⟨100, fun n client hqm => Nat.le_of_not_gt fun hgt => ?_⟩
  exact hall ⟨n, client, hqm, hgt⟩

-- Concrete pure-query execution after building a 4-node tree: verifies both exact trace and bound.
example :
    let build : (spec 4).Client PUnit := do
      let _ ← union 0 1
      let _ ← union 2 3
      let _ ← union 0 2
    let rBuild := UnionFind.run (UnionFind.init 4) build
    let qs : List (Fin 4 × Fin 4) := [(0, 3), (0, 2), (1, 3), (0, 1), (2, 3)]
    let rSame := UnionFind.run rBuild.state (runSameList qs)
    total id rSame.traces = 18 ∧
    total id rSame.traces ≤ 4 * qs.length + 4 :=
  ⟨by decide, runSameList_total_le_linear _ [(0, 3), (0, 2), (1, 3), (0, 1), (2, 3)]⟩

end CslibFrontierTests.DataStructure.DisjointSet.InverseAckermannLowerBound
