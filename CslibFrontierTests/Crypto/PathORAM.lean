/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Concrete
meta import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Core

/-!
# Concrete Non-Vacuity Witnesses and Boundary Checks for Path ORAM

Exercises `Cslib.Crypto.Protocols.ORAM.PathORAM` (`Tree`, `Core`, `PostProcess`, `Concrete`, and the
stash-overflow bound) on small concrete parameter instances:

1. **End-to-end non-trivial regime witness (`L = 2, Z = 5, N = 4`):** verifies concrete 3-step
   read/write outputs (`![0, 42, 1]`), preservation of `PathORAMInvariant`, and a strictly
   non-trivial stash-overflow tail bound
   (`Pr[stash.length > 8] ≤ 42 * (3 / 5)^8 = 275562 / 390625 < 1`).
2. **Outer-boundary geometry check (`L = 2`, singleton root subtree):** evaluates
   `(subtreeLeaves T).card = 0` and `(outerBoundary T).card = 2`, achieving equality in
   `outerBoundary_card_le`.
3. **Rooted-subtree overflow characterization (`L = 1`):** positive witness (`Z = 1, R = 0`) and
   negative boundary check (`Z = 2, R = 0`), plus forced stash overflow when `3 * Z = 3 < N = 4`.
4. **Adaptive obliviousness, all-time union bound, and capacity refutations (`Concrete`):**
   verifies `0`-error adaptive `Game.IndistinguishableWithin`, growing-parameter
   `Game.Indistinguishable`, and adaptive 2-step execution; refutes `Game.IndistinguishableWithin`
   at `ε = 1 / 2` under omitted `posMap` resampling (`L = 2`, advantage `3 / 4`); checks an
   all-time `< 1` overflow regime (`L = 6, N = 64, q = 3, R = 11`) and `PolynomiallyLowerBounded.id`
   asymptotic recovery; and checks capacity-driven `¬ Game.SuccWithin` witnesses refuting omission
   of `5 ≤ Z` (`Z = 0, N ≤ 2 ^ L`) and omission of `N ≤ 2 ^ L` (`Z = 5, L = 0, q = 1, R = 9,
   N = 15`).
5. **Executable materialized-step regression checks (`q = 28, 40, 100`):** verifies linear-time
   compiled evaluation of `oramRun` (both `some Z` and `none`), direct chained `pathORAMStep`
   loops, direct chained `evictPath` loops, and forced-stash overflow (`L = 1, Z = 1, N = 4`)
   at step counts that hang under unmaterialized closure chains.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.PathORAM

open Cslib.Crypto.Protocols.ORAM.PathORAM
open Cslib.Crypto
open scoped NNReal

private def sampleOps : Fin 3 → ORAMOp 4 ℕ :=
  ![⟨0, some 42⟩, ⟨0, none⟩, ⟨1, some 99⟩]

private def sampleMem : Fin 4 → ℕ :=
  fun a => a.val

/-- Concrete 3-step witness on `L = 2, Z = 5, N = 4` verifying concrete read/write outputs,
`PathORAMInvariant` on the final state, and a non-trivial stash-overflow tail bound
(`42 * (3 / 5 : ℝ) ^ 8 < 1`). -/
example :
    let res := oramRun (some 5) (initPathORAMState (L := 2) 5 (fun a : Fin 4 => a) sampleMem)
      sampleOps ![2, 1, 3]
    res.outputs = ![0, 42, 1] ∧
      PathORAMInvariant 5 (evalMem sampleMem sampleOps).finalMem res.finalState ∧
      ((pathORAMRunDist (L := 2) (N := 4) 5 sampleMem sampleOps).toOuterMeasure
        {st | st.stash.length > 8}).toReal < 1 := by
  have hcor := pathORAM_correct (initPathORAMState_invariant (L := 2) 5
    (fun a : Fin 4 => (a : Fin (2 ^ 2))) sampleMem) sampleOps ![2, 1, 3]
  refine ⟨?_, hcor.2, ?_⟩
  · rw [hcor.1]
    decide
  · exact (pathORAM_stash_overflow_bound (L := 2) (N := 4) (Z := 5) (by norm_num) (by norm_num)
      sampleMem sampleOps 8).trans_lt (by norm_num)

private def rootOnlySubtree (L : ℕ) : RootSubtree L where
  nodes := {rootNode L}
  nonempty := Finset.singleton_nonempty _
  closed_parent := fun v hv => by
    rw [Finset.mem_singleton.mp hv]
    simp [parentNode, rootNode]

/-- Tightness check for `outerBoundary_card_le` on the singleton root subtree at `L = 2`:
`0` leaves in `T`, `2` outer-boundary children, achieving equality `0 + 2 = T.card + 1`. -/
example :
    (subtreeLeaves (rootOnlySubtree 2)).card = 0 ∧
      (outerBoundary (rootOnlySubtree 2)).card = 2 := by
  have hleaves : subtreeLeaves (rootOnlySubtree 2) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun y _ => by simp [rootOnlySubtree, leafNode, rootNode]
  let c0 : PathNode 2 := leftChild (rootNode 2) (by decide)
  let c1 : PathNode 2 := rightChild (rootNode 2) (by decide)
  have hbound : outerBoundary (rootOnlySubtree 2) = {c0, c1} := Finset.ext fun w => by
    simp only [outerBoundary, rootOnlySubtree, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Finset.mem_insert]
    constructor
    · rintro ⟨_, hpos, hpar⟩
      have hlev : (parentNode w).level.val = 0 := by
        rw [hpar]
        rfl
      rw [parentNode_level_val] at hlev
      rcases w with ⟨⟨ℓ, hℓ⟩, ⟨j, hj⟩⟩
      dsimp only at hpos hlev
      have hℓ1 : ℓ = 1 := by omega
      subst hℓ1
      have hj2 : j = 0 ∨ j = 1 := by
        have : j < 2 ^ 1 := hj
        omega
      rcases hj2 with rfl | rfl
      · exact Or.inl (PathNode.ext rfl rfl)
      · exact Or.inr (PathNode.ext rfl rfl)
    · rintro (rfl | rfl)
      · exact ⟨fun h => by simpa [c0, leftChild, rootNode] using congrArg (·.level.val) h,
          by decide, parentNode_leftChild _ _⟩
      · exact ⟨fun h => by simpa [c1, rightChild, rootNode] using congrArg (·.level.val) h,
          by decide, parentNode_rightChild _ _⟩
  have hne : c0 ≠ c1 := fun h => by
    simpa [c0, c1, leftChild, rightChild, rootNode] using congrArg (·.index.val) h
  rw [hleaves, hbound, Finset.card_empty, Finset.card_pair hne]
  exact ⟨rfl, rfl⟩

/-! ### Depth-1 overflow characterization and forced stash overflow -/

private lemma overflow_depth1 (Z : ℕ) (c : PathNode 1 → ℕ) :
    overflow Z c =
      (c (rootNode 1) + (c (leftChild (rootNode 1) (by decide)) - Z) +
        (c (rightChild (rootNode 1) (by decide)) - Z)) - Z := by
  have h0 : (rootNode 1).level.val < 1 := by decide
  rw [overflow, subtreeOverflow_of_lt Z c h0, subtreeOverflow_of_eq Z c (by rfl),
    subtreeOverflow_of_eq Z c (by rfl)]

private def depthOneLeafLoad : PathNode 1 → ℕ :=
  fun v => if v.level.val = 1 then 2 else 0

/-- Positive Lemma 2 witness (`L = 1, Z = 1, R = 0`): leaf loads `2, 2` produce positive overflow
and therefore a rooted subtree of load `> Z * T.card`. -/
example :
    overflow 1 depthOneLeafLoad > 0 ∧
      ∃ T : RootSubtree 1, (∑ v ∈ T.nodes, depthOneLeafLoad v) > 1 * T.card + 0 := by
  have hgt : overflow 1 depthOneLeafLoad > 0 := by
    rw [overflow_depth1]
    decide
  exact ⟨hgt, (postProcess_stash_gt_iff_exists_rootSubtree 1 depthOneLeafLoad 0).mp hgt⟩

/-- Negative Lemma 2 boundary check (`L = 1, Z = 2, R = 0`): leaf loads `2, 2` fit without
overflow, so no rooted subtree exceeds `2 * T.card`. -/
example :
    overflow 2 depthOneLeafLoad = 0 ∧
      ¬ ∃ T : RootSubtree 1, (∑ v ∈ T.nodes, depthOneLeafLoad v) > 2 * T.card + 0 := by
  have hzero : overflow 2 depthOneLeafLoad = 0 := by
    rw [overflow_depth1]
    decide
  refine ⟨hzero, ?_⟩
  rw [← postProcess_stash_gt_iff_exists_rootSubtree]
  omega

/-- Forced stash overflow boundary witness (`L = 1, Z = 1, N = 4`): placing 4 blocks across the
two leaves of a depth-1 capacity-1 tree overflows into the stash with length `1`. -/
example :
    let pm : Fin 4 → Fin (2 ^ 1) := fun a => ⟨a.val % 2, Nat.mod_lt _ (by decide)⟩
    (initPathORAMState (L := 1) 1 pm sampleMem).stash.length = 1 := by
  dsimp only
  rw [initPathORAMState, postProcess_stash_length_eq_overflow 1 _ rfl, overflow_depth1]
  decide

/-- Adaptive `0`-error leaf-index access-pattern obliviousness instances (`L = 2, N = 4, Z = 5,
q = 3` and growing `L n = n + 1`). -/
example :
    Game.IndistinguishableWithin
      (adaptiveAccessGameLeft (L := fun _ => 2) (N := fun _ => 4) (q := fun _ => 3) (Val := ℕ)
        (fun _ => 5))
      (adaptiveAccessGameRight (L := fun _ => 2) (N := fun _ => 4) (q := fun _ => 3) (Val := ℕ)
        (fun _ => 5))
      (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (0 : ℝ≥0)) :=
  adaptiveAccess_indistinguishableWithin

example :
    Game.Indistinguishable
      (adaptiveAccessGameLeft (L := fun n => n + 1) (N := fun n => 2 ^ (n + 1))
        (q := fun n => n + 1) (Val := ℕ) (fun _ => 5))
      (adaptiveAccessGameRight (L := fun n => n + 1) (N := fun n => 2 ^ (n + 1))
        (q := fun n => n + 1) (Val := ℕ) (fun _ => 5))
      (fun _ => True) :=
  adaptiveAccess_indistinguishable (fun _ => True)

/-- Adaptive 2-step execution preserves correctness and agrees with `adaptiveEvalMem` and
`adaptivePosMapTrace` when step 1 inspects the leaf accessed at step 0. -/
example :
    let pm₀ : Fin 4 → Fin (2 ^ 2) := fun a => ⟨a.val, by omega⟩
    let fresh : Fin 2 → Fin (2 ^ 2) := ![⟨3, by decide⟩, ⟨1, by decide⟩]
    let sched : AdaptiveORAMSchedule 2 4 2 ℕ := fun k ps _ =>
      match k with
      | ⟨0, _⟩ => ⟨1, none⟩
      | ⟨1, _⟩ => ⟨2, some (if (ps 0).val = 1 then 77 else 99)⟩
    let st₀ := initPathORAMState 5 pm₀ sampleMem
    let res := adaptiveORAMRun (some 5) st₀ sched fresh
    let eval := adaptiveEvalMem sampleMem sched res.accesses
    res.outputs = eval.outputs ∧
      res.accesses = (adaptivePosMapTrace (sched.toAddrSchedule sampleMem) pm₀ fresh).accesses ∧
      eval.finalMem 2 = 77 := by
  have hrun := adaptiveORAMRun_correct_and_posMap (initPathORAMState_invariant (L := 2) 5
    (fun a => ⟨a.val, by omega⟩) sampleMem)
    (fun k ps _ =>
      match k with
      | ⟨0, _⟩ => ⟨1, none⟩
      | ⟨1, _⟩ => ⟨2, some (if (ps 0).val = 1 then 77 else 99)⟩)
    ![⟨3, by decide⟩, ⟨1, by decide⟩]
  refine ⟨hrun.1, hrun.2.2.1, ?_⟩
  decide

/-- Non-remapping separation at `L = 2, N = 4`: omitting `posMap` resampling gives exact advantage
`1 - (2 ^ 2 : ℝ≥0)⁻¹ = 3 / 4`, refuting `Game.IndistinguishableWithin` at `ε = 1 / 2 < 3 / 4`. -/
example :
    ¬ Game.IndistinguishableWithin
        (noRemapAccessGameLeft (L := fun _ => 2) (N := fun _ => 4) (q := fun _ => 2)
          (Val := Unit))
        (noRemapAccessGameRight (L := fun _ => 2) (N := fun _ => 4) (q := fun _ => 2)
          (Val := Unit))
        (fun (_ : ℕ) (_ : Unit) _ => True) (fun _ _ => (1 / 2 : ℝ≥0)) :=
  Game.IndistinguishableWithin.not_of_lt 0 ()
    (noRemapCollisionAdversary 2 (N := 4) (Val := Unit) (by decide)) trivial (by
      rw [noRemapCollision_advantage_eq, ← NNReal.coe_lt_coe,
        NNReal.coe_sub (inv_le_one_of_one_le₀ (by norm_num))]
      norm_num)

/-- Non-adaptive all-time `Game.SuccWithin` stash-overflow witness on satisfiable overflow
parameters (`L = 6, N = 64, Z = 5, q = 3, R = 11`), with non-trivial union bound
`(3 + 1) * 42 * (3 / 5) ^ 11 < 1`. -/
example :
    ((3 + 1 : ℕ) : ℝ≥0) * ((42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 11) < 1 ∧
      Game.SuccWithin
        (allTimeStashOverflowGame (N := fun _ => 64) (q := fun _ => 3)
          (fun _ => 6) (fun _ => 5) (fun _ => 11) (Val := ℕ))
        (fun (_ : ℕ) (_ : Unit) _ => True)
        (fun _ _ => ((3 + 1 : ℕ) : ℝ≥0) * ((42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 11)) :=
  ⟨by norm_num, allTimeStashOverflow_succWithin (fun _ => by decide) (fun _ => by decide)⟩

/-- Asymptotic recovery: polynomial workload `q n = n` with linear stash `R n = n` yields
`Game.Indistinguishable` against `PMF.pure false`. -/
example :
    Game.Indistinguishable
      (allTimeStashOverflowGame (N := fun n => 2 ^ n) (q := id)
        id (fun _ => 5) id (Val := ℕ))
      (fun _ _ => PMF.pure false) (fun _ => True) :=
  allTimeStashOverflow_indistinguishable_pure_false
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (Filter.Eventually.of_forall fun _ => le_rfl)
    (by fun_prop) PolynomiallyLowerBounded.id (fun _ => True)

/-- Refuting omission of `5 ≤ Z`: at `Z = 0, L = 4, N = 9, R = 8`, `N ≤ 2 ^ L` holds (`9 ≤ 16`)
and `42 * (3 / 5) ^ 8 < 1`, yet `Z * (2 ^ 5 - 1) + 8 < 9` forces overflow with probability `1`. -/
example :
    ¬ Game.SuccWithin
        (stashOverflowGame (N := fun _ => 9) (q := fun _ => 0)
          (fun _ => 4) (fun _ => 0) (fun _ => 8) (Val := Unit))
        (fun (_ : ℕ) (_ : Unit) _ => True)
        (fun _ _ => (42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 8) :=
  not_stashOverflow_succWithin_of_capacity_lt 0 () ⟨fun _ _ => (), fun _ => Fin.elim0⟩
    trivial (by decide) ((singleStepOverflowBound_lt_one_iff 8).mpr (by decide))

/-- Refuting omission of `N ≤ 2 ^ L`: at `Z = 5, L = 0, N = 15, q = 1, R = 9`, `5 ≤ Z` holds and
the actual `q = 1` all-time union bound `2 * 42 * (3 / 5) ^ 9 < 1`, yet `5 * (2 ^ 1 - 1) + 9 < 15`
forces overflow with probability `1`. -/
example :
    ¬ Game.SuccWithin
        (allTimeStashOverflowGame (N := fun _ => 15) (q := fun _ => 1)
          (fun _ => 0) (fun _ => 5) (fun _ => 9) (Val := Unit))
        (fun (_ : ℕ) (_ : Unit) _ => True)
        (fun _ _ => ((1 + 1 : ℕ) : ℝ≥0) * ((42 : ℝ≥0) * (3 / 5 : ℝ≥0) ^ 9)) :=
  not_allTimeStashOverflow_succWithin_of_capacity_lt 0 ()
    ⟨fun _ _ => (), fun _ _ => ⟨0, none⟩⟩ trivial (by decide) (by norm_num)

/-! ### Executable materialized-step regression checks (`q = 28, 40, 100`) -/

private meta def runMaterializedOram (L : ℕ) (cap : Option ℕ) (q : ℕ) (hq : 0 < q) :
    ℕ × ℕ × ℕ :=
  let st0 : PathORAMState L 4 ℕ := initInfState (fun _ => 0) (fun i => i.val + 10)
  let ops : Fin q → ORAMOp 4 ℕ :=
    fun i => ⟨⟨i.val % 4, Nat.mod_lt _ (by decide)⟩, some (i.val + 1)⟩
  let fresh : Fin q → Fin (2 ^ L) :=
    fun i => ⟨i.val % 2 ^ L, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩
  let res := oramRun cap st0 ops fresh
  (res.outputs ⟨0, hq⟩, res.outputs ⟨q - 1, Nat.sub_lt hq (by decide)⟩, res.finalState.stash.length)

private meta def runDirectPathORAMSteps (q : ℕ) : ℕ × ℕ :=
  let st0 : PathORAMState 2 4 ℕ := initInfState (fun _ => 0) (fun i => i.val + 10)
  let (st, lastOut) := (List.range q).foldl (init := (st0, 0)) fun (st, _) i =>
    let op : ORAMOp 4 ℕ := ⟨⟨i % 4, Nat.mod_lt _ (by decide)⟩, some (i + 1)⟩
    let leaf : Fin (2 ^ 2) := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
    let r := pathORAMStep 4 st op leaf
    (r.state, r.outVal)
  let totalBlocks := st.stash.length +
    ((List.finRange 3).map fun ℓ =>
      ((List.finRange (2 ^ ℓ.val)).map fun j => (st.tree ⟨ℓ, j⟩).length).sum).sum
  (lastOut, totalBlocks)

private meta def runDirectEvictSteps (q : ℕ) : ℕ × ℕ :=
  let st0 : PathORAMState 2 4 ℕ := initInfState (fun _ => 0) (fun i => i.val + 10)
  let ev := (List.range q).foldl (init := (⟨[], st0.tree⟩ : EvictState 2 4 ℕ)) fun ev i =>
    let leaf : Fin (2 ^ 2) := ⟨1 + i % 3, by omega⟩
    evictPath (some 4) leaf st0.posMap ev.pool ev.tree
  (ev.pool.length, (ev.tree (leafNode 2 0)).length)

/-- info: ((10, 24, 0), (10, 96, 0), (10, 36, 0), (10, 24, 1), (24, 4), (96, 4), 0, 4) -/
#guard_msgs in
#eval (runMaterializedOram 2 (some 4) 28 (by decide),
  runMaterializedOram 2 (some 4) 100 (by decide),
  runMaterializedOram 2 none 40 (by decide),
  runMaterializedOram 1 (some 1) 28 (by decide),
  runDirectPathORAMSteps 28,
  runDirectPathORAMSteps 100,
  runDirectEvictSteps 100)

end CslibFrontierTests.Crypto.PathORAM
