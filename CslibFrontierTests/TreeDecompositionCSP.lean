/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.TreeDecomposition.CSP
public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Data.Fin.VecNotation

/-! # Tree-decomposition CSP counting and decision tests

Kernel-checked tests (with no `native_decide`) exercising pure `cspCountNice`, `cspDecideNice`,
`cspCountRooted`, `cspDecideRooted`, `cspCountActiveRooted`, `cspDecideActiveRooted`, the
finite-alphabet equivalence bridges `cspCountNice_equiv` / `cspDecideNice_equiv`, the Word-RAM
nice-tree realization theorems `exists_program_cspDecide_nice` and
`exists_program_cspCount_nice_singleWord`, and the demoted external-preprocessing corollaries
`exists_program_cspDecide_of_toNiceTreePruned` and
`exists_program_cspCount_of_toNiceTreePruned_singleWord`:

1. Proper `3`-coloring (`Fin 3`) of the 4-vertex path `P₄`: `cspCountNice` evaluates by `decide`
   to `24` (`3 * 2 ^ 3`), `cspDecideNice` evaluates to `true`, and `cspCountRooted` /
   `cspDecideRooted` match.
2. Proper `3`-coloring (`Fin 3`) of `K₄` on a single-bag width-3 decomposition: `cspCountNice`
   evaluates by `decide` to `0` and `cspDecideNice` certifies `¬Satisfiable`.
3. Active primal graph DP (`cspCountActiveRooted`, `cspDecideActiveRooted`) and the
   `Bool ≃ Fin 2` bridge (`cspCountNice_equiv` / `cspDecideNice_equiv`) on a Boolean `≠`
   constraint over `{0, 1}` inside `Fin 3` with an isolated variable `2`.
4. Word-RAM execution witnesses at concrete `w = 16` for nice decompositions (`path4Nice`,
   `k4Nice`, `diamondJoinNice`, `[0, 0]`, `[]`) and the demoted post-`toNiceTreePruned` step on
   `path4Rooted`.
5. Regression boundary witnesses verifying:
   - scope deduplication in `ConstraintTable.ofConstraint` (`List.replicate 30 0` produces a
     `2`-entry table instead of `2 ^ 30` and runs at `w = 16`), and
   - tight active-variable `maxEntryBound` on a width-`0`, `103`-node padded nice tree
     (`maxEntryBound = 2` instead of `2 ^ 103`, running single-word counting at `w = 16`).
-/

public section

namespace Cslib.Tests.TreeDecompositionCSP

open SimpleGraph Cslib.Logic.PL Cslib.Algorithms.Lean Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.Algorithms.WordRAM.TreeDecomposition Cslib.WordRAM

/-! ### 1. Non-Boolean `3`-coloring (`Fin 3`) on `P₄` -/

/-- Binary inequality relation (`a ≠ b`). -/
@[expose] def neqSem (q : ℕ) : Unit → List (Fin q) → Bool
  | (), [a, b] => decide (a ≠ b)
  | (), _ => false

/-- `3`-coloring CSP on `P₄`: edges `0-1`, `1-2`, `2-3`. -/
@[expose] def path4CSP : CSP Unit (Fin 4) :=
  [⟨(), [0, 1]⟩, ⟨(), [1, 2]⟩, ⟨(), [2, 3]⟩]

/-- Concrete `NiceTree` covering edges `{0, 1}`, `{1, 2}`, `{2, 3}` with width `1`. -/
@[expose] def path4NiceTree : NiceTree (Fin 4) :=
  .forget 3 (.forget 2 (.introduce 3 (.forget 1 (.introduce 2 (.forget 0
    (.introduce 1 (.introduce 0 .leaf)))))))

/-- Nice tree decomposition of `path4CSP.primalGraph`. -/
def path4Nice : path4CSP.primalGraph.NiceTreeDecomposition where
  tree := path4NiceTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag := by decide
  exists_adj_mem_bag := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd huv (by decide)
      | (simp only [path4NiceTree, NiceTree.CoversFinset.eq_1, NiceTree.CoversFinset.eq_2,
          NiceTree.CoversFinset.eq_3, NiceTree.bag]; decide)

/-- Width-1 rooted tree decomposition covering `path4CSP.primalGraph`. -/
def path4Rooted : path4CSP.primalGraph.RootedTreeDecomposition 2 where
  parent := ![0, 0, 1]
  parent_zero := by decide
  parent_lt := by decide
  bag := ![{0, 1}, {1, 2}, {2, 3}]
  exists_mem_bag := by decide
  exists_adj_mem_bag := by decide
  top_unique := by decide

private lemma pos3 : 0 < 3 := by decide

example : path4Nice.width = 1 := by decide
example : cspCountNice 3 pos3 (neqSem 3) path4CSP path4Nice = 24 := by decide
example : CSP.modelCount (neqSem 3) path4CSP = 24 := by
  rw [← cspCountNice_eq_modelCount pos3 (neqSem 3) path4Nice]
  decide

example : cspDecideNice 3 pos3 (neqSem 3) path4CSP path4Nice = true := by decide
example : CSP.Satisfiable (neqSem 3) path4CSP :=
  (cspDecideNice_eq_true_iff pos3 (neqSem 3) path4Nice).mp (by decide)

example : cspCountRooted 3 pos3 (neqSem 3) path4CSP path4Rooted = 24 := by
  rw [cspCountRooted_eq_modelCount, ← cspCountNice_eq_modelCount pos3 (neqSem 3) path4Nice]
  decide

example : cspDecideRooted 3 pos3 (neqSem 3) path4CSP path4Rooted = true := by
  rw [cspDecideRooted_eq_true_iff]
  exact (cspDecideNice_eq_true_iff pos3 (neqSem 3) path4Nice).mp (by decide)

/-! ### 2. Unsatisfiable `3`-coloring on `K₄` -/

/-- `K₄` all-pairs inequality CSP over `Fin 4`. -/
@[expose] def k4CSP : CSP Unit (Fin 4) :=
  [⟨(), [0, 1]⟩, ⟨(), [0, 2]⟩, ⟨(), [0, 3]⟩, ⟨(), [1, 2]⟩, ⟨(), [1, 3]⟩, ⟨(), [2, 3]⟩]

/-- Single-bag `NiceTree` over `Fin 4` introducing `{0, 1, 2, 3}` then forgetting all. -/
@[expose] def k4NiceTree : NiceTree (Fin 4) :=
  .forget 3 (.forget 2 (.forget 1 (.forget 0
    (.introduce 3 (.introduce 2 (.introduce 1 (.introduce 0 .leaf)))))))

/-- Nice decomposition of `k4CSP.primalGraph`. -/
def k4Nice : k4CSP.primalGraph.NiceTreeDecomposition where
  tree := k4NiceTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag := by decide
  exists_adj_mem_bag := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd huv (by decide)
      | (simp only [k4NiceTree, NiceTree.CoversFinset.eq_1, NiceTree.CoversFinset.eq_2,
          NiceTree.CoversFinset.eq_3, NiceTree.bag]; decide)

example : cspCountNice 3 pos3 (neqSem 3) k4CSP k4Nice = 0 := by decide
example : CSP.modelCount (neqSem 3) k4CSP = 0 := by
  rw [← cspCountNice_eq_modelCount pos3 (neqSem 3) k4Nice]
  decide
example : ¬CSP.Satisfiable (neqSem 3) k4CSP := by
  rw [← cspDecideNice_eq_true_iff pos3 (neqSem 3) k4Nice]
  decide

/-! ### 3. Active primal graph and `Equiv Bool (Fin 2)` bridge -/

/-- Boolean inequality constraint only on variables `0` and `1` (leaving `2` unconstrained). -/
@[expose] def boolXorSem : Unit → List Bool → Bool
  | (), [a, b] => a != b
  | (), _ => false

/-- CSP on `Fin 3` constraining only `{0, 1}`. -/
@[expose] def activePairCSP : CSP Unit (Fin 3) :=
  [⟨(), [0, 1]⟩]

/-- Decomposition over `activePairCSP.activePrimalGraph`: variable `2` is omitted from all bags. -/
def activePairRooted : activePairCSP.activePrimalGraph.RootedTreeDecomposition 0 where
  parent := ![0]
  parent_zero := by decide
  parent_lt := by decide
  bag := ![{(⟨0, by decide⟩ : ↥activePairCSP.vars.toFinset),
    (⟨1, by decide⟩ : ↥activePairCSP.vars.toFinset)}]
  exists_mem_bag := by
    rintro ⟨v, hv⟩
    fin_cases v
    · exact ⟨0, Finset.mem_insert_self _ _⟩
    · exact ⟨0, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
    · exact absurd hv (by decide)
  exists_adj_mem_bag := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ _
    refine ⟨0, ?_, ?_⟩
    · fin_cases u
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd hu (by decide)
    · fin_cases v
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      · exact absurd hv (by decide)
  top_unique := by
    rintro ⟨v, hv⟩ i j _ _ _ _
    fin_cases i; fin_cases j; rfl

/-- Explicit `NiceTree` over `Fin 3` covering `{0, 1}` and `2` for `Equiv Bool (Fin 2)`. -/
@[expose] def pairFullNiceTree : NiceTree (Fin 3) :=
  .forget 2 (.introduce 2 (.forget 1 (.forget 0 (.introduce 1 (.introduce 0 .leaf)))))

/-- Nice decomposition over `activePairCSP.primalGraph`. -/
def pairFullNice : activePairCSP.primalGraph.NiceTreeDecomposition where
  tree := pairFullNiceTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag := by decide
  exists_adj_mem_bag := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd huv (by decide)
      | (simp only [pairFullNiceTree, NiceTree.CoversFinset.eq_1, NiceTree.CoversFinset.eq_2,
          NiceTree.CoversFinset.eq_3, NiceTree.bag]; decide)

private lemma pos2 : 0 < 2 := by decide

/-- `cspCountNice_equiv` and `cspDecideNice_equiv` recover `Bool` CSP model count `2`
and satisfiability directly from kernel evaluation on `pairFullNice` (ignoring isolated `2`). -/
example : CSP.modelCount boolXorSem activePairCSP = 2 := by
  rw [← cspCountNice_equiv boolXorSem pairFullNice finTwoEquiv.symm]
  decide

example : CSP.Satisfiable boolXorSem activePairCSP :=
  (cspDecideNice_equiv boolXorSem pairFullNice finTwoEquiv.symm).mp (by decide)

/-- Counting and decision on `activePairCSP.activePrimalGraph` match `CSP.modelCount` (`2`) and
`CSP.Satisfiable` (`true`). -/
example :
    cspCountActiveRooted 2 pos2 (semFin boolXorSem finTwoEquiv.symm)
        activePairCSP activePairRooted = 2 ∧
      cspDecideActiveRooted 2 pos2 (semFin boolXorSem finTwoEquiv.symm)
        activePairCSP activePairRooted = true := by
  have hc : CSP.modelCount boolXorSem activePairCSP = 2 := by
    rw [← cspCountNice_equiv boolXorSem pairFullNice finTwoEquiv.symm]
    decide
  have hs : CSP.Satisfiable boolXorSem activePairCSP :=
    (cspDecideNice_equiv boolXorSem pairFullNice finTwoEquiv.symm).mp (by decide)
  refine ⟨?_, ?_⟩
  · rw [cspCountActiveRooted_eq_modelCount, modelCount_semFin pos2 boolXorSem finTwoEquiv.symm, hc]
  · rw [cspDecideActiveRooted_eq_true_iff, satisfiable_semFin_iff boolXorSem finTwoEquiv.symm]
    exact hs

/-! ### 4. Word-RAM execution witnesses and subtle boundary scopes -/

/-- Binary equality relation (`a = b`). -/
@[expose] def eqSem (q : ℕ) : Unit → List (Fin q) → Bool
  | (), [a, b] => decide (a = b)
  | (), _ => false

/-- Constant relation taking value `b` on any tuple (including `[]`). -/
@[expose] def constSem (b : Bool) : Unit → List (Fin 2) → Bool
  | (), _ => b

/-- CSP with a repeated variable in scope `[0, 0]` plus an unconstrained variable `1`. -/
@[expose] def dupVarCSP : CSP Unit (Fin 2) := [⟨(), [0, 0]⟩]

/-- CSP with an empty-scope `[]` constraint over `Fin 2`. -/
@[expose] def emptyScopeCSP : CSP Unit (Fin 2) := [⟨(), []⟩]

/-- Single-bag `NiceTree` covering `Fin 2`. -/
@[expose] def twoVarNiceTree : NiceTree (Fin 2) :=
  .forget 1 (.forget 0 (.introduce 1 (.introduce 0 .leaf)))

/-- Nice decomposition for `dupVarCSP.primalGraph` (no edges). -/
def dupVarNice : dupVarCSP.primalGraph.NiceTreeDecomposition where
  tree := twoVarNiceTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag := by decide
  exists_adj_mem_bag := by intro u v huv; exact absurd huv (by decide +revert)

/-- Nice decomposition for `emptyScopeCSP.primalGraph` (no edges). -/
def emptyScopeNice : emptyScopeCSP.primalGraph.NiceTreeDecomposition where
  tree := twoVarNiceTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag := by decide
  exists_adj_mem_bag := by intro u v huv; exact absurd huv (by decide +revert)

example : cspCountNice 2 pos2 (eqSem 2) dupVarCSP dupVarNice = 2 := by decide
example : cspCountNice 2 pos2 (neqSem 2) dupVarCSP dupVarNice = 0 := by decide
example : cspCountNice 2 pos2 (constSem true) emptyScopeCSP emptyScopeNice = 1 := by decide
example : cspCountNice 2 pos2 (constSem false) emptyScopeCSP emptyScopeNice = 0 := by decide

/-- Branching diamond CSP on `Fin 4` with edges `(0,1), (0,2), (1,2), (0,3), (1,3)`. -/
@[expose] def diamondCSP : CSP Unit (Fin 4) :=
  [⟨(), [0, 1]⟩, ⟨(), [0, 2]⟩, ⟨(), [1, 2]⟩, ⟨(), [0, 3]⟩, ⟨(), [1, 3]⟩]

/-- Branching nice tree for `diamondCSP` whose `.join` children have distinct bag list orders
`[0, 1]` and `[1, 0]`, exercising non-identity `radixProjProg` projection. -/
@[expose] def diamondJoinTree : NiceTree (Fin 4) :=
  .forget 1 (.forget 0
    (.join
      (.forget 2 (.introduce 2 (.introduce 0 (.introduce 1 .leaf))))
      (.forget 3 (.introduce 3 (.introduce 1 (.introduce 0 .leaf))))))

/-- Nice decomposition for `diamondCSP.primalGraph`. -/
def diamondJoinNice : diamondCSP.primalGraph.NiceTreeDecomposition where
  tree := diamondJoinTree
  localValid := by decide
  bag_root := by decide
  exists_mem_bag := by decide
  exists_adj_mem_bag := by
    intro u v huv
    fin_cases u <;> fin_cases v <;>
      first
      | exact absurd huv (by decide)
      | (simp only [diamondJoinTree, NiceTree.CoversFinset.eq_1, NiceTree.CoversFinset.eq_2,
          NiceTree.CoversFinset.eq_3, NiceTree.CoversFinset.eq_4, NiceTree.bag]; decide)

example : cspCountNice 3 pos3 (neqSem 3) diamondCSP diamondJoinNice = 6 := by decide
example : cspCountNice 2 pos2 (neqSem 2) diamondCSP diamondJoinNice = 0 := by decide

open Classical in
/-- Checked Word-RAM nice-tree decision witnesses (`path4Nice`, `k4Nice`, `diamondJoinNice`,
`[0, 0]`, `[]`) at realistic word width `w = 16`. -/
example : ∃ r C : ℕ, ∃ prog : Program .exact r,
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice false 3 pos3 (Equiv.refl (Fin 4))
        (neqSem 3) path4CSP path4Nice).encode) 1 steps ∧
      steps ≤ C * (cspNiceStepBound 3 path4Nice.size 1 6 3 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice false 3 pos3 (Equiv.refl (Fin 4))
        (neqSem 3) k4CSP k4Nice).encode) 0 steps ∧
      steps ≤ C * (cspNiceStepBound 3 k4Nice.size 3 12 6 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice false 3 pos3 (Equiv.refl (Fin 4))
        (neqSem 3) diamondCSP diamondJoinNice).encode) 1 steps ∧
      steps ≤ C * (cspNiceStepBound 3 diamondJoinNice.size 2 10 5 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice false 2 pos2 (Equiv.refl (Fin 4))
        (neqSem 2) diamondCSP diamondJoinNice).encode) 0 steps ∧
      steps ≤ C * (cspNiceStepBound 2 diamondJoinNice.size 2 10 5 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice false 2 pos2 (Equiv.refl (Fin 2))
        (neqSem 2) dupVarCSP dupVarNice).encode) 0 steps ∧
      steps ≤ C * (cspNiceStepBound 2 dupVarNice.size 1 2 1 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice false 2 pos2 (Equiv.refl (Fin 2))
        (constSem true) emptyScopeCSP emptyScopeNice).encode) 1 steps ∧
      steps ≤ C * (cspNiceStepBound 2 emptyScopeNice.size 1 0 1 + 1) + 1) := by
  obtain ⟨r, C, prog, hprog⟩ := exists_program_cspDecide_nice
  refine ⟨r, C, prog, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos3 (Equiv.refl (Fin 4)) (neqSem 3) path4CSP
      path4Nice (by decide) 16 (by decide)
    rw [show (if CSP.Satisfiable (neqSem 3) path4CSP then 1 else 0) = 1 from by
      have hsat : CSP.Satisfiable (neqSem 3) path4CSP :=
        (cspDecideNice_eq_true_iff pos3 (neqSem 3) path4Nice).mp (by decide)
      simp [hsat]] at hex
    rw [show path4CSP.vars.length = 6 by decide, show path4CSP.length = 3 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · have hk4_fit : Fits 16 (TreeCSPInstance.ofNice false 3 pos3 (Equiv.refl (Fin 4)) (neqSem 3)
        k4CSP k4Nice).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofNice_le pos3 false (Equiv.refl (Fin 4)) (neqSem 3)
          k4CSP k4Nice (k := 3) (by decide))
    obtain ⟨steps, hex, hle⟩ := hprog (k := 3) pos3 (Equiv.refl (Fin 4)) (neqSem 3) k4CSP k4Nice
      (by decide) 16 hk4_fit
    rw [show (if CSP.Satisfiable (neqSem 3) k4CSP then 1 else 0) = 0 from by
      have hunsat : ¬CSP.Satisfiable (neqSem 3) k4CSP := by
        rw [← cspDecideNice_eq_true_iff pos3 (neqSem 3) k4Nice]; decide
      simp [hunsat]] at hex
    rw [show k4CSP.vars.length = 12 by decide, show k4CSP.length = 6 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · have hd3_fit : Fits 16 (TreeCSPInstance.ofNice false 3 pos3 (Equiv.refl (Fin 4)) (neqSem 3)
        diamondCSP diamondJoinNice).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofNice_le pos3 false (Equiv.refl (Fin 4)) (neqSem 3)
          diamondCSP diamondJoinNice (k := 2) (by decide))
    obtain ⟨steps, hex, hle⟩ := hprog (k := 2) pos3 (Equiv.refl (Fin 4)) (neqSem 3) diamondCSP
      diamondJoinNice (by decide) 16 hd3_fit
    rw [show (if CSP.Satisfiable (neqSem 3) diamondCSP then 1 else 0) = 1 from by
      have hsat : CSP.Satisfiable (neqSem 3) diamondCSP :=
        (cspDecideNice_eq_true_iff pos3 (neqSem 3) diamondJoinNice).mp (by decide)
      simp [hsat]] at hex
    rw [show diamondCSP.vars.length = 10 by decide, show diamondCSP.length = 5 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · have hd2_fit : Fits 16 (TreeCSPInstance.ofNice false 2 pos2 (Equiv.refl (Fin 4)) (neqSem 2)
        diamondCSP diamondJoinNice).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofNice_le pos2 false (Equiv.refl (Fin 4)) (neqSem 2)
          diamondCSP diamondJoinNice (k := 2) (by decide))
    obtain ⟨steps, hex, hle⟩ := hprog (k := 2) pos2 (Equiv.refl (Fin 4)) (neqSem 2) diamondCSP
      diamondJoinNice (by decide) 16 hd2_fit
    rw [show (if CSP.Satisfiable (neqSem 2) diamondCSP then 1 else 0) = 0 from by
      have hunsat : ¬CSP.Satisfiable (neqSem 2) diamondCSP := by
        rw [← cspDecideNice_eq_true_iff pos2 (neqSem 2) diamondJoinNice]; decide
      simp [hunsat]] at hex
    rw [show diamondCSP.vars.length = 10 by decide, show diamondCSP.length = 5 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos2 (Equiv.refl (Fin 2)) (neqSem 2) dupVarCSP
      dupVarNice (by decide) 16 (by decide)
    rw [show (if CSP.Satisfiable (neqSem 2) dupVarCSP then 1 else 0) = 0 from by
      have hunsat : ¬CSP.Satisfiable (neqSem 2) dupVarCSP := by
        rw [← cspDecideNice_eq_true_iff pos2 (neqSem 2) dupVarNice]; decide
      simp [hunsat]] at hex
    rw [show dupVarCSP.vars.length = 2 by decide, show dupVarCSP.length = 1 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos2 (Equiv.refl (Fin 2)) (constSem true)
      emptyScopeCSP emptyScopeNice (by decide) 16 (by decide)
    rw [show (if CSP.Satisfiable (constSem true) emptyScopeCSP then 1 else 0) = 1 from by
      have hsat : CSP.Satisfiable (constSem true) emptyScopeCSP :=
        (cspDecideNice_eq_true_iff pos2 (constSem true) emptyScopeNice).mp (by decide)
      simp [hsat]] at hex
    rw [show emptyScopeCSP.vars.length = 0 by decide, show emptyScopeCSP.length = 1 by rfl] at hle
    exact ⟨steps, hex, hle⟩

/-- Checked Word-RAM nice-tree single-word counting witnesses (`path4Nice`, `diamondJoinNice` at
`q = 3` and `q = 2`, `[0, 0]`, `[]`), all fitting at `w = 16` under the tight `q ^ F.numVars`
entry bound (`diamondJoinNice` previously required `w = 24` due to `3 ^ 13`). -/
example : ∃ r C : ℕ, ∃ prog : Program .exact r,
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice true 3 pos3 (Equiv.refl (Fin 4))
        (neqSem 3) path4CSP path4Nice).encode) 24 steps ∧
      steps ≤ C * (cspNiceStepBound 3 path4Nice.size 1 6 3 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice true 3 pos3 (Equiv.refl (Fin 4))
        (neqSem 3) diamondCSP diamondJoinNice).encode) 6 steps ∧
      steps ≤ C * (cspNiceStepBound 3 diamondJoinNice.size 2 10 5 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 4))
        (neqSem 2) diamondCSP diamondJoinNice).encode) 0 steps ∧
      steps ≤ C * (cspNiceStepBound 2 diamondJoinNice.size 2 10 5 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 2))
        (eqSem 2) dupVarCSP dupVarNice).encode) 2 steps ∧
      steps ≤ C * (cspNiceStepBound 2 dupVarNice.size 1 2 1 + 1) + 1) ∧
    (∃ steps,
      Executes 16 prog (.init (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 2))
        (constSem false) emptyScopeCSP emptyScopeNice).encode) 0 steps ∧
      steps ≤ C * (cspNiceStepBound 2 emptyScopeNice.size 1 0 1 + 1) + 1) := by
  obtain ⟨r, C, prog, hprog⟩ := exists_program_cspCount_nice_singleWord
  refine ⟨r, C, prog, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos3 (Equiv.refl (Fin 4)) (neqSem 3) path4CSP
      path4Nice (by decide) 16 (by decide)
    rw [show (@CSP.modelCount _ _ (Fin 3) _ inferInstance ⟨⟨0, pos3⟩⟩ (neqSem 3) path4CSP) =
        24 by
      rw [← cspCountNice_eq_modelCount pos3 (neqSem 3) path4Nice]; decide] at hex
    rw [show path4CSP.vars.length = 6 by decide, show path4CSP.length = 3 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · have hd3_fit : Fits 16 (TreeCSPInstance.ofNice true 3 pos3 (Equiv.refl (Fin 4)) (neqSem 3)
        diamondCSP diamondJoinNice).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofNice_le pos3 true (Equiv.refl (Fin 4)) (neqSem 3)
          diamondCSP diamondJoinNice (k := 2) (by decide))
    obtain ⟨steps, hex, hle⟩ := hprog (k := 2) pos3 (Equiv.refl (Fin 4)) (neqSem 3) diamondCSP
      diamondJoinNice (by decide) 16 hd3_fit
    rw [show (@CSP.modelCount _ _ (Fin 3) _ inferInstance ⟨⟨0, pos3⟩⟩ (neqSem 3) diamondCSP) =
        6 by
      rw [← cspCountNice_eq_modelCount pos3 (neqSem 3) diamondJoinNice]; decide] at hex
    rw [show diamondCSP.vars.length = 10 by decide, show diamondCSP.length = 5 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · have hd2_fit : Fits 16 (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 4)) (neqSem 2)
        diamondCSP diamondJoinNice).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofNice_le pos2 true (Equiv.refl (Fin 4)) (neqSem 2)
          diamondCSP diamondJoinNice (k := 2) (by decide))
    obtain ⟨steps, hex, hle⟩ := hprog (k := 2) pos2 (Equiv.refl (Fin 4)) (neqSem 2) diamondCSP
      diamondJoinNice (by decide) 16 hd2_fit
    rw [show (@CSP.modelCount _ _ (Fin 2) _ inferInstance ⟨⟨0, pos2⟩⟩ (neqSem 2) diamondCSP) =
        0 by
      rw [← cspCountNice_eq_modelCount pos2 (neqSem 2) diamondJoinNice]; decide] at hex
    rw [show diamondCSP.vars.length = 10 by decide, show diamondCSP.length = 5 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos2 (Equiv.refl (Fin 2)) (eqSem 2) dupVarCSP
      dupVarNice (by decide) 16 (by decide)
    rw [show (@CSP.modelCount _ _ (Fin 2) _ inferInstance ⟨⟨0, pos2⟩⟩ (eqSem 2) dupVarCSP) =
        2 by
      rw [← cspCountNice_eq_modelCount pos2 (eqSem 2) dupVarNice]; decide] at hex
    rw [show dupVarCSP.vars.length = 2 by decide, show dupVarCSP.length = 1 by rfl] at hle
    exact ⟨steps, hex, hle⟩
  · obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos2 (Equiv.refl (Fin 2)) (constSem false)
      emptyScopeCSP emptyScopeNice (by decide) 16 (by decide)
    rw [show (@CSP.modelCount _ _ (Fin 2) _ inferInstance ⟨⟨0, pos2⟩⟩
        (constSem false) emptyScopeCSP) = 0 by
      rw [← cspCountNice_eq_modelCount pos2 (constSem false) emptyScopeNice]; decide] at hex
    rw [show emptyScopeCSP.vars.length = 0 by decide, show emptyScopeCSP.length = 1 by rfl] at hle
    exact ⟨steps, hex, hle⟩

open Classical in
/-- Checked Word-RAM witnesses for the demoted external-`toNiceTreePruned` corollaries on
`path4Rooted` (`Satisfiable = true`, `modelCount = 24`), both at concrete word width `w = 16` via
`TreeCSPInstance.wordBound_ofToNiceTreePruned_le`. -/
example :
    (∃ r C : ℕ, ∃ prog : Program .exact r,
      ∃ steps,
        Executes 16 prog (.init (TreeCSPInstance.ofToNiceTreePruned false 3 pos3
          (Equiv.refl (Fin 4)) (neqSem 3) path4CSP path4Rooted).encode) 1 steps ∧
        steps ≤ C * (cspPrunedNiceStepBound 3 4 1 6 3 + 1) + 1) ∧
    (∃ r C : ℕ, ∃ prog : Program .exact r,
      ∃ steps,
        Executes 16 prog (.init (TreeCSPInstance.ofToNiceTreePruned true 3 pos3
          (Equiv.refl (Fin 4)) (neqSem 3) path4CSP path4Rooted).encode) 24 steps ∧
        steps ≤ C * (cspPrunedNiceStepBound 3 4 1 6 3 + 1) + 1) := by
  have hwk : path4Rooted.width ≤ 1 := path4Rooted.width_le_iff.2 (by decide)
  refine ⟨?_, ?_⟩
  · obtain ⟨r, C, prog, hprog⟩ := exists_program_cspDecide_of_toNiceTreePruned
    have hfit : Fits 16 (TreeCSPInstance.ofToNiceTreePruned false 3 pos3 (Equiv.refl (Fin 4))
        (neqSem 3) path4CSP path4Rooted).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofToNiceTreePruned_le pos3 false (Equiv.refl (Fin 4))
          (neqSem 3) path4CSP path4Rooted hwk)
    obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos3 (Equiv.refl (Fin 4)) (neqSem 3) path4CSP
      path4Rooted hwk 16 hfit
    rw [show (if CSP.Satisfiable (neqSem 3) path4CSP then 1 else 0) = 1 from by
      have hsat : CSP.Satisfiable (neqSem 3) path4CSP :=
        (cspDecideNice_eq_true_iff pos3 (neqSem 3) path4Nice).mp (by decide)
      simp [hsat]] at hex
    rw [show path4CSP.vars.length = 6 by decide, show path4CSP.length = 3 by rfl] at hle
    exact ⟨r, C, prog, steps, hex, hle⟩
  · obtain ⟨r, C, prog, hprog⟩ := exists_program_cspCount_of_toNiceTreePruned_singleWord
    have hfit : Fits 16 (TreeCSPInstance.ofToNiceTreePruned true 3 pos3 (Equiv.refl (Fin 4))
        (neqSem 3) path4CSP path4Rooted).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofToNiceTreePruned_le pos3 true (Equiv.refl (Fin 4))
          (neqSem 3) path4CSP path4Rooted hwk)
    obtain ⟨steps, hex, hle⟩ := hprog (k := 1) pos3 (Equiv.refl (Fin 4)) (neqSem 3) path4CSP
      path4Rooted hwk 16 hfit
    rw [show (@CSP.modelCount _ _ (Fin 3) _ inferInstance ⟨⟨0, pos3⟩⟩ (neqSem 3) path4CSP) =
        24 by
      rw [← cspCountNice_eq_modelCount pos3 (neqSem 3) path4Nice]; decide] at hex
    rw [show path4CSP.vars.length = 6 by decide, show path4CSP.length = 3 by rfl] at hle
    exact ⟨r, C, prog, steps, hex, hle⟩

/-! ### 5. Boundary regression witnesses: scope deduplication and padded nice trees -/

/-- Single-variable CSP repeating variable `0` `30` times in one constraint scope. -/
@[expose] def repVarCSP : CSP Unit (Fin 1) := [⟨(), List.replicate 30 0⟩]

/-- Width-`0` nice tree decomposition on `Fin 1`. -/
def repVarNice : repVarCSP.primalGraph.NiceTreeDecomposition where
  tree := .forget 0 (.introduce 0 .leaf)
  localValid := by decide
  bag_root := by decide
  exists_mem_bag := by decide
  exists_adj_mem_bag := fun u v huv => absurd (Subsingleton.elim u v) huv.1

/-- `ConstraintTable.ofConstraint` deduplicates `List.replicate 30 0` to scope `[0]` with a
`2`-entry truth table rather than `2 ^ 30` entries. -/
example :
    (ConstraintTable.ofConstraint pos2 (Equiv.refl (Fin 1)) (constSem true)
        ⟨(), List.replicate 30 0⟩).scope = [0] ∧
      (ConstraintTable.ofConstraint pos2 (Equiv.refl (Fin 1)) (constSem true)
        ⟨(), List.replicate 30 0⟩).table.length = 2 := by
  decide

open Classical in
/-- Repeated-variable constraint `List.replicate 30 0` runs at `w = 16` in both decision and
single-word counting modes (whereas without scope deduplication `2 ^ 30` forced `w ≥ 31`). -/
example :
    (∃ r C : ℕ, ∃ prog : Program .exact r,
      ∃ steps,
        Executes 16 prog (.init (TreeCSPInstance.ofNice false 2 pos2 (Equiv.refl (Fin 1))
          (constSem true) repVarCSP repVarNice).encode) 1 steps ∧
        steps ≤ C * (cspNiceStepBound 2 repVarNice.size 0 30 1 + 1) + 1) ∧
    (∃ r C : ℕ, ∃ prog : Program .exact r,
      ∃ steps,
        Executes 16 prog (.init (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 1))
          (constSem true) repVarCSP repVarNice).encode) 2 steps ∧
        steps ≤ C * (cspNiceStepBound 2 repVarNice.size 0 30 1 + 1) + 1) := by
  have hsat : CSP.Satisfiable (constSem true) repVarCSP :=
    ⟨fun _ => 0, by decide⟩
  have hcnt : (@CSP.modelCount _ _ (Fin 2) _ inferInstance ⟨⟨0, pos2⟩⟩
      (constSem true) repVarCSP) = 2 := by
    rw [← cspCountNice_eq_modelCount pos2 (constSem true) repVarNice]; decide
  refine ⟨?_, ?_⟩
  · obtain ⟨r, C, prog, hprog⟩ := exists_program_cspDecide_nice
    have hfit : Fits 16 (TreeCSPInstance.ofNice false 2 pos2 (Equiv.refl (Fin 1))
        (constSem true) repVarCSP repVarNice).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofNice_le pos2 false (Equiv.refl (Fin 1)) (constSem true)
          repVarCSP repVarNice (k := 0) (by decide))
    obtain ⟨steps, hex, hle⟩ := hprog (k := 0) pos2 (Equiv.refl (Fin 1)) (constSem true)
      repVarCSP repVarNice (by decide) 16 hfit
    simp only [hsat, ↓reduceIte] at hex
    rw [show repVarCSP.vars.length = 30 by decide, show repVarCSP.length = 1 by rfl] at hle
    exact ⟨r, C, prog, steps, hex, hle⟩
  · obtain ⟨r, C, prog, hprog⟩ := exists_program_cspCount_nice_singleWord
    have hfit : Fits 16 (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 1))
        (constSem true) repVarCSP repVarNice).wordBound :=
      (by decide : Fits 16 _).of_le
        (TreeCSPInstance.wordBound_ofNice_le pos2 true (Equiv.refl (Fin 1)) (constSem true)
          repVarCSP repVarNice (k := 0) (by decide))
    obtain ⟨steps, hex, hle⟩ := hprog (k := 0) pos2 (Equiv.refl (Fin 1)) (constSem true)
      repVarCSP repVarNice (by decide) 16 hfit
    rw [hcnt] at hex
    rw [show repVarCSP.vars.length = 30 by decide, show repVarCSP.length = 1 by rfl] at hle
    exact ⟨r, C, prog, steps, hex, hle⟩

/-- Single-variable tautology CSP on `Fin 1`. -/
@[expose] def singleVarCSP : CSP Unit (Fin 1) := [⟨(), [0]⟩]

/-- Empty-bag nice tree padded with `s` redundant `.join .leaf` nodes (size `2 * s + 1`). -/
@[expose] def paddedLeaf : ℕ → NiceTree (Fin 1)
  | 0 => .leaf
  | s + 1 => .join .leaf (paddedLeaf s)

private lemma paddedLeaf_props (s : ℕ) :
    (paddedLeaf s).bag = ∅ ∧ (paddedLeaf s).subtreeVerts = ∅ ∧
    (paddedLeaf s).LocalValid ∧ (paddedLeaf s).size = 2 * s + 1 ∧
    (paddedLeaf s).maxBagCard = 0 := by
  induction s with
  | zero => exact ⟨rfl, rfl, trivial, rfl, rfl⟩
  | succ s ih =>
    obtain ⟨hb, hsv, hlv, hsz, hmb⟩ := ih
    refine ⟨rfl, ?_, ⟨hb.symm, by simp [NiceTree.subtreeVerts], trivial, hlv⟩, ?_, ?_⟩
    · simp [paddedLeaf, NiceTree.subtreeVerts, hsv]
    · simp [paddedLeaf, NiceTree.size_join, hsz]; omega
    · simp [paddedLeaf, NiceTree.maxBagCard, NiceTree.bag, hmb]

/-- Width-`0`, `(2 * s + 3)`-node nice decomposition of `singleVarCSP.primalGraph`. -/
def paddedSingleVarNice (s : ℕ) : singleVarCSP.primalGraph.NiceTreeDecomposition where
  tree := .forget 0 (.introduce 0 (paddedLeaf s))
  localValid := by
    have ⟨hb, hsv, hlv, _, _⟩ := paddedLeaf_props s
    exact ⟨by simp [NiceTree.bag], by simp [hsv], hlv⟩
  bag_root := by
    have ⟨hb, _, _, _, _⟩ := paddedLeaf_props s
    simp [NiceTree.bag, hb]
  exists_mem_bag := fun v => by
    fin_cases v
    simp [NiceTree.subtreeVerts]
  exists_adj_mem_bag := fun u v huv => absurd (Subsingleton.elim u v) huv.1

/-- On a `103`-node padded width-`0` nice tree (`s = 50`) for a 1-variable CSP, `maxEntryBound`
stays `2 = 2 ^ 1` (instead of `2 ^ 103`), so single-word counting runs at `w = 16`. -/
example :
    (paddedSingleVarNice 50).size = 103 ∧
    (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 1)) (constSem true) singleVarCSP
      (paddedSingleVarNice 50)).maxEntryBound = 2 ∧
    (∃ r C : ℕ, ∃ prog : Program .exact r,
      ∃ steps,
        Executes 16 prog (.init (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 1))
          (constSem true) singleVarCSP (paddedSingleVarNice 50)).encode) 2 steps ∧
        steps ≤ C * (cspNiceStepBound 2 103 0 1 1 + 1) + 1) := by
  have hsz : (paddedSingleVarNice 50).size = 103 := by
    change ((NiceTree.forget 0 (.introduce 0 (paddedLeaf 50))).size) = 103
    have := (paddedLeaf_props 50).2.2.2.1
    simp [NiceTree.size_forget, NiceTree.size_introduce, this]
  have hwk : (paddedSingleVarNice 50).width ≤ 0 := by
    rw [SimpleGraph.NiceTreeDecomposition.width, NiceTree.width_le_iff]
    have ⟨hb, _, _, _, hmb⟩ := paddedLeaf_props 50
    simp [paddedSingleVarNice, NiceTree.maxBagCard, NiceTree.bag, hb, hmb]
  have hme : (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 1)) (constSem true)
      singleVarCSP (paddedSingleVarNice 50)).maxEntryBound = 2 := by
    rw [TreeCSPInstance.maxEntryBound_ofNice_eq]
    decide
  refine ⟨hsz, hme, ?_⟩
  obtain ⟨r, C, prog, hprog⟩ := exists_program_cspCount_nice_singleWord
  have hfit : Fits 16 (TreeCSPInstance.ofNice true 2 pos2 (Equiv.refl (Fin 1))
      (constSem true) singleVarCSP (paddedSingleVarNice 50)).wordBound := by
    have hwb := TreeCSPInstance.wordBound_ofNice_le pos2 true (Equiv.refl (Fin 1))
      (constSem true) singleVarCSP (paddedSingleVarNice 50) hwk
    rw [hsz] at hwb
    exact (by decide : Fits 16 _).of_le hwb
  obtain ⟨steps, hex, hle⟩ := hprog (k := 0) pos2 (Equiv.refl (Fin 1)) (constSem true)
    singleVarCSP (paddedSingleVarNice 50) hwk 16 hfit
  have hcnt : (@CSP.modelCount _ _ (Fin 2) _ inferInstance ⟨⟨0, pos2⟩⟩
      (constSem true) singleVarCSP) = 2 := by
    rw [← cspCountNice_eq_modelCount pos2 (constSem true) (paddedSingleVarNice 0)]
    decide
  rw [hcnt] at hex
  rw [hsz, show singleVarCSP.vars.length = 1 by decide, show singleVarCSP.length = 1 by rfl] at hle
  exact ⟨r, C, prog, steps, hex, hle⟩

end Cslib.Tests.TreeDecompositionCSP
