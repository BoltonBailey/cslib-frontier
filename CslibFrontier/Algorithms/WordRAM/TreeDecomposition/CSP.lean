/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.Model
public import CslibFrontier.Computability.WordRAM.Function
import CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP.Pass
import CslibFrontier.Computability.WordRAM.Realization.Program.Standard

/-!
# Word-RAM DP for extensional finite-domain CSPs over serialized nice tree decompositions

This module certifies one fixed exact-basis Word-RAM (`Program .exact r`) program solving
**extensional finite-domain CSPs** whose input is a **pre-serialized nice tree decomposition**
together with **pre-materialized constraint truth tables** (`TreeCSPInstance.encode`).

## Computational model and scope

* **External preprocessing (uncharged by the Word-RAM)**:
  - `ConstraintTable.ofConstraint` deduplicates repeated variables in `c.scope` and materializes a
    `q ^ |c.scope.toFinset|`-word truth table (`≤ q ^ (k + 1)` entries for width-`k` decompositions
    of `F.primalGraph`) before `.init inst.encode`.
  - The nice-tree theorems (`exists_program_cspDecide_nice`,
    `exists_program_cspCount_nice_singleWord`) take a caller-supplied `NiceTreeDecomposition`.
  - The demoted corollaries `exists_program_cspDecide_of_toNiceTreePruned` and
    `exists_program_cspCount_of_toNiceTreePruned_singleWord` additionally compute
    `R.toNiceTreePruned` externally before `.init inst.encode`, so their step bound
    `cspPrunedNiceStepBound` does not depend on or charge the rooted decomposition's node count `n`.
    Implementing and charging rooted-to-nice normalization (Cygan et al., *Parameterized
    Algorithms*, Lemma 7.4) on the Word-RAM remains open (#9170).
* **Charged Word-RAM DP phases**:
  - Bag materialization and erasure (`copyBagProg`, `eraseBagProg`),
  - Radix decoding and Horner projection (`lookupRadixProg`, `radixProjProg`),
  - Constraint truth-table scanning and indexing (`checkLeafConstraintsProg`,
    `checkIntroConstraintsProg`),
  - Bottom-up table combination across `leaf`, `introduce`, `forget`, and `join` nodes.
* **Word-width conventions**:
  - **Decision mode (`counting = false`)**: all DP entries lie in `{0, 1}` (`maxEntryBound = 1`),
    so logarithmic word width `w = O(log(m + N.size + |F.vars| + |F| + q ^ (k + 1)))` suffices
    (`TreeCSPInstance.wordBound_ofNice_le`).
  - **Single-word counting mode (`counting = true`)**: DP entries are bounded by
    `q ^ activeForgetCount inst.vars inst.tree` (`= q ^ F.numVars` on valid nice tree
    decompositions of `F.primalGraph`, eliminating spurious dependence on redundant tree nodes;
    `TreeCSPInstance.maxEntryBound_ofNice_eq`). Because `Basis.exact` executes single-word addition
    at `forget` and multiplication at `join` in unit cost, counting requires wide words
    `w > F.numVars · log₂ q` (matching the single-word arithmetic convention of
    `CslibFrontier.Algorithms.WordRAM.HamiltonianCount`). Logarithmic-word multi-word exact model
    counting remains open (#9170).

The implementation is factored under `CslibFrontier.Algorithms.WordRAM.TreeDecomposition.CSP`
into `Model` (pure DP specification, encoding, and bounds; publicly re-exported here), `Radix`,
`BagOps`, `ConstraintScan`, `NodeDesc`, parallel node handlers `LeafIntro`, `Forget`, and `Join`,
`NodeStep`, and `Pass` (imported privately so the top-level interface stays minimal).

## Main definitions

* `Cslib.Algorithms.WordRAM.TreeDecomposition.ConstraintTable`: materialized truth table of a
  constraint over `ℕ` variable indices (with deduplicated scope via `ConstraintTable.ofConstraint`).
* `Cslib.Algorithms.WordRAM.TreeDecomposition.encodeNiceTree`: post-order 4-word-per-node
  serialization of `NiceTree ℕ`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.activeForgetCount`: active-variable `forget` count
  giving the tight counting-mode entry exponent.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.TreeCSPInstance`: serialized extensional CSP + nice
  tree decomposition instance (`counting = false` for decision, `counting = true` for single-word
  wide-word exact model counting), with constructors `ofNiceTree`, `ofNice`, and the external
  preprocessing helper `ofToNiceTreePruned`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.cspNiceStepBound`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.cspPrunedNiceStepBound`: explicit FPT step-count
  polynomials for the nice-tree DP phase.

## Main results

* `Cslib.Algorithms.WordRAM.TreeDecomposition.exists_program_csp_treeDecomposition`,
  `Cslib.Algorithms.WordRAM.TreeDecomposition.uniformComputableInTime_csp_treeDecomposition`:
  one fixed Word-RAM program computes `TreeCSPInstance.result` within
  `C * (inst.stepBound + 1) + 1` instructions whenever `Fits w inst.wordBound`.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.exists_program_cspDecide_nice`: logarithmic-word FPT
  Word-RAM satisfiability over a pre-serialized `NiceTreeDecomposition` and pre-materialized
  constraint truth tables.
* `Cslib.Algorithms.WordRAM.TreeDecomposition.exists_program_cspCount_nice_singleWord`: single-word
  wide-word (`w > F.numVars · log₂ q`, unit-cost `Basis.exact` arithmetic) FPT Word-RAM exact model
  counting over a pre-serialized `NiceTreeDecomposition` and pre-materialized constraint tables.
* `TreeDecomposition.exists_program_cspDecide_of_toNiceTreePruned`,
  `TreeDecomposition.exists_program_cspCount_of_toNiceTreePruned_singleWord`:
  demoted intermediate corollaries where rooted-to-nice pruning
  (`RootedTreeDecomposition.toNiceTreePruned`) is computed externally outside the Word-RAM and
  uncharged (#9170; single-word wide-word counting for the second).
-/

public section

namespace Cslib.Algorithms.WordRAM.TreeDecomposition

open SimpleGraph
open Cslib.Logic.PL
open Cslib.Algorithms.Lean.TreeDecomposition
open Cslib.DataStructure
open Cslib.WordRAM
open Cslib.WordRAM.Realization

/-- One fixed exact-basis Word-RAM program computes `TreeCSPInstance.result` within
`≤ C * (inst.stepBound + 1) + 1` instructions for every word width `w` satisfying
`Fits w inst.wordBound` and `InputFits w inst.encode`. -/
theorem exists_program_csp_treeDecomposition :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      prog.ComputesInTime
        (fun _ inst => inst.encode)
        (fun inst _ => C * (inst.stepBound + 1) + 1)
        (fun inst w => Fits w inst.wordBound)
        TreeCSPInstance.result := by
  obtain ⟨r, C, pc, prog, _, _, hexec⟩ :=
    runTreeCSPProg_realizes.exists_standard_init_program_state_from_words (0 : Fin 1)
  refine ⟨r, C, prog, fun inst w hw hin => ?_⟩
  obtain ⟨hval, hres, hcost⟩ := runTreeCSPProg_spec inst hw
  obtain ⟨y, n, hruns, hhalt, _, _, hn_le⟩ :=
    hexec w () inst.encode (fun j => Fin.elim0 j) (Nat.zero_le _)
      (hw.of_le <| by
        unfold TreeCSPInstance.wordBound
        dsimp only
        omega)
      hin ⟨inst, rfl, hw⟩ hval
  rw [clientResult_width, hres] at hhalt
  exact ⟨n + 1, ⟨⟨pc, y⟩, n, hruns, hhalt, rfl⟩,
    hn_le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C (by omega)) 1)⟩

/-- Uniform exact-basis Word-RAM computability certificate for `TreeCSPInstance.result`. -/
theorem uniformComputableInTime_csp_treeDecomposition :
    ∃ C : ℕ,
      UniformComputableInTime .exact
        TreeCSPInstance.result
        (fun _ inst => inst.encode)
        (fun inst _ => C * (inst.stepBound + 1) + 1)
        (fun inst w => Fits w inst.wordBound) := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_csp_treeDecomposition
  refine ⟨C, r, prog, hcomp, fun inst => ?_⟩
  obtain ⟨w, hw_le, hin⟩ := InputFits.exists_width inst.encode inst.wordBound
  exact ⟨w, (fits_self inst.wordBound).mono hw_le, hin⟩

private theorem steps_le_of_stepBound_le {steps C a b : ℕ} (hsteps : steps ≤ C * (a + 1) + 1)
    (hab : a ≤ b) : steps ≤ C * (b + 1) + 1 :=
  hsteps.trans (Nat.add_le_add_right (Nat.mul_le_mul_left C (Nat.add_le_add_right hab 1)) 1)

open Classical in
/-- **Word-RAM Extensional CSP Decision (Supplied Nice Tree Decomposition).** One fixed exact-basis
Word-RAM program decides `CSP.Satisfiable sem F` (returning `1` if satisfiable, `0` otherwise) from
the serialized nice tree decomposition `N` (`N.width ≤ k`) and externally materialized,
scope-deduplicated constraint truth tables (`TreeCSPInstance.ofNice false ...`) in
`≤ C * (cspNiceStepBound q N.size k |F.vars| |F| + 1) + 1` instructions at any word width `w`
satisfying `Fits w inst.wordBound`. Because decision-mode DP entries lie in `{0, 1}`,
`TreeCSPInstance.wordBound_ofNice_le` guarantees logarithmic word width
`w = O(log(m + N.size + |F.vars| + |F| + q ^ (k + 1)))`. Tree-decomposition construction and
constraint truth-table materialization (`ConstraintTable.ofConstraint`) are external to the
Word-RAM and uncharged. -/
theorem exists_program_cspDecide_nice :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      ∀ {Rel V : Type*} [DecidableEq V] {q m k : ℕ} (hq : 0 < q) (e : V ≃ Fin m)
        (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
        (N : F.primalGraph.NiceTreeDecomposition),
        N.width ≤ k →
        ∀ w : ℕ,
          let inst := TreeCSPInstance.ofNice false q hq e sem F N
          Fits w inst.wordBound →
          ∃ steps,
            Executes w prog (.init inst.encode) (if CSP.Satisfiable sem F then 1 else 0) steps ∧
            steps ≤ C * (cspNiceStepBound q N.size k F.vars.length F.length + 1) + 1 := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_csp_treeDecomposition
  refine ⟨r, C, prog, fun {_ _} [_] {q _ _} hq e sem F N hk w hw => ?_⟩
  let inst := TreeCSPInstance.ofNice false q hq e sem F N
  obtain ⟨steps, hexec, hsteps⟩ := hcomp inst w hw (inputFits_encode inst hw)
  have hres : inst.result = if CSP.Satisfiable sem F then 1 else 0 := by
    dsimp only [inst, TreeCSPInstance.ofNice]
    rw [TreeCSPInstance.result_ofNiceTree_decide]
    exact if_congr (cspDecideNice_eq_true_iff hq sem N) rfl rfl
  rw [hres] at hexec
  exact ⟨steps, hexec, steps_le_of_stepBound_le hsteps
    (TreeCSPInstance.stepBound_ofNice_le hq false e sem F N hk)⟩

/-- **Single-Word Wide-Word (`w > F.numVars · log₂ q`) Word-RAM Extensional CSP Exact Model
Counting (Supplied Nice Tree Decomposition).** One fixed exact-basis Word-RAM program computes
`CSP.modelCount sem F` from the serialized nice tree decomposition `N` (`N.width ≤ k`) and
externally materialized, scope-deduplicated constraint truth tables (`TreeCSPInstance.ofNice true`)
in `≤ C * (cspNiceStepBound q N.size k |F.vars| |F| + 1) + 1` instructions at any word width `w`
satisfying `Fits w inst.wordBound`.

On valid nice tree decompositions, `inst.maxEntryBound = q ^ F.numVars`
(`TreeCSPInstance.maxEntryBound_ofNice_eq`, independent of redundant tree nodes), so this theorem
operates in the **wide-word single-register regime** (`w > F.numVars · log₂ q`) where `Basis.exact`
charges unit cost for adding (`forget`) and multiplying (`join`) single-word counts (matching
`CslibFrontier.Algorithms.WordRAM.HamiltonianCount`). Logarithmic-word multi-word exact counting,
tree-decomposition construction, and truth-table materialization remain open (#9170). -/
theorem exists_program_cspCount_nice_singleWord :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      ∀ {Rel V : Type*} [DecidableEq V] {q m k : ℕ} (hq : 0 < q) (e : V ≃ Fin m)
        (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
        (N : F.primalGraph.NiceTreeDecomposition),
        N.width ≤ k →
        ∀ w : ℕ,
          let inst := TreeCSPInstance.ofNice true q hq e sem F N
          Fits w inst.wordBound →
          ∃ steps,
            Executes w prog (.init inst.encode)
              (@CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F) steps ∧
            steps ≤ C * (cspNiceStepBound q N.size k F.vars.length F.length + 1) + 1 := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_csp_treeDecomposition
  refine ⟨r, C, prog, fun {_ _} [_] {q _ _} hq e sem F N hk w hw => ?_⟩
  let inst := TreeCSPInstance.ofNice true q hq e sem F N
  obtain ⟨steps, hexec, hsteps⟩ := hcomp inst w hw (inputFits_encode inst hw)
  rw [TreeCSPInstance.result_ofNice_count hq e sem F N] at hexec
  exact ⟨steps, hexec, steps_le_of_stepBound_le hsteps
    (TreeCSPInstance.stepBound_ofNice_le hq true e sem F N hk)⟩

open Classical in
/-- Intermediate step (not a rooted-tree Word-RAM algorithm or a Word-RAM formalization of Cygan
et al., *Parameterized Algorithms*, Lemma 7.4): corollary of `exists_program_cspDecide_nice` in
which `R.toNiceTreePruned` and `ConstraintTable.ofConstraint` are computed externally outside the
Word-RAM and uncharged before `.init inst.encode`. Consequently, `cspPrunedNiceStepBound` bounds
only the post-normalization nice-tree DP phase and has no dependence on the input rooted tree's
node count `n`. Executing and charging rooted-to-nice normalization on the Word-RAM remains open
(#9170). -/
theorem exists_program_cspDecide_of_toNiceTreePruned :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      ∀ {Rel V : Type*} [LinearOrder V] {q m n k : ℕ} (hq : 0 < q) (e : V ≃ Fin m)
        (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
        (R : F.primalGraph.RootedTreeDecomposition n),
        R.width ≤ k →
        ∀ w : ℕ,
          let inst := TreeCSPInstance.ofToNiceTreePruned false q hq e sem F R
          Fits w inst.wordBound →
          ∃ steps,
            Executes w prog (.init inst.encode) (if CSP.Satisfiable sem F then 1 else 0) steps ∧
            steps ≤ C * (cspPrunedNiceStepBound q m k F.vars.length F.length + 1) + 1 := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_csp_treeDecomposition
  refine ⟨r, C, prog, fun {_ _} [_] {q _ _ _} hq e sem F R hk w hw => ?_⟩
  let inst := TreeCSPInstance.ofToNiceTreePruned false q hq e sem F R
  obtain ⟨steps, hexec, hsteps⟩ := hcomp inst w hw (inputFits_encode inst hw)
  have hres : inst.result = if CSP.Satisfiable sem F then 1 else 0 := by
    dsimp only [inst, TreeCSPInstance.ofToNiceTreePruned, TreeCSPInstance.ofNice]
    rw [TreeCSPInstance.result_ofNiceTree_decide]
    exact if_congr (cspDecideNice_eq_true_iff hq sem R.toNiceTreePruned) rfl rfl
  rw [hres] at hexec
  exact ⟨steps, hexec, steps_le_of_stepBound_le hsteps
    (TreeCSPInstance.stepBound_ofToNiceTreePruned_le hq false e sem F R hk)⟩

/-- Intermediate step (not a rooted-tree Word-RAM algorithm, not a Word-RAM formalization of Cygan
et al., *Parameterized Algorithms*, Lemma 7.4, and not a logarithmic-word counting algorithm):
single-word wide-word (`w > F.numVars · log₂ q`, unit-cost `Basis.exact` arithmetic) corollary of
`exists_program_cspCount_nice_singleWord` in which `R.toNiceTreePruned` and
`ConstraintTable.ofConstraint` are computed externally outside the Word-RAM and uncharged before
`.init inst.encode`. Consequently, `cspPrunedNiceStepBound` bounds only the post-normalization
nice-tree DP phase and has no dependence on `n`. Executing and charging rooted-to-nice
normalization on the Word-RAM and logarithmic-word multi-word exact counting remain open (#9170).
-/
theorem exists_program_cspCount_of_toNiceTreePruned_singleWord :
    ∃ r C : ℕ, ∃ prog : Program .exact r,
      ∀ {Rel V : Type*} [LinearOrder V] {q m n k : ℕ} (hq : 0 < q) (e : V ≃ Fin m)
        (sem : Rel → List (Fin q) → Bool) (F : CSP Rel V)
        (R : F.primalGraph.RootedTreeDecomposition n),
        R.width ≤ k →
        ∀ w : ℕ,
          let inst := TreeCSPInstance.ofToNiceTreePruned true q hq e sem F R
          Fits w inst.wordBound →
          ∃ steps,
            Executes w prog (.init inst.encode)
              (@CSP.modelCount _ _ (Fin q) _ inferInstance ⟨⟨0, hq⟩⟩ sem F) steps ∧
            steps ≤ C * (cspPrunedNiceStepBound q m k F.vars.length F.length + 1) + 1 := by
  obtain ⟨r, C, prog, hcomp⟩ := exists_program_csp_treeDecomposition
  refine ⟨r, C, prog, fun {_ _} [_] {q _ _ _} hq e sem F R hk w hw => ?_⟩
  let inst := TreeCSPInstance.ofToNiceTreePruned true q hq e sem F R
  obtain ⟨steps, hexec, hsteps⟩ := hcomp inst w hw (inputFits_encode inst hw)
  rw [TreeCSPInstance.result_ofToNiceTreePruned_count hq e sem F R] at hexec
  exact ⟨steps, hexec, steps_le_of_stepBound_le hsteps
    (TreeCSPInstance.stepBound_ofToNiceTreePruned_le hq true e sem F R hk)⟩

end Cslib.Algorithms.WordRAM.TreeDecomposition
