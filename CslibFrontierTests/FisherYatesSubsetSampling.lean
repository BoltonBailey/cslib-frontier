/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module

import CslibFrontier.Computability.Probabilistic.Sampling.FisherYates
import CslibFrontier.Computability.Probabilistic.Sampling.SubsetUnranking
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.NormNum

/-!
Tests for `FisherYates` and `SubsetUnranking` under ordinary `import`:
rank-order comparison between false-first (`Cslib.BitString.unrankCombination`) and include-first
(`m.choose n - 1 - r`), boundary cases (`n = 0`, `n = m`), `listSwap` / `permOfEquiv` conventions
on `Fin 3`, and client checks of the public probabilistic and PPT APIs.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.FisherYatesSubsetSampling

open Cslib Cslib.BitString Cslib.Probability Turing.MultiTapeTM
open scoped ENNReal

/-! ### 1. Combination rank-order comparison and subset-sampler boundaries -/

-- At `m = 3, n = 2`, false-first (`unrankCombination`) and include-first (`m.choose n - 1 - r`)
-- assign opposite endpoints to rank `0` and rank `2` while agreeing on rank `1`.
example :
    unrankCombination 3 2 0 = [false, true, true] ∧
    unrankCombination 3 2 (Nat.choose 3 2 - 1 - 0) = [true, true, false] ∧
    unrankCombination 3 2 0 ≠ unrankCombination 3 2 (Nat.choose 3 2 - 1 - 0) ∧
    unrankCombination 3 2 1 = [true, false, true] ∧
    unrankCombination 3 2 (Nat.choose 3 2 - 1 - 1) = [true, false, true] ∧
    unrankCombination 3 2 2 = [true, true, false] ∧
    unrankCombination 3 2 (Nat.choose 3 2 - 1 - 2) = [false, true, true] := by
  decide

example :
    supportOfList 3 (unrankCombination 3 2 0) = ({1, 2} : Finset (Fin 3)) ∧
    supportOfList 3 (unrankCombination 3 2 (Nat.choose 3 2 - 1 - 0)) =
      ({0, 1} : Finset (Fin 3)) ∧
    supportOfList 3 (unrankCombination 3 2 0) ≠
      supportOfList 3 (unrankCombination 3 2 (Nat.choose 3 2 - 1 - 0)) := by
  decide

-- Boundary cases `n = 0`, `n = m`, and `m = n = 0` for unranking and support conversion.
example :
    unrankCombination 3 0 0 = [false, false, false] ∧
    supportOfList 3 (unrankCombination 3 0 0) = (∅ : Finset (Fin 3)) ∧
    unrankCombination 3 3 0 = [true, true, true] ∧
    supportOfList 3 (unrankCombination 3 3 0) = (Finset.univ : Finset (Fin 3)) ∧
    unrankCombination 0 0 0 = [] := by
  decide

-- Support invariants at boundary cases `n = 0` and `n = m`.
example {w : List Bool} (hw : w ∈ (ProbComp.eval (sampleSubsetProgram 3 0 4)).support) :
    w.length = 3 ∧ w.count true = 0 :=
  mem_support_sampleSubsetProgram (by decide : 0 ≤ 3) hw

example {w : List Bool} (hw : w ∈ (ProbComp.eval (sampleSubsetProgram 3 3 4)).support) :
    w.length = 3 ∧ w.count true = 3 :=
  mem_support_sampleSubsetProgram le_rfl hw

-- Ordinary-import client check of `isPPTOn_sampleSubsetProgram` with runtime unary `(m, n, width)`.
example :
    IsPPTOn (encPair (encPair encUnary encUnary) encUnary) encBits
      (fun p : (ℕ × ℕ) × ℕ => sampleSubsetProgram p.1.1 p.1.2 p.2) :=
  isPPTOn_sampleSubsetProgram
    ((ComputableInPolyTime.fst encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary))
    ((ComputableInPolyTime.snd encUnary encUnary).comp
      (ComputableInPolyTime.fst (encPair encUnary encUnary) encUnary))
    (ComputableInPolyTime.snd (encPair encUnary encUnary) encUnary)

-- Ordinary-import client checks of `dist_eval_sampleSubsetProgram_le` at boundary and interior
-- parameters, including direct composition with `PMF.dist_map_le`.
open scoped Cslib.Probability.PMF in
example :
    dist ((ProbComp.eval (sampleSubsetProgram 3 2 10)).map (supportOfList 3))
      ((@PMF.uniformOfFintype {S : Finset (Fin 3) // S.card = 2} _
        ⟨(subsetEquiv 3 2).symm ⟨0, by decide⟩⟩).map Subtype.val) ≤ 3 / 1024 := by
  have h := dist_eval_sampleSubsetProgram_le (m := 3) (n := 2) (width := 10) (by decide)
  have hchoose : (Nat.choose 3 2 : ℝ) / (2 : ℝ) ^ 10 = 3 / 1024 := by
    norm_num [show Nat.choose 3 2 = 3 by decide]
  exact h.trans_eq hchoose

open scoped Cslib.Probability.PMF in
example (f : Finset (Fin 3) → Bool) :
    dist (((ProbComp.eval (sampleSubsetProgram 3 0 4)).map (supportOfList 3)).map f)
      (((@PMF.uniformOfFintype {S : Finset (Fin 3) // S.card = 0} _
        ⟨(subsetEquiv 3 0).symm ⟨0, by decide⟩⟩).map Subtype.val).map f) ≤ 1 / 16 := by
  have h := (PMF.dist_map_le _ _ f).trans
    (dist_eval_sampleSubsetProgram_le (m := 3) (n := 0) (width := 4) (by decide))
  exact h.trans_eq (by norm_num)

open scoped Cslib.Probability.PMF in
example :
    dist ((ProbComp.eval (sampleSubsetProgram 3 3 4)).map (supportOfList 3))
      ((@PMF.uniformOfFintype {S : Finset (Fin 3) // S.card = 3} _
        ⟨(subsetEquiv 3 3).symm ⟨0, by decide⟩⟩).map Subtype.val) ≤ 1 / 16 := by
  have h := dist_eval_sampleSubsetProgram_le (m := 3) (n := 3) (width := 4) le_rfl
  exact h.trans_eq (by norm_num)

/-! ### 2. `listSwap` / `permOfEquiv` boundary checks and Fisher–Yates client checks -/

-- Boundary case `n = 0` and identity permutation.
example : permOfEquiv (1 : Equiv.Perm (Fin 0)) = [] := by decide
example : permOfEquiv (1 : Equiv.Perm (Fin 3)) = [0, 1, 2] := by decide

-- Self-swap (`i = j`), distinct swap (`i ≠ j`), and right-multiplication convention
-- `π * Equiv.swap i j` distinguished from left multiplication `Equiv.swap i j * π` on `Fin 3`.
private def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
private def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

example :
    permOfEquiv swap01 = [1, 0, 2] ∧
    listSwap (permOfEquiv swap01) 1 1 = permOfEquiv swap01 ∧
    listSwap (permOfEquiv swap01) 1 2 = [1, 2, 0] ∧
    permOfEquiv (swap01 * swap12) = [1, 2, 0] ∧
    permOfEquiv (swap12 * swap01) = [2, 0, 1] ∧
    listSwap (permOfEquiv swap01) 1 2 = permOfEquiv (swap01 * swap12) ∧
    listSwap (permOfEquiv swap01) 1 2 ≠ permOfEquiv (swap12 * swap01) := by
  decide

-- Ordinary-import client checks of the Fisher–Yates public interface.
example (n : ℕ) :
    fisherYatesTarget n 0 1 = PMF.uniformOfFintype (Equiv.Perm (Fin n)) :=
  fisherYatesTarget_zero n

example (n i : ℕ) (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∀ st' ∈ (ProbComp.eval (fyBatch n i (permOfEquiv π))).support,
      ∃ (i' : ℕ) (π' : Equiv.Perm (Fin n)), i' ≤ n ∧ st' = (i', permOfEquiv π') :=
  fyBatch_support hi π

-- Explicit satisfiable continuation witness for `fyBatch_harmonic`, exercising
-- `permOfEquiv_injective` under ordinary import.
example (n i : ℕ) (hi : i ≤ n) (π : Equiv.Perm (Fin n)) :
    ∃ target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)),
      (∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
        target (j, permOfEquiv σ) = fisherYatesTarget n j σ) ∧
      (ProbComp.eval (fyBatch n i (permOfEquiv π))).bind target =
        fisherYatesTarget n i π := by
  classical
  let target : ℕ × List ℕ → PMF (Equiv.Perm (Fin n)) := fun st =>
    if h : ∃ σ : Equiv.Perm (Fin n), permOfEquiv σ = st.2 then
      fisherYatesTarget n st.1 h.choose
    else
      PMF.pure 1
  have htarget : ∀ (j : ℕ) (σ : Equiv.Perm (Fin n)), j ≤ n →
      target (j, permOfEquiv σ) = fisherYatesTarget n j σ := by
    intro j σ _
    have hex : ∃ τ : Equiv.Perm (Fin n), permOfEquiv τ = permOfEquiv σ := ⟨σ, rfl⟩
    simp only [target, hex, ↓reduceDIte]
    rw [permOfEquiv_injective n hex.choose_spec]
  exact ⟨target, htarget, fyBatch_harmonic hi π target htarget⟩

example (n i : ℕ) (perm : List ℕ) :
    (ProbComp.eval (fyBatch n i perm)).toOuterMeasure {p : ℕ × List ℕ | p.1 < n} ≤ 2⁻¹ :=
  fyBatch_retry_le_half n i perm

example :
    IsPPTOn (encPair encUnary (encPair encUnary encPermList)) (encPair encUnary encPermList)
      (fun q : ℕ × ℕ × List ℕ => fyBatch q.1 q.2.1 q.2.2) :=
  isPPTOn_fyBatch

end CslibFrontierTests.FisherYatesSubsetSampling
