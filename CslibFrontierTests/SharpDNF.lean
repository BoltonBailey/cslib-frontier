/-
Copyright (c) 2026 Samuel Schlesinger, Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Christian Reitwiessner
-/

import CslibFrontier.Computability.Complexity.Classes.Hierarchy.Polynomial
import CslibFrontier.Computability.Complexity.Problems.SharpCycle
import CslibFrontier.Computability.Complexity.Problems.SharpDNF
import CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT
import CslibFrontier.Logics.Propositional.Resolution.ResK
import CslibFrontier.Probability.PMF.ToReal

/-!
# Tests for `#DNF`, `#CYCLE`, `#3SAT`, and irregular time-hierarchy clocks

Concrete boundary checks and witnesses across:
- `CslibFrontier.Computability.Complexity.Problems.SharpDNF`
- `CslibFrontier.Computability.Complexity.Problems.SharpCycle`
- `CslibFrontier.Computability.Complexity.Problems.SharpThreeSAT`
- `CslibFrontier.Computability.Complexity.Classes.Hierarchy.Polynomial`
-/

namespace CslibFrontierTests.SharpDNF

section DNF

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Complexity.KarpLubyMadras

private def single : DNF ℕ := [[(0, true)]]
private def orTwo : DNF ℕ := [[(0, true)], [(1, true)]]
private def contra : DNF ℕ := [[(0, true), (0, false)], [(0, true), (1, true)]]
private def unsat : DNF ℕ := [[(0, true), (0, false)]]

-- Model counts (incl. empty formula, empty term, contradictory term, repeated literal),
-- consistency, and minimum consistent width.
example :
    SharpDNF single = 1 ∧
    SharpDNF orTwo = 3 ∧
    SharpDNF contra = 1 ∧
    SharpDNF unsat = 0 ∧
    SharpDNF [] = 0 ∧
    SharpDNF [[]] = 1 ∧
    SharpDNF [[(0, true), (0, true)]] = 1 := by
  simp only [SharpDNF, DNF.modelCount_eq_card_filter]
  decide +kernel

example :
    Term.varWidth ([(0, true), (0, true)] : Term ℕ) = 1 ∧
    Term.consistent ([(0, true), (1, false)] : Term ℕ) = true ∧
    Term.consistent ([(0, true), (0, false)] : Term ℕ) = false ∧
    minWidth orTwo = 1 ∧
    minWidth contra = 2 ∧
    minWidth unsat = 1 := by
  decide +kernel

/-- Distinct-variable width (`Term.varWidth`) vs. distinct-literal width (`Clause.width` and
`DNF.termWidth`) on a contradictory literal pair `[pos 0, neg 0]`. -/
theorem term_varWidth_separates_literal_width :
    Term.varWidth ([(0, true), (0, false)] : Term ℕ) = 1 ∧
    Clause.width ([(0, true), (0, false)] : Clause ℕ) = 2 ∧
    DNF.termWidth ([[(0, true), (0, false)]] : DNF ℕ) = 2 := by
  decide +kernel

-- Exact trial probabilities for `orTwo` (`3/8`), `contra` (`1/4`), and `unsat` (`0`).
example :
    (ProbComp.eval (trial orTwo) true).toReal = 3 / 8 ∧
    (ProbComp.eval (trial contra) true).toReal = 1 / 4 ∧
    (ProbComp.eval (trial unsat) true).toReal = 0 := by
  have h1 : DNF.modelCount orTwo = 3 := by rw [DNF.modelCount_eq_card_filter]; decide +kernel
  have h2 : Probability.dyadicSize orTwo.length = 4 := by decide +kernel
  have h3 : CNF.numVars orTwo - minWidth orTwo = 1 := by decide +kernel
  have hc1 : DNF.modelCount contra = 1 := by rw [DNF.modelCount_eq_card_filter]; decide +kernel
  have hc2 : Probability.dyadicSize contra.length = 4 := by decide +kernel
  have hc3 : CNF.numVars contra - minWidth contra = 0 := by decide +kernel
  have hu1 : DNF.modelCount unsat = 0 := by rw [DNF.modelCount_eq_card_filter]; decide +kernel
  simp only [eval_trial_true_toReal, h1, h2, h3, hc1, hc2, hc3, hu1]
  norm_num

-- Relative-error predicate boundaries (in-range, out-of-range, and zero count).
example :
    ApproxWithin 3 4 7 2 ∧ ¬ApproxWithin 3 4 4 1 ∧
    ApproxWithin 0 4 0 5 ∧ ¬ApproxWithin 0 4 1 5 := by
  refine ⟨⟨by norm_num, by norm_num [abs_of_nonneg]⟩, ?_, ⟨by norm_num, by norm_num⟩,
    fun h => absurd h.num_eq_zero one_ne_zero⟩
  rintro ⟨-, h⟩
  norm_num [abs_of_nonneg] at h

end DNF

section Cycle

open Cslib.Complexity

-- Self-loop, non-cycle vertex, opposite-arc rotation equality, undeclared vertex, and empty graph.
example :
    (⟨[0], [(0, 0)]⟩ : Graph).IsSimpleCycle ([0] : Cycle ℕ) ∧
    ¬ (⟨[0], []⟩ : Graph).IsSimpleCycle ([0] : Cycle ℕ) ∧
    (⟨[0, 1], [(0, 1), (1, 0)]⟩ : Graph).IsSimpleCycle ([0, 1] : Cycle ℕ) ∧
    ([0, 1] : Cycle ℕ) = ([1, 0] : Cycle ℕ) ∧
    ¬ (⟨[0], [(0, 1), (1, 0)]⟩ : Graph).IsSimpleCycle ([0, 1] : Cycle ℕ) := by
  refine ⟨by simp [Graph.isSimpleCycle_coe], by simp [Graph.isSimpleCycle_coe],
    by simp [Graph.isSimpleCycle_coe], Cycle.coe_eq_coe.2 ⟨1, rfl⟩,
    by simp [Graph.isSimpleCycle_coe]⟩

example : SharpCycle ⟨[], []⟩ = 0 := by
  refine (Set.ncard_eq_zero (SharpCycle.finite_setOf_isSimpleCycle _)).2
    (Set.eq_empty_iff_forall_notMem.2 fun c hc => ?_)
  induction c using Quotient.inductionOn with
  | h p =>
    obtain ⟨hne, -, hv, -⟩ := Graph.isSimpleCycle_coe.1 hc
    obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hne
    simpa using hv a List.mem_cons_self

end Cycle

section ThreeSAT

open Cslib.Complexity

-- Width-4 guard yields `0`, while `toSharpThreeSAT` preserves all `15` models.
example :
    SharpThreeSAT [[(0, true)], [(1, true), (2, true), (3, true), (4, true)]] = 0 ∧
    SharpThreeSAT (toSharpThreeSAT [[(0, true), (1, true), (2, true), (3, true)]]) = 15 ∧
    SharpThreeSAT (toSharpThreeSAT [[(0, true)], [(1, true), (2, true), (3, true), (4, true)]]) =
      15 := by
  simp only [sharpThreeSAT_toSharpThreeSAT]
  decide

end ThreeSAT

section TimeHierarchy

open Cslib.Complexity Turing.MultiTapeTM Filter

-- Irregular clock: frequent domination gives a diagonal separation while eventual domination fails.
private def irregular (n : ℕ) : ℕ := if n % 2 = 0 then n else (n + 1) ^ 2

private theorem frequently_irregular (c : ℕ) :
    ∃ᶠ n in atTop, c * irregular n + c ≤ (n + 1) ^ 2 := by
  rw [frequently_atTop]
  intro N
  refine ⟨2 * (N + c + 1), by omega, ?_⟩
  have heven : 2 * (N + c + 1) % 2 = 0 := by omega
  simp only [irregular, heven, ↓reduceIte]
  nlinarith

example : {x | timeDiagonal (fun n => (n + 1) ^ 2) x = true} ∉ DTIME encBits irregular :=
  setOf_timeDiagonal_notMem_DTIME_of_frequently_le frequently_irregular

example : ¬∀ᶠ n in atTop, 2 * irregular n + 2 ≤ (n + 1) ^ 2 := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  have hbad := hN (2 * N + 1) (by omega)
  have hodd : (2 * N + 1) % 2 ≠ 0 := by omega
  simp only [irregular, hodd, ↓reduceIte] at hbad
  omega

end TimeHierarchy

end CslibFrontierTests.SharpDNF
