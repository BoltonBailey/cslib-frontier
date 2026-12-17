/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module

import CslibFrontier.Computability.Languages.QuantumContextFree
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A quantum context-free grammar with interference

The grammar has the productions `S → A`, `S → B`, `A → true`, `B → true` and `B → false` in one
channel, with amplitude `-1` on `S → B` and `1` on the others. The two derivations of `[true]`
cancel, so the grammar generates the characteristic function of `{[false]}`. This is the
symmetric difference of `{[true]}` and `{[true], [false]}`, obtained as in the symmetric
difference construction of [MooreCrutchfield2000, §3.6].
-/

set_option linter.privateModule false

namespace CslibFrontierTests.QuantumContextFree

open Cslib.Language

private abbrev splitLeft : ContextFreeRule Bool (Fin 3) := ⟨0, [.nonterminal 1]⟩
private abbrev splitRight : ContextFreeRule Bool (Fin 3) := ⟨0, [.nonterminal 2]⟩
private abbrev finishLeft : ContextFreeRule Bool (Fin 3) := ⟨1, [.terminal true]⟩
private abbrev finishRight : ContextFreeRule Bool (Fin 3) := ⟨2, [.terminal true]⟩
private abbrev finishFalse : ContextFreeRule Bool (Fin 3) := ⟨2, [.terminal false]⟩

private noncomputable abbrev grammar : QuantumContextFreeGrammar Bool where
  grammar := ⟨Fin 3, 0, {splitLeft, splitRight, finishLeft, finishRight, finishFalse}⟩
  finiteNonterminals := inferInstance
  channels := 1
  channels_pos := by decide
  weight _ r := if r.val = splitRight then -1 else 1

private noncomputable abbrev leftTrace : List grammar.grammar.rules :=
  [⟨splitLeft, by decide⟩, ⟨finishLeft, by decide⟩]

private noncomputable abbrev rightTrace : List grammar.grammar.rules :=
  [⟨splitRight, by decide⟩, ⟨finishRight, by decide⟩]

private noncomputable abbrev falseTrace : List grammar.grammar.rules :=
  [⟨splitRight, by decide⟩, ⟨finishFalse, by decide⟩]

private theorem terminal_eq_map_iff (a : Bool) (w : List Bool) :
    [Symbol.terminal (N := Fin 3) a] = w.map .terminal ↔ w = [a] := by
  rcases w with _ | ⟨b, _ | ⟨c, rest⟩⟩
  · simp
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, Symbol.terminal.injEq, and_true]
    exact eq_comm
  · simp

/-- The leftmost derivations of terminal words are exactly the three traces. -/
private theorem replay_eq_some_iff (steps : List grammar.grammar.rules) (w : List Bool) :
    grammar.replay steps = some (w.map .terminal) ↔
      (steps = leftTrace ∨ steps = rightTrace) ∧ w = [true] ∨ steps = falseTrace ∧ w = [false] := by
  rcases steps with _ | ⟨⟨r₁, h₁⟩, _ | ⟨⟨r₂, h₂⟩, _ | ⟨r₃, rest⟩⟩⟩
  · rcases w with _ | ⟨b, rest⟩ <;> simp [QuantumContextFreeGrammar.replay]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁
    rcases h₁ with rfl | rfl | rfl | rfl | rfl <;>
      rcases w with _ | ⟨b, rest⟩ <;>
      simp [QuantumContextFreeGrammar.replay, ContextFreeRule.rewriteLeftmost]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
      simp [QuantumContextFreeGrammar.replay, ContextFreeRule.rewriteLeftmost,
        terminal_eq_map_iff]
  · simp only [Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
    rcases h₁ with rfl | rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl | rfl <;>
      simp [QuantumContextFreeGrammar.replay, ContextFreeRule.rewriteLeftmost]

private theorem contribution_eq_zero_of_not_mem (w : List Bool)
    {steps : List grammar.grammar.rules}
    (h : steps ∉ ({leftTrace, rightTrace, falseTrace} : Finset _)) :
    grammar.contribution 0 w steps = 0 := by
  simp only [QuantumContextFreeGrammar.contribution, ite_eq_right_iff]
  intro hsteps
  exfalso
  refine h ?_
  rcases (replay_eq_some_iff steps w).mp hsteps with ⟨rfl | rfl, -⟩ | ⟨rfl, -⟩ <;> simp

private theorem contribution_left (w : List Bool) :
    grammar.contribution 0 w leftTrace = if w = [true] then 1 else 0 := by
  have hreplay : grammar.replay leftTrace = some [.terminal true] := by
    simp [QuantumContextFreeGrammar.replay, ContextFreeRule.rewriteLeftmost]
  have hsplit : splitLeft ≠ splitRight := by decide
  have hfinish : finishLeft ≠ splitRight := by decide
  simp [QuantumContextFreeGrammar.contribution, hreplay, terminal_eq_map_iff, hsplit, hfinish]

private theorem contribution_right (w : List Bool) :
    grammar.contribution 0 w rightTrace = if w = [true] then -1 else 0 := by
  have hreplay : grammar.replay rightTrace = some [.terminal true] := by
    simp [QuantumContextFreeGrammar.replay, ContextFreeRule.rewriteLeftmost]
  have hfinish : finishRight ≠ splitRight := by decide
  simp [QuantumContextFreeGrammar.contribution, hreplay, terminal_eq_map_iff, hfinish]

private theorem contribution_false (w : List Bool) :
    grammar.contribution 0 w falseTrace = if w = [false] then -1 else 0 := by
  have hreplay : grammar.replay falseTrace = some [.terminal false] := by
    simp [QuantumContextFreeGrammar.replay, ContextFreeRule.rewriteLeftmost]
  have hfinish : finishFalse ≠ splitRight := by decide
  simp [QuantumContextFreeGrammar.contribution, hreplay, terminal_eq_map_iff, hfinish]

private theorem amplitude_eq (w : List Bool) :
    grammar.amplitude 0 w = if w = [false] then -1 else 0 := by
  classical
  rw [QuantumContextFreeGrammar.amplitude,
    tsum_eq_sum (s := ({leftTrace, rightTrace, falseTrace} : Finset _))
      (fun _ h => contribution_eq_zero_of_not_mem w h)]
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
    contribution_left, contribution_right, contribution_false]
  split_ifs <;> ring

private theorem score_eq (w : List Bool) :
    grammar.score w = if w = [false] then 1 else 0 := by
  by_cases h : w = [false] <;> simp [QuantumContextFreeGrammar.score, amplitude_eq, h]

/-- Two successful derivations of `[true]` cancel in the single channel. -/
example :
    grammar.contribution 0 [true] leftTrace + grammar.contribution 0 [true] rightTrace = 0 := by
  simp [contribution_left, contribution_right]

/-- `[true]` belongs to the underlying context-free grammar's language yet has score `0`,
showing that the converse of `QuantumContextFreeGrammar.mem_language_of_score_ne_zero` fails. -/
example : [true] ∈ grammar.grammar.language ∧ grammar.score [true] = 0 := by
  refine ⟨grammar.derives_of_replay_eq_some ((replay_eq_some_iff leftTrace [true]).mpr ?_),
    by simp [score_eq]⟩
  exact Or.inl ⟨Or.inl rfl, rfl⟩

/-- `grammar` witnesses `IsQuantumContextFree {[false]}` through destructive interference on
`[true]`. -/
example : IsQuantumContextFree ({[false]} : Language Bool) := by
  have hs (w : List Bool) : ∀ i, Summable (grammar.contribution i w) := by
    intro i
    fin_cases i
    exact summable_of_ne_finset_zero (s := ({leftTrace, rightTrace, falseTrace} : Finset _))
      (fun _ h => contribution_eq_zero_of_not_mem w h)
  refine ⟨inferInstance, grammar, fun w hw => ?_, fun w hw => ?_⟩
  · refine (grammar.checkedScore_eq_some_iff w 1).mpr ⟨hs w, ?_⟩
    rw [Set.mem_singleton_iff.mp hw, score_eq]
    simp
  · refine (grammar.checkedScore_eq_some_iff w 0).mpr ⟨hs w, ?_⟩
    rw [score_eq]
    simp [show w ≠ [false] from hw]

-- Cancellation is distinguishable from the default value of a divergent sum.
example : grammar.checkedScore [true] = some 0 := by
  apply (grammar.checkedScore_eq_some_iff _ _).mpr
  refine ⟨fun i => ?_, by simp [score_eq]⟩
  fin_cases i
  exact summable_of_ne_finset_zero (s := ({leftTrace, rightTrace, falseTrace} : Finset _))
    (fun _ h => contribution_eq_zero_of_not_mem [true] h)

private abbrev loopRule : ContextFreeRule Bool Unit := ⟨(), [.nonterminal ()]⟩
private abbrev stopRule : ContextFreeRule Bool Unit := ⟨(), [.terminal true]⟩

private noncomputable abbrev cyclic : QuantumContextFreeGrammar Bool where
  grammar := ⟨Unit, (), {loopRule, stopRule}⟩
  finiteNonterminals := inferInstance
  channels := 1
  channels_pos := by decide
  weight _ _ := 1

private noncomputable def loopTrace (n : ℕ) : List cyclic.grammar.rules :=
  List.replicate n ⟨loopRule, by decide⟩ ++ [⟨stopRule, by decide⟩]

open Filter in
-- S → S repeated n times followed by S → true contributes one for every n.
example : cyclic.checkedScore [true] = none := by
  have hinj : Function.Injective loopTrace := by
    intro m n h
    simpa [loopTrace] using congrArg List.length h
  have hreplay (n : ℕ) :
      cyclic.replay (loopTrace n) = some ([true].map Symbol.terminal) := by
    induction n with
    | zero => simp [loopTrace, QuantumContextFreeGrammar.replay, ContextFreeRule.rewriteLeftmost]
    | succ n ih =>
      simpa [loopTrace, List.replicate_succ, QuantumContextFreeGrammar.replay,
        ContextFreeRule.rewriteLeftmost] using ih
  have hprod (s : List cyclic.grammar.rules) : (s.map (cyclic.weight 0)).prod = 1 := by
    induction s with
    | nil => rfl
    | cons x xs ih =>
      rw [List.map_cons, List.prod_cons, ih]
      exact one_mul _
  have hcontrib (n : ℕ) : cyclic.contribution 0 [true] (loopTrace n) = 1 := by
    unfold QuantumContextFreeGrammar.contribution
    rw [ite_eq_left (hreplay n), hprod]
  unfold QuantumContextFreeGrammar.checkedScore
  refine ite_eq_right fun h => ?_
  have hs : Summable (fun n => cyclic.contribution 0 [true] (loopTrace n)) :=
    (h 0).comp_injective hinj
  simp only [hcontrib] at hs
  exact (one_ne_zero : (1 : ℂ) ≠ 0)
    (tendsto_nhds_unique tendsto_const_nhds hs.tendsto_cofinite_zero)

/-- Leftmost rewriting skips leading terminals and inspects only the first nonterminal. -/
example :
    finishLeft.rewriteLeftmost [.terminal false, .nonterminal 1, .nonterminal 2] =
      some [.terminal false, .terminal true, .nonterminal 2] ∧
    finishRight.rewriteLeftmost [.terminal false, .nonterminal 1, .nonterminal 2] = none := by
  decide

end CslibFrontierTests.QuantumContextFree
