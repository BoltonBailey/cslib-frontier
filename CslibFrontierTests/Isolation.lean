/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.ValiantVazirani
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Probability.Isolation

/-! Unique satisfiability boundary witnesses, concrete Valiant–Vazirani reductions,
isolation-lemma unique vs tied weights, and axiom guard. -/

namespace CslibFrontierTests.Isolation

open Cslib Cslib.Complexity Cslib.Logic.PL Cslib.Probability Turing.MultiTapeTM

/-! ### Unique satisfiability boundaries -/

example : ([[(0, true)]] : CNF ℕ) ∈ USAT := by
  refine ⟨fun _ => true, rfl, fun τ hτ v hv => ?_⟩
  simp only [CNF.vars, List.flatten_cons, List.flatten_nil, List.append_nil, List.map_cons,
    List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  subst hv
  simpa using hτ

example : ([] : CNF ℕ) ∈ USAT := ⟨fun _ => false, rfl, fun _ _ _ hv => by simp [CNF.vars] at hv⟩

example : ([[(0, true), (1, true)]] : CNF ℕ) ∉ USAT := by
  rintro ⟨σ, -, h⟩
  have h₀ := h (fun v => v == 0) rfl 0 (by simp [CNF.vars])
  have h₁ := h (fun v => v == 1) rfl 0 (by simp [CNF.vars])
  exact absurd (h₀.trans h₁.symm) (by decide)

example : ([[(0, true)], [(0, false)]] : CNF ℕ) ∈ PromiseUSAT.no := by
  rintro ⟨σ, hσ⟩
  cases h : σ 0 <;> simp [h] at hσ

/-! ### Concrete Valiant–Vazirani reduction checks -/

open ValiantVazirani

example :
    reduce ([[(0, true)]], []) = [[(0, true)]] ∧
    randomBits [[(0, true)]] = 8 ∧
    reduce ([[(0, true)]], [false, true, true, true]) =
      [[(0, true)], [(1, true)], [(3, false)], [(3, false), (1, true), (0, true)],
        [(3, false), (1, false), (0, false)], [(3, true), (1, false), (0, true)],
        [(3, true), (1, true), (0, false)]] := by
  decide

-- Satisfiable (`x₀ + 1 = 0`) vs unsatisfiable (`x₀ = 0`) reduced formulas.
example : CNF.Satisfiable (reduce ([[(0, true)]], [false, true, true, true])) ∧
    ¬CNF.Satisfiable (reduce ([[(0, true)]], [false, true, true, false])) := by
  refine ⟨⟨fun v => decide (v ∈ [0, 1]), by decide⟩, ?_⟩
  rw [show reduce ([[(0, true)]], [false, true, true, false]) =
    [[(0, true)], [(1, false)], [(3, false)], [(3, false), (1, true), (0, true)],
      [(3, false), (1, false), (0, false)], [(3, true), (1, false), (0, true)],
      [(3, true), (1, true), (0, false)]] by decide]
  rintro ⟨σ, hσ⟩
  cases h₀ : σ 0 <;> cases h₁ : σ 1 <;> cases h₃ : σ 3 <;> simp [h₀, h₁, h₃] at hσ

/-! ### Isolation lemma: unique vs tied minimum weight -/

private def family : Finset (Finset (Fin 2)) := {{0}, {1}, {0, 1}}

example :
    {0} ∈ minWeightSets (fun x : Fin 4 => x.val + 1) ![0, 1] family ∧
    {1} ∉ minWeightSets (fun x : Fin 4 => x.val + 1) ![0, 1] family ∧
    {0} ∈ minWeightSets (fun x : Fin 4 => x.val + 1) ![0, 0] family ∧
    {1} ∈ minWeightSets (fun x : Fin 4 => x.val + 1) ![0, 0] family := by
  simp [mem_minWeightSets, family, setWeight]

/-! ### Axiom guard -/

/--
info: 'Cslib.Complexity.ValiantVazirani.reduce_mem_UNSAT' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Complexity.ValiantVazirani.reduce_mem_UNSAT

end CslibFrontierTests.Isolation
