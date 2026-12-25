/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

import CslibFrontier.Computability.Complexity.Classes.Measure.DTIME
import CslibFrontier.Computability.Complexity.Classes.PH.Collapse
import CslibFrontier.Computability.Complexity.Classes.Selective.Chain
import CslibFrontier.Computability.Complexity.Classes.Selective.Downward
import CslibFrontier.Computability.Complexity.Classes.Selective.LeftCut
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.Finset.Tournament
import CslibFrontier.Logics.Propositional.Resolution

/-!
# Concrete boundary and counterexample tests for complexity classes

Tests `truncateBlocks`, standard enumeration and the `allIn` p-martingale, P-selectivity
(`¬IsSelector`, `leftCut`, cyclic tournament, `selectorChain`), and downward self-reducibility
(`CNF.restrict`, `SAT ∈ PSPACE`).
-/

namespace CslibFrontierTests.ResourceClasses

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

/-! ### PH block truncation -/

example : truncateBlocks [.X + 1, 2] 1 2 [true, false, true, false, true] =
    [true, false, false, true] := by simp [truncateBlocks, takeBlocks]

example : truncateBlocks [.X, .X] 2 2 [true, false, true, true] =
    [true, false, true, true] := by simp [truncateBlocks, takeBlocks]

/-! ### Resource-bounded measure: standard enumeration and concrete p-martingale -/

section Measure

open Cslib.Complexity.Measure

example : stdIndex [] = 0 ∧ stdIndex [false] = 1 ∧ stdIndex [true] = 2 ∧
    stdIndex [false, false] = 3 ∧ stdIndex [false, true] = 4 ∧ stdIndex [true, false] = 5 ∧
    stdIndex [true, true] = 6 ∧ stdIndex [false, false, false] = 7 := by decide

example : stdWord 4 = [false, true] ∧ stdWord 5 = [true, false] := by
  rw [stdWord_eq_iff, stdWord_eq_iff]; decide

private noncomputable def allIn (w : List Bool) : ℝ := if w.all id then 2 ^ w.length else 0

private theorem isPMartingale_allIn : IsPMartingale allIn where
  isMartingale :=
    { nonneg := fun w => by unfold allIn; split <;> positivity
      average := fun w => by
        simp only [allIn, List.all_append, List.all_cons, List.all_nil, id, Bool.and_true,
          Bool.and_false, List.length_append, List.length_singleton, pow_succ]
        split <;> simp }
  exists_approx := ⟨fun p => if p.2.all id then 2 ^ (p.1 + p.2.length) else 0, by fun_prop,
    fun r w => by
      unfold allIn; beta_reduce
      by_cases h : w.all id = true
      · rw [ite_eq_left h, ite_eq_left h, Nat.cast_pow, Nat.cast_ofNat, pow_add,
          mul_div_cancel_left₀ _ (by positivity), sub_self, abs_zero]; positivity
      · rw [ite_eq_right h, ite_eq_right h, Nat.cast_zero, zero_div, sub_zero, abs_zero]
        positivity⟩

example : IsPMartingale allIn ∧ Set.univ ∈ successSet allIn ∧ ∅ ∉ successSet allIn := by
  refine ⟨isPMartingale_allIn, ?_, ?_⟩
  · rw [mem_successSet_iff]
    intro C; obtain ⟨n, hn⟩ := exists_nat_gt C; refine ⟨n, ?_⟩
    have h : charPrefix Set.univ n = List.replicate n true :=
      List.ext_getElem (by simp) fun j hj _ => by
        rw [List.getElem_replicate, Bool.eq_iff_iff, getElem_charPrefix_eq_true_iff hj]; simp
    have : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have hall : (List.replicate n true).all id = true := by simp
    rw [allIn, h, ite_eq_left hall, List.length_replicate]; linarith
  · rw [notMem_successSet_iff]
    refine ⟨1, fun n => ?_⟩
    have h : charPrefix ∅ n = List.replicate n false :=
      List.ext_getElem (by simp) fun j hj _ => by
        rw [List.getElem_replicate, Bool.eq_iff_iff, getElem_charPrefix_eq_true_iff hj]; simp
    rcases n with _ | n
    · simp [allIn, charPrefix]
    · simp [allIn, h, List.all_replicate]

end Measure

/-! ### Selectors, left cuts, and cyclic tournament -/

section Selective

example : ¬IsSelector ({1} : Set ℕ) fun x _ => x := fun h =>
  absurd (h.mem (x := 0) (y := 1) (.inr rfl)) (by simp)

private def quarter (i : ℕ) : Bool := i == 1

example : [false, true] ∈ leftCut quarter ∧ [false, false] ∈ leftCut quarter ∧
    [true] ∉ leftCut quarter ∧ [false, true, true] ∉ leftCut quarter := by
  simp only [mem_leftCut]; decide

private def cyclic (x y : Fin 3) : Prop := y = x ∨ y = x + 1
private instance : DecidableRel cyclic := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

example : (∀ y : Fin 3, ∃ x, ¬cyclic x y) ∧
    ∃ S ⊆ (Finset.univ : Finset (Fin 3)), S.card ≤ 2 ∧ ∀ x ∈ Finset.univ, ∃ y ∈ S, cyclic x y :=
  ⟨by decide, Finset.exists_dominating_subset_of_card_lt_two_pow cyclic 2 _
    (fun x _ y _ => by revert x y; decide) (by decide)⟩

private def cyclicSel (p : Fin 3 × Fin 3) : Bool := decide (p.1 = p.2 ∨ p.1 = p.2 + 1)

example : selectorCovers cyclicSel 1 0 = true ∧ selectorCovers cyclicSel 2 1 = true ∧
    selectorCovers cyclicSel 1 2 = false ∧
    (selectorChain cyclicSel [0, 1, 2]).IsChain (fun x y => selectorCovers cyclicSel x y = true) ∧
    (selectorChain cyclicSel [0, 1, 2]).length = 3 :=
  ⟨by decide, by decide, by decide, isChain_selectorChain cyclicSel [0, 1, 2],
    (perm_selectorChain cyclicSel [0, 1, 2]).length_eq⟩

private def sampleCNF : Cslib.Logic.PL.CNF ℕ :=
  [[(0, true), (1, false)], [(0, false), (1, true)]]

example : Cslib.Logic.PL.CNF.restrict sampleCNF 0 true = [[(1, true)]] ∧
    (encCNF (Cslib.Logic.PL.CNF.restrict sampleCNF 0 true)).length <
      (encCNF sampleCNF).length :=
  ⟨by decide, by decide⟩

example : SAT ∈ PSPACE encCNF := SAT.downwardSelfReducible.mem_PSPACE

end Selective

end CslibFrontierTests.ResourceClasses
