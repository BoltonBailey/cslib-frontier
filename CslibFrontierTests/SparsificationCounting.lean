/-
Copyright (c) 2026 Samuel Schlesinger, Anton Kovsharov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Anton Kovsharov
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingInsertions
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingList
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingTree
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.CountingUnits
import CslibFrontier.Logics.Propositional.ClauseSet.Sparsification.Path

/-!
# Tests for counting sparsification

Boundary witnesses, sharpness counterexamples, and concrete `decide` checks across:
- `Counting`, `CountingDeletion`, `CountingInsertions`, `CountingOccurrences`,
  `CountingSurvival`, `CountingTree`, `CountingUnits`, and `CountingList`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.SparsificationCounting

section CoreSplit

open Cslib.Logic.PL ClauseSet.Sparsification

private theorem count_eq_card {V : Type*} [DecidableEq V]
    (ψ : ClauseSet V) (s : Finset V) :
    ψ.toCNF.modelCountOn s = (Finset.univ.filter fun σ : s → Bool =>
      ψ.Sat (fun v => if h : v ∈ s then σ ⟨v, h⟩ else false)).card := by
  unfold CNF.modelCountOn
  congr 1
  ext σ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, ClauseSet.eval_toCNF_eq_true_iff]

private def parent : ClauseSet (Fin 3) :=
  {{(0, true), (1, true)}, {(0, true), (2, true)}}

private def heart : Finset (Literal (Fin 3)) := {(0, true)}

-- Old decision branches overlap at `x = y = z = true` (`4 + 2 > 5`), while the negated-heart unit
-- in `countingChild` removes the overlap (`4 + 1 = 5`).
example :
    (child parent 2 heart false).Sat (fun _ => true) ∧
    (child parent 2 heart true).Sat (fun _ => true) ∧
    ¬ (countingChild parent 2 heart true).Sat (fun _ => true) := by
  decide

example :
    parent.toCNF.modelCountOn Finset.univ = 5 ∧
    (child parent 2 heart false).toCNF.modelCountOn Finset.univ = 4 ∧
    (child parent 2 heart true).toCNF.modelCountOn Finset.univ = 2 ∧
    (countingChild parent 2 heart false).toCNF.modelCountOn Finset.univ = 4 ∧
    (countingChild parent 2 heart true).toCNF.modelCountOn Finset.univ = 1 := by
  simp only [count_eq_card]
  decide

-- Unused fourth variable doubles the parent and child counts (`10 = 8 + 2`).
private def parentFour : ClauseSet (Fin 4) :=
  {{(0, true), (1, true)}, {(0, true), (2, true)}}

example :
    parentFour.toCNF.modelCountOn Finset.univ = 10 ∧
    (countingChild parentFour 2 {(0, true)} false).toCNF.modelCountOn Finset.univ = 8 ∧
    (countingChild parentFour 2 {(0, true)} true).toCNF.modelCountOn Finset.univ = 2 := by
  simp only [count_eq_card]
  decide

-- Parent support alone cannot control an arbitrary heart: its negated unit adds variable `0`.
example : ¬ (∀ C ∈ countingChild (∅ : ClauseSet (Fin 1)) 1 {(0, true)} true,
    ∀ l ∈ C, l.1 ∈ (∅ : Finset (Fin 1))) := by
  decide

-- Empty variable type & empty heart; contradictory heart (`5` and `0`); pre-existing negated unit;
-- `Refines` failure; duplicate clauses in CNF presentation.
example :
    (countingChild (∅ : ClauseSet Empty) 0 ∅ false).toCNF.modelCountOn ∅ = 0 ∧
    (countingChild (∅ : ClauseSet Empty) 0 ∅ true).toCNF.modelCountOn ∅ = 1 ∧
    (countingChild parent 2 {(0, true), (0, false)} false).toCNF.modelCountOn Finset.univ = 5 ∧
    (countingChild parent 2 {(0, true), (0, false)} true).toCNF.modelCountOn Finset.univ = 0 ∧
    (CNF.toClauseSet ([[(0, true), (1, true)], [(0, true), (1, true)],
      [(0, true), (2, true)]] : CNF (Fin 3))).toCNF.modelCountOn Finset.univ = 5 := by
  simp only [count_eq_card]
  decide

example :
    countingChild (insert {(0, false)} parent) 2 heart true =
      ({ {(0, false)}, {(1, true)}, {(2, true)} } : ClauseSet (Fin 3)) ∧
    ¬ Refines (countingChild parent 2 heart true) parent := by
  unfold Refines
  decide

end CoreSplit

section DeletionInsertionsOccurrencesSurvival

open Cslib.Logic.PL ClauseSet.Sparsification Finset

-- A negated-heart unit deletes a clause outside the selected flower, and stays in payload.
example :
    {(0, false), (1, true)} ∉ countingChild
      ({{(0, false), (1, true)}, {(0, true), (2, true)}, {(0, true), (3, true)}} :
        ClauseSet (Fin 4)) 2 {(0, true)} true ∧
    {(0, false)} ∈ countingIntro
      ({{(0, true), (1, true), (2, true)}} : ClauseSet (Fin 3)) 3 {(0, true)} true := by
  decide

-- Two-petal B-step inserts 3 units (both petal units and the negated-heart unit).
example :
    let root : ClauseSet (Fin 3) := {{(0, true), (1, true)}, {(0, true), (2, true)}}
    countingInsertionCount 1
      (fun i => if i = 0 then root else countingChild root 2 {(0, true)} true)
      (fun _ => 2) (fun _ => {(0, true)}) (fun _ => true) 1 = 3 := by
  decide

-- Two-step fixture where the second B-step deletes an unselected marked pair with NO petal donor.
private def root9 : ClauseSet (Fin 9) :=
  {{(1, true), (2, true)}, {(0, true), (1, false), (3, true)},
    {(0, true), (1, true), (4, true)}, {(0, true), (5, true), (6, true)},
    {(0, true), (7, true), (8, true)}}

private def first9 := countingChild root9 3 {(0, true)} true
private def nodes9 (tail : Bool) (i : ℕ) :=
  if i = 0 then root9 else if i = 1 then first9 else countingChild first9 2 {(1, true)} tail
private def sizes9 (i : ℕ) := if i = 0 then 3 else 2
private def hearts9 (i : ℕ) : Finset (Literal (Fin 9)) :=
  if i = 0 then {(0, true)} else {(1, true)}
private def dirs9 (tail : Bool) (i : ℕ) := if i = 0 then true else tail

example :
    (first9.filter fun C => C.card = 2 ∧ C ∉ nodes9 true 2).card = 3 ∧
    (first9.filter fun C => C ∉ root9 ∧ C.card = 2 ∧ C ∉ nodes9 true 2).card = 2 ∧
    {(1, false), (3, true)} ∉ flower first9 2 {(1, true)} ∧
    (¬ ∃ D ∈ petals first9 2 {(1, true)},
      D ⊆ ({(1, false), (3, true)} : Finset (Literal (Fin 9)))) ∧
    {(1, false)} ∈ countingIntro first9 2 {(1, true)} true \ (first9 ∪ root9) ∧
    countingInsertionCount 2 (nodes9 true) sizes9 hearts9 (dirs9 true) 2 = 4 ∧
    ((nodes9 true 2).filter fun C => C ∉ root9 ∧ C.card = 2).card = 2 ∧
    countingInsertionCount 2 (nodes9 false) sizes9 hearts9 (dirs9 false) 2 = 4 ∧
    ((nodes9 false 2).filter fun C => C ∉ root9 ∧ C.card = 2).card = 3 := by
  decide

-- Nontautology counterexample: a tautological clause drops a newly introduced width-2 petal
-- immediately (`4` intro pairs vs `3` surviving pairs).
private def tautRoot : ClauseSet (Fin 8) :=
  {{(0, true), (0, false), (1, true)}, {(0, true), (2, true), (3, true)},
    {(0, true), (4, true), (5, true)}, {(0, true), (6, true), (7, true)}}

example :
    Reduced tautRoot ∧
    ((countingIntro tautRoot 3 {(0, true)} true \ tautRoot).filter fun C => C.card = 2).card = 4 ∧
    ((countingChild tautRoot 3 {(0, true)} true).filter
      fun C => C ∉ tautRoot ∧ C.card = 2).card = 3 := by
  unfold Reduced
  decide

-- Dropping maximum-heart priority breaks the `< 4` marked-occurrence bound in one step.
private def star : ClauseSet (Fin 6) :=
  {{(0, true), (1, true), (2, true)}, {(0, true), (1, true), (3, true)},
    {(0, true), (1, true), (4, true)}, {(0, true), (1, true), (5, true)}}

example :
    Heavy (2 ^ ·) star 3 {(0, true)} ∧
    ¬ ((countingChild star 3 {(0, true)} true).filter fun C =>
      C ∉ star ∧ C.card = 2 ∧ {(1, true)} ⊆ C).card < 4 := by
  unfold Heavy
  decide

example : ¬ Choice (2 ^ ·) star 3 {(0, true)} := by
  intro h
  have hh : Heavy (2 ^ ·) star 3 {(0, true), (1, true)} := by unfold Heavy; decide
  have hbad := h.2.2 {(0, true), (1, true)} hh
  change 2 ≤ 1 at hbad
  omega

-- Dropping minimum-width priority breaks the `< 2` bound at the second A step.
private def minRoot : ClauseSet (Fin 5) :=
  {{(0, true), (1, true), (2, true)}, {(0, true), (3, true), (4, true)}}

private def minFirst := countingChild minRoot 3 {(0, true), (1, true)} false
private def minSecond := countingChild minFirst 3 {(0, true), (3, true)} false

example :
    Heavy (fun _ => 1) minFirst 3 {(0, true), (3, true)} ∧
    ¬ (minSecond.filter fun C => C ∉ minRoot ∧ C.card = 2 ∧ {(0, true)} ⊆ C).card < 2 := by
  unfold Heavy
  decide

example : ¬ Choice (fun _ => 1) minFirst 3 {(0, true), (3, true)} := by
  intro h
  have hh : Heavy (fun _ => 1) minFirst 2 {(0, true)} := by unfold Heavy; decide
  have hbad := h.2.1 2 {(0, true)} hh
  omega

-- Reducedness counterexample for survival: a pre-existing unit subsumes the new width-2 petal.
private def unreduced : ClauseSet (Fin 3) :=
  {{(1, true)}, {(0, true), (1, true), (2, true)}}

example :
    (∀ C ∈ unreduced, ∀ l ∈ C, Std.Internal.Sat.Literal.negate l ∉ C) ∧
    Heavy (fun _ => 1) unreduced 3 {(0, true)} ∧
    ¬ Reduced unreduced ∧
    {(1, true), (2, true)} ∈ intro unreduced 3 {(0, true)} true ∧
    {(1, true), (2, true)} ∉ countingChild unreduced 3 {(0, true)} true := by
  unfold Heavy Reduced
  decide

end DeletionInsertionsOccurrencesSurvival

section TreeAndUnits

open Cslib.Logic.PL ClauseSet.Sparsification Finset

private theorem one_le_two_pow : ∀ j, 1 ≤ j → 1 ≤ 2 ^ j := fun _ _ => Nat.one_le_two_pow

-- Sharpness of `z ≥ 2` for potential decrease: a single clause (`z = 1`) stays at potential `4`,
-- while two clauses (`z = 2`) strictly drop (`8 → 2, 6`).
private def singleFlower : ClauseSet (Fin 2) := {{(0, true), (1, true)}}
private def twoFlower : ClauseSet (Fin 3) := {{(0, true), (1, true)}, {(0, true), (2, true)}}

example :
    potential singleFlower = 4 ∧
    (flower singleFlower 2 {(0, true)}).card = 1 ∧
    potential (countingChild singleFlower 2 {(0, true)} true) = 4 ∧
    potential twoFlower = 8 ∧
    potential (countingChild twoFlower 2 {(0, true)} false) = 2 ∧
    potential (countingChild twoFlower 2 {(0, true)} true) = 6 := by
  decide

-- Depth-2 recursion with 3 sparse leaves whose model counts partition `21 = 16 + 4 + 1`.
private def multiRoot : ClauseSet (Fin 5) :=
  {{(0, true), (1, true), (2, true)},
   {(0, true), (1, true), (3, true)},
   {(1, true), (4, true)}}

private def child₀ : ClauseSet (Fin 5) := {{(0, true), (1, true)}, {(1, true), (4, true)}}
private def leaf₀₀ : ClauseSet (Fin 5) := {{(1, true)}}
private def leaf₀₁ : ClauseSet (Fin 5) := {{(1, false)}, {(0, true)}, {(4, true)}}
private def leaf₁ : ClauseSet (Fin 5) :=
  {{(0, false)}, {(1, false)}, {(2, true)}, {(3, true)}, {(1, true), (4, true)}}

private theorem countingLeaves_multiRoot :
    countingLeaves (2 ^ ·) multiRoot = [leaf₀₀, leaf₀₁, leaf₁] := by
  have hstep1 : countingLeaves (2 ^ ·) multiRoot =
      countingLeaves (2 ^ ·) child₀ ++ countingLeaves (2 ^ ·) leaf₁ := by
    rw [countingLeaves_of_mem_powerset_unique one_le_two_pow (c := 3)
      (H := {(0, true), (1, true)})
      (by unfold Heavy; decide) (by decide) (by unfold Heavy; decide) (by unfold Heavy; decide)]
    have hc0 : countingChild multiRoot 3 {(0, true), (1, true)} false = child₀ := by decide
    have hl1 : countingChild multiRoot 3 {(0, true), (1, true)} true = leaf₁ := by decide
    rw [hc0, hl1]
  have hstep2 : countingLeaves (2 ^ ·) child₀ =
      countingLeaves (2 ^ ·) leaf₀₀ ++ countingLeaves (2 ^ ·) leaf₀₁ := by
    rw [countingLeaves_of_mem_powerset_unique one_le_two_pow (c := 2)
      (H := {(1, true)})
      (by unfold Heavy; decide) (by decide) (by unfold Heavy; decide) (by unfold Heavy; decide)]
    have hl00 : countingChild child₀ 2 {(1, true)} false = leaf₀₀ := by decide
    have hl01 : countingChild child₀ 2 {(1, true)} true = leaf₀₁ := by decide
    rw [hl00, hl01]
  rw [hstep1, hstep2,
    countingLeaves_of_sparse ((sparse_iff_forall_mem_powerset one_le_two_pow _).mpr
      (by unfold Heavy; decide)),
    countingLeaves_of_sparse ((sparse_iff_forall_mem_powerset one_le_two_pow _).mpr
      (by unfold Heavy; decide)),
    countingLeaves_of_sparse ((sparse_iff_forall_mem_powerset one_le_two_pow _).mpr
      (by unfold Heavy; decide))]
  rfl

private def witnessAssign : Fin 5 → Bool
  | 0 => false
  | 1 => false
  | _ => true

example :
    leaf₀₀.toCNF.modelCountOn Finset.univ = 16 ∧
    leaf₀₁.toCNF.modelCountOn Finset.univ = 4 ∧
    leaf₁.toCNF.modelCountOn Finset.univ = 1 ∧
    multiRoot.toCNF.modelCountOn Finset.univ = 21 ∧
    ((countingLeaves (2 ^ ·) (∅ : ClauseSet Empty)).map
      fun L => L.toCNF.modelCountOn ∅).sum = 1 ∧
    ((countingLeaves (2 ^ ·) ({∅} : ClauseSet (Fin 2))).map
      fun L => L.toCNF.modelCountOn Finset.univ).sum = 0 := by
  simp only [sum_modelCountOn_countingLeaves]
  simp only [count_eq_card]
  decide

example :
    (countingLeaves (2 ^ ·) multiRoot).countP (fun L => decide (L.Sat (fun _ => true))) = 1 ∧
    leaf₁.Sat witnessAssign ∧ ¬ leaf₀₀.Sat witnessAssign ∧ ¬ leaf₀₁.Sat witnessAssign := by
  rw [countingLeaves_multiRoot]
  decide

-- Contradictory unit pair + heavy flower still branches into 2 sparse leaves (`0` models).
private def unsatHeavy : ClauseSet (Fin 4) :=
  {{(0, true)}, {(0, false)}, {(1, true), (2, true)}, {(1, true), (3, true)}}

example : (countingLeaves (2 ^ ·) unsatHeavy).length = 2 ∧
    ((countingLeaves (2 ^ ·) unsatHeavy).map
      fun L => L.toCNF.modelCountOn Finset.univ).sum = 0 := by
  refine ⟨?_, by rw [sum_modelCountOn_countingLeaves, count_eq_card]; decide⟩
  have hstep : countingLeaves (2 ^ ·) unsatHeavy =
      countingLeaves (2 ^ ·) (countingChild unsatHeavy 2 {(1, true)} false) ++
        countingLeaves (2 ^ ·) (countingChild unsatHeavy 2 {(1, true)} true) :=
    countingLeaves_of_mem_powerset_unique one_le_two_pow (c := 2) (H := {(1, true)})
      (by unfold Heavy; decide) (by decide) (by unfold Heavy; decide) (by unfold Heavy; decide)
  rw [hstep,
    countingLeaves_of_sparse ((sparse_iff_forall_mem_powerset one_le_two_pow _).mpr
      (by unfold Heavy; decide)),
    countingLeaves_of_sparse ((sparse_iff_forall_mem_powerset one_le_two_pow _).mpr
      (by unfold Heavy; decide))]
  rfl

-- Unit-insertion boundary controls: empty clause drops new unit; duplicate negated-heart unit is
-- not double-counted; opposite A-step keeps both signed units; pre-existing unit not charged again;
-- without root support in declared set, the `2 * |∅|` budget fails.
private def unitRoot5 : ClauseSet (Fin 5) :=
  {{(0, true), (1, true)}, {(0, true), (2, true)}, {(0, true), (3, true), (4, true)}}

private def unitMid5 := countingChild unitRoot5 2 {(0, true)} true

example :
    countingChild ({∅} : ClauseSet (Fin 1)) 2 {(0, true)} false = {∅} ∧
    (countingUnitInsertions ({∅} : ClauseSet (Fin 1)) 2 {(0, true)} false).card = 1 ∧
    countingUnitInsertions unitRoot5 2 {(0, true)} true =
      ({ {(1, true)}, {(2, true)}, {(0, false)} } : ClauseSet (Fin 5)) ∧
    countingUnitInsertions unitMid5 3 {(0, true)} true = ∅ ∧
    countingUnitInsertions unitMid5 3 {(0, true)} false = ({ {(0, true)} } : ClauseSet (Fin 5)) ∧
    {(0, false)} ∈ countingChild unitMid5 3 {(0, true)} false ∧
    {(0, true)} ∈ countingChild unitMid5 3 {(0, true)} false ∧
    (countingUnitInsertions (insert {(0, false)} unitRoot5) 2 {(0, true)} true).card = 2 ∧
    countingUnitInsertions ({{(0, true), (0, false)}} : ClauseSet (Fin 1)) 2 {(0, true)} true =
      {{(0, false)}} ∧
    ¬ (countingUnitInsertions ({{(0, true), (0, false)}} : ClauseSet (Fin 1))
        2 {(0, true)} false).card ≤ 2 * (∅ : Finset (Fin 1)).card := by
  decide

end TreeAndUnits

section RuntimeThresholds

open Cslib.Logic.PL Cslib.Logic.PL.CNF.Sparsification

private abbrev ψ2 : CNF ℕ := [[(1, true), (2, true)], [(1, true), (3, true)]]

example :
    isSparse (countingThreshold 1) 2 ψ2 = false ∧
    isSparse (countingThreshold 100) 2 ψ2 = true ∧
    countingNext (countingThreshold 1) 2 ψ2 false = [[(1, true)]] := by
  decide

example (M : ℕ) :
    isSparse (countingThreshold M) 0 ψ2 = true ∧
    isSparse (countingThreshold M) 2 ([] : CNF ℕ) = true := by
  simp [isSparse, candidates, hearts, heavy]

end RuntimeThresholds

end CslibFrontierTests.SparsificationCounting
