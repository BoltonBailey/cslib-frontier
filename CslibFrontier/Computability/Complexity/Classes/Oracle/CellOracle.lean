/-
Copyright (c) 2026 Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.Oracle.ClockedMachine
public import CslibFrontier.Foundations.BooleanAnalysis.LowDegree
import CslibFrontier.Computability.Complexity.Classes.Oracle.AnswerPolynomials

/-!
# Oracle languages with free cells

Fix an injective map `cell : ι → List Bool` giving each variable a word, and an oracle language
`C`. For an assignment `x : ι → Bool` the language `Cslib.Complexity.cellOracle cell C x` contains
the word `cell c` exactly when `x c` is true, and agrees with `C` on every other word. A clocked
oracle machine run against `cellOracle cell C x` is run against replies determined by the assignment
`x`, each reply being a single variable or a constant, so the indicator that it accepts is a
polynomial of degree at most its clock in `x`
(`Cslib.Complexity.mem_lowDegree_accept_cellOracle`), by
`Cslib.Complexity.exists_mem_lowDegree_interpret`.

## Main definitions

* `Cslib.Complexity.cellOracle`: the language with free cells.

## Main results

* `Cslib.Complexity.mem_lowDegree_accept_of_answers`: acceptance of a clocked machine against
  answers that are polynomials of degree `s` is a polynomial of degree `s` times the clock.
* `Cslib.Complexity.mem_lowDegree_accept_cellOracle`: acceptance of a clocked machine is a
  polynomial in the cells of degree at most its clock.

## References

* [L. Fortnow, *Resolving the Open Oracle Questions of Worlds to Die Harder
  For*][Fortnow2026Oracle], Section 4.3 (p. 20), the oracle `A_a` of Lemma 4.4
-/

@[expose] public section

namespace Cslib.Complexity

open Cslib.BitString OracleComp

variable {ι : Type*} {cell : ι → List Bool}

/-- The language that holds the word `cell c` when `x c` is true and agrees with `C` on the words
that are not cells. -/
def cellOracle (cell : ι → List Bool) (C : Set (List Bool)) (x : ι → Bool) : Set (List Bool) :=
  {w | (∃ c, cell c = w ∧ x c = true) ∨ (w ∉ Set.range cell ∧ w ∈ C)}

theorem cell_mem_cellOracle (hcell : Function.Injective cell) (C : Set (List Bool))
    (x : ι → Bool) (c : ι) : cell c ∈ cellOracle cell C x ↔ x c = true := by
  constructor
  · rintro (⟨c', hc', hx⟩ | ⟨hw, -⟩)
    · rw [← hcell hc']
      exact hx
    · exact absurd ⟨c, rfl⟩ hw
  · exact fun hx => Or.inl ⟨c, rfl, hx⟩

theorem mem_cellOracle_of_notMem_range {C : Set (List Bool)} (x : ι → Bool) {w : List Bool}
    (hw : w ∉ Set.range cell) : w ∈ cellOracle cell C x ↔ w ∈ C := by
  constructor
  · rintro (⟨c, hc, -⟩ | ⟨-, h⟩)
    · exact absurd ⟨c, hc⟩ hw
    · exact h
  · exact fun h => Or.inr ⟨hw, h⟩

open Classical in
/-- A word's membership in `cellOracle` is a polynomial of degree at most `1` in the assignment:
a variable for a cell, a constant otherwise. -/
theorem mem_lowDegree_bitVal_cellOracle {R : Type*} [CommRing R] (hcell : Function.Injective cell)
    (C : Set (List Bool)) (w : List Bool) :
    (fun x => bitVal R (decide (w ∈ cellOracle cell C x))) ∈ lowDegree R ι 1 := by
  by_cases hw : w ∈ Set.range cell
  · obtain ⟨c, rfl⟩ := hw
    have : (fun x : ι → Bool => bitVal R (decide (cell c ∈ cellOracle cell C x))) =
        fun x => bitVal R (x c) := funext fun x => by
      have h := cell_mem_cellOracle hcell C x c
      by_cases hx : x c = true
      · simp [bitVal, hx, h.mpr hx]
      · have hn : cell c ∉ cellOracle cell C x := fun hm => hx (h.mp hm)
        simp [bitVal, hx, hn]
    rw [this]
    exact bitVal_mem_lowDegree c
  · have : (fun x : ι → Bool => bitVal R (decide (w ∈ cellOracle cell C x))) =
        fun _ => bitVal R (decide (w ∈ C)) := funext fun x => by
      have h := mem_cellOracle_of_notMem_range (C := C) x hw
      by_cases hC : w ∈ C
      · simp [hC, h.mpr hC]
      · have hn : w ∉ cellOracle cell C x := fun hm => hC (h.mp hm)
        simp [hC, hn]
    rw [this]
    exact const_mem_lowDegree _ _

open Classical in
/-- **Acceptance against answers that are polynomials.** Let a language `B x` depend on an
assignment `x` so that the membership of each word of length at most the clock of a machine is a
polynomial of degree at most `s` in `x`. Then the indicator that the machine accepts a word `u`,
run against `B x`, is a polynomial in `x` of degree at most `s` times the clock. -/
theorem mem_lowDegree_accept_of_answers {R : Type*} [CommRing R] (B : (ι → Bool) → Set (List Bool))
    (M : ClockedOracleMachine) (u : List Bool) {s : ℕ}
    (hB : ∀ y : List Bool, y.length ≤ M.clock u.length →
      (fun x => bitVal R (decide (y ∈ B x))) ∈ lowDegree R ι s) :
    (fun x => bitVal R (interpret (m := Id) (languageOracle (B x)) (M.accept u))) ∈
      lowDegree R ι (M.clock u.length * s) := by
  obtain ⟨P, hP, hagree⟩ := exists_mem_lowDegree_interpret (R := R) (ι := ι)
    (spec := fun _ : Unit × List Bool => List Bool) (fun _ b => [b])
    (fun x q => decide (q.2 ∈ B x)) (fun q => q.2.length ≤ M.clock u.length) s
    (fun q hq => hB q.2 hq) (fun out => bitVal R (decide (out = [true])))
    (M.run u) (M.clock u.length) Set.univ fun x _ =>
      ⟨M.length_queriesWith_run_le u _, fun q hq => M.length_le_of_mem_queriesWith_run u _ q hq⟩
  have hfun : (fun x => bitVal R (interpret (m := Id) (languageOracle (B x)) (M.accept u))) =
      P := by
    funext x
    rw [hagree x trivial]
    simp only [ClockedOracleMachine.accept, interpret_map]
    rfl
  rw [hfun]
  exact hP

/-- **Acceptance is a polynomial in the cells.** The indicator that a clocked oracle machine
accepts a word, run against the language with free cells, is a polynomial of degree at most the
clock of the machine, in the assignment of the cells. -/
theorem mem_lowDegree_accept_cellOracle {R : Type*} [CommRing R] (hcell : Function.Injective cell)
    (C : Set (List Bool)) (M : ClockedOracleMachine) (u : List Bool) :
    (fun x => bitVal R (interpret (m := Id) (languageOracle (cellOracle cell C x)) (M.accept u))) ∈
      lowDegree R ι (M.clock u.length) := by
  simpa using mem_lowDegree_accept_of_answers (R := R) (cellOracle cell C) M u
    (s := 1) fun y _ => mem_lowDegree_bitVal_cellOracle hcell C y

end Cslib.Complexity
