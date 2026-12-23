/-
Copyright (c) 2026 Sam McGuire. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Boolean.MonotoneTest
public import CslibFrontier.Computability.Circuit.Monotone.Basic

/-!
# Zero-NOT tests as monotone circuits

A zero-NOT program is in the image of the inclusion of the monotone basis into
the De Morgan basis. This lets us apply size lower bounds for the monotone
signature directly to the tests extracted by the negation transfer.
-/

public section

namespace Cslib.Circuits.Boolean.NegationTransfer

variable {n g s : ℕ}

private theorem program_of_zero_cost (p : Program signature n g) (hz : p.cost notCost = 0) :
    ∃ q : Program Monotone.signature n g, q.mapOp Monotone.toDeMorgan = p := by
  induction p with
  | empty => exact ⟨.empty, rfl⟩
  | gate p l ih =>
    rw [Program.cost_gate, Nat.add_eq_zero_iff] at hz
    obtain ⟨q, rfl⟩ := ih hz.1
    obtain ⟨op, w⟩ := l
    cases op with
    | not => simp [notCost] at hz
    | const b => exact ⟨q.gate ⟨.const b, w⟩, rfl⟩
    | and => exact ⟨q.gate ⟨.and, w⟩, rfl⟩
    | or => exact ⟨q.gate ⟨.or, w⟩, rfl⟩

/-- A zero-NOT test can be implemented on the monotone basis with the same size budget. -/
theorem exists_monotone_of_isTest {f : BooleanFunction n} (h : IsTest s f) :
    ∃ c : Circuit Monotone.signature n 1, c.Computes Monotone.interpretation (single f) ∧
      c.size ≤ s := by
  obtain ⟨⟨p, out⟩, bound, hz, correct⟩ := h
  obtain ⟨q, heq⟩ := program_of_zero_cost p hz
  subst p
  let c : Circuit Monotone.signature n 1 := ⟨q, out⟩
  refine ⟨c, ?_, bound⟩
  intro x
  funext i
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi, ← Circuit.eval_mapOp (φ := Monotone.toDeMorgan) (J := interpretation)]
  exact correct x

end Cslib.Circuits.Boolean.NegationTransfer
