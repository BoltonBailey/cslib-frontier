/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Relation.SubDiamond

set_option linter.privateModule false

namespace CslibFrontierTests.Foundations.Relation

open _root_.Relation

/-- A genuine branching diamond on `Fin 4`: `0 → 1`, `0 → 2`, `1 → 3`, `2 → 3`. -/
private def diamondRel (a b : Fin 4) : Prop :=
  (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3)

private theorem diamondRel_subDiamond : SubDiamond diamondRel := by
  intro a b c hab hac
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hac with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;>
    first
    | exact Or.inl rfl
    | exact Or.inr ⟨3, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
        Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    | exact Or.inr ⟨3, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)),
        Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    | exact absurd h1 (by decide)

private theorem diamondRel_normal_three : Normal diamondRel 3 := by
  rintro ⟨b, h⟩
  rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)

private theorem diamondRel_path_left : RelatesInSteps diamondRel 0 3 2 :=
  RelatesInSteps.head 0 1 3 1 (Or.inl ⟨rfl, rfl⟩)
    (RelatesInSteps.head 1 3 3 0 (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (RelatesInSteps.refl 3))

private theorem diamondRel_path_right : RelatesInSteps diamondRel 0 3 2 :=
  RelatesInSteps.head 0 2 3 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    (RelatesInSteps.head 2 3 3 0 (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))) (RelatesInSteps.refl 3))

/-- Both branches of the diamond reach the same normal form in equal length (`2`). -/
example : (3 : Fin 4) = 3 ∧ 2 = 2 :=
  diamondRel_subDiamond.normalizing_eq_and_length_eq
    diamondRel_path_left diamondRel_path_right
    diamondRel_normal_three diamondRel_normal_three

/-- Any normalizing derivation from `0` in `diamondRel` has exact length `2`. -/
example {u : Fin 4} {n : ℕ} (hn : RelatesInSteps diamondRel 0 u n) (hu : Normal diamondRel u) :
    u = 3 ∧ n = 2 :=
  (diamondRel_subDiamond.normalizing_eq_and_length_eq diamondRel_path_left hn
    diamondRel_normal_three hu).imp Eq.symm Eq.symm

end CslibFrontierTests.Foundations.Relation
