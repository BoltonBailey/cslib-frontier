/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Reduction
import CslibFrontier.Computability.Complexity.Classes.P.Finite

/-!
# Reductions from easy instances to nontrivial problems

Every problem in `P` polynomial-time reduces to every problem with a member and a nonmember:
decide membership, then output the member or the nonmember. So `P` lies below every nontrivial
problem in the polynomial-time many-one order, and under `P = NP` every nontrivial problem is
`NP`-hard. Likewise every decidable problem computable-mapping-reduces to every nontrivial
problem, so every nontrivial decidable language is `R`-complete under `≤ₘ`.

Conversely, reducing `Set.univ` and `∅` on `Unit` via `NPHard.reduce` unconditionally establishes
that every `NP`-hard set and its complement are nonempty (`NPHard.nonempty`,
`NPHard.compl_nonempty`, including when `P = NP`), and under `P ≠ NP` every `NP`-hard set and its
complement have at least two elements (`NPHard.nontrivial_of_P_ne_NP`).

## Main results

* `Cslib.Complexity.polyTimeReducible_of_mem_P`: every problem in `P` reduces to every problem
  with a member and a nonmember.
* `Cslib.Complexity.NPHard.nonempty`, `Cslib.Complexity.NPHard.compl_nonempty`: every `NP`-hard
  set has nonempty domain and nonempty complement unconditionally.
* `Cslib.Complexity.NPHard.nontrivial_of_P_ne_NP`: nontriviality (`≥ 2` members and `≥ 2`
  nonmembers) of `NP`-hard sets under `P ≠ NP`.
* `Turing.MultiTapeTM.IsDecidable.mappingReducible_of_mem_notMem`: every decidable problem
  `≤ₘ`-reduces to every problem with a member and a nonmember.
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

/-- Every problem in `P` reduces to every problem with a member `b₁` and a nonmember `b₀`:
decide membership and output `b₁` or `b₀`. -/
theorem polyTimeReducible_of_mem_P {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {A : Set α} {B : Set β} (hA : A ∈ P encA) {b₁ b₀ : β} (h₁ : b₁ ∈ B) (h₀ : b₀ ∉ B) :
    PolyTimeReducible encA encB A B := by
  obtain ⟨f, hf, hfA⟩ := hA
  refine ⟨fun a => if f a then b₁ else b₀, hf.ite (.const b₁) (.const b₀), fun a => ?_⟩
  rw [hfA a]
  cases hfa : f a
  · simp only [hfa, Bool.false_eq_true, ↓reduceIte, h₀]
  · simp only [hfa, ↓reduceIte, h₁]

/-- Every `NP`-hard set is nonempty, obtained by reducing `(Set.univ : Set Unit) ∈ NP encUnit` via
`NPHard.reduce` and evaluating at `()`. This holds unconditionally, including when `P = NP`. -/
theorem NPHard.nonempty {α : Type*} {encA : α ↪ List Bool} {A : Set α}
    (hA : NPHard encA A) : A.Nonempty := by
  obtain ⟨f, -, hf⟩ := hA.reduce (encA := encUnit) (P_subset_NP univ_mem_P)
  exact ⟨f (), (hf ()).mp trivial⟩

/-- Every `NP`-hard set has a nonempty complement, obtained by reducing `(∅ : Set Unit)` from
`NP encUnit` via `NPHard.reduce` and evaluating at `()`. This holds unconditionally, including
when `P = NP`. -/
theorem NPHard.compl_nonempty {α : Type*} {encA : α ↪ List Bool} {A : Set α}
    (hA : NPHard encA A) : Aᶜ.Nonempty := by
  obtain ⟨f, -, hf⟩ := hA.reduce (encA := encUnit) (P_subset_NP empty_mem_P)
  exact ⟨f (), fun h => (hf ()).mpr h⟩

/-- Under `P ≠ NP` (for any encoding `encB`), an `NP`-hard set is neither empty, universal, a
singleton, nor a co-singleton, so both it and its complement have at least two elements. -/
theorem NPHard.nontrivial_of_P_ne_NP {α : Type} {β : Type*} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} (hA : NPHard encA A) (hPNP : P encB ≠ NP encB) :
    A.Nonempty ∧ Aᶜ.Nonempty ∧
      (∀ a ∈ A, ∃ y ∈ A, y ≠ a) ∧ (∀ a ∉ A, ∃ n ∉ A, n ≠ a) := by
  have hnotP : A ∉ P encA := fun hP =>
    hPNP (P_subset_NP.antisymm fun _ hX => (hA.reduce hX).mem_P hP)
  refine ⟨hA.nonempty, hA.compl_nonempty, fun a ha => ?_, fun a ha => ?_⟩
  · by_contra hno
    push Not at hno
    have hEq : A = {a} := Set.ext fun x => ⟨fun hx => hno x hx, fun hx => hx ▸ ha⟩
    exact hnotP (hEq ▸ (Set.finite_singleton a).mem_P)
  · by_contra hno
    push Not at hno
    have hEq : A = {a}ᶜ := Set.ext fun x => ⟨fun hx hxa => ha (hxa ▸ hx), fun hx => by
      by_contra hnx
      exact hx (hno x hnx)⟩
    exact hnotP (hEq ▸ compl_mem_P (Set.finite_singleton a).mem_P)

end Cslib.Complexity

namespace Turing.MultiTapeTM

/-- **Every nontrivial target is hard for decidable sets under computable mapping reductions**:
run the decider for `A` and output `b₁ ∈ B` on acceptance and `b₀ ∉ B` on rejection. This has no
`≤ₘᵖ` or `≤_fo` analogue for general decidable `A` since `A`'s decider has unbounded overhead. -/
theorem IsDecidable.mappingReducible_of_mem_notMem {α β : Type*} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} (hA : IsDecidable A encA) {B : Set β}
    {b₁ b₀ : β} (h₁ : b₁ ∈ B) (h₀ : b₀ ∉ B) :
    MappingReducible encA encB A B := by
  obtain ⟨f, hf, hAf⟩ := hA.exists_isComputable
  refine ⟨fun a => if f a then b₁ else b₀,
    (IsComputable.of_finite (encIn := encBool) (encMid := encB)
      fun b : Bool => if b then b₁ else b₀).comp hf, fun a => (hAf a).trans ?_⟩
  cases hfa : f a with
  | false => simp [hfa, h₀]
  | true => simp [hfa, h₁]

end Turing.MultiTapeTM
