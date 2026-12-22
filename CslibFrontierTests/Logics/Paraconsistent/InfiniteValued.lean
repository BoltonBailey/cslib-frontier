/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.Paraconsistent.InfiniteValued

/-! # Tests for paraconsistent truth-value algebras and infinite-valued logics -/

set_option linter.hashCommand false
set_option linter.privateModule false

/-! ## Logics/Paraconsistent/TruthValue.lean -/

section
namespace CslibFrontierTests.Logics.Paraconsistent.TruthValue

open Cslib.Logic.Paraconsistent Cslib.Logic.Paraconsistent.TruthValue

-- Classical (2-valued), Kleene K₃ / Priest LP (3-valued), and Belnap–Dunn (4-valued) sizes.
example : Fintype.card (TruthValue Empty) = 2 ∧
    Fintype.card (TruthValue Unit) = 3 ∧
    Fintype.card (TruthValue Bool) = 4 := by
  simp [card_eq]

-- Priest LP fixed point and failure of classical non-contradiction collapse on `TruthValue Unit`.
example : neg (indet ()) = indet () ∧
    conj (indet ()) (neg (indet ())) = indet () ∧
    disj (indet ()) (neg (indet ())) = indet () := by
  decide

-- Belnap–Dunn 4-valued meet/join of distinct indeterminate values on `TruthValue Bool`.
example : conj (indet false) (indet true) = det false ∧
    disj (indet false) (indet true) = det true ∧
    iff (indet false) (indet true) = det false := by
  decide

-- For `|ι| = 3`, `TruthValue (Fin 3)` is the 5-element modular non-distributive diamond `M₃`.
example : IsModularLattice (TruthValue (Fin 3)) := inferInstance
example : (indet (0 : Fin 3)) ⊓ (indet 1 ⊔ indet 2) ≠
    (indet 0 ⊓ indet 1) ⊔ (indet 0 ⊓ indet 2) := by
  decide

-- Bounded lattice `simp` normal forms fire cleanly without premature bridge rewrites.
example (a b c : TruthValue Bool) :
    a ≤ ⊤ ∧ ⊥ ≤ a ∧ (a ≤ b ⊓ c ↔ a ≤ b ∧ a ≤ c) ∧ (a ⊔ b ≤ c ↔ a ≤ c ∧ b ≤ c) := by
  simp

/--
info: 'Cslib.Logic.Paraconsistent.TruthValue.instIsModularLattice' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms Cslib.Logic.Paraconsistent.TruthValue.instIsModularLattice

/--
info: 'Cslib.Logic.Paraconsistent.TruthValue.map_iff_of_injective' depends on axioms: [propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms map_iff_of_injective

end CslibFrontierTests.Logics.Paraconsistent.TruthValue
end

/-! ## Logics/Paraconsistent/InfiniteValued.lean -/

section
namespace CslibFrontierTests.Logics.Paraconsistent.InfiniteValued

open Cslib.Logic.Paraconsistent Cslib.Logic.Paraconsistent.Formula

-- Constructive decision of countably infinite-valued single-designated validity `Valid ℕ`:
-- double negation holds, while object-language implication explosion fails in `Valid ℕ` and holds
-- in classical 2-valued `Valid Empty`.
example :
    Valid ℕ (iff (atom 0) (neg (neg (atom 0)))) ∧
      ¬ Valid ℕ (imp (conj (atom 0) (neg (atom 0))) (atom 1)) ∧
      Valid Empty (imp (conj (atom 0) (neg (atom 0))) (atom 1)) := by
  decide

-- Single-designated `LogicalMatrix.truthValue` (`designated = {.det true}`) is explosive at the
-- consequence level even over nonempty/infinite domains (`Unit`, `ℕ`) and paracomplete (LEM fails
-- for `Unit` and `ℕ`, while holding classically for `Empty`).
example :
    (LogicalMatrix.truthValue Unit).Entails {atom (0 : ℕ), neg (atom 0)} (atom 1) ∧
    (LogicalMatrix.truthValue ℕ).Entails {conj (atom (0 : ℕ)) (neg (atom 0))} (atom 1) ∧
    ¬ Valid Unit (disj (atom (0 : ℕ)) (neg (atom 0))) ∧
    ¬ Valid ℕ (disj (atom (0 : ℕ)) (neg (atom 0))) ∧
    Valid Empty (disj (atom (0 : ℕ)) (neg (atom 0))) :=
  ⟨LogicalMatrix.truthValue_entails_explosion (atom 0) (atom 1),
   LogicalMatrix.truthValue_entails_conj_explosion (atom 0) (atom 1),
   not_valid_em_of_nonempty 0,
   not_valid_em_of_nonempty 0,
   by decide⟩

-- `LogicalMatrix.paraconsistentTruthValue` (`designated = {v | v ≠ .det false}`, agreeing with
-- Priest's `LP` on `{neg, conj, disj}` at `ι = Unit`) is genuinely paraconsistent at the
-- consequence level for nonempty `ι` (`Unit`, `ℕ`), validates the Law of Excluded Middle, and
-- collapses to explosive classical consequence when `ι = Empty`.
example :
    ¬ (LogicalMatrix.paraconsistentTruthValue Unit).Entails
        {atom (0 : ℕ), neg (atom 0)} (atom 1) ∧
    ¬ (LogicalMatrix.paraconsistentTruthValue ℕ).Entails
        {conj (atom (0 : ℕ)) (neg (atom 0))} (atom 1) ∧
    (LogicalMatrix.paraconsistentTruthValue Unit).Valid
        (disj (atom (0 : ℕ)) (neg (atom 0))) ∧
    (LogicalMatrix.paraconsistentTruthValue ℕ).Valid
        (disj (conj (atom (0 : ℕ)) (atom 1)) (neg (conj (atom 0) (atom 1)))) ∧
    (LogicalMatrix.paraconsistentTruthValue Empty).Entails
        {atom (0 : ℕ), neg (atom 0)} (atom 1) := by
  refine ⟨LogicalMatrix.not_paraconsistentTruthValue_entails_explosion_of_nonempty (by decide),
    LogicalMatrix.not_paraconsistentTruthValue_entails_conj_explosion_of_nonempty (by decide),
    LogicalMatrix.paraconsistentTruthValue_valid_em (atom 0),
    LogicalMatrix.paraconsistentTruthValue_valid_em (conj (atom 0) (atom 1)),
    fun v hv => ?_⟩
  have h0 := hv (atom 0) (Set.mem_insert _ _)
  have hn0 := hv (neg (atom 0)) (Set.mem_insert_of_mem _ rfl)
  rw [LogicalMatrix.eval_paraconsistentTruthValue] at h0 hn0
  cases h : v 0 with
  | det b => cases b <;> simp [LogicalMatrix.paraconsistentTruthValue, eval, h] at h0 hn0
  | indet x => exact isEmptyElim x

-- Dugundji pigeonhole separation between 3-valued (`Unit`), 4-valued (`Bool`), and `ℕ`-valued
-- logics: `natPigeonholeFormula 2` holds in 3-valued logic but fails in 4-valued and `ℕ`-valued
-- logics, while `natPigeonholeFormula 3` separates 4-valued from `ℕ`-valued logic.
example :
    Valid Unit (natPigeonholeFormula 2) ∧
      ¬ Valid Bool (natPigeonholeFormula 2) ∧
      Valid Bool (natPigeonholeFormula 3) ∧
      ¬ Valid ℕ (natPigeonholeFormula 3) :=
  ⟨(valid_natPigeonholeFormula_iff 2).mpr (by decide),
   by simp [valid_natPigeonholeFormula_iff],
   (valid_natPigeonholeFormula_iff 3).mpr (by decide),
   not_valid_natPigeonholeFormula_of_infinite 3⟩

-- Dugundji's theorem applies to arbitrary finite `LogicalMatrix` instances, including
-- non-standard connective tables, empty or universal designated sets, and 1-element carriers.
example :
    (Valid ℕ : Formula ℕ → Prop) ≠
      ({ designated := ∅
         top := ()
         neg := id
         conj := fun _ _ => ()
         eqv := fun _ _ => ()
         iff := fun _ _ => () } : LogicalMatrix Unit).Valid ∧
    (Valid ℕ : Formula ℕ → Prop) ≠
      ({ designated := Set.univ
         top := true
         neg := id
         conj := fun a _ => a
         eqv := fun _ b => b
         iff := fun a b => xor a b } : LogicalMatrix Bool).Valid :=
  ⟨valid_ne_logicalMatrix_valid _, valid_ne_logicalMatrix_valid _⟩

-- Over a finite atom type `Fin 1`, `[Infinite α]` fails and `Valid ℕ` admits a finite
-- characteristic matrix (`LogicalMatrix.truthValue (Fin 1)`).
example : (Valid ℕ : Formula (Fin 1) → Prop) = (LogicalMatrix.truthValue (Fin 1)).Valid := by
  funext φ
  apply propext
  rw [LogicalMatrix.valid_truthValue]
  exact valid_nat_iff_fin φ (le_trans (Finset.card_le_univ φ.atoms) (by simp))

-- Sharpness of `Fintype.card M < vars.length` in `LogicalMatrix.valid_existsDistinctEqv`:
-- for `M = TruthValue Empty` (`card = 2`), 2 atoms fail while 3 atoms are forced valid.
example :
    ¬ (LogicalMatrix.truthValue Empty).Valid (existsDistinctEqv ([(0 : ℕ), 1].map atom)) ∧
      (LogicalMatrix.truthValue Empty).Valid (existsDistinctEqv ([(0 : ℕ), 1, 2].map atom)) := by
  refine ⟨?_, ?_⟩
  · rw [LogicalMatrix.valid_truthValue]
    decide
  · exact (LogicalMatrix.truthValue Empty).valid_existsDistinctEqv (ι := ℕ)
      (fun _ h => (LogicalMatrix.valid_truthValue _).mpr
        (h.of_injective (f := Empty.elim) fun x => isEmptyElim x))
      (by decide) (by simp [TruthValue.card_eq])

end CslibFrontierTests.Logics.Paraconsistent.InfiniteValued
end
