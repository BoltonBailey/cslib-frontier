/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import Cslib.Computability.Languages.ExampleEventuallyZero
import CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel

public section

set_option linter.privateModule false

/-!
# Tests for `KupfermanVardiAndMichel`

Concrete non-vacuous witnesses, boundary regimes (`Empty` state space, infinite alphabet `ℕ`,
`n = 0`, `n = 2`, `n = 3`, `m = 4`), and `assert_not_exists Complex` verification for
`CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel`.
-/

assert_not_exists Complex

namespace CslibFrontierTests.KupfermanVardiAndMichel

open Filter Cslib Cslib.Automata Cslib.Automata.Omega Cslib.Automata.ωAcceptor Cslib.ωLanguage

/-! ### Exact `KVState` cardinalities -/

example : Fintype.card (KVState Empty) = 1 := by
  rw [card_kvState]
  decide

example : Fintype.card (KVState Unit) = 8 := by
  rw [card_kvState]
  decide

example : Fintype.card (KVState Bool) = 144 := by
  rw [card_kvState]
  decide

example : Fintype.card (KVState (Option (Fin 2))) = 4096 := by
  rw [card_kvState]
  decide

/-! ### Kupferman–Vardi complementation witnesses & boundary regimes -/

/-- `[0, 1]^ω` has infinitely many `1`s, so it is accepted by
`Example.eventuallyZeroNa.kvComplement`. -/
example : ωSequence.cycle ([0, 1] : List (Fin 2)) (List.cons_ne_nil _ _) ∈
    language Example.eventuallyZeroNa.kvComplement := by
  rw [NA.Buchi.kvComplement_language_eq, ωLanguage.mem_compl,
    Example.eventuallyZero_accepted_by_na_buchi]
  intro hev
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  have hone : ωSequence.cycle ([0, 1] : List (Fin 2)) (List.cons_ne_nil _ _) (2 * N + 1) = 1 := by
    have hmod : (2 * N + 1) % ([0, 1] : List (Fin 2)).length = 1 := by
      change (2 * N + 1) % 2 = 1
      omega
    simp only [ωSequence.get_cycle, hmod, List.getElem_cons_succ, List.getElem_cons_zero]
  have hzero := hN (2 * N + 1) (by omega)
  exact absurd (hone.symm.trans hzero) (by decide)

/-- The all-`0` word is rejected by `Example.eventuallyZeroNa.kvComplement`. -/
example : ωSequence.const (0 : Fin 2) ∉ language Example.eventuallyZeroNa.kvComplement := by
  rw [NA.Buchi.kvComplement_language_eq, ωLanguage.mem_compl, not_not,
    Example.eventuallyZero_accepted_by_na_buchi]
  exact eventually_atTop.mpr ⟨0, fun _ _ => rfl⟩

/-- Boundary case `Q = Empty`: complementing the 0-state NBA accepts every ω-word. -/
private def emptyStateNBA : NA.Buchi Empty Bool where
  Tr _ _ _ := False
  start := ∅
  accept := ∅

example : ωSequence.const true ∈ language emptyStateNBA.kvComplement := by
  rw [NA.Buchi.kvComplement_language_eq, ωLanguage.mem_compl]
  rintro ⟨r, _, _⟩
  exact (r 0).elim

/-- Boundary case infinite alphabet `α = ℕ`: complementing a 2-state NBA accepting words with
infinitely many `0`s accepts `fun k => k + 1`. -/
private def infZeroNatNBA : NA.Buchi Bool ℕ where
  Tr _ a q' := q' = decide (a = 0)
  start := {q | q = false}
  accept := {q | q = true}

example : (⟨fun k : ℕ => k + 1⟩ : ωSequence ℕ) ∈ language infZeroNatNBA.kvComplement := by
  rw [NA.Buchi.kvComplement_language_eq, ωLanguage.mem_compl]
  rintro ⟨r, ⟨_, hstep⟩, hinf⟩
  obtain ⟨k, hk, hacc⟩ := frequently_atTop.mp hinf 1
  cases k with
  | zero => omega
  | succ k =>
    have hs := hstep k
    simp only [infZeroNatNBA, ωSequence.get_fun, Set.mem_ofPred_eq] at hs hacc
    rw [hacc] at hs
    have h0 : k + 1 = 0 := of_decide_eq_true hs.symm
    omega

/-- Complement closure of `ωLanguage.IsRegular` on `Example.eventuallyZero` and `PEmpty.{2}`. -/
example : Example.eventuallyZeroᶜ.IsRegular :=
  IsRegular.compl_kv ⟨Fin 2, inferInstance, Example.eventuallyZeroNa,
    Example.eventuallyZero_accepted_by_na_buchi⟩

example : ((⊥ : ωLanguage PEmpty.{2})ᶜ).IsRegular :=
  IsRegular.bot.compl_kv

/-- Lasso extensionality applied to `Example.eventuallyZeroNa` and its trivial reindexing. -/
example : language Example.eventuallyZeroNa =
    language ({
      Tr := fun s x t => Example.eventuallyZeroNa.Tr ((Equiv.refl (Fin 2)).symm s) x
        ((Equiv.refl (Fin 2)).symm t)
      start := (Equiv.refl (Fin 2)).symm ⁻¹' Example.eventuallyZeroNa.start
      accept := (Equiv.refl (Fin 2)).symm ⁻¹' Example.eventuallyZeroNa.accept
    } : NA.Buchi (Fin 2) _) := by
  rw [NA.Buchi.language_eq_iff_lasso]
  intro u v hv
  rfl

/-! ### Michel's factorial lower bound & tight pincer witnesses -/

/-- `michelNBA 2` is genuinely nontrivial: it accepts the constant word `some 0`. -/
example : ωSequence.const (some (0 : Fin 2)) ∈ language (michelNBA 2) := by
  let r : ωSequence (Option (Fin 2)) := ⟨fun k => if k % 2 = 0 then none else some 0⟩
  refine ⟨r, ⟨trivial, fun k => ?_⟩, frequently_atTop.mpr fun N => ?_⟩
  · by_cases hk : k % 2 = 0
    · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
      simp only [r, ωSequence.get_fun, ωSequence.get_const, hk, hk1, ↓reduceIte, michelNBA]
      exact ⟨0, rfl, rfl⟩
    · have hk1 : (k + 1) % 2 = 0 := by omega
      simp only [r, ωSequence.get_fun, ωSequence.get_const, hk, hk1, ↓reduceIte, michelNBA]
      exact Or.inr ⟨trivial, trivial⟩
  · refine ⟨2 * N, by omega, ?_⟩
    have hmod : (2 * N) % 2 = 0 := by omega
    simp only [r, ωSequence.get_fun, hmod, ↓reduceIte, michelNBA, Set.mem_ofPred_eq]

/-- Permutation fooling words belong to `(language (michelNBA n))ᶜ` for `n = 0`, `1`, and `2`. -/
example : michelPermWord (Equiv.refl (Fin 0)) ∈ (language (michelNBA 0))ᶜ :=
  michelPermWord_mem_compl (Equiv.refl (Fin 0))

example : michelPermWord (Equiv.refl (Fin 1)) ∈ (language (michelNBA 1))ᶜ :=
  michelPermWord_mem_compl (Equiv.refl (Fin 1))

example : michelPermWord (Equiv.swap (0 : Fin 2) 1) ∈ (language (michelNBA 2))ᶜ :=
  michelPermWord_mem_compl (Equiv.swap (0 : Fin 2) 1)

/-- Concrete instantiation of Michel's lower bound at `n = 3`:
`6 ≤ |(michelNBA 3).kvComplement|`. -/
example : 6 ≤ Fintype.card (KVState (Option (Fin 3))) :=
  michel_complement_card_ge_factorial 3 (michelNBA 3).kvComplement
    (michelNBA 3).kvComplement_language_eq

/-- Concrete instantiation of `exists_fin_nba_complement_ge_pred_factorial` at `m = 4`. -/
example : ∃ A : NA.Buchi (Fin 4) (Fin 4),
    ∀ (Q : Type) [Fintype Q] (B : NA.Buchi Q (Fin 4)),
      language B = (language A)ᶜ → 6 ≤ Fintype.card Q :=
  exists_fin_nba_complement_ge_pred_factorial (m := 4) (by decide)

/-- Concrete instantiation of the tight pincer at `n = 2` (`2 ≤ sc ≤ 4096`) and `n = 0`. -/
example :
    (∃ (Q : Type) (_ : Fintype Q) (B : NA.Buchi Q (Option (Fin 2))),
      language B = (language (michelNBA 2))ᶜ ∧ Fintype.card Q = 4096) ∧
    ∀ (Q : Type) [Fintype Q] (B : NA.Buchi Q (Option (Fin 2))),
      language B = (language (michelNBA 2))ᶜ → 2 ≤ Fintype.card Q :=
  buchi_complementation_tight_pincer 2

example :
    (∃ (Q : Type) (_ : Fintype Q) (B : NA.Buchi Q (Option (Fin 0))),
      language B = (language (michelNBA 0))ᶜ ∧ Fintype.card Q = 8) ∧
    ∀ (Q : Type) [Fintype Q] (B : NA.Buchi Q (Option (Fin 0))),
      language B = (language (michelNBA 0))ᶜ → 1 ≤ Fintype.card Q :=
  buchi_complementation_tight_pincer 0

end CslibFrontierTests.KupfermanVardiAndMichel
