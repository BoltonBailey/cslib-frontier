/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.LanguageHom
public import Mathlib.Computability.DFA

import CslibFrontier.Computability.Languages.RegularLanguage

/-!
# Regular substitutions

A substitution `τ : α → Language β` is *regular* if every `τ a` is regular [Yu1997, §4.2].
Yu's Theorem 4.4 states that the regular languages are closed under regular substitution and
inverse regular substitution.

## Main definitions

* `Cslib.ForMathlib.Language.substPreimage τ L`: the inverse substitution, the words `u` such that
  some word of `substWord τ u` lies in `L`.

## Main results

* `Cslib.ForMathlib.Language.IsRegular.subst`: over a finite alphabet, the image of a regular
  language under a regular substitution is regular [Yu1997, §4.2, Theorem 4.4].
* `Cslib.ForMathlib.Language.IsRegular.subst_of_finite`: the case of finite substitutions
  [Yu1997, §4.2, Theorem 4.3 (5)].
* `Cslib.ForMathlib.Language.IsRegular.substPreimage`: the inverse image of a regular language
  under any substitution is regular [Yu1997, §4.2, Theorem 4.4]. Regularity of `τ` is not needed,
  so this also covers inverse finite substitution (Theorem 4.3 (7)).

## Implementation notes

Yu realizes regular substitutions by finite transductions. For the image, we instead induct on a
regular expression for `L` (`Cslib.Language.IsRegular.iff_regex`), using that `Language.subst τ`
is a semiring homomorphism that commutes with Kleene star. For the inverse image, a DFA on sets of
states of `M` tracks all states that `M` reaches on some word of `substWord τ u`.
-/

@[expose] public section

namespace Cslib.ForMathlib.Language

open _root_.Language (substWord mem_one substWord_append substWord_singleton append_mem_mul
  subst_kstar)

variable {α β : Type*}

/-- The inverse of a substitution `τ` applied to `L`: the words `u` such that some word of
`substWord τ u` lies in `L`. -/
def substPreimage (τ : α → Language β) (L : Language β) : Language α :=
  {u | ∃ v ∈ substWord τ u, v ∈ L}

@[simp] theorem mem_substPreimage {τ : α → Language β} {L : Language β} {u : List α} :
    u ∈ substPreimage τ L ↔ ∃ v ∈ substWord τ u, v ∈ L :=
  Iff.rfl

/-- **Closure under inverse substitution** [Yu1997, §4.2, Theorem 4.4]: the inverse image of a
regular language under any substitution is regular. -/
theorem IsRegular.substPreimage (τ : α → Language β) {L : Language β} (hL : L.IsRegular) :
    (substPreimage τ L).IsRegular := by
  classical
  obtain ⟨σ, _, M, rfl⟩ := hL
  let D : DFA α (Set σ) :=
    { step := fun S a => {q | ∃ p ∈ S, ∃ w ∈ τ a, M.evalFrom p w = q}
      start := {M.start}
      accept := {S | ∃ q ∈ S, q ∈ M.accept} }
  have key : ∀ u, D.eval u = {q | ∃ v ∈ substWord τ u, M.eval v = q} := by
    intro u
    induction u using List.reverseRecOn with
    | nil =>
      ext q
      simp [D, mem_one, eq_comm]
    | append_singleton u a ih =>
      ext q
      rw [DFA.eval_append_singleton, ih, substWord_append, substWord_singleton]
      constructor
      · rintro ⟨_, ⟨v, hv, rfl⟩, w, hw, rfl⟩
        exact ⟨v ++ w, append_mem_mul hv hw, by rw [DFA.eval, DFA.evalFrom_of_append]⟩
      · rintro ⟨_, ⟨v, hv, w, hw, rfl⟩, rfl⟩
        exact ⟨_, ⟨v, hv, rfl⟩, w, hw, by rw [DFA.eval, DFA.evalFrom_of_append]⟩
  refine ⟨Set σ, inferInstance, D, ?_⟩
  ext u
  rw [DFA.mem_accepts, key, mem_substPreimage]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, hacc⟩
    exact ⟨v, hv, hacc⟩
  · rintro ⟨v, hv, hacc⟩
    exact ⟨_, ⟨v, hv, rfl⟩, hacc⟩

/-- **Closure under regular substitution** [Yu1997, §4.2, Theorem 4.4]: over a finite alphabet,
the image of a regular language under a substitution whose images of letters are regular is
regular. -/
theorem IsRegular.subst [Finite α] {τ : α → Language β} (hτ : ∀ a, (τ a).IsRegular)
    {L : Language α} (hL : L.IsRegular) : (_root_.Language.subst τ L).IsRegular := by
  obtain ⟨r, rfl⟩ := Cslib.Language.IsRegular.iff_regex.mp hL
  clear hL
  induction r with
  | zero => simp
  | epsilon => simp
  | char a => simpa [RegularExpression.matches'_char] using hτ a
  | plus r₁ r₂ ih₁ ih₂ =>
    simpa [RegularExpression.matches'_add] using Cslib.Language.IsRegular.add ih₁ ih₂
  | comp r₁ r₂ ih₁ ih₂ =>
    simpa [RegularExpression.matches'_mul] using Cslib.Language.IsRegular.mul ih₁ ih₂
  | star r ih =>
    simpa [RegularExpression.matches'_star, subst_kstar] using Cslib.Language.IsRegular.kstar ih

/-- **Closure under finite substitution** [Yu1997, §4.2, Theorem 4.3 (5)]: over a finite alphabet,
the image of a regular language under a substitution whose images of letters are finite is
regular. -/
theorem IsRegular.subst_of_finite [Finite α] {τ : α → Language β} (hτ : ∀ a, (τ a).Finite)
    {L : Language α} (hL : L.IsRegular) : (_root_.Language.subst τ L).IsRegular :=
  IsRegular.subst (fun a => Cslib.Language.IsRegular.of_finite (hτ a)) hL

end Cslib.ForMathlib.Language

end
