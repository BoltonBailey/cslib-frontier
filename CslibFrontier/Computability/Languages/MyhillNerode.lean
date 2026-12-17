/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/MyhillNerode.lean`)

public import CslibFrontier.Init
public import Cslib.Computability.Languages.MyhillNerode

import Cslib.Computability.Languages.RegularLanguage

/-!
# Minimal DFAs and Nerode classes

A DFA has the minimum number of states for its language exactly when the words leading to each
state form one class of the Nerode congruence [Yu1997, Corollary 4.1, p. 93]. Minimality is CSLib's
`Cslib.Automata.DA.FinAcc.IsMinimalAutomaton`: as many states as Nerode classes, which by
`Language.dfa_num_state_min` and `Language.nerodeCongruenceDA_language_eq` is the least number of
states of a DFA for the language (Yu's Theorem 4.8). The "only if" direction rests on
`Cslib.Automata.DA.FinAcc.unique_minimal`.

## Main results

* `Cslib.Automata.DA.FinAcc.isMinimalAutomaton_iff`: a DFA is minimal for its language iff each
  state is reached by exactly the words of one Nerode class.

## References

* [S. Yu, *Regular Languages*, Handbook of Formal Languages, Vol. 1, Chapter 2,
  pp. 41–110][Yu1997]
-/

public section

namespace Cslib.Automata.DA.FinAcc

open Cslib.Language _root_.Language Acceptor

variable {α State : Type} [Finite State] {M : FinAcc State α}

/-- **Characterization of minimum-state DFAs** [Yu1997, Corollary 4.1]: a DFA `M` has as many states
as its language has Nerode classes iff, for every state `q`, the words leading to `q` are exactly
the Nerode class of some word `x`. -/
theorem isMinimalAutomaton_iff :
    M.IsMinimalAutomaton (language M) ↔
      ∀ q : State, ∃ x : List α,
        ∀ y, M.mtr M.start y = q ↔ ((language M).NerodeCongruence).r x y := by
  have hN := ((language M).NerodeCongruence).iseqv
  constructor
  · intro hm q
    have hr : (language M).IsRegular := IsRegular.iff_dfa.mpr ⟨State, inferInstance, M, rfl⟩
    obtain ⟨φ, hφ, -⟩ := unique_minimal _ hr hm
    refine ⟨(φ q).out, fun y => ?_⟩
    rw [← φ.injective.eq_iff, hφ]
    conv_lhs => rw [← Quotient.out_eq (φ q)]
    exact ⟨fun h => hN.symm (Quotient.exact h), fun h => Quotient.sound (hN.symm h)⟩
  · intro h
    choose x hx using h
    refine ⟨rfl, Nat.card_congr (Equiv.ofBijective
      (fun q => (Quotient.mk _ (x q) : (language M).NerodeQuotient))
      ⟨fun q q' hq => ?_, fun c => ?_⟩)⟩
    · have hxq : M.mtr M.start (x q) = q := (hx q (x q)).mpr (hN.refl _)
      rw [← hxq]
      exact (hx q' (x q)).mpr (hN.symm (Quotient.exact hq))
    · induction c using Quotient.inductionOn with
      | h y => exact ⟨M.mtr M.start y, Quotient.sound ((hx _ y).mp rfl)⟩

end Cslib.Automata.DA.FinAcc
