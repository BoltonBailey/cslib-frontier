/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.StateComplexity
public import Mathlib.Computability.NFA

import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# NFA size and the state complexity of the reversal

Yu's chapter of the Handbook of Formal Languages gives lower bounds on the number of states of an
NFA from the state complexity of its language and of the reversal [Yu1997, §4.3]:

* **Theorem 4.11**: an NFA accepting `L` has at least `⌈log₂ k⌉` states, where `k` is the state
  complexity of `L` or of its reversal. For the reversal: reversing the NFA and applying the
  subset construction gives a DFA for `Lᴿ` with `2^n` states.
* **Corollary 4.2** claims the stronger bound `⌈log₂ k⌉ + 1` for the reversal when `k > 1`. It
  fails: the two-state NFA reading `b` then `a` alternately, with both states final, accepts the
  prefixes of `(ba)*`, whose reversal has state complexity at least `4` (and needs at least `3`
  states even as a partial DFA), but `⌈log₂ 3⌉ + 1 = 3 > 2`.

## Main results

* `Cslib.ForMathlib.NFA.stateComplexity_reverse_accepts_le`
  [Yu1997, §4.3, Theorem 4.11, for `Lᴿ`].
* `Cslib.ForMathlib.Language.exists_nfa_four_le_stateComplexity_reverse`: the counterexample to
  [Yu1997, §4.3, Corollary 4.2].
-/

public section

namespace Cslib.ForMathlib.NFA

variable {α : Type*} {σ : Type*}

/-- **NFA size bounds the reversal** [Yu1997, §4.3, Theorem 4.11]: the reversal of the language
of an NFA with `n` states has state complexity at most `2^n`. -/
theorem stateComplexity_reverse_accepts_le [Fintype σ] (N : NFA α σ) :
    N.accepts.reverse.stateComplexity ≤ 2 ^ Fintype.card σ := by
  classical
  have := Language.stateComplexity_accepts_le_card N.reverse.toDFA
  rwa [_root_.NFA.toDFA_correct, ENat.card_eq_coe_fintype_card, Fintype.card_set,
    show N.reverse.accepts = N.accepts.reverse from Set.ext fun _ => _root_.NFA.mem_accepts_reverse]
    at this

end Cslib.ForMathlib.NFA

namespace Cslib.ForMathlib.Language

variable {α : Type*}

/-- The two-state NFA with transitions `0 -b→ 1` and `1 -a→ 0`, start state `0` and both states
final. It accepts the prefixes of `(ba)*`. -/
private def altNFA (a b : α) : NFA α (Fin 2) where
  step q c := {q' | (q = 0 ∧ c = b ∧ q' = 1) ∨ (q = 1 ∧ c = a ∧ q' = 0)}
  start := {0}
  accept := Set.univ

/-- **Corollary 4.2 of [Yu1997, §4.3] fails**: the chapter claims that an NFA accepting `L` has
at least `⌈log₂ k⌉ + 1` states, where `k > 1` is the least number of states of a DFA for the
reversal of `L`. Here a two-state NFA with a single start state accepts a language whose reversal
has state complexity at least `4`; a partial DFA for it still needs `3` states (drop the dead
state), and `⌈log₂ 3⌉ + 1 = 3 > 2`. -/
theorem exists_nfa_four_le_stateComplexity_reverse {a b : α} (hab : a ≠ b) :
    ∃ N : NFA α (Fin 2), N.start = {0} ∧ 4 ≤ N.accepts.reverse.stateComplexity := by
  refine ⟨altNFA a b, rfl, ?_⟩
  set N := altNFA a b
  have hempty : ∀ w, N.evalFrom ∅ w = ∅ := fun w => by
    induction w with
    | nil => rfl
    | cons c w ih => rw [NFA.evalFrom_cons, NFA.stepSet_empty, ih]
  have s0a : N.stepSet {0} a = ∅ := by
    ext q; fin_cases q <;> simp [N, altNFA, NFA.stepSet, hab]
  have s0b : N.stepSet {0} b = {1} := by
    ext q; fin_cases q <;> simp [N, altNFA, NFA.stepSet]
  have s1a : N.stepSet {1} a = {0} := by
    ext q; fin_cases q <;> simp [N, altNFA, NFA.stepSet]
  have s1b : N.stepSet {1} b = ∅ := by
    ext q; fin_cases q <;> simp [N, altNFA, NFA.stepSet, Ne.symm hab]
  have mem : ∀ w, w ∈ N.accepts.reverse ↔ (N.evalFrom {0} w.reverse).Nonempty := fun w => by
    rw [_root_.Language.mem_reverse, NFA.mem_accepts]
    exact ⟨fun ⟨q, _, hq⟩ => ⟨q, hq⟩, fun ⟨q, hq⟩ => ⟨q, trivial, hq⟩⟩
  have m0 : [] ∈ N.accepts.reverse := (mem _).mpr ⟨0, rfl⟩
  have m1 : [a] ∉ N.accepts.reverse := by
    simp [mem, NFA.evalFrom_cons, s0a, hempty]
  have m2 : [b] ∈ N.accepts.reverse := by
    simp [mem, NFA.evalFrom_cons, s0b]
  have m3 : [a, b] ∈ N.accepts.reverse := by
    simp [mem, NFA.evalFrom_cons, s0b, s1a]
  have m4 : [b, b] ∉ N.accepts.reverse := by
    simp [mem, NFA.evalFrom_cons, s0b, s1b, hempty]
  have m5 : [a, a] ∉ N.accepts.reverse := by
    simp [mem, NFA.evalFrom_cons, s0a, hempty]
  have m6 : [a, a, b] ∉ N.accepts.reverse := by
    simp [mem, NFA.evalFrom_cons, s0b, s1a, s0a, hempty]
  let f : Fin 4 → List α := ![[], [a], [b], [a, a]]
  have := _root_.Language.le_stateComplexity_of_injective (L := N.accepts.reverse) f fun i j h => by
    have h0 : f i ++ [] ∈ N.accepts.reverse ↔ f j ++ [] ∈ N.accepts.reverse :=
      Set.ext_iff.mp h []
    have h1 : f i ++ [b] ∈ N.accepts.reverse ↔ f j ++ [b] ∈ N.accepts.reverse :=
      Set.ext_iff.mp h [b]
    fin_cases i <;> fin_cases j <;> simp [f, m0, m1, m2, m3, m4, m5, m6] at h0 h1 ⊢
  simpa using this

end Cslib.ForMathlib.Language

end
