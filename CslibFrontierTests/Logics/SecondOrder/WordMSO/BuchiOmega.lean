/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Computability.Automata.Omega.KupfermanVardiAndMichel
import CslibFrontier.Computability.Circuit.Boolean.BarringtonAperiodic.Monoids
import CslibFrontier.Logics.SecondOrder.WordMSO.BuchiOmega
import CslibFrontier.Logics.SecondOrder.WordMSO.NonElementaryLowerBound
import CslibFrontier.Logics.SecondOrder.WordMSO.Schutzenberger
import Cslib.Computability.Automata.DA.ToNA

/-! # Tests for Buchi omega-automata, star-free languages, and lower bounds -/

set_option linter.privateModule false

/-! ## Logics/SecondOrder/WordMSO/BuchiOmega.lean -/

section
namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.BuchiOmega

open Set Filter Cslib Cslib.ωSequence Cslib.ωLanguage Cslib.Automata Cslib.Automata.ωAcceptor
open Cslib.Logic.WordMSO

/-! ### 1. Infinitely often `true` and its complement (eventually always `false`) -/

private def infOftenTrueNBA : FinBuchi Bool where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step _ a t := t.val == (if a then 1 else 0)

private theorem infOftenTrueNBA_language :
    language infOftenTrueNBA.toBuchi = ⟨{w : ωSequence Bool | ∃ᶠ k in atTop, w k = true}⟩ := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωLanguage.mem_def, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨ss, ⟨-, htr⟩, hinf⟩
    rw [Filter.frequently_atTop] at hinf ⊢
    intro n
    obtain ⟨m, hm_ge, hm_acc⟩ := hinf (n + 1)
    have hm1 : (ss m).val = 1 := beq_iff_eq.1 hm_acc
    cases hm_eq : m with
    | zero => omega
    | succ k =>
      have hstep := htr k
      change ((ss (k + 1)).val == (if w k then 1 else 0)) = true at hstep
      rw [← hm_eq, hm1] at hstep
      refine ⟨k, by omega, ?_⟩
      cases hw : w k
      · rw [hw] at hstep
        simp at hstep
      · rfl
  · intro hinf
    let ss : ωSequence (Fin 2) :=
      ⟨fun k => match k with | 0 => 0 | k + 1 => if w k then 1 else 0⟩
    refine ⟨ss, ⟨rfl, fun k => ?_⟩, ?_⟩
    · change ((if w k then (1 : Fin 2) else 0).val == (if w k then 1 else 0)) = true
      cases w k <;> rfl
    · rw [Filter.frequently_atTop] at hinf ⊢
      intro n
      obtain ⟨k, hk_ge, hwk⟩ := hinf n
      refine ⟨k + 1, by omega, ?_⟩
      change ((if w k then (1 : Fin 2) else 0).val == 1) = true
      simp [hwk]

private def infOftenTrueSentence : Sentence Bool :=
  Formula.all (.ex (Formula.and (.lt (Fin.castSucc (Fin.last 0)) (Fin.last 1))
    (.letter true (Fin.last 1))))

private theorem infOftenTrueSentence_language :
    Sentence.omegaLanguage infOftenTrueSentence = language infOftenTrueNBA.toBuchi := by
  rw [infOftenTrueNBA_language]
  apply ωLanguage.mem_ext
  intro w
  rw [Sentence.mem_omegaLanguage, ωLanguage.mem_def, Set.mem_ofPred_eq, Filter.frequently_atTop]
  simp only [infOftenTrueSentence, Formula.omegaRealize_all, Formula.omegaRealize_ex,
    Formula.omegaRealize_and, Formula.omegaRealize_lt, Formula.omegaRealize_letter,
    Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · intro h a
    obtain ⟨b, hab, hwb⟩ := h a
    exact ⟨b, by omega, hwb⟩
  · intro h a
    obtain ⟨b, hba, hwb⟩ := h (a + 1)
    exact ⟨b, by omega, hwb⟩

/-- Concrete membership and non-membership witnesses for `infOftenTrueSentence`. -/
theorem witness_infOftenTrue_membership :
    ∃ φ : Sentence Bool,
      ωSequence.const true ∈ φ.omegaLanguage ∧ ωSequence.const false ∉ φ.omegaLanguage := by
  refine ⟨infOftenTrueSentence, ?_, ?_⟩
  · rw [infOftenTrueSentence_language, infOftenTrueNBA_language]
    exact Filter.Frequently.of_forall fun _ => rfl
  · rw [infOftenTrueSentence_language, infOftenTrueNBA_language]
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωSequence.const, Filter.frequently_atTop]
    push Not
    exact ⟨0, fun _ _ => Bool.noConfusion⟩

private def eventuallyAlwaysFalseNBA : FinBuchi Bool where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step s a t :=
    if s.val == 0 then
      if t.val == 0 then true else !a
    else
      if t.val == 1 then !a else false

private theorem eventuallyAlwaysFalseNBA_language :
    language eventuallyAlwaysFalseNBA.toBuchi = (language infOftenTrueNBA.toBuchi)ᶜ := by
  rw [infOftenTrueNBA_language]
  apply ωLanguage.mem_ext
  intro w
  rw [ωLanguage.mem_compl]
  change w ∈ language eventuallyAlwaysFalseNBA.toBuchi ↔ ¬ ∃ᶠ k in atTop, w k = true
  rw [Filter.frequently_atTop]
  push Not
  constructor
  · rintro ⟨ss, ⟨-, htr⟩, hinf⟩
    obtain ⟨m, -, hm⟩ := Filter.frequently_atTop.1 hinf 0
    have hm1 : (ss m).val = 1 := beq_iff_eq.1 hm
    have hstay : ∀ k ≥ m, (ss k).val = 1 := by
      intro k hk
      induction k with
      | zero =>
        have : m = 0 := by omega
        rwa [← this]
      | succ k ih =>
        by_cases hmk : m ≤ k
        · have hprev := ih hmk
          have hstep := htr k
          change (if (ss k).val == 0 then _
            else if (ss (k + 1)).val == 1 then !w k else false) = true at hstep
          rw [hprev] at hstep
          simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte] at hstep
          by_cases h1 : (ss (k + 1)).val = 1
          · exact h1
          · simp [beq_false_of_ne h1] at hstep
        · have : k + 1 = m := by omega
          rwa [this]
    refine ⟨m, fun k hk => ?_⟩
    have hstep := htr k
    change (if (ss k).val == 0 then _
      else if (ss (k + 1)).val == 1 then !w k else false) = true at hstep
    rw [hstay k hk, hstay (k + 1) (by omega)] at hstep
    simp only [show (1 == 0) = false by decide, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.not_eq_true'] at hstep
    rw [hstep]
    exact Bool.noConfusion
  · rintro ⟨N, hN⟩
    let ss : ωSequence (Fin 2) := ⟨fun k => if k ≤ N then 0 else 1⟩
    refine ⟨ss, ⟨?_, fun k => ?_⟩, ?_⟩
    · change ((if 0 ≤ N then (0 : Fin 2) else 1).val == 0) = true
      simp
    · change (if (if k ≤ N then (0 : Fin 2) else 1).val == 0 then
          if (if k + 1 ≤ N then (0 : Fin 2) else 1).val == 0 then true else !w k
        else if (if k + 1 ≤ N then (0 : Fin 2) else 1).val == 1 then !w k else false) = true
      by_cases h1 : k ≤ N
      · by_cases h2 : k + 1 ≤ N
        · simp [h1, h2]
        · have hwk : w k = false := Bool.eq_false_iff.2 (hN k (by omega))
          simp [h1, h2, hwk]
      · have h2 : ¬ k + 1 ≤ N := by omega
        have hwk : w k = false := Bool.eq_false_iff.2 (hN k (by omega))
        simp [h1, h2, hwk]
    · rw [Filter.frequently_atTop]
      intro n
      refine ⟨max n (N + 1), le_max_left _ _, ?_⟩
      change ((if max n (N + 1) ≤ N then (0 : Fin 2) else 1).val == 1) = true
      have hgt : ¬ max n (N + 1) ≤ N := by omega
      simp [hgt]

/-- Computable Büchi complementation matches `eventuallyAlwaysFalseNBA`, distinguishes
`const false` from `const true`, and yields `S1S`-definability via `omegaDefinable_iff_isRegular`.
-/
theorem witness_compl_and_definable :
    ∃ A B : FinBuchi Bool,
      language A.compl.toBuchi = language B.toBuchi ∧
      ωSequence.const false ∈ language A.compl.toBuchi ∧
      ωSequence.const true ∉ language A.compl.toBuchi ∧
      OmegaDefinable (language A.toBuchi)ᶜ := by
  refine ⟨infOftenTrueNBA, eventuallyAlwaysFalseNBA, ?_, ?_, ?_, ?_⟩
  · rw [FinBuchi.compl_language_eq, eventuallyAlwaysFalseNBA_language]
  · rw [FinBuchi.compl_language_eq, ωLanguage.mem_compl, infOftenTrueNBA_language]
    simp only [ωLanguage.mem_def, Set.mem_ofPred_eq, ωSequence.const, Filter.frequently_atTop]
    push Not
    exact ⟨0, fun _ _ => Bool.noConfusion⟩
  · rw [FinBuchi.compl_language_eq, ωLanguage.mem_compl, not_not, infOftenTrueNBA_language]
    exact Filter.Frequently.of_forall fun _ => rfl
  · rw [omegaDefinable_iff_isRegular]
    have hreg : (language infOftenTrueNBA.toBuchi).IsRegular :=
      ⟨Fin 2, inferInstance, infOftenTrueNBA.toBuchi, rfl⟩
    exact hreg.compl_kv

/-! ### 2. Kernel-evaluated lasso emptiness witnesses and counterexamples -/

private def noAcceptLoopNBA : FinBuchi Bool where
  numStates := 2
  start s := s.val == 0
  accept s := s.val == 1
  step s a t := s.val == 0 && a && t.val == 1

/-- Kernel-evaluated nonemptiness (`decide`) on a nonempty NBA (paired with a bounded lasso via
`NA.Buchi.nonempty_iff_bounded_lasso`), an empty reachable-accepting-state NBA, and the empty
8-state 2-flag intersection `infOftenTrueNBA.inter eventuallyAlwaysFalseNBA`. -/
theorem witness_kernel_emptiness :
    (∃ A : FinBuchi Bool, A.isNonempty = true ∧
      (language A.toBuchi).toSet.Nonempty ∧
      ∃ (u v : List Bool) (hv : v ≠ []),
        u.length < A.numStates ∧ v.length ≤ A.numStates ∧
        u ++ω ωSequence.cycle v hv ∈ language A.toBuchi) ∧
    (∃ A : FinBuchi Bool, A.isNonempty = false ∧ language A.toBuchi = ⊥) ∧
    (∃ A B : FinBuchi Bool,
      A.isNonempty = true ∧ B.isNonempty = true ∧
      (A.inter B).isNonempty = false ∧ language (A.inter B).toBuchi = ⊥) := by
  have h1 : infOftenTrueNBA.isNonempty = true := by decide
  have h1_ne : (language infOftenTrueNBA.toBuchi).toSet.Nonempty :=
    (FinBuchi.isNonempty_eq_true_iff infOftenTrueNBA).1 h1
  have h1_lasso := (NA.Buchi.nonempty_iff_bounded_lasso infOftenTrueNBA.toBuchi).1 h1_ne
  have h2 : noAcceptLoopNBA.isNonempty = false := by decide
  have h2_bot : language noAcceptLoopNBA.toBuchi = ⊥ := by
    have hne : ¬ (language noAcceptLoopNBA.toBuchi).toSet.Nonempty := by
      rw [← FinBuchi.isNonempty_eq_true_iff, h2]
      exact Bool.noConfusion
    exact ωLanguage.mem_ext fun w => by
      simp only [ωLanguage.notMem_bot, iff_false]
      exact fun hw => hne ⟨w, hw⟩
  have h3a : eventuallyAlwaysFalseNBA.isNonempty = true := by decide
  have h3 : (infOftenTrueNBA.inter eventuallyAlwaysFalseNBA).isNonempty = false := by decide
  have h3_bot : language (infOftenTrueNBA.inter eventuallyAlwaysFalseNBA).toBuchi = ⊥ := by
    have hne : ¬ (language (infOftenTrueNBA.inter eventuallyAlwaysFalseNBA).toBuchi).toSet.Nonempty
        := by
      rw [← FinBuchi.isNonempty_eq_true_iff, h3]
      exact Bool.noConfusion
    exact ωLanguage.mem_ext fun w => by
      simp only [ωLanguage.notMem_bot, iff_false]
      exact fun hw => hne ⟨w, hw⟩
  exact ⟨⟨infOftenTrueNBA, h1, h1_ne, by simpa using h1_lasso⟩,
    ⟨noAcceptLoopNBA, h2, h2_bot⟩,
    ⟨infOftenTrueNBA, eventuallyAlwaysFalseNBA, h1, h3a, h3, h3_bot⟩⟩

/-! ### 3. Kernel-evaluated `S1S` tests and completeness validity check -/

/-- Kernel-evaluated (`decide`) `S1S` satisfiability and validity checks exercising
`FinBuchi.compl`, `FinBuchi.inter`, `FinBuchi.projVar`, and `FinBuchi.unext`, together with
soundness (`s1sSatTest_eq_true_iff`) for the nonempty language witness. -/
theorem witness_s1s_decision :
    s1sSatTest (Formula.falsum : Sentence Bool) = false ∧
    s1sSatTest (Formula.ex (.letter true (Fin.last 0)) : Sentence Bool) = true ∧
    (Sentence.omegaLanguage
      (Formula.ex (.letter true (Fin.last 0)) : Sentence Bool)).toSet.Nonempty ∧
    s1sSatTest (Formula.imp .falsum .falsum : Sentence Bool) = true ∧
    s1sValidTest (Formula.falsum : Sentence Bool) = false := by
  refine ⟨by decide, by decide, ?_, by decide, by decide⟩
  exact (s1sSatTest_eq_true_iff
    (Formula.ex (.letter true (Fin.last 0)) : Sentence Bool)).1 (by decide)

/-! #### Completeness cross-check for `S1S` validity -/

/-- Completeness check of `s1sValidTest` against the semantic tautology `⊥ → ⊥`.
Nested `FinBuchi.compl` calls in `s1sValidTest (.imp .falsum .falsum)` generate profile-class
products exponential in `N ^ 2`, exceeding Lean kernel `decide` recursion depth, so this validity
check is established via `s1sValidTest_eq_true_iff` rather than `decide`. -/
private theorem witness_s1s_valid_top :
    s1sValidTest (Formula.imp .falsum .falsum : Sentence Bool) = true := by
  exact (s1sValidTest_eq_true_iff (Formula.imp .falsum .falsum : Sentence Bool)).2 (by
    apply ωLanguage.mem_ext
    intro w
    simp [Sentence.mem_omegaLanguage])

end CslibFrontierTests.Logics.SecondOrder.WordMSO.BuchiOmega
end

/-! ## Logics/SecondOrder/WordMSO/NonElementaryLowerBound.lean -/

section
namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.NonElementaryLowerBound

open Cslib Cslib.Automata Cslib.Language Cslib.Logic.WordMSO

/-! ### Tower sizes and `CounterSym` -/

example : Nat.twoTower 1 = 2 := by decide
example : Nat.twoTower 2 = 4 := by decide
example : Nat.twoTower 3 = 16 := by decide

example : Fintype.card CounterSym = 5 := by decide
example : bitSym false = .bit0 := rfl
example : bitSym true = .bit1 := rfl
example : bitSym true ≠ .mark := bitSym_ne_mark true
example : bitSym false ≠ .bar := bitSym_ne_bar false
example : bitSym true ≠ .hash := bitSym_ne_hash true
example {b₁ b₂ : Bool} (h : bitSym b₁ = bitSym b₂) : b₁ = b₂ := bitSym_inj h

/-! ### Concrete counter words for `k = 0, 1, 2` -/

example : encWord 0 ⟨0, by decide⟩ = [.bit0] := by decide
example : encWord 0 ⟨1, by decide⟩ = [.bit1] := by decide
example : counterLeft 0 ⟨1, by decide⟩ = [.hash, .bit1, .hash] := by decide
example : counterRight 0 ⟨1, by decide⟩ = [.bit1, .hash] := by decide

example : encWord 1 ⟨2, by decide⟩ =
    [.bar, .mark, .bit0, .bit0, .bar, .mark, .bit1, .bit1] := by
  decide
example : (counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨3, by decide⟩).length = 19 := by
  decide

example : (encWord 2 ⟨5, by decide⟩).length = 48 := by decide
example : (counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨5, by decide⟩).length = 99 := by
  decide

/-! ### Concrete fooling-set bounds on small parity automata -/

private def parityStep (s b : Bool) : Bool := xor s b

private def parityDFA : DA.FinAcc Bool Bool where
  tr := parityStep
  start := false
  accept := {s | s = false}

private def parityMathlibDFA : DFA Bool Bool where
  step := parityStep
  start := false
  accept := {s | s = false}

private def parityEpsNA : εNA.FinAcc Bool Bool where
  Tr s o s' := o.elim False (fun b => s' = parityStep s b)
  start := {false}
  accept := {s | s = false}

private theorem mem_parityDFA (w : List Bool) :
    w ∈ Acceptor.language parityDFA ↔ Even (w.count true) := by
  change parityDFA.mtr false w = false ↔ Even (w.count true)
  induction w using List.reverseRecOn with
  | nil => exact iff_of_true rfl ⟨0, rfl⟩
  | append_singleton w a ih =>
    cases a
    · rw [FLTS.mtr_concat_eq, List.count_append,
        show ([false] : List Bool).count true = 0 from rfl, add_zero]
      change parityStep (parityDFA.mtr false w) false = false ↔ Even (w.count true)
      simpa [parityStep] using ih
    · rw [FLTS.mtr_concat_eq, List.count_append,
        show ([true] : List Bool).count true = 1 from rfl, Nat.even_add_one, ← ih]
      change xor (parityDFA.mtr false w) true = false ↔ parityDFA.mtr false w ≠ false
      cases parityDFA.mtr false w <;> decide

private theorem parityEpsNA_mtr :
    ∀ {s t : Bool} {μs : List (Option Bool)},
      parityEpsNA.MTr s μs t → t = parityDFA.mtr s μs.reduceOption
  | _, _, _, .refl => rfl
  | _, _, _, .stepL (μ := none) htr _ => False.elim htr
  | _, _, _, .stepL (μ := some c) htr hrest => by
    subst htr
    simpa [List.reduceOption, parityDFA, FLTS.mtr] using parityEpsNA_mtr hrest

private theorem parityEpsNA_mtr_of (s : Bool) (w : List Bool) :
    parityEpsNA.MTr s (w.map some) (parityDFA.mtr s w) := by
  induction w generalizing s with
  | nil => exact LTS.MTr.refl
  | cons a w ih =>
    exact LTS.MTr.stepL (s2 := parityStep s a) rfl (ih (parityStep s a))

private theorem reduceOption_map_some (w : List Bool) : (w.map some).reduceOption = w := by
  induction w with
  | nil => rfl
  | cons a w ih => exact congrArg (a :: ·) ih

private theorem mem_parityEpsNA (w : List Bool) :
    w ∈ Acceptor.language parityEpsNA ↔ w ∈ Acceptor.language parityDFA := by
  rw [εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨s, hs, t, ht, μs, rfl, htr⟩
    obtain rfl : s = false := hs
    rw [parityEpsNA_mtr htr] at ht
    exact ht
  · intro hw
    exact ⟨false, rfl, parityDFA.mtr false w, hw, w.map some,
      reduceOption_map_some w, parityEpsNA_mtr_of false w⟩

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  DA.FinAcc.card_le_of_foolingSet parityDFA
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by fin_cases i <;> rw [mem_parityDFA] <;> simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by rw [mem_parityDFA] at hm; simp at hm
      · exact .inl fun hm => by rw [mem_parityDFA] at hm; simp at hm
      · exact absurd rfl hij)

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  NA.FinAcc.card_le_of_foolingSet parityDFA.toNAFinAcc
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by
      rw [DA.FinAcc.toNAFinAcc_language_eq, mem_parityDFA]
      fin_cases i <;> simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by
          rw [DA.FinAcc.toNAFinAcc_language_eq, mem_parityDFA] at hm
          simp at hm
      · exact .inl fun hm => by
          rw [DA.FinAcc.toNAFinAcc_language_eq, mem_parityDFA] at hm
          simp at hm
      · exact absurd rfl hij)

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  εNA.FinAcc.card_le_of_foolingSet parityEpsNA
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by
      rw [mem_parityEpsNA, mem_parityDFA]
      fin_cases i <;> simp)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by
          rw [mem_parityEpsNA, mem_parityDFA] at hm
          simp at hm
      · exact .inl fun hm => by
          rw [mem_parityEpsNA, mem_parityDFA] at hm
          simp at hm
      · exact absurd rfl hij)

example : Fintype.card (Fin 2) ≤ Fintype.card Bool :=
  dfa_card_le_of_foolingSet parityMathlibDFA
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i : Fin 2 => if i = 0 then [] else [true])
    (fun i => by
      have h : (if i = 0 then [] else [true]) ++ (if i = 0 then [] else [true]) ∈
          Acceptor.language parityDFA := by
        fin_cases i <;> rw [mem_parityDFA] <;> simp
      exact h)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact .inl fun hm => by
          have hm' : ([] ++ [true]) ∈ Acceptor.language parityDFA := hm
          rw [mem_parityDFA] at hm'
          simp at hm'
      · exact .inl fun hm => by
          have hm' : ([true] ++ []) ∈ Acceptor.language parityDFA := hm
          rw [mem_parityDFA] at hm'
          simp at hm'
      · exact absurd rfl hij)

/-! ### Star-free and `FO[<]` counter families for `k = 0, 1, 2` -/

example : sfMismatch 0 =
    StarFreeExpression.plus
      (StarFreeExpression.comp (.char .bit0) (StarFreeExpression.comp sfTop (.char .bit1)))
      (StarFreeExpression.comp (.char .bit1) (StarFreeExpression.comp sfTop (.char .bit0))) :=
  rfl
example : (sfMismatch 0).size ≤ 250 := sfMismatch_size_le 0
example : (sfMismatch 1).size ≤ 1000 := sfMismatch_size_le 1
example : sfCounterExpr 0 =
    .comp (.char .hash) (.comp (.compl (sfMismatch 0)) (.char .hash)) := rfl
example :
    let p₀ : Fin 3 := (Fin.last 0).castSucc.castSucc
    let p₁ : Fin 3 := (Fin.last 1).castSucc
    let p₂ : Fin 3 := Fin.last 2
    foCounterSentence 0 = .ex (.ex (.ex
      (Formula.and (Formula.first p₀) (Formula.and (Formula.last p₂) (Formula.and (.lt p₀ p₁)
        (Formula.and (.lt p₁ p₂) (Formula.and (.letter .hash p₀)
          (Formula.and (.letter .hash p₁) (Formula.and (.letter .hash p₂)
            (Formula.and (Formula.all (.imp (.letter .hash (Fin.last 3))
              (Formula.or (Formula.eq (Fin.last 3) p₀.castSucc)
                (Formula.or (Formula.eq (Fin.last 3) p₁.castSucc)
                  (Formula.eq (Fin.last 3) p₂.castSucc)))))
              (eqFO 0 p₀ p₁ p₁ p₂))))))))))) := rfl
example : (sfCounterExpr 0).size ≤ 255 := sfCounterExpr_size_le 0
example : (sfCounterExpr 1).size ≤ 1020 := sfCounterExpr_size_le 1
example : (sfCounterExpr 2).size ≤ 2295 := sfCounterExpr_size_le 2

example : (foCounterSentence 0).size ≤ 550 := foCounterSentence_size_le 0
example : (foCounterSentence 1).size ≤ 1600 := foCounterSentence_size_le 1
example : (foCounterSentence 2).size ≤ 3350 := foCounterSentence_size_le 2

example : (foCounterSentence 0).IsFO := isFO_foCounterSentence 0
example : (foCounterSentence 1).IsFO := isFO_foCounterSentence 1
example : (foCounterSentence 2).IsFO := isFO_foCounterSentence 2

example : counterLeft 0 ⟨1, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∈
    (sfCounterExpr 0).matches' :=
  (mem_sfCounterExpr_iff 0 ⟨1, by decide⟩ ⟨1, by decide⟩).2 rfl
example : counterLeft 0 ⟨0, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∉
    (sfCounterExpr 0).matches' := fun h => by
  have heq := (mem_sfCounterExpr_iff 0 ⟨0, by decide⟩ ⟨1, by decide⟩).1 h
  revert heq; decide

example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨2, by decide⟩ ∈
    (sfCounterExpr 1).matches' :=
  (mem_sfCounterExpr_iff 1 ⟨2, by decide⟩ ⟨2, by decide⟩).2 rfl
example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨3, by decide⟩ ∉
    (sfCounterExpr 1).matches' := fun h => by
  have heq := (mem_sfCounterExpr_iff 1 ⟨2, by decide⟩ ⟨3, by decide⟩).1 h
  revert heq; decide

example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨5, by decide⟩ ∈
    (sfCounterExpr 2).matches' :=
  (mem_sfCounterExpr_iff 2 ⟨5, by decide⟩ ⟨5, by decide⟩).2 rfl
example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨11, by decide⟩ ∉
    (sfCounterExpr 2).matches' := fun h => by
  have heq := (mem_sfCounterExpr_iff 2 ⟨5, by decide⟩ ⟨11, by decide⟩).1 h
  revert heq; decide

example : counterLeft 0 ⟨1, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∈
    (foCounterSentence 0).language :=
  (mem_foCounterSentence_iff 0 ⟨1, by decide⟩ ⟨1, by decide⟩).2 rfl
example : counterLeft 0 ⟨0, by decide⟩ ++ counterRight 0 ⟨1, by decide⟩ ∉
    (foCounterSentence 0).language := fun h => by
  have heq := (mem_foCounterSentence_iff 0 ⟨0, by decide⟩ ⟨1, by decide⟩).1 h
  revert heq; decide

example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨2, by decide⟩ ∈
    (foCounterSentence 1).language :=
  (mem_foCounterSentence_iff 1 ⟨2, by decide⟩ ⟨2, by decide⟩).2 rfl
example : counterLeft 1 ⟨2, by decide⟩ ++ counterRight 1 ⟨3, by decide⟩ ∉
    (foCounterSentence 1).language := fun h => by
  have heq := (mem_foCounterSentence_iff 1 ⟨2, by decide⟩ ⟨3, by decide⟩).1 h
  revert heq; decide

example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨5, by decide⟩ ∈
    WordFO.language (foCounterSentence 2).toWordFO := by
  rw [wordFO_foCounter_language]
  exact (mem_foCounterSentence_iff 2 ⟨5, by decide⟩ ⟨5, by decide⟩).2 rfl
example : counterLeft 2 ⟨5, by decide⟩ ++ counterRight 2 ⟨11, by decide⟩ ∉
    WordFO.language (foCounterSentence 2).toWordFO := fun h => by
  rw [wordFO_foCounter_language] at h
  have heq := (mem_foCounterSentence_iff 2 ⟨5, by decide⟩ ⟨11, by decide⟩).1 h
  revert heq; decide

example : FODefinable (foCounterSentence 2).language := foDefinable_foCounter 2

example {Q : Type*} [Fintype Q] (dfa : DA.FinAcc Q CounterSym)
    (hdfa : Acceptor.language dfa = (sfCounterExpr 2).matches') : 16 ≤ Fintype.card Q := by
  rw [show (16 : ℕ) = Nat.twoTower 3 by decide]
  exact sfCounterExpr_dfa_card_ge dfa hdfa

example {Q : Type*} [Fintype Q] (dfa : DA.FinAcc Q CounterSym)
    (hdfa : Acceptor.language dfa = (foCounterSentence 2).language) : 16 ≤ Fintype.card Q := by
  rw [show (16 : ℕ) = Nat.twoTower 3 by decide]
  exact foCounterSentence_dfa_card_ge dfa hdfa

/-! ### Elementary-function counterexamples -/

private theorem isElementaryBounded_pow2 : IsElementaryBounded (fun n => 2 ^ n) :=
  ⟨1, 1, 1, fun n => by
    simpa only [Function.iterate_one, one_mul, pow_one] using
      Nat.pow_le_pow_right Nat.two_pos (Nat.le_succ n)⟩

/-- Concrete elementary bound `2 ^ n` is beaten by the `FO[<]` counter family. -/
theorem foCounter_beats_pow2 : ∃ k : ℕ, (foCounterSentence k).IsFO ∧
    (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : DA.FinAcc Q₀ CounterSym),
      Acceptor.language d = (foCounterSentence k).language) ∧
    ∀ (Q : Type*) [Fintype Q] (na : NA.FinAcc Q CounterSym),
      Acceptor.language na = (foCounterSentence k).language →
        2 ^ (foCounterSentence k).size < Fintype.card Q :=
  not_isElementaryBounded_foCounter isElementaryBounded_pow2

/-- Concrete elementary bound `2 ^ n` is beaten by the star-free counter family. -/
theorem sfCounter_beats_pow2 : ∃ k : ℕ,
    (∃ (Q₀ : Type) (_ : Fintype Q₀) (d : DA.FinAcc Q₀ CounterSym),
      Acceptor.language d = (sfCounterExpr k).matches') ∧
    ∀ (Q : Type*) [Fintype Q] (na : NA.FinAcc Q CounterSym),
      Acceptor.language na = (sfCounterExpr k).matches' →
        2 ^ (sfCounterExpr k).size < Fintype.card Q :=
  not_isElementaryBounded_sfCounter isElementaryBounded_pow2

end CslibFrontierTests.Logics.SecondOrder.WordMSO.NonElementaryLowerBound
end

/-! ## Logics/SecondOrder/WordMSO/Schutzenberger.lean -/

section
namespace CslibFrontierTests.Logics.SecondOrder.WordMSO.Schutzenberger

open Cslib Cslib.Language Cslib.Logic.WordMSO Cslib.BranchingPrograms Cslib.Automata

/-! ### Aperiodic index -/

example : IsAperiodicOfIndex 2 ({[true]} : Language Bool) := isAperiodicOfIndex_singleton true

example : IsAperiodicOfIndex 5 ({[true]} : Language Bool) :=
  (isAperiodicOfIndex_singleton true).mono (by norm_num)

example : IsAperiodicOfIndex 5 ({[true]} * {[false]} : Language Bool) :=
  (isAperiodicOfIndex_singleton true).mul (isAperiodicOfIndex_singleton false)

/-! ### Positive witness: the all-`true` language, recognized by `BoolAnd` -/

/-- The letter map into the aperiodic monoid `BoolAnd`. -/
def andHom : FreeMonoid Bool →* BoolAnd := FreeMonoid.lift fun b => ⟨b⟩

/-- Words all of whose letters are `true`, as the `BoolAnd`-preimage of `⟨true⟩`. -/
def allTrue : Language Bool := (andHom ∘ FreeMonoid.ofList) ⁻¹' {⟨true⟩}

example : [true, true, true] ∈ allTrue := rfl
example : [] ∈ allTrue := rfl
example : [true, false, true] ∉ allTrue := by
  change ¬ andHom (FreeMonoid.ofList [true, false, true]) = ⟨true⟩
  rw [andHom, FreeMonoid.lift_ofList, BoolAnd.ext_iff, BoolAnd.list_prod_val_eq_true]
  decide

example : IsStarFree allTrue :=
  isStarFree_preimage_of_isAperiodicMonoid BoolAnd.isAperiodic _ _

example : IsStarFree allTrue :=
  isStarFree_iff_exists_isAperiodicMonoid.2
    ⟨BoolAnd, inferInstance, inferInstance, BoolAnd.isAperiodic, andHom, {⟨true⟩}, rfl⟩

example : FODefinable allTrue :=
  foDefinable_iff_exists_isAperiodicMonoid.2
    ⟨BoolAnd, inferInstance, inferInstance, BoolAnd.isAperiodic, andHom, {⟨true⟩}, rfl⟩

example : allTrue.IsRegular ∧ IsAperiodicMonoid allTrue.SyntacticMonoid :=
  foDefinable_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.1
    (foDefinable_iff_exists_isAperiodicMonoid.2
      ⟨BoolAnd, inferInstance, inferInstance, BoolAnd.isAperiodic, andHom, {⟨true⟩}, rfl⟩)

/-! ### Negative witness: even length -/

/-- Words of even length. -/
def evenLen : Language Bool := {w | Even w.length}

example : [true, false] ∈ evenLen := ⟨1, rfl⟩
example : [true] ∉ evenLen := by
  change ¬ Even 1
  decide

example : ¬ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), IsAperiodicMonoid M ∧
    ∃ (f : FreeMonoid Bool →* M) (S : Set M), (f ∘ FreeMonoid.ofList) ⁻¹' S = evenLen :=
  fun h => not_isStarFree_even (isStarFree_iff_exists_isAperiodicMonoid.2 h)

/-! ### DFAs and the decision procedure -/

/-- A two-state DFA for "all letters are `true`": state `false` is a dead state. -/
def allTrueDFA : DA.FinAcc Bool Bool where
  tr s b := s && b
  start := true
  accept := {s | s = true}

/-- A two-state DFA for even length. -/
def parityDFA : DA.FinAcc Bool Bool where
  tr s _ := !s
  start := true
  accept := {s | s = true}

instance : DecidablePred (· ∈ allTrueDFA.accept) := fun s =>
  inferInstanceAs (Decidable (s = true))

instance : DecidablePred (· ∈ parityDFA.accept) := fun s =>
  inferInstanceAs (Decidable (s = true))

example : [true, true] ∈ Acceptor.language allTrueDFA := rfl
example : [true, false] ∉ Acceptor.language allTrueDFA := by
  change ¬ allTrueDFA.mtr true [true, false] = true
  decide
example : [true, false] ∈ Acceptor.language parityDFA := rfl
example : [true] ∉ Acceptor.language parityDFA := by
  change ¬ parityDFA.mtr true [true] = true
  decide

example : starFreeTest allTrueDFA = true := by decide

example : starFreeTest parityDFA = false := by decide

example : IsStarFree (Acceptor.language allTrueDFA) :=
  (starFreeTest_eq_true_iff allTrueDFA).1 (by decide)

example : ¬ IsStarFree (Acceptor.language parityDFA) := fun h => by
  have := (starFreeTest_eq_true_iff parityDFA).2 h
  revert this
  decide

/-- The parity DFA recognizes exactly the even-length words. -/
theorem language_parityDFA : Acceptor.language parityDFA = evenLen := by
  refine Set.ext fun w => ?_
  change parityDFA.mtr true w = true ↔ Even w.length
  induction w using List.reverseRecOn with
  | nil => exact iff_of_true rfl ⟨0, rfl⟩
  | append_singleton w a ih =>
    rw [FLTS.mtr_concat_eq, List.length_append, List.length_singleton, Nat.even_add_one, ← ih]
    change (!parityDFA.mtr true w) = true ↔ ¬ parityDFA.mtr true w = true
    cases parityDFA.mtr true w <;> decide

/-- Completeness of `starFreeTest` agrees with the independent proof that even length is not
star-free. -/
example : starFreeTest parityDFA = false := by
  rw [Bool.eq_false_iff, ne_eq, starFreeTest_eq_true_iff, language_parityDFA]
  exact not_isStarFree_even

theorem isRegular_evenLen : evenLen.IsRegular := by
  rw [← language_parityDFA]
  exact IsRegular.iff_dfa.2 ⟨Bool, inferInstance, parityDFA, rfl⟩

example : ¬ IsAperiodicMonoid evenLen.SyntacticMonoid := fun h =>
  not_isStarFree_even (isStarFree_iff_isRegular_and_isAperiodicMonoid_syntacticMonoid.2
    ⟨isRegular_evenLen, h⟩)

example : ¬ ∃ n, IsAperiodicOfIndex n evenLen := fun ⟨n, h⟩ =>
  not_isStarFree_even (isStarFree_iff_isRegular_and_exists_isAperiodicOfIndex.2
    ⟨isRegular_evenLen, n, h⟩)

example : ¬ FODefinable evenLen := fun h =>
  not_isStarFree_even (foDefinable_iff_isStarFree.1 h)

example : Decidable (IsStarFree (Acceptor.language parityDFA)) := inferInstance

end CslibFrontierTests.Logics.SecondOrder.WordMSO.Schutzenberger
end
