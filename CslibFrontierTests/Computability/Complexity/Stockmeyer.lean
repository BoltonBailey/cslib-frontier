/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Complexity.Stockmeyer
import CslibFrontier.Foundations.ModelTheory.Basic
import CslibFrontier.Tactic.FirstOrder.Simp
import Mathlib.Tactic.FinCases

/-!
# Tests for Stockmeyer's theorem (`SO = PH`)

Non-vacuity witnesses for:
1. Concrete `Σ_2^1` and `Π_2^1` sentences over the empty relational vocabulary, evaluated explicitly
   on `Fin 0`, `Fin 1`, and `Fin 2` (confirming both true and false instances, including the empty
   carrier `Fin 0`).
2. Second-order prenex normalization (`SO.Sentence.exists_prefixSentence`) on a formula with an
   element quantifier outside a relation quantifier, checked on both empty (`Fin 0`) and nonempty
   (`Fin 1`) domains.
3. Instantiation of both the unordered
   (`SO.sigmaOneDefinable_iff_isoClosed_and_queryLanguage_mem_SigmaP`,
   `SO.piOneDefinable_iff_isoClosed_and_queryLanguage_mem_PiP`,
   `SO.definable_iff_isoClosed_and_queryLanguage_mem_PH`) and ordered
   (`SO.Ordered.sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP`,
   `SO.Ordered.piOneDefinable_iff_encodedLanguage_mem_PiP`,
   `SO.Ordered.soDefinable_iff_encodedLanguage_mem_PH`) Stockmeyer characterizations.
-/

public section

namespace CslibFrontierTests.Computability.Complexity.Stockmeyer

open FirstOrder FirstOrder.Language CategoryTheory
open Cslib.Logic Cslib.Complexity Turing.MultiTapeTM

/-- The finite relational vocabulary of the empty language (`0` relation symbols). -/
def emptyVocab : Vocabulary FirstOrder.Language.empty where
  count := 0
  symbol := Equiv.equivOfIsEmpty _ _

/-- A concrete `Σ_2^1` sentence over `Language.empty`:
`∃ A, ∀ B, (∃ x, A x) ∧ (∃ y, ¬ A y) ∧ ((∀ x, B x ↔ A x) → ∃ z, B z)`.
It holds on a structure `M` if and only if `M` has at least two elements. -/
def sigma2CardGeTwo : SO.PrefixSentence FirstOrder.Language.empty true 2 :=
  .cons inferInstance (fun _ : Unit => 1) <|
    .cons inferInstance (fun _ : Unit => 1) <|
      .nil <|
        let symA : ((FirstOrder.Language.empty.sum (ESO.varLanguage (fun _ : Unit => 1))).sum
            (ESO.varLanguage (fun _ : Unit => 1))).Relations 1 := Sum.inl (Sum.inr ⟨(), rfl⟩)
        let symB : ((FirstOrder.Language.empty.sum (ESO.varLanguage (fun _ : Unit => 1))).sum
            (ESO.varLanguage (fun _ : Unit => 1))).Relations 1 := Sum.inr ⟨(), rfl⟩
        (∃' Relations.boundedFormula₁ symA &0) ⊓
          (∃' ∼(Relations.boundedFormula₁ symA &0)) ⊓
          ((∀' (Relations.boundedFormula₁ symB &0 ⇔ Relations.boundedFormula₁ symA &0)) ⟹
            ∃' Relations.boundedFormula₁ symB &0)

/-- The concrete `Σ_2^1` sentence characterizes domains with at least two distinct elements. -/
theorem realize_sigma2CardGeTwo (M : Type) :
    letI : FirstOrder.Language.empty.Structure M := default
    sigma2CardGeTwo.Realize M ↔ ∃ x y : M, x ≠ y := by
  let _ : FirstOrder.Language.empty.Structure M := default
  simp only [sigma2CardGeTwo, SO.PrefixSentence.Realize]
  constructor
  · rintro ⟨A, hA⟩
    let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) A
    let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) A
    have h := hA A
    simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_not] at h
    rcases h with ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, _⟩
    refine ⟨x, y, fun hxy => hy (hxy ▸ hx)⟩
  · rintro ⟨x, y, hxy⟩
    refine ⟨fun _ => {t | t 0 = x}, fun B => ?_⟩
    let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) (fun _ => {t | t 0 = x})
    let _ := ESO.varLanguage.structure (arity := fun _ : Unit => 1) B
    simp only [FirstOrder.Language.Sentence.Realize, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_inf,
      FirstOrder.Language.BoundedFormula.realize_imp,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_iff,
      FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_not]
    refine ⟨⟨⟨x, rfl⟩, ⟨y, fun h => hxy h.symm⟩⟩, fun hBA => ⟨x, (hBA x).2 rfl⟩⟩

/-- Concrete `Fin 0`, `Fin 1`, and `Fin 2` evaluations for `Σ_2^1` and its dual `Π_2^1`. -/
example :
    (letI : FirstOrder.Language.empty.Structure (Fin 0) := default;
      ¬ sigma2CardGeTwo.Realize (Fin 0)) ∧
    (letI : FirstOrder.Language.empty.Structure (Fin 1) := default;
      ¬ sigma2CardGeTwo.Realize (Fin 1)) ∧
    (letI : FirstOrder.Language.empty.Structure (Fin 2) := default;
      sigma2CardGeTwo.Realize (Fin 2)) ∧
    (letI : FirstOrder.Language.empty.Structure (Fin 0) := default;
      sigma2CardGeTwo.neg.Realize (Fin 0)) ∧
    (letI : FirstOrder.Language.empty.Structure (Fin 2) := default;
      ¬ sigma2CardGeTwo.neg.Realize (Fin 2)) := by
  let _ : FirstOrder.Language.empty.Structure (Fin 0) := default
  let _ : FirstOrder.Language.empty.Structure (Fin 1) := default
  let _ : FirstOrder.Language.empty.Structure (Fin 2) := default
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [realize_sigma2CardGeTwo]; rintro ⟨x, _⟩; exact x.elim0
  · rw [realize_sigma2CardGeTwo]; rintro ⟨x, y, hxy⟩; exact hxy (Subsingleton.elim x y)
  · rw [realize_sigma2CardGeTwo]; exact ⟨0, 1, by decide⟩
  · rw [sigma2CardGeTwo.realize_neg, realize_sigma2CardGeTwo]; rintro ⟨x, _⟩; exact x.elim0
  · rw [sigma2CardGeTwo.realize_neg, realize_sigma2CardGeTwo]
    exact not_not.2 ⟨0, 1, by decide⟩

/-- Non-vacuous Stockmeyer instantiation on unordered finite structures:
`{M | ∃ x y : M, x ≠ y}` is in `Σ_2^1`, so its query language lies in `Σ_2^P` and `PH`, and its
complement lies in `Π_2^1` and `Π_2^P`. -/
example :
    let K : Set (Bundled.{0} FirstOrder.Language.empty.Structure) :=
      {M | ∃ x y : M, x ≠ y}
    SO.SigmaOneDefinable 2 K ∧
      emptyVocab.queryLanguage K ∈ SigmaP 2 encStructure ∧
      SO.PiOneDefinable 2 Kᶜ ∧
      emptyVocab.queryLanguage Kᶜ ∈ PiP 2 encStructure ∧
      emptyVocab.queryLanguage K ∈ PH encStructure := by
  intro K
  have hSig : SO.SigmaOneDefinable 2 K := by
    refine ⟨sigma2CardGeTwo, fun M _ => ?_⟩
    have hEq : M.str = (default : FirstOrder.Language.empty.Structure M) :=
      FirstOrder.Language.Structure.ext_of_isRelational fun r _ => isEmptyElim r
    have hReal := realize_sigma2CardGeTwo M
    rw [← hEq] at hReal
    exact hReal.symm
  have hPi : SO.PiOneDefinable 2 Kᶜ :=
    SO.compl_piOneDefinable_iff_sigmaOneDefinable.2 hSig
  refine ⟨hSig, ?_, hPi, ?_, ?_⟩
  · exact ((SO.sigmaOneDefinable_iff_isoClosed_and_queryLanguage_mem_SigmaP
      emptyVocab (by omega) K).1 hSig).2
  · exact ((SO.piOneDefinable_iff_isoClosed_and_queryLanguage_mem_PiP
      emptyVocab (by omega) Kᶜ).1 hPi).2
  · exact ((SO.definable_iff_isoClosed_and_queryLanguage_mem_PH
      emptyVocab K).1 hSig.toDefinable).2

/-- Prenex normalization test on a non-prenex `SO.Sentence` with an element quantifier outside a
relation quantifier (`∃ x, ∀ R, R x → R x`), verified on both empty (`Fin 0`) and nonempty (`Fin 1`)
structures. -/
example :
    let φ : SO.Sentence FirstOrder.Language.empty :=
      SO.BoundedFormula.ex <|
        SO.BoundedFormula.allRel (ι := Unit) inferInstance (fun _ => 1) <|
          .ofFirstOrder (Relations.boundedFormula₁ (Sum.inr ⟨(), rfl⟩) &0 ⟹
            Relations.boundedFormula₁ (Sum.inr ⟨(), rfl⟩) &0)
    ∃ (k : ℕ) (Φ : SO.PrefixSentence FirstOrder.Language.empty true k),
      (∀ (M : Type) [FirstOrder.Language.empty.Structure M], φ.Realize M ↔ Φ.Realize M) ∧
      (letI : FirstOrder.Language.empty.Structure (Fin 0) := default; ¬ Φ.Realize (Fin 0)) ∧
      (letI : FirstOrder.Language.empty.Structure (Fin 1) := default; Φ.Realize (Fin 1)) := by
  intro φ
  obtain ⟨k, Φ, hΦ⟩ := SO.Sentence.exists_prefixSentence.{0, 0, 0} φ
  let _ : FirstOrder.Language.empty.Structure (Fin 0) := default
  let _ : FirstOrder.Language.empty.Structure (Fin 1) := default
  refine ⟨k, Φ, hΦ, ?_, ?_⟩
  · rw [← hΦ (Fin 0)]
    simp only [φ, SO.Sentence.Realize, SO.BoundedFormula.realize_ex]
    rintro ⟨x, _⟩
    exact x.elim0
  · rw [← hΦ (Fin 1)]
    simp only [φ, SO.Sentence.Realize, SO.BoundedFormula.realize_ex, SO.BoundedFormula.Realize]
    exact ⟨0, fun _ => by simp⟩

/-- Ordered Stockmeyer instantiation on a nontrivial ordered query (`{M | 3 ≤ M.size}`, which holds
on `Fin 3` and fails on `Fin 2`): it is in `Σ_1^1`, `Π_1^1`, and `SO`, matching `SigmaP 1`,
`PiP 1`, and `PH`. -/
example :
    let K : FO.Ordered.Query FirstOrder.Language.empty := {M | 3 ≤ M.size}
    (⟨2, le_rfl, default⟩ : FO.Ordered.Structure FirstOrder.Language.empty) ∉ K ∧
      (⟨3, by decide, default⟩ : FO.Ordered.Structure FirstOrder.Language.empty) ∈ K ∧
      K.encodedLanguage emptyVocab ∈ SigmaP 1 encStructure ∧
      K.encodedLanguage emptyVocab ∈ PiP 1 encStructure ∧
      K.encodedLanguage emptyVocab ∈ PH encStructure := by
  intro K
  let φ3 : (FO.Ordered.language FirstOrder.Language.empty).Sentence :=
    FirstOrder.Language.Sentence.cardGe (FO.Ordered.language FirstOrder.Language.empty) 3
  have hφ3 (M : FO.Ordered.Structure FirstOrder.Language.empty) : M ∈ K ↔ M ⊨ φ3 := by
    rw [FO.realize_cardGe_iff_le_card]
    simp [K]
  have hSig1 : SO.Ordered.SigmaOneDefinable 1 K :=
    ⟨(SO.PrefixSentence.nil (q := false) φ3).padStart, fun M => by
      rw [SO.PrefixSentence.realize_padStart]
      exact hφ3 M⟩
  have hPi1 : SO.Ordered.PiOneDefinable 1 K :=
    ⟨(SO.PrefixSentence.nil (q := true) φ3).padStart, fun M => by
      rw [SO.PrefixSentence.realize_padStart]
      exact hφ3 M⟩
  exact ⟨by decide, by decide,
    (SO.Ordered.sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP
      emptyVocab le_rfl K).1 hSig1,
    (SO.Ordered.piOneDefinable_iff_encodedLanguage_mem_PiP
      emptyVocab le_rfl K).1 hPi1,
    (SO.Ordered.soDefinable_iff_encodedLanguage_mem_PH emptyVocab K).1 hSig1.toSODefinable⟩

/-- Nonempty unary relational vocabulary (`1` unary relation symbol) exercising both directions
(including `.2`, complexity → logic) of ordered Stockmeyer on a nontrivial query. -/
example :
    let L := ESO.varLanguage (fun _ : Unit => 1)
    let e : Fin 1 ≃ Unit := ⟨fun _ => (), fun _ => 0, fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
    let v : Vocabulary L := ESO.varLanguage.vocabulary (fun _ : Unit => 1) e
    let K : FO.Ordered.Query L := {M | ∃ x : Fin M.size, M.input.RelMap ⟨(), rfl⟩ ![x]}
    (⟨2, le_rfl, ESO.varLanguage.structure fun _ => ∅⟩ : FO.Ordered.Structure L) ∉ K ∧
      (⟨2, le_rfl, ESO.varLanguage.structure fun _ => Set.univ⟩ : FO.Ordered.Structure L) ∈ K ∧
      K.encodedLanguage v ∈ SigmaP 2 encStructure ∧
      SO.Ordered.SigmaOneDefinable 2 K := by
  intro L e v K
  let φ : (FO.Ordered.language L).Sentence :=
    ∃' Relations.boundedFormula₁ (Sum.inl ⟨(), rfl⟩) &0
  have hφ (M : FO.Ordered.Structure L) : M ∈ K ↔ M ⊨ φ := by
    simp only [K, φ, Set.mem_ofPred_eq, FirstOrder.Language.Sentence.Realize,
      FirstOrder.Language.Formula.Realize, FirstOrder.Language.BoundedFormula.realize_ex]
    simp only [FirstOrder.Language.Relations.boundedFormula₁,
      FirstOrder.Language.Relations.boundedFormula, FirstOrder.Language.BoundedFormula.Realize]
    refine exists_congr fun x => iff_of_eq ?_
    change M.input.RelMap ⟨(), rfl⟩ ![x] = M.input.RelMap ⟨(), rfl⟩ _
    congr 1
    funext i
    fin_cases i
    rfl
  have hSig1 : SO.Ordered.SigmaOneDefinable 1 K :=
    ⟨(SO.PrefixSentence.nil (q := false) φ).padStart, fun M => by
      rw [SO.PrefixSentence.realize_padStart]
      exact hφ M⟩
  have hMem2 : K.encodedLanguage v ∈ SigmaP 2 encStructure :=
    SigmaP_subset_SigmaP_succ 1
      ((SO.Ordered.sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP v le_rfl K).1 hSig1)
  have hSig2 : SO.Ordered.SigmaOneDefinable 2 K :=
    (SO.Ordered.sigmaOneDefinable_iff_encodedLanguage_mem_SigmaP v (by decide) K).2 hMem2
  refine ⟨?_, ?_, hMem2, hSig2⟩
  · rintro ⟨_, hx⟩; exact hx
  · exact ⟨0, trivial⟩

end CslibFrontierTests.Computability.Complexity.Stockmeyer
