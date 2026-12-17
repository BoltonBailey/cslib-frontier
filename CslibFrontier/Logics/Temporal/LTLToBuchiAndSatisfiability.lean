/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.NA.OmegaHierarchy
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.List.Dedup
import CslibFrontier.Tactic.NatLog
import Mathlib.Data.Fintype.BigOperators

/-!
# Linear Temporal Logic (`LTL`), Vardi–Wolper Büchi Compilation, and Wolper Separation

Zero-`Complex` (`assert_not_exists Complex`), computable formalization of Pnueli's (1977)
Linear Temporal Logic over infinite traces (`ωSequence`), built on `NA.GenBuchi` and `NA.Buchi`:

1. **Syntax, Semantics & Fischer–Ladner Closure:** `LTL.Formula AP` with derived connectives `top`,
   `or`, `imp`, `iff`, `eventually`, `always`, `release`, trace semantics `Models`, and
   `flClosure` (`card ≤ 2 * φ.size`).
2. **Vardi–Wolper (1986) `LTL → GenBuchi → Buchi` Compiler:** `ltlToGenBuchi φ` and `ltlToBuchi φ`
   with computable `DecidablePred` instances, exact trace equivalence, and state bound
   `≤ (φ.size + 1) * 2 ^ φ.size`.
3. **Sistla–Clarke (1985) Small-Lasso Property & Kripke Model Checking:** Computable `decideLTLSat`,
   `decideLTLValid`, and finite `KripkeStructure.decideModels` over arbitrary `[DecidableEq AP]`.
4. **Lamport Stuttering & Wolper (1983) Strict Hierarchy `LTL \ {X} ⊊ LTL ⊊ NBA`:** Stuttering
   invariance of `X`-free formulas separating `strictlyAlternating p`, threshold stabilization on
   `puncturedWord p n` (`n ≥ φ.size`), and Wolper separation of `evenPosTrue p`.
-/

assert_not_exists Complex

public section

namespace Cslib.Logic.LTL

open Filter Finset Cslib.Automata Cslib.Automata.ωAcceptor

/-! ### Part 1: LTL syntax, derived modalities, trace semantics, and Fischer–Ladner closure -/

/-- Formula of Pnueli's (1977) propositional Linear Temporal Logic over atomic propositions `AP`. -/
inductive Formula (AP : Type*) : Type _ where
  /-- Atomic proposition `p`. -/
  | atom (p : AP) : Formula AP
  /-- Propositional falsity `⊥`. -/
  | bot : Formula AP
  /-- Boolean negation `¬ φ`. -/
  | neg (φ : Formula AP) : Formula AP
  /-- Boolean conjunction `φ ∧ ψ`. -/
  | and (φ ψ : Formula AP) : Formula AP
  /-- Strong next-time modality `X φ`. -/
  | next (φ : Formula AP) : Formula AP
  /-- Strong until modality `φ U ψ`. -/
  | until (φ ψ : Formula AP) : Formula AP
  deriving DecidableEq

namespace Formula

/-- Derived truth `⊤ := ¬ ⊥`. -/
@[expose] def top {AP : Type*} : Formula AP := .neg .bot

/-- Derived disjunction `φ ∨ ψ := ¬ (¬ φ ∧ ¬ ψ)`. -/
@[expose] def or {AP : Type*} (φ ψ : Formula AP) : Formula AP := .neg (.and (.neg φ) (.neg ψ))

/-- Derived implication `φ → ψ := ¬ φ ∨ ψ`. -/
@[expose] def imp {AP : Type*} (φ ψ : Formula AP) : Formula AP := .or (.neg φ) ψ

/-- Derived biconditional `φ ↔ ψ`. -/
@[expose] def iff {AP : Type*} (φ ψ : Formula AP) : Formula AP := .and (.imp φ ψ) (.imp ψ φ)

/-- Derived eventually modality `F φ := ⊤ U φ`. -/
@[expose] def eventually {AP : Type*} (φ : Formula AP) : Formula AP := .until .top φ

/-- Derived always modality `G φ := ¬ F ¬ φ`. -/
@[expose] def always {AP : Type*} (φ : Formula AP) : Formula AP := .neg (.eventually (.neg φ))

/-- Derived release modality `φ R ψ := ¬ (¬ φ U ¬ ψ)`. -/
@[expose] def release {AP : Type*} (φ ψ : Formula AP) : Formula AP :=
  .neg (.until (.neg φ) (.neg ψ))

/-- Syntactic AST size of an `LTL` formula (always `≥ 1`). -/
@[expose] def size {AP : Type*} : Formula AP → ℕ
  | .atom _ => 1
  | .bot => 1
  | .neg φ => φ.size + 1
  | .next φ => φ.size + 1
  | .and φ ψ => φ.size + ψ.size + 1
  | .until φ ψ => φ.size + ψ.size + 1

/-- Whether `φ` contains no occurrence of the `next` (`X`) operator. -/
@[expose] def isNextFree {AP : Type*} : Formula AP → Bool
  | .atom _ => true
  | .bot => true
  | .neg φ => φ.isNextFree
  | .next _ => false
  | .and φ ψ => φ.isNextFree && ψ.isNextFree
  | .until φ ψ => φ.isNextFree && ψ.isNextFree

/-- Exact trace satisfaction `w, i ⊨ φ` over an infinite valuation trace
`w : ωSequence (AP → Bool)`. -/
@[expose] def Models {AP : Type*} (w : ωSequence (AP → Bool)) : ℕ → Formula AP → Prop
  | i, .atom p => w i p = true
  | _, .bot => False
  | i, .neg φ => ¬ φ.Models w i
  | i, .and φ ψ => φ.Models w i ∧ ψ.Models w i
  | i, .next φ => φ.Models w (i + 1)
  | i, .until φ ψ => ∃ j ≥ i, ψ.Models w j ∧ ∀ k : ℕ, i ≤ k → k < j → φ.Models w k

/-- ω-language `{w | w, 0 ⊨ φ}` defined by `φ`. -/
@[expose] def omegaLang {AP : Type*} (φ : Formula AP) : ωLanguage (AP → Bool) :=
  {w | φ.Models w 0}

/-- `φ` is ω-satisfiable if some infinite trace satisfies `φ` at position `0`. -/
@[expose] def Satisfiable {AP : Type*} (φ : Formula AP) : Prop := φ.omegaLang.toSet.Nonempty

/-- `φ` is ω-valid if every infinite trace satisfies `φ` at position `0`. -/
@[expose] def Valid {AP : Type*} (φ : Formula AP) : Prop :=
  ∀ w : ωSequence (AP → Bool), φ.Models w 0

/-- Exact semantics of the derived temporal modalities `F`, `G`, `R`, and one-step `U` unfolding. -/
theorem models_derived_and_until_unfold {AP : Type*} (w : ωSequence (AP → Bool)) (i : ℕ)
    (φ ψ : Formula AP) :
    (φ.eventually.Models w i ↔ ∃ j ≥ i, φ.Models w j) ∧
    (φ.always.Models w i ↔ ∀ j ≥ i, φ.Models w j) ∧
    ((φ.release ψ).Models w i ↔ ∀ j ≥ i, ψ.Models w j ∨ ∃ k, i ≤ k ∧ k < j ∧ φ.Models w k) ∧
    ((φ.until ψ).Models w i ↔ ψ.Models w i ∨ (φ.Models w i ∧ (φ.until ψ).Models w (i + 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨j, hj, hφ, _⟩
      exact ⟨j, hj, hφ⟩
    · rintro ⟨j, hj, hφ⟩
      exact ⟨j, hj, hφ, fun _ _ _ => not_false⟩
  · constructor
    · intro h j hj
      by_contra hnot
      exact h ⟨j, hj, hnot, fun _ _ _ => not_false⟩
    · rintro hall ⟨j, hj, hnot, _⟩
      exact hnot (hall j hj)
  · constructor
    · intro h j hj
      by_cases hψ : ψ.Models w j
      · exact Or.inl hψ
      · right
        by_contra hno
        push Not at hno
        exact h ⟨j, hj, hψ, fun k h1 h2 => hno k h1 h2⟩
    · rintro hall ⟨j, hj, hnotψ, hnotφ⟩
      rcases hall j hj with hψ | ⟨k, h1, h2, hφ⟩
      · exact hnotψ hψ
      · exact hnotφ k h1 h2 hφ
  · constructor
    · rintro ⟨j, hj, hψ, hφ⟩
      by_cases heq : j = i
      · exact Or.inl (heq ▸ hψ)
      · exact Or.inr ⟨hφ i le_rfl (by omega), j, by omega, hψ, fun k h1 h2 => hφ k (by omega) h2⟩
    · rintro (hψ | ⟨hφ, j, hj, hψ, hall⟩)
      · exact ⟨i, le_rfl, hψ, fun _ h1 h2 => by omega⟩
      · refine ⟨j, by omega, hψ, fun k h1 h2 => ?_⟩
        by_cases hki : k = i
        · exact hki ▸ hφ
        · exact hall k (by omega) h2

/-- Deduplicated computable list of all subformulas of `φ`. -/
@[expose] def subformulaList {AP : Type*} [DecidableEq AP] : Formula AP → List (Formula AP)
  | .atom p => [.atom p]
  | .bot => [.bot]
  | .neg φ => (.neg φ :: φ.subformulaList).dedup
  | .next φ => (.next φ :: φ.subformulaList).dedup
  | .and φ ψ => (.and φ ψ :: (φ.subformulaList ++ ψ.subformulaList)).dedup
  | .until φ ψ => (.until φ ψ :: (φ.subformulaList ++ ψ.subformulaList)).dedup

/-- Subformula finset of `φ`. -/
@[expose] def subformulas {AP : Type*} [DecidableEq AP] (φ : Formula AP) : Finset (Formula AP) :=
  φ.subformulaList.toFinset

/-- Single-negation normalizer avoiding double-negation blowup in the Fischer–Ladner closure. -/
@[expose] def negNorm {AP : Type*} : Formula AP → Formula AP
  | .neg φ => φ
  | φ => .neg φ

/-- Fischer–Ladner closure of `φ` (subformulas closed under single negation `negNorm`). -/
@[expose] def flClosure {AP : Type*} [DecidableEq AP] (φ : Formula AP) : Finset (Formula AP) :=
  φ.subformulas ∪ φ.subformulas.image negNorm

/-- Structural Boolean predicate recognizing `until` subformulas. -/
@[expose] def isUntil {AP : Type*} : Formula AP → Bool
  | .until _ _ => true
  | _ => false

/-- Computable list of all `until` subformulas of `φ`. -/
@[expose] def untilList {AP : Type*} [DecidableEq AP] (φ : Formula AP) : List (Formula AP) :=
  φ.subformulaList.filter fun θ => decide (θ.isUntil = true)

private theorem size_pos {AP : Type*} (φ : Formula AP) : 1 ≤ φ.size := by
  cases φ <;> simp only [size] <;> omega

private theorem mem_subformulaList_self {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    φ ∈ φ.subformulaList := by
  cases φ <;> simp only [subformulaList, List.mem_dedup, List.mem_cons, true_or]

private theorem subformulaList_nodup {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    φ.subformulaList.Nodup := by
  cases φ <;> simp only [subformulaList, List.nodup_cons, List.not_mem_nil, not_false_eq_true,
    List.nodup_nil, and_self, List.nodup_dedup]

private theorem subformulaList_sublist_of_mem {AP : Type*} [DecidableEq AP] :
    ∀ (φ θ : Formula AP), θ ∈ φ.subformulaList → ∀ χ ∈ θ.subformulaList, χ ∈ φ.subformulaList
  | .atom _, θ, hθ, χ, hχ => by
    simp only [subformulaList, List.mem_singleton] at hθ
    subst hθ
    exact hχ
  | .bot, θ, hθ, χ, hχ => by
    simp only [subformulaList, List.mem_singleton] at hθ
    subst hθ
    exact hχ
  | .neg φ, θ, hθ, χ, hχ => by
    simp only [subformulaList, List.mem_dedup, List.mem_cons] at hθ ⊢
    rcases hθ with rfl | hmem
    · simp only [subformulaList, List.mem_dedup, List.mem_cons] at hχ
      exact hχ
    · exact Or.inr (subformulaList_sublist_of_mem φ θ hmem χ hχ)
  | .next φ, θ, hθ, χ, hχ => by
    simp only [subformulaList, List.mem_dedup, List.mem_cons] at hθ ⊢
    rcases hθ with rfl | hmem
    · simp only [subformulaList, List.mem_dedup, List.mem_cons] at hχ
      exact hχ
    · exact Or.inr (subformulaList_sublist_of_mem φ θ hmem χ hχ)
  | .and φ ψ, θ, hθ, χ, hχ => by
    simp only [subformulaList, List.mem_dedup, List.mem_cons, List.mem_append] at hθ ⊢
    rcases hθ with rfl | hmem | hmem
    · simp only [subformulaList, List.mem_dedup, List.mem_cons, List.mem_append] at hχ
      exact hχ
    · exact Or.inr (Or.inl (subformulaList_sublist_of_mem φ θ hmem χ hχ))
    · exact Or.inr (Or.inr (subformulaList_sublist_of_mem ψ θ hmem χ hχ))
  | .until φ ψ, θ, hθ, χ, hχ => by
    simp only [subformulaList, List.mem_dedup, List.mem_cons, List.mem_append] at hθ ⊢
    rcases hθ with rfl | hmem | hmem
    · simp only [subformulaList, List.mem_dedup, List.mem_cons, List.mem_append] at hχ
      exact hχ
    · exact Or.inr (Or.inl (subformulaList_sublist_of_mem φ θ hmem χ hχ))
    · exact Or.inr (Or.inr (subformulaList_sublist_of_mem ψ θ hmem χ hχ))

private theorem subformulaList_length_le_size {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    φ.subformulaList.length ≤ φ.size := by
  induction φ with
  | atom _ => exact le_rfl
  | bot => exact le_rfl
  | neg φ ih =>
    have hsub := (List.dedup_sublist (.neg φ :: φ.subformulaList)).length_le
    simp only [subformulaList, size, List.length_cons] at hsub ⊢
    omega
  | next φ ih =>
    have hsub := (List.dedup_sublist (.next φ :: φ.subformulaList)).length_le
    simp only [subformulaList, size, List.length_cons] at hsub ⊢
    omega
  | and φ ψ ih₁ ih₂ =>
    have hsub := (List.dedup_sublist (.and φ ψ :: (φ.subformulaList ++ ψ.subformulaList))).length_le
    simp only [subformulaList, size, List.length_cons, List.length_append] at hsub ⊢
    omega
  | «until» φ ψ ih₁ ih₂ =>
    have hsub :=
      (List.dedup_sublist (.until φ ψ :: (φ.subformulaList ++ ψ.subformulaList))).length_le
    simp only [subformulaList, size, List.length_cons, List.length_append] at hsub ⊢
    omega

/-- Fischer–Ladner closure size bounds: `|subformulas φ| ≤ φ.size`, `|untilList φ| ≤ φ.size`,
`|flClosure φ| ≤ 2 * φ.size`, and `flClosure φ` is closed under `negNorm`. -/
theorem card_flClosure_le {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    φ ∈ φ.flClosure ∧
    (∀ θ ∈ φ.flClosure, θ.negNorm ∈ φ.flClosure) ∧
    φ.subformulaList.length ≤ φ.size ∧
    φ.untilList.length ≤ φ.size ∧
    φ.flClosure.card ≤ 2 * φ.size := by
  have hlen : φ.subformulaList.length ≤ φ.size := subformulaList_length_le_size φ
  have hcard_sub : φ.subformulas.card ≤ φ.size :=
    le_trans (List.toFinset_card_le φ.subformulaList) hlen
  refine ⟨?_, ?_, hlen, le_trans (List.length_filter_le _ _) hlen, ?_⟩
  · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (mem_subformulaList_self φ))
  · intro θ hθ
    rcases Finset.mem_union.mp hθ with hsub | himg
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem negNorm hsub)
    · obtain ⟨ψ, hψ, rfl⟩ := Finset.mem_image.mp himg
      cases ψ with
      | neg χ =>
        have hχ : χ ∈ φ.subformulaList :=
          subformulaList_sublist_of_mem φ (.neg χ) (List.mem_toFinset.mp hψ) χ (by
            simp only [subformulaList, List.mem_dedup, List.mem_cons]
            exact Or.inr (mem_subformulaList_self χ))
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem negNorm (List.mem_toFinset.mpr hχ))
      | atom _ | bot | and _ _ | next _ | «until» _ _ =>
        exact Finset.mem_union_left _ hψ
  · have h1 := Finset.card_union_le φ.subformulas (φ.subformulas.image negNorm)
    have h2 := Finset.card_image_le (f := negNorm) (s := φ.subformulas)
    dsimp only [flClosure]
    omega

end Formula

/-! ### Part 2: Vardi–Wolper (1986) `LTL → GenBuchi → Buchi` compilation -/

/-- Boolean truth assignment over the indexed subformulas of `φ`. -/
abbrev HintAtom {AP : Type*} [DecidableEq AP] (φ : Formula AP) : Type :=
  Fin φ.subformulaList.length → Bool

/-- State space of the compiled Vardi–Wolper Büchi automaton `ltlToBuchi φ`. -/
abbrev LTLBuchiState {AP : Type*} [DecidableEq AP] (φ : Formula AP) : Type :=
  HintAtom φ × Fin (φ.untilList.length + 1)

/-- Look up the Boolean value assigned to formula `θ` by hint atom `B` (`false` if absent). -/
@[expose] def hintEval {AP : Type*} [DecidableEq AP] (φ : Formula AP) (B : HintAtom φ)
    (θ : Formula AP) : Bool :=
  match (List.finRange φ.subformulaList.length).find?
      fun i => decide (φ.subformulaList[i] = θ) with
  | some i => B i
  | none => false

/-- Local propositional and until-implication consistency check for a hint atom `B`. -/
@[expose] def isElementary {AP : Type*} [DecidableEq AP] (φ : Formula AP) (B : HintAtom φ) :
    Bool :=
  (List.finRange φ.subformulaList.length).all fun i =>
    match φ.subformulaList[i] with
    | .atom _ => true
    | .bot => !B i
    | .neg ψ => B i == !hintEval φ B ψ
    | .and ψ χ => B i == (hintEval φ B ψ && hintEval φ B χ)
    | .next _ => true
    | .until ψ χ => (!hintEval φ B χ || B i) && (!B i || hintEval φ B χ || hintEval φ B ψ)

/-- Agreement of hint atom `B` with a trace valuation `σ : AP → Bool` on atomic subformulas. -/
@[expose] def matchesLabel {AP : Type*} [DecidableEq AP] (φ : Formula AP) (B : HintAtom φ)
    (σ : AP → Bool) : Bool :=
  (List.finRange φ.subformulaList.length).all fun i =>
    match φ.subformulaList[i] with
    | .atom p => B i == σ p
    | _ => true

/-- One-step temporal consistency of `(B, B')` on all `next` and `until` subformulas of `φ`. -/
@[expose] def stepConsistent {AP : Type*} [DecidableEq AP] (φ : Formula AP)
    (B B' : HintAtom φ) : Bool :=
  (List.finRange φ.subformulaList.length).all fun i =>
    match φ.subformulaList[i] with
    | .next ψ => B i == hintEval φ B' ψ
    | .until ψ χ =>
      B i == (hintEval φ B χ || (hintEval φ B ψ && hintEval φ B' (.until ψ χ)))
    | _ => true

/-- Fairness satisfaction predicate for the `j`-th `until` subformula of `φ` at hint atom `B`. -/
@[expose] def untilAcceptBool {AP : Type*} [DecidableEq AP] (φ : Formula AP)
    (j : Fin φ.untilList.length) (B : HintAtom φ) : Bool :=
  let u := φ.untilList[j]
  match u with
  | .until _ χ => !hintEval φ B u || hintEval φ B χ
  | _ => true

/-- Vardi–Wolper generalized Büchi automaton accepting `φ.omegaLang`. -/
@[expose] def ltlToGenBuchi {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    NA.GenBuchi (HintAtom φ) (Fin φ.untilList.length) (AP → Bool) where
  Tr B σ B' := isElementary φ B = true ∧ matchesLabel φ B σ = true ∧
    isElementary φ B' = true ∧ stepConsistent φ B B' = true
  start := {B | isElementary φ B = true ∧ hintEval φ B φ = true}
  accept j := {B | untilAcceptBool φ j B = true}

instance instDecidableMemStartLtlToGenBuchi {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    DecidablePred (· ∈ (ltlToGenBuchi φ).start) := fun B =>
  inferInstanceAs (Decidable (isElementary φ B = true ∧ hintEval φ B φ = true))

instance instDecidableTrLtlToGenBuchi {AP : Type*} [DecidableEq AP] (φ : Formula AP)
    (B : HintAtom φ) (σ : AP → Bool) (B' : HintAtom φ) :
    Decidable ((ltlToGenBuchi φ).Tr B σ B') :=
  inferInstanceAs (Decidable (isElementary φ B = true ∧ matchesLabel φ B σ = true ∧
    isElementary φ B' = true ∧ stepConsistent φ B B' = true))

instance instDecidableMemAcceptLtlToGenBuchi {AP : Type*} [DecidableEq AP] (φ : Formula AP)
    (j : Fin φ.untilList.length) :
    DecidablePred (· ∈ (ltlToGenBuchi φ).accept j) := fun B =>
  inferInstanceAs (Decidable (untilAcceptBool φ j B = true))

/-- Vardi–Wolper (1986) Büchi automaton compiled from `φ : Formula AP`. -/
abbrev ltlToBuchi {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    NA.Buchi (LTLBuchiState φ) (AP → Bool) :=
  (ltlToGenBuchi φ).toBuchi

private theorem hintEval_getElem {AP : Type*} [DecidableEq AP] (φ : Formula AP) (B : HintAtom φ)
    (i : Fin φ.subformulaList.length) : hintEval φ B φ.subformulaList[i] = B i := by
  simp only [hintEval]
  cases hfind : (List.finRange φ.subformulaList.length).find?
      (fun j => decide (φ.subformulaList[j] = φ.subformulaList[i])) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind i (List.mem_finRange i)
    exact (hnone (by simp only [decide_true])).elim
  | some j =>
    have hsome := List.find?_some hfind
    have heq_val : φ.subformulaList[j] = φ.subformulaList[i] := of_decide_eq_true hsome
    have hij : j = i := Fin.ext ((List.Nodup.getElem_inj_iff (Formula.subformulaList_nodup φ)).mp
      heq_val)
    rw [hij]

private theorem exists_idx_of_mem_subformulaList {AP : Type*} [DecidableEq AP]
    {φ θ : Formula AP} (hθ : θ ∈ φ.subformulaList) :
    ∃ i : Fin φ.subformulaList.length, φ.subformulaList[i] = θ := by
  obtain ⟨k, hk, hget⟩ := List.getElem_of_mem hθ
  exact ⟨⟨k, hk⟩, hget⟩

private theorem ltlToGenBuchi_truth {AP : Type*} [DecidableEq AP] (φ : Formula AP)
    {w : ωSequence (AP → Bool)} {r : ωSequence (HintAtom φ)}
    (hstep : (ltlToGenBuchi φ).OmegaExecution r w)
    (hinf : ∀ j : Fin φ.untilList.length, ∃ᶠ k in atTop, r k ∈ (ltlToGenBuchi φ).accept j) :
    ∀ θ ∈ φ.subformulaList, ∀ k : ℕ, hintEval φ (r k) θ = true ↔ θ.Models w k := by
  intro θ
  induction θ with
  | atom p =>
    intro hθ k
    obtain ⟨i, hi⟩ := exists_idx_of_mem_subformulaList hθ
    have hmatch := (hstep k).2.1
    have hall := List.all_eq_true.mp hmatch i (List.mem_finRange i)
    have hget : hintEval φ (r k) (.atom p) = r k i := by rw [← hi, hintEval_getElem]
    rw [hi] at hall
    rw [hget, beq_iff_eq.mp hall]
    rfl
  | bot =>
    intro hθ k
    obtain ⟨i, hi⟩ := exists_idx_of_mem_subformulaList hθ
    have helem := (hstep k).1
    have hall := List.all_eq_true.mp helem i (List.mem_finRange i)
    have hget : hintEval φ (r k) .bot = r k i := by rw [← hi, hintEval_getElem]
    rw [hi] at hall
    simp only [Bool.not_eq_true'] at hall
    rw [hget, hall]
    simp only [Formula.Models, Bool.false_eq_true]
  | neg ψ ih =>
    intro hθ k
    obtain ⟨i, hi⟩ := exists_idx_of_mem_subformulaList hθ
    have hψ : ψ ∈ φ.subformulaList :=
      Formula.subformulaList_sublist_of_mem φ (.neg ψ) hθ ψ (by
        simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons]
        exact Or.inr (Formula.mem_subformulaList_self ψ))
    have helem := (hstep k).1
    have hall := List.all_eq_true.mp helem i (List.mem_finRange i)
    have hget : hintEval φ (r k) (.neg ψ) = r k i := by rw [← hi, hintEval_getElem]
    rw [hi] at hall
    have heq : r k i = !hintEval φ (r k) ψ := beq_iff_eq.mp hall
    rw [hget, heq, Bool.not_eq_true', Formula.Models, ← ih hψ k]
    simp only [Bool.not_eq_true]
  | and ψ χ ih₁ ih₂ =>
    intro hθ k
    obtain ⟨i, hi⟩ := exists_idx_of_mem_subformulaList hθ
    have hψ : ψ ∈ φ.subformulaList :=
      Formula.subformulaList_sublist_of_mem φ (.and ψ χ) hθ ψ (by
        simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (Formula.mem_subformulaList_self ψ)))
    have hχ : χ ∈ φ.subformulaList :=
      Formula.subformulaList_sublist_of_mem φ (.and ψ χ) hθ χ (by
        simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Formula.mem_subformulaList_self χ)))
    have helem := (hstep k).1
    have hall := List.all_eq_true.mp helem i (List.mem_finRange i)
    have hget : hintEval φ (r k) (.and ψ χ) = r k i := by rw [← hi, hintEval_getElem]
    rw [hi] at hall
    have heq : r k i = (hintEval φ (r k) ψ && hintEval φ (r k) χ) := beq_iff_eq.mp hall
    rw [hget, heq, Bool.and_eq_true, ih₁ hψ k, ih₂ hχ k]
    rfl
  | next ψ ih =>
    intro hθ k
    obtain ⟨i, hi⟩ := exists_idx_of_mem_subformulaList hθ
    have hψ : ψ ∈ φ.subformulaList :=
      Formula.subformulaList_sublist_of_mem φ (.next ψ) hθ ψ (by
        simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons]
        exact Or.inr (Formula.mem_subformulaList_self ψ))
    have hsc := (hstep k).2.2.2
    have hall := List.all_eq_true.mp hsc i (List.mem_finRange i)
    have hget : hintEval φ (r k) (.next ψ) = r k i := by rw [← hi, hintEval_getElem]
    rw [hi] at hall
    have heq : r k i = hintEval φ (r (k + 1)) ψ := beq_iff_eq.mp hall
    rw [hget, heq, ih hψ (k + 1)]
    rfl
  | «until» ψ χ ih₁ ih₂ =>
    intro hθ k
    obtain ⟨i, hi⟩ := exists_idx_of_mem_subformulaList hθ
    have hψ : ψ ∈ φ.subformulaList :=
      Formula.subformulaList_sublist_of_mem φ (.until ψ χ) hθ ψ (by
        simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inl (Formula.mem_subformulaList_self ψ)))
    have hχ : χ ∈ φ.subformulaList :=
      Formula.subformulaList_sublist_of_mem φ (.until ψ χ) hθ χ (by
        simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
        exact Or.inr (Or.inr (Formula.mem_subformulaList_self χ)))
    have hunfold : ∀ t, hintEval φ (r t) (.until ψ χ) =
        (hintEval φ (r t) χ || (hintEval φ (r t) ψ && hintEval φ (r (t + 1)) (.until ψ χ))) := by
      intro t
      have hsc := (hstep t).2.2.2
      have hall := List.all_eq_true.mp hsc i (List.mem_finRange i)
      have hget : hintEval φ (r t) (.until ψ χ) = r t i := by rw [← hi, hintEval_getElem]
      rw [hget]
      rw [hi] at hall
      exact beq_iff_eq.mp hall
    constructor
    · intro htrue
      have hmemU : (.until ψ χ) ∈ φ.untilList :=
        List.mem_filter.mpr ⟨hθ, rfl⟩
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.getElem_of_mem hmemU
      let jFin : Fin φ.untilList.length := ⟨idx, hidx_lt⟩
      obtain ⟨m, hmk, hacc⟩ := frequently_atTop.mp (hinf jFin) k
      simp only [ltlToGenBuchi, Set.mem_ofPred_eq, untilAcceptBool] at hacc
      have hidx_fin : φ.untilList[jFin] = Formula.until ψ χ := hidx_eq
      have hacc' : hintEval φ (r m) (.until ψ χ) = false ∨ hintEval φ (r m) χ = true := by
        have h : (!hintEval φ (r m) (.until ψ χ) || hintEval φ (r m) χ) = true := by
          simpa only [hidx_fin] using hacc
        simpa only [Bool.or_eq_true, Bool.not_eq_true'] using h
      have hreach : ∀ d : ℕ, ∀ t : ℕ, hintEval φ (r t) (.until ψ χ) = true →
          (hintEval φ (r (t + d)) (.until ψ χ) = false ∨ hintEval φ (r (t + d)) χ = true) →
          (ψ.until χ).Models w t := by
        intro d
        induction d with
        | zero =>
          intro t ht h0
          rcases h0 with hf | hχt
          · exact (Bool.false_ne_true (hf.symm.trans ht)).elim
          · exact (Formula.models_derived_and_until_unfold w t ψ χ).2.2.2.mpr
              (Or.inl ((ih₂ hχ t).mp hχt))
        | succ d ihd =>
          intro t ht hd
          have hu := hunfold t
          rw [ht] at hu
          have hdisj : hintEval φ (r t) χ = true ∨
              (hintEval φ (r t) ψ = true ∧ hintEval φ (r (t + 1)) (.until ψ χ) = true) := by
            simpa only [Bool.or_eq_true, Bool.and_eq_true] using hu.symm
          rcases hdisj with hχt | ⟨hψt, hnext⟩
          · exact (Formula.models_derived_and_until_unfold w t ψ χ).2.2.2.mpr
              (Or.inl ((ih₂ hχ t).mp hχt))
          · have hd' : hintEval φ (r (t + 1 + d)) (.until ψ χ) = false ∨
                hintEval φ (r (t + 1 + d)) χ = true := by
              have heq : t + 1 + d = t + (d + 1) := by omega
              rwa [heq]
            exact (Formula.models_derived_and_until_unfold w t ψ χ).2.2.2.mpr
              (Or.inr ⟨(ih₁ hψ t).mp hψt, ihd (t + 1) hnext hd'⟩)
      have heq : k + (m - k) = m := by omega
      exact hreach (m - k) k htrue (heq.symm ▸ hacc')
    · rintro ⟨j, hjk, hχj, hψall⟩
      have hback : ∀ d : ℕ, ∀ t : ℕ, χ.Models w (t + d) →
          (∀ s, t ≤ s → s < t + d → ψ.Models w s) →
          hintEval φ (r t) (.until ψ χ) = true := by
        intro d
        induction d with
        | zero =>
          intro t hχt _
          rw [hunfold t, (ih₂ hχ t).mpr hχt, Bool.true_or]
        | succ d ihd =>
          intro t hχd hψd
          have hψt : hintEval φ (r t) ψ = true := (ih₁ hψ t).mpr (hψd t le_rfl (by omega))
          have hnext : hintEval φ (r (t + 1)) (.until ψ χ) = true :=
            ihd (t + 1) (by simpa only [Nat.add_assoc, Nat.add_comm 1 d] using hχd)
              (fun s h1 h2 => hψd s (by omega) (by omega))
          rw [hunfold t, hψt, hnext, Bool.and_true, Bool.or_true]
      have heq : k + (j - k) = j := by omega
      exact hback (j - k) k (heq.symm ▸ hχj) (fun s h1 h2 => hψall s h1 (by omega))

/-- Vardi–Wolper theorem (1986): `ltlToBuchi φ` accepts `φ.omegaLang` with at most
`(φ.size + 1) * 2 ^ φ.size` states (hence at most `(φ.size + 2) * 2 ^ (2 * φ.size)`). -/
theorem ltlToBuchi_omegaLang_and_card {AP : Type*} [DecidableEq AP] (φ : Formula AP) :
    language (ltlToBuchi φ) = φ.omegaLang ∧
    (∀ w : ωSequence (AP → Bool), φ.Models w 0 ↔ w ∈ language (ltlToBuchi φ)) ∧
    Fintype.card (LTLBuchiState φ) ≤ (φ.size + 1) * 2 ^ φ.size ∧
    Fintype.card (LTLBuchiState φ) ≤ (φ.size + 2) * 2 ^ (2 * φ.size) := by
  classical
  have hlang : language (ltlToBuchi φ) = φ.omegaLang := by
    rw [ltlToBuchi, NA.GenBuchi.toBuchi_language_eq]
    ext w
    constructor
    · rintro ⟨r, ⟨h0, hstep⟩, hinf⟩
      exact (ltlToGenBuchi_truth φ hstep hinf φ (Formula.mem_subformulaList_self φ) 0).mp h0.2
    · intro hmod
      let r : ℕ → HintAtom φ := fun k i => decide (φ.subformulaList[i].Models w k)
      have heval : ∀ k θ, θ ∈ φ.subformulaList → hintEval φ (r k) θ = decide (θ.Models w k) := by
        intro k θ hθ
        obtain ⟨i, hi⟩ := exists_idx_of_mem_subformulaList hθ
        rw [← hi, hintEval_getElem]
      have helem : ∀ k, isElementary φ (r k) = true := by
        intro k
        rw [isElementary, List.all_eq_true]
        intro i _
        have hi_mem : φ.subformulaList[i] ∈ φ.subformulaList := List.getElem_mem i.isLt
        cases hθ : φ.subformulaList[i] with
        | atom _ => rfl
        | bot =>
          have hri : r k i = false := by simp only [r, hθ, Formula.Models, decide_false]
          simp only [hri, Bool.not_false]
        | neg ψ =>
          dsimp only
          have hψ : ψ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.neg ψ) (hθ ▸ hi_mem) ψ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons]
              exact Or.inr (Formula.mem_subformulaList_self ψ))
          rw [heval k ψ hψ]
          simp only [r, hθ, Formula.Models, decide_not, beq_self_eq_true]
        | and ψ χ =>
          dsimp only
          have hψ : ψ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.and ψ χ) (hθ ▸ hi_mem) ψ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inl (Formula.mem_subformulaList_self ψ)))
          have hχ : χ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.and ψ χ) (hθ ▸ hi_mem) χ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inr (Formula.mem_subformulaList_self χ)))
          rw [heval k ψ hψ, heval k χ hχ]
          simp only [r, hθ, Formula.Models, Bool.decide_and, beq_self_eq_true]
        | next _ => rfl
        | «until» ψ χ =>
          dsimp only
          have hψ : ψ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.until ψ χ) (hθ ▸ hi_mem) ψ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inl (Formula.mem_subformulaList_self ψ)))
          have hχ : χ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.until ψ χ) (hθ ▸ hi_mem) χ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inr (Formula.mem_subformulaList_self χ)))
          rw [heval k ψ hψ, heval k χ hχ]
          have hri : r k i = decide ((ψ.until χ).Models w k) := by simp only [r, hθ]
          rw [hri]
          have hu := (Formula.models_derived_and_until_unfold w k ψ χ).2.2.2
          by_cases h1 : χ.Models w k
          · have h2 : (ψ.until χ).Models w k := hu.mpr (Or.inl h1)
            simp only [decide_eq_true h1, decide_eq_true h2, Bool.not_true, Bool.or_true,
              Bool.true_or, Bool.true_and]
          · by_cases h2 : (ψ.until χ).Models w k
            · have h3 : ψ.Models w k := (hu.mp h2).resolve_left h1 |>.1
              simp only [decide_eq_false h1, decide_eq_true h2, decide_eq_true h3, Bool.not_false,
                Bool.or_true, Bool.and_self]
            · simp only [decide_eq_false h1, decide_eq_false h2, Bool.not_false, Bool.true_or,
                Bool.and_self]
      have hmatch : ∀ k, matchesLabel φ (r k) (w k) = true := by
        intro k
        rw [matchesLabel, List.all_eq_true]
        intro i _
        cases hθ : φ.subformulaList[i] with
        | atom p =>
          dsimp only
          have hri : r k i = w k p := by
            simp only [r, hθ, Formula.Models, Bool.decide_eq_true]
          simp only [hri, beq_self_eq_true]
        | bot | neg _ | and _ _ | next _ | «until» _ _ => rfl
      have hsc : ∀ k, stepConsistent φ (r k) (r (k + 1)) = true := by
        intro k
        rw [stepConsistent, List.all_eq_true]
        intro i _
        have hi_mem : φ.subformulaList[i] ∈ φ.subformulaList := List.getElem_mem i.isLt
        cases hθ : φ.subformulaList[i] with
        | next ψ =>
          dsimp only
          have hψ : ψ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.next ψ) (hθ ▸ hi_mem) ψ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons]
              exact Or.inr (Formula.mem_subformulaList_self ψ))
          rw [heval (k + 1) ψ hψ]
          simp only [r, hθ, Formula.Models, beq_self_eq_true]
        | «until» ψ χ =>
          dsimp only
          have hψ : ψ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.until ψ χ) (hθ ▸ hi_mem) ψ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inl (Formula.mem_subformulaList_self ψ)))
          have hχ : χ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.until ψ χ) (hθ ▸ hi_mem) χ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inr (Formula.mem_subformulaList_self χ)))
          rw [heval k ψ hψ, heval k χ hχ, heval (k + 1) (.until ψ χ) (hθ ▸ hi_mem)]
          have hu := (Formula.models_derived_and_until_unfold w k ψ χ).2.2.2
          have hri : r k i = decide ((ψ.until χ).Models w k) := by simp only [r, hθ]
          rw [hri, ← Bool.decide_and, ← Bool.decide_or]
          exact beq_iff_eq.mpr (decide_eq_decide.mpr hu)
        | atom _ | bot | neg _ | and _ _ => rfl
      refine ⟨⟨r⟩, ⟨⟨helem 0, ?_⟩, fun k => ⟨helem k, hmatch k, helem (k + 1), hsc k⟩⟩,
        fun j => frequently_atTop.mpr fun N => ?_⟩
      · rw [ωSequence.get_fun, heval 0 φ (Formula.mem_subformulaList_self φ)]
        exact decide_eq_true hmod
      · have hj_mem : φ.untilList[j] ∈ φ.subformulaList :=
          (List.mem_filter.mp (List.getElem_mem j.isLt)).1
        cases hu : φ.untilList[j] with
        | «until» ψ χ =>
          have hχ : χ ∈ φ.subformulaList :=
            Formula.subformulaList_sublist_of_mem φ (.until ψ χ) (hu ▸ hj_mem) χ (by
              simp only [Formula.subformulaList, List.mem_dedup, List.mem_cons, List.mem_append]
              exact Or.inr (Or.inr (Formula.mem_subformulaList_self χ)))
          by_cases hU : (ψ.until χ).Models w N
          · obtain ⟨m, hmN, hχm, _⟩ := hU
            refine ⟨m, hmN, ?_⟩
            simp only [ltlToGenBuchi, ωSequence.get_fun, Set.mem_ofPred_eq, untilAcceptBool, hu]
            rw [heval m χ hχ, decide_eq_true hχm, Bool.or_true]
          · refine ⟨N, le_rfl, ?_⟩
            simp only [ltlToGenBuchi, ωSequence.get_fun, Set.mem_ofPred_eq, untilAcceptBool, hu]
            rw [heval N (.until ψ χ) (hu ▸ hj_mem), decide_eq_false hU, Bool.not_false,
              Bool.true_or]
        | atom _ | bot | neg _ | and _ _ | next _ =>
          refine ⟨N, le_rfl, ?_⟩
          simp only [ltlToGenBuchi, ωSequence.get_fun, Set.mem_ofPred_eq, untilAcceptBool, hu]
  have hcard1 : Fintype.card (LTLBuchiState φ) ≤ (φ.size + 1) * 2 ^ φ.size := by
    have hfl := Formula.card_flClosure_le φ
    have hsub_len : φ.subformulaList.length ≤ φ.size := hfl.2.2.1
    have hunt_len : φ.untilList.length ≤ φ.size := hfl.2.2.2.1
    simp only [LTLBuchiState, HintAtom, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin]
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.succ_le_succ hunt_len) (Nat.pow_le_pow_right (by omega) hsub_len)
  have hcard2 : Fintype.card (LTLBuchiState φ) ≤ (φ.size + 2) * 2 ^ (2 * φ.size) := by nat_log
  refine ⟨hlang, fun w => ?_, hcard1, hcard2⟩
  rw [hlang]
  rfl

/-! ### Part 3: Sistla–Clarke small-lasso satisfiability and finite Kripke model checking -/

/-- Sistla–Clarke (1985) small lasso theorem: `φ` is ω-satisfiable iff satisfied by a lasso
`u ++ω v^ω` with `|u| ≤ (φ.size + 1) * 2 ^ φ.size` and `1 ≤ |v| ≤ (φ.size + 1) * 2 ^ φ.size`. -/
theorem satisfiable_iff_small_lasso {AP : Type*} (φ : Formula AP) :
    φ.Satisfiable ↔
      ∃ (u v : List (AP → Bool)) (hv : v ≠ []),
        u.length ≤ (φ.size + 1) * 2 ^ φ.size ∧
        v.length ≤ (φ.size + 1) * 2 ^ φ.size ∧
        u.length + v.length ≤ (φ.size + 2) * 2 ^ (2 * φ.size + 1) ∧
        φ.Models (u ++ω ωSequence.cycle v hv) 0 := by
  classical
  have hvw := ltlToBuchi_omegaLang_and_card φ
  constructor
  · intro hsat
    have hne : (language (ltlToBuchi φ)).toSet.Nonempty := hvw.1.symm ▸ hsat
    obtain ⟨u, v, hv, hulen, hvlen, hmem⟩ :=
      (NA.Buchi.nonempty_iff_bounded_lasso (ltlToBuchi φ)).mp hne
    have hu_le : u.length ≤ (φ.size + 1) * 2 ^ φ.size := le_trans (le_of_lt hulen) hvw.2.2.1
    have hv_le : v.length ≤ (φ.size + 1) * 2 ^ φ.size := le_trans hvlen hvw.2.2.1
    have hsum_le : u.length + v.length ≤ (φ.size + 2) * 2 ^ (2 * φ.size + 1) := by nat_log
    exact ⟨u, v, hv, hu_le, hv_le, hsum_le, (hvw.2.1 _).mpr hmem⟩
  · rintro ⟨u, v, hv, _, _, _, hmod⟩
    exact ⟨u ++ω ωSequence.cycle v hv, hmod⟩

/-- Computable `LTL` satisfiability decision procedure over a finite proposition set `AP`. -/
@[expose] def decideLTLSat {AP : Type*} [Fintype AP] [DecidableEq AP] (φ : Formula AP) : Bool :=
  (ltlToBuchi φ).decideNonempty

/-- Computable `LTL` validity decision procedure (`!decideLTLSat (.neg φ)`). -/
@[expose] def decideLTLValid {AP : Type*} [Fintype AP] [DecidableEq AP] (φ : Formula AP) : Bool :=
  !decideLTLSat (.neg φ)

/-- Exact soundness and completeness of `decideLTLSat` and `decideLTLValid`. -/
theorem decideLTLSat_and_Valid_iff {AP : Type*} [Fintype AP] [DecidableEq AP] (φ : Formula AP) :
    (decideLTLSat φ = true ↔ φ.Satisfiable) ∧
    (decideLTLValid φ = true ↔ φ.Valid) := by
  have hsat : ∀ ψ : Formula AP, decideLTLSat ψ = true ↔ ψ.Satisfiable := by
    intro ψ
    rw [decideLTLSat, NA.Buchi.decideNonempty_eq_true_iff,
      (ltlToBuchi_omegaLang_and_card ψ).1]
    rfl
  refine ⟨hsat φ, ?_⟩
  simp only [decideLTLValid, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, hsat (.neg φ)]
  constructor
  · intro hnot w
    by_contra hnw
    exact hnot ⟨w, hnw⟩
  · rintro hval ⟨w, hnw⟩
    exact hnw (hval w)

/-- Kripke structure over state space `S` labeled by atomic propositions `AP`. -/
structure KripkeStructure (S AP : Type*) where
  /-- Initial states. -/
  init : Set S
  /-- State transition relation `s → s'`. -/
  step : S → Set S
  /-- State labeling assigning each state its true atomic propositions. -/
  label : S → AP → Bool

/-- Universal `LTL` model checking over initial infinite paths. If there are no such
paths, every formula holds vacuously; finite maximal runs are not included. -/
@[expose] def KripkeStructure.ModelsForall {S AP : Type*} (K : KripkeStructure S AP)
    (φ : Formula AP) : Prop :=
  ∀ π : ℕ → S, π 0 ∈ K.init → (∀ i : ℕ, π (i + 1) ∈ K.step (π i)) →
    φ.Models ⟨fun i => K.label (π i)⟩ 0

/-- Synchronous counterexample product NBA `K × ltlToBuchi (¬ φ)` over alphabet `Unit`. -/
@[expose] def KripkeStructure.counterexampleNBA {S AP : Type*} [DecidableEq AP]
    (K : KripkeStructure S AP) (φ : Formula AP) :
    NA.Buchi (S × LTLBuchiState (.neg φ)) Unit where
  Tr p _ p' := p'.1 ∈ K.step p.1 ∧ (ltlToBuchi (.neg φ)).Tr p.2 (K.label p.1) p'.2
  start := {p | p.1 ∈ K.init ∧ p.2 ∈ (ltlToBuchi (.neg φ)).start}
  accept := {p | p.2 ∈ (ltlToBuchi (.neg φ)).accept}

instance KripkeStructure.instDecidableMemStartCounterexampleNBA {S AP : Type*} [DecidableEq AP]
    (K : KripkeStructure S AP) [DecidablePred (· ∈ K.init)] (φ : Formula AP) :
    DecidablePred (· ∈ (K.counterexampleNBA φ).start) := fun p =>
  inferInstanceAs (Decidable (p.1 ∈ K.init ∧ p.2 ∈ (ltlToBuchi (.neg φ)).start))

instance KripkeStructure.instDecidableTrCounterexampleNBA {S AP : Type*} [DecidableEq AP]
    (K : KripkeStructure S AP) [∀ s, DecidablePred (· ∈ K.step s)] (φ : Formula AP)
    (p : S × LTLBuchiState (.neg φ)) (u : Unit) (p' : S × LTLBuchiState (.neg φ)) :
    Decidable ((K.counterexampleNBA φ).Tr p u p') :=
  inferInstanceAs (Decidable (p'.1 ∈ K.step p.1 ∧
    (ltlToBuchi (.neg φ)).Tr p.2 (K.label p.1) p'.2))

instance KripkeStructure.instDecidableMemAcceptCounterexampleNBA {S AP : Type*} [DecidableEq AP]
    (K : KripkeStructure S AP) (φ : Formula AP) :
    DecidablePred (· ∈ (K.counterexampleNBA φ).accept) := fun p =>
  inferInstanceAs (Decidable (p.2 ∈ (ltlToBuchi (.neg φ)).accept))

/-- Computable finite Kripke model checker (works over any `[DecidableEq AP]`). -/
@[expose] def KripkeStructure.decideModels {S AP : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq AP] (K : KripkeStructure S AP) [DecidablePred (· ∈ K.init)]
    [∀ s, DecidablePred (· ∈ K.step s)] (φ : Formula AP) : Bool :=
  !(K.counterexampleNBA φ).decideNonempty

/-- Exact soundness and completeness of Vardi–Wolper finite Kripke `LTL` model checking. -/
theorem KripkeStructure.decideModels_eq_true_iff {S AP : Type*} [Fintype S] [DecidableEq S]
    [DecidableEq AP] (K : KripkeStructure S AP) [DecidablePred (· ∈ K.init)]
    [∀ s, DecidablePred (· ∈ K.step s)] (φ : Formula AP) :
    K.decideModels φ = true ↔ K.ModelsForall φ := by
  simp only [decideModels, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    NA.Buchi.decideNonempty_eq_true_iff]
  have hce : (language (K.counterexampleNBA φ)).toSet.Nonempty ↔
      ∃ π : ℕ → S, π 0 ∈ K.init ∧ (∀ i : ℕ, π (i + 1) ∈ K.step (π i)) ∧
        ¬ φ.Models ⟨fun i => K.label (π i)⟩ 0 := by
    constructor
    · rintro ⟨_, R, ⟨h0, hstep⟩, hinf⟩
      refine ⟨fun i => (R i).1, h0.1, fun i => (hstep i).1, ?_⟩
      exact ((ltlToBuchi_omegaLang_and_card (.neg φ)).2.1 ⟨fun i => K.label (R i).1⟩).mpr
        ⟨R.map Prod.snd, ⟨h0.2, fun i => (hstep i).2⟩, hinf⟩
    · rintro ⟨π, h0, hstep, hnot⟩
      obtain ⟨r, ⟨hr0, hrstep⟩, hrinf⟩ :=
        ((ltlToBuchi_omegaLang_and_card (.neg φ)).2.1 ⟨fun i => K.label (π i)⟩).mp hnot
      exact ⟨ωSequence.const (), ⟨fun i => (π i, r i)⟩,
        ⟨⟨h0, hr0⟩, fun i => ⟨hstep i, hrstep i⟩⟩, hrinf⟩
  rw [hce]
  constructor
  · intro hnot π h0 hstep
    by_contra hnw
    exact hnot ⟨π, h0, hstep, hnw⟩
  · rintro hall ⟨π, h0, hstep, hnw⟩
    exact hnw (hall π h0 hstep)

/-! ### Part 4: `X`-free stuttering invariance and Wolper's (1983) expressiveness hierarchy -/

/-- Symmetric block-matching stuttering equivalence between infinite traces `w₁` and `w₂`. -/
@[expose] def StutterEquiv {AP : Type*} (w₁ w₂ : ωSequence (AP → Bool)) : Prop :=
  ∃ g₁ g₂ : ℕ → ℕ, StrictMono g₁ ∧ StrictMono g₂ ∧ g₁ 0 = 0 ∧ g₂ 0 = 0 ∧
    ∀ (m k₁ k₂ : ℕ), g₁ m ≤ k₁ → k₁ < g₁ (m + 1) → g₂ m ≤ k₂ → k₂ < g₂ (m + 1) → w₁ k₁ = w₂ k₂

private theorem strictMono_block_of_zero {g : ℕ → ℕ} (hg : StrictMono g) (hg0 : g 0 = 0)
    (k : ℕ) : ∃ m : ℕ, g m ≤ k ∧ k < g (m + 1) := by
  classical
  have hge : ∀ m, m ≤ g m := by
    intro m
    induction m with
    | zero => omega
    | succ m ih =>
      have := hg (show m < m + 1 from Nat.lt_succ_self m)
      omega
  have hex : ∃ m, k < g (m + 1) := ⟨k, by have := hge (k + 1); omega⟩
  have hm : k < g (Nat.find hex + 1) := Nat.find_spec hex
  cases hm_eq : Nat.find hex with
  | zero =>
    rw [hm_eq] at hm
    exact ⟨0, by omega, hm⟩
  | succ m =>
    rw [hm_eq] at hm
    have hnot : ¬ k < g (m + 1) := Nat.find_min hex (by rw [hm_eq]; exact Nat.lt_succ_self m)
    exact ⟨m + 1, not_lt.mp hnot, hm⟩

private theorem models_until_of_stutter_blocks {AP : Type*}
    {w₁ w₂ : ωSequence (AP → Bool)} {g₁ g₂ : ℕ → ℕ}
    (hg₁ : StrictMono g₁) (hg₂ : StrictMono g₂) (hg₁0 : g₁ 0 = 0) (hg₂0 : g₂ 0 = 0)
    {ψ χ : Formula AP}
    (ihψ : ∀ m k₁ k₂, g₁ m ≤ k₁ → k₁ < g₁ (m + 1) → g₂ m ≤ k₂ → k₂ < g₂ (m + 1) →
      (ψ.Models w₁ k₁ ↔ ψ.Models w₂ k₂))
    (ihχ : ∀ m k₁ k₂, g₁ m ≤ k₁ → k₁ < g₁ (m + 1) → g₂ m ≤ k₂ → k₂ < g₂ (m + 1) →
      (χ.Models w₁ k₁ ↔ χ.Models w₂ k₂))
    {m k₁ k₂ : ℕ} (h1a : g₁ m ≤ k₁) (h1b : k₁ < g₁ (m + 1))
    (h2a : g₂ m ≤ k₂) (h2b : k₂ < g₂ (m + 1))
    (hu : (ψ.until χ).Models w₁ k₁) : (ψ.until χ).Models w₂ k₂ := by
  obtain ⟨j₁, hj₁, hχj₁, hψall⟩ := hu
  obtain ⟨m', hm'a, hm'b⟩ := strictMono_block_of_zero hg₁ hg₁0 j₁
  have hmm' : m ≤ m' := by
    by_contra hlt
    have h1 : m' + 1 ≤ m := by omega
    have h2 : g₁ (m' + 1) ≤ g₁ m := hg₁.monotone h1
    omega
  by_cases heq : m' = m
  · subst heq
    exact ⟨k₂, le_rfl, (ihχ m' j₁ k₂ hm'a hm'b h2a h2b).mp hχj₁, fun _ h1 h2 => by omega⟩
  · have hlt : m < m' := by omega
    have hk₂_lt : k₂ < g₂ m' := lt_of_lt_of_le h2b (hg₂.monotone hlt)
    refine ⟨g₂ m', le_of_lt hk₂_lt,
      (ihχ m' j₁ (g₂ m') hm'a hm'b le_rfl (hg₂ (Nat.lt_succ_self m'))).mp hχj₁,
      fun t₂ ht₂a ht₂b => ?_⟩
    obtain ⟨r, hra, hrb⟩ := strictMono_block_of_zero hg₂ hg₂0 t₂
    have hmr : m ≤ r := by
      by_contra hlt'
      have h1 : g₂ (r + 1) ≤ g₂ m := hg₂.monotone (by omega)
      omega
    have hrm' : r < m' := by
      by_contra hge'
      have h1 : g₂ m' ≤ g₂ r := hg₂.monotone (by omega)
      omega
    by_cases hrm : r = m
    · subst hrm
      have hk₁_lt : k₁ < j₁ := lt_of_lt_of_le h1b (le_trans (hg₁.monotone hlt) hm'a)
      exact (ihψ r k₁ t₂ h1a h1b hra hrb).mp (hψall k₁ le_rfl hk₁_lt)
    · have hm_lt_r : m < r := by omega
      have h1 : k₁ ≤ g₁ r := le_trans (le_of_lt h1b) (hg₁.monotone hm_lt_r)
      have h2 : g₁ r < j₁ := lt_of_lt_of_le (hg₁ hrm') hm'a
      exact (ihψ r (g₁ r) t₂ le_rfl (hg₁ (Nat.lt_succ_self r)) hra hrb).mp (hψall (g₁ r) h1 h2)

/-- Lamport (1983) / Peled–Wilke stuttering invariance of `X`-free `LTL` formulas. -/
theorem Formula.models_iff_of_stutterEquiv {AP : Type*} {φ : Formula AP}
    (hX : φ.isNextFree = true) {w₁ w₂ : ωSequence (AP → Bool)} (hst : StutterEquiv w₁ w₂) :
    φ.Models w₁ 0 ↔ φ.Models w₂ 0 := by
  obtain ⟨g₁, g₂, hg₁, hg₂, hg₁0, hg₂0, hmatch⟩ := hst
  have hmain : ∀ (θ : Formula AP), θ.isNextFree = true →
      ∀ m k₁ k₂, g₁ m ≤ k₁ → k₁ < g₁ (m + 1) → g₂ m ≤ k₂ → k₂ < g₂ (m + 1) →
        (θ.Models w₁ k₁ ↔ θ.Models w₂ k₂) := by
    intro θ
    induction θ with
    | atom p =>
      intro _ m k₁ k₂ h1a h1b h2a h2b
      simp only [Formula.Models, hmatch m k₁ k₂ h1a h1b h2a h2b]
    | bot =>
      intro _ _ _ _ _ _ _ _
      exact Iff.rfl
    | neg ψ ih =>
      intro hψ m k₁ k₂ h1a h1b h2a h2b
      exact not_congr (ih hψ m k₁ k₂ h1a h1b h2a h2b)
    | next _ =>
      intro hfalse
      simp only [Formula.isNextFree, Bool.false_eq_true] at hfalse
    | and ψ χ ih₁ ih₂ =>
      intro hand m k₁ k₂ h1a h1b h2a h2b
      simp only [Formula.isNextFree, Bool.and_eq_true] at hand
      exact and_congr (ih₁ hand.1 m k₁ k₂ h1a h1b h2a h2b) (ih₂ hand.2 m k₁ k₂ h1a h1b h2a h2b)
    | «until» ψ χ ih₁ ih₂ =>
      intro hunt m k₁ k₂ h1a h1b h2a h2b
      simp only [Formula.isNextFree, Bool.and_eq_true] at hunt
      constructor
      · exact models_until_of_stutter_blocks hg₁ hg₂ hg₁0 hg₂0 (ih₁ hunt.1) (ih₂ hunt.2)
          h1a h1b h2a h2b
      · exact models_until_of_stutter_blocks hg₂ hg₁ hg₂0 hg₁0
          (fun m' a b ha hb hc hd => (ih₁ hunt.1 m' b a hc hd ha hb).symm)
          (fun m' a b ha hb hc hd => (ih₂ hunt.2 m' b a hc hd ha hb).symm)
          h2a h2b h1a h1b
  have hg1_pos : 0 < g₁ 1 := by
    rw [← hg₁0]
    exact hg₁ Nat.zero_lt_one
  have hg2_pos : 0 < g₂ 1 := by
    rw [← hg₂0]
    exact hg₂ Nat.zero_lt_one
  exact hmain φ hX 0 0 0 (by omega) hg1_pos (by omega) hg2_pos

/-- Strictly alternating trace language separating `LTL \ {X} ⊊ LTL`. -/
theorem strictlyAlternating_separates_nextFree {AP : Type*} (p : AP) :
    let alt : ωLanguage (AP → Bool) := ⟨{w | ∀ k : ℕ, w k p = decide (k % 2 = 0)}⟩
    (Formula.and (.atom p) (.always (.iff (.atom p) (.neg (.next (.atom p)))))).omegaLang = alt ∧
    ¬ ∃ φ : Formula AP, φ.isNextFree = true ∧ φ.omegaLang = alt := by
  classical
  intro alt
  constructor
  · ext w
    simp only [Formula.omegaLang, Formula.Models, Set.mem_ofPred_eq,
      (Formula.models_derived_and_until_unfold w 0 _ .bot).2.1, alt]
    have hiff : ∀ k, ((Formula.iff (.atom p) (.neg (.next (.atom p)))).Models w k) ↔
        (w k p = true ↔ w (k + 1) p ≠ true) := by
      intro k
      simp only [Formula.iff, Formula.imp, Formula.or, Formula.Models, not_and_or, not_not]
      tauto
    simp only [hiff, ge_iff_le, Nat.zero_le, forall_const]
    constructor
    · rintro ⟨h0, hstep⟩ k
      induction k with
      | zero => exact h0
      | succ k ih =>
        have hs := hstep k
        by_cases hk : k % 2 = 0
        · have h1 : w k p = true := by rw [ih, decide_eq_true hk]
          have h2 : w (k + 1) p ≠ true := hs.mp h1
          have h3 : ¬ (k + 1) % 2 = 0 := by omega
          rw [Bool.eq_false_iff.mpr h2, decide_eq_false h3]
        · have h1 : w k p = false := by rw [ih, decide_eq_false hk]
          have h2 : ¬ (w (k + 1) p ≠ true) := fun hn =>
            Bool.false_ne_true (h1.symm.trans (hs.mpr hn))
          have h3 : (k + 1) % 2 = 0 := by omega
          rw [not_not.mp h2, decide_eq_true h3]
    · intro hall
      refine ⟨hall 0, fun k => ?_⟩
      rw [hall k, hall (k + 1)]
      by_cases hk : k % 2 = 0
      · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
        simp only [decide_eq_true hk, decide_eq_false hk1, ne_eq, Bool.false_eq_true,
          not_false_eq_true]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp only [decide_eq_false hk, decide_eq_true hk1, Bool.false_eq_true, ne_eq,
          not_true_eq_false]
  · rintro ⟨φ, hX, hlang⟩
    let w₁ : ωSequence (AP → Bool) := ⟨fun k q => decide (q = p ∧ k % 2 = 0)⟩
    let w₂ : ωSequence (AP → Bool) := ⟨fun k q => decide (q = p ∧ k % 3 ≠ 2)⟩
    have hst : StutterEquiv w₁ w₂ := by
      refine ⟨id, fun m => m + (m + 1) / 2, strictMono_id, ?_, rfl, rfl,
        fun m k₁ k₂ h1a h1b h2a h2b => ?_⟩
      · intro a b hab
        dsimp only
        omega
      · funext q
        have hk₁ : k₁ = m := by dsimp only [id] at h1a h1b; omega
        subst hk₁
        dsimp only at h2a h2b
        simp only [w₁, w₂, ωSequence.get_fun]
        congr 1
        apply propext
        constructor
        · rintro ⟨rfl, hm⟩
          exact ⟨rfl, by omega⟩
        · rintro ⟨rfl, hk₂⟩
          exact ⟨rfl, by omega⟩
    have hw₁_in : w₁ ∈ alt := by
      intro k
      simp only [w₁, ωSequence.get_fun, true_and]
    have hw₁_mod : φ.Models w₁ 0 := by
      have : w₁ ∈ φ.omegaLang := hlang.symm ▸ hw₁_in
      exact this
    have hw₂_mod : φ.Models w₂ 0 := (Formula.models_iff_of_stutterEquiv hX hst).mp hw₁_mod
    have hw₂_in : w₂ ∈ alt := hlang ▸ hw₂_mod
    have h1 := hw₂_in 1
    simp only [w₂, ωSequence.get_fun] at h1
    exact Bool.false_ne_true h1.symm

/-- Punctured trace `p^n · (¬ p) · p^ω` witnessing aperiodic threshold stabilization of `LTL`. -/
@[expose] def puncturedWord {AP : Type*} [DecidableEq AP] (p : AP) (n : ℕ) :
    ωSequence (AP → Bool) :=
  ⟨fun k q => decide (q = p ∧ k ≠ n)⟩

private theorem models_shift {AP : Type*} (φ : Formula AP) (w : ωSequence (AP → Bool)) :
    ∀ i j : ℕ, φ.Models w (i + j) ↔ φ.Models (w.drop i) j := by
  induction φ with
  | atom p =>
    intro i j
    simp only [Formula.Models, ωSequence.get_drop]
  | bot =>
    intro _ _
    exact Iff.rfl
  | neg ψ ih =>
    intro i j
    exact not_congr (ih i j)
  | and ψ χ ih₁ ih₂ =>
    intro i j
    exact and_congr (ih₁ i j) (ih₂ i j)
  | next ψ ih =>
    intro i j
    have heq : i + j + 1 = i + (j + 1) := by omega
    simp only [Formula.Models, heq, ih i (j + 1)]
  | «until» ψ χ ih₁ ih₂ =>
    intro i j
    constructor
    · rintro ⟨m, hmj, hχ, hψ⟩
      refine ⟨m - i, by omega, ?_, fun k h1 h2 => ?_⟩
      · have heq : i + (m - i) = m := by omega
        exact (ih₂ i (m - i)).mp (heq.symm ▸ hχ)
      · exact (ih₁ i k).mp (hψ (i + k) (by omega) (by omega))
    · rintro ⟨m, hmj, hχ, hψ⟩
      refine ⟨i + m, by omega, (ih₂ i m).mpr hχ, fun k h1 h2 => ?_⟩
      have heq : i + (k - i) = k := by omega
      exact heq ▸ (ih₁ i (k - i)).mpr (hψ (k - i) (by omega) (by omega))

private theorem puncturedWord_shift_one {AP : Type*} [DecidableEq AP] (p : AP) (n : ℕ) :
    (puncturedWord p (n + 1)).drop 1 = puncturedWord p n := by
  ext k q
  simp only [ωSequence.get_drop, puncturedWord, ωSequence.get_fun, ne_eq, Nat.add_comm 1 k,
    Nat.add_right_cancel_iff]

/-- Non-counting threshold stabilization: `puncturedWord p n` and `puncturedWord p (n + 1)`
agree on every `φ : Formula AP` once `φ.size ≤ n`. -/
theorem models_puncturedWord_iff {AP : Type*} [DecidableEq AP] (p : AP) (φ : Formula AP)
    {n : ℕ} (hn : φ.size ≤ n) :
    φ.Models (puncturedWord p n) 0 ↔ φ.Models (puncturedWord p (n + 1)) 0 := by
  induction φ generalizing n with
  | atom q =>
    simp only [Formula.size] at hn
    have h0n : (0 : ℕ) ≠ n := by omega
    have h0n1 : (0 : ℕ) ≠ n + 1 := by omega
    simp only [Formula.Models, puncturedWord, ωSequence.get_fun, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.1, h0n1⟩, fun h => ⟨h.1, h0n⟩⟩
  | bot => exact Iff.rfl
  | neg ψ ih =>
    simp only [Formula.size] at hn
    exact not_congr (ih (by omega))
  | and ψ χ ih₁ ih₂ =>
    simp only [Formula.size] at hn
    exact and_congr (ih₁ (by omega)) (ih₂ (by omega))
  | next ψ ih =>
    simp only [Formula.size] at hn
    have hn_pos : 1 ≤ n := by have := Formula.size_pos ψ; omega
    have h1 : ψ.Models (puncturedWord p n) 1 ↔ ψ.Models (puncturedWord p (n - 1)) 0 := by
      have hsh := models_shift ψ (puncturedWord p n) 1 0
      have hpw : (puncturedWord p n).drop 1 = puncturedWord p (n - 1) := by
        have heq : n = (n - 1) + 1 := by omega
        conv_lhs => rw [heq]
        exact puncturedWord_shift_one p (n - 1)
      simpa only [Nat.add_zero, hpw] using hsh
    have h2 : ψ.Models (puncturedWord p (n + 1)) 1 ↔ ψ.Models (puncturedWord p n) 0 := by
      have hsh := models_shift ψ (puncturedWord p (n + 1)) 1 0
      simpa only [Nat.add_zero, puncturedWord_shift_one p n] using hsh
    have hstep := ih (n := n - 1) (by omega)
    have hnm : n - 1 + 1 = n := by omega
    rw [hnm] at hstep
    exact h1.trans (hstep.trans h2.symm)
  | «until» ψ χ ih₁ ih₂ =>
    simp only [Formula.size] at hn
    have hsh : (ψ.until χ).Models (puncturedWord p (n + 1)) 1 ↔
        (ψ.until χ).Models (puncturedWord p n) 0 := by
      have h := models_shift (.until ψ χ) (puncturedWord p (n + 1)) 1 0
      simpa only [Nat.add_zero, puncturedWord_shift_one p n] using h
    rw [(Formula.models_derived_and_until_unfold (puncturedWord p (n + 1)) 0 ψ χ).2.2.2,
      ← ih₂ (by omega), ← ih₁ (by omega), hsh]
    constructor
    · intro hu
      rcases (Formula.models_derived_and_until_unfold (puncturedWord p n) 0 ψ χ).2.2.2.mp hu with
        hχ | ⟨hψ, _⟩
      · exact Or.inl hχ
      · exact Or.inr ⟨hψ, hu⟩
    · rintro (hχ | ⟨_, hu⟩)
      · exact (Formula.models_derived_and_until_unfold (puncturedWord p n) 0 ψ χ).2.2.2.mpr
          (Or.inl hχ)
      · exact hu

/-- Wolper's (1983) even-position language `{w | ∀ k, w (2 * k) p = true}` (`(p · Σ)^ω`). -/
@[expose] def evenPosTrue {AP : Type*} (p : AP) : ωLanguage (AP → Bool) :=
  ⟨{w | ∀ k : ℕ, w (2 * k) p = true}⟩

/-- Two-state NBA accepting `evenPosTrue p`. -/
@[expose] def evenPosNBA {AP : Type*} (p : AP) : NA.Buchi Bool (AP → Bool) where
  Tr q σ q' := if q = true then σ p = true ∧ q' = false else q' = true
  start := {q | q = true}
  accept := {q | q = true}

/-- Wolper's (1983) strict expressiveness separation `LTL ⊊ ω-Regular (NBA)`. -/
theorem wolper_evenPosTrue_not_ltl_definable {AP : Type*} (p : AP) :
    language (evenPosNBA p) = evenPosTrue p ∧
    (evenPosTrue p).IsRegular ∧
    ¬ ∃ φ : Formula AP, φ.omegaLang = evenPosTrue p := by
  classical
  have heq : language (evenPosNBA p) = evenPosTrue p := by
    ext w
    constructor
    · rintro ⟨r, ⟨h0, hstep⟩, _⟩ k
      have hr : ∀ t : ℕ, r t = decide (t % 2 = 0) := by
        intro t
        induction t with
        | zero => exact h0
        | succ t ih =>
          have hs := hstep t
          simp only [evenPosNBA, ih] at hs
          by_cases ht : t % 2 = 0
          · have ht1 : ¬ (t + 1) % 2 = 0 := by omega
            simp only [decide_eq_true ht, ↓reduceIte] at hs
            rw [hs.2, decide_eq_false ht1]
          · have ht1 : (t + 1) % 2 = 0 := by omega
            simp only [decide_eq_false ht, Bool.false_eq_true, ↓reduceIte] at hs
            rw [hs, decide_eq_true ht1]
      have hs := hstep (2 * k)
      have hmod : (2 * k) % 2 = 0 := by omega
      simp only [evenPosNBA, hr (2 * k), decide_eq_true hmod, ↓reduceIte] at hs
      exact hs.1
    · intro heven
      refine ⟨⟨fun t => decide (t % 2 = 0)⟩, ⟨rfl, fun t => ?_⟩,
        frequently_atTop.mpr fun N => ?_⟩
      · simp only [evenPosNBA, ωSequence.get_fun]
        by_cases ht : t % 2 = 0
        · have ht1 : ¬ (t + 1) % 2 = 0 := by omega
          simp only [decide_eq_true ht, decide_eq_false ht1, ↓reduceIte, and_true]
          have heq_t : t = 2 * (t / 2) := by omega
          rw [heq_t]
          exact heven (t / 2)
        · have ht1 : (t + 1) % 2 = 0 := by omega
          simp only [decide_eq_false ht, decide_eq_true ht1, Bool.false_eq_true, ↓reduceIte]
      · refine ⟨2 * N, by omega, ?_⟩
        have hmod : (2 * N) % 2 = 0 := by omega
        simp only [evenPosNBA, ωSequence.get_fun, Set.mem_ofPred_eq, decide_eq_true hmod]
  refine ⟨heq, ⟨Bool, inferInstance, evenPosNBA p, heq⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have h1 : puncturedWord p (2 * φ.size + 1) ∈ evenPosTrue p := by
    intro k
    have hne : 2 * k ≠ 2 * φ.size + 1 := by omega
    simp only [puncturedWord, ωSequence.get_fun, decide_eq_true_eq]
    exact ⟨trivial, hne⟩
  have h2 : φ.Models (puncturedWord p (2 * φ.size + 1)) 0 := by
    rw [← hφ] at h1
    exact h1
  have h3 : φ.Models (puncturedWord p (2 * φ.size)) 0 :=
    (models_puncturedWord_iff p φ (by omega : φ.size ≤ 2 * φ.size)).mpr h2
  have h4 : puncturedWord p (2 * φ.size) ∈ evenPosTrue p := by
    rw [← hφ]
    exact h3
  have h5 := h4 φ.size
  simp only [puncturedWord, ωSequence.get_fun, ne_eq, not_true_eq_false, and_false, decide_false,
    Bool.false_eq_true] at h5

end Cslib.Logic.LTL
