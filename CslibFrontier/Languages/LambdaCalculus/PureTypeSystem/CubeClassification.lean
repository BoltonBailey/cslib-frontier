/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.LambdaCube

import Cslib.Foundations.Relation.Confluence
import Cslib.Foundations.Relation.Termination
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Confluence
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Conversion
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Generation
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.SubjectReduction
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.Substitution
import CslibFrontier.Languages.LambdaCalculus.PureTypeSystem.TypingUniqueness

/-!
# Classification, kind spines, and erasure skeletons for the lambda cube

Every corner of the lambda cube shares the sort axiom `star : box` and product rules
`(s₁, s₂, s₂)`. Hence `box` is untypable, every derivable kind is a product spine ending in
`star`, and every typable term lies in one of three beta-conversion-disjoint strata: kinds, type
constructors, or objects. We also define computable classifiers (`isKindHead`, `isConstructor`) and
kind-erasure skeletons (`KindSkel`, `skel`, `inferKind`) proved sound across all eight corners.

## Main definitions

* `IsKindForm`: syntactic spine of a lambda-cube kind: a nested product ending in `star`.
* `IsKind`, `IsConstructor`, `IsObject`: the three typing strata at a lambda-cube corner.
* `isKindHead`, `isConstructor`: total computable classifiers for kind spines and type constructors.
* `KindSkel`, `skel`, `inferKind`: simple-type kind skeletons, term-dependency erasure, and
  computable kind-skeleton inference.

## Main results

* `Cube.not_typing_box`, `Cube.conv_to_sort`, `Cube.sort_type_eq_box`, `Cube.pi_sort_eq`:
  top-sort exclusion and sort/product inversion across the lambda cube.
* `Cube.typing_box_isKindForm`, `isKindHead_eq_true_iff`: exact syntactic characterization of
  derivable kinds.
* `Cube.classify`, `Cube.not_conv_kind_constructor`, `Cube.not_conv_kind_object`,
  `Cube.not_conv_constructor_object`: three-stratum classification and pairwise beta-conversion
  disjointness.
* `Cube.isKindHead_eq_true_of_kind`, `Cube.isKind_of_isKindForm`,
  `Cube.isKindHead_eq_false_of_sorted_type`, `Cube.isKindHead_eq_false_of_type`,
  `Cube.isKindHead_conv`: soundness and conversion invariance of `isKindHead`.
* `Cube.isConstructor_eq_true`, `Cube.isConstructor_eq_false_of_kind`,
  `Cube.isConstructor_eq_false_of_object`: soundness of `isConstructor` across all three strata.
* `Cube.skel_instantiate`, `Cube.skel_beta`, `Cube.skel_red`, `Cube.skel_conv`,
  `Cube.inferKind_eq_skel`: invariance of kind-erasure skeletons under instantiation and beta
  conversion, and soundness of `inferKind`.

## References

* [Barendregt1992], §5.1–§5.2, develops the lambda cube, kind structure, and stratification of
  typable terms.
* [Geuvers1994] uses kind-erasure skeletons in strong normalization for the calculus of
  constructions (`Cube.lambdaC`).
-/

public section

namespace Cslib.LambdaCalculus.PureTypeSystem

universe u

private theorem red_of_conv_sort {S : Type u} {t : Term S} {s : S}
    (h : Conv t (.sort s)) : Red t (.sort s) := by
  obtain ⟨_, ht, hs⟩ := beta_confluent.to_churchRosser h
  cases (normal_sort s).reflTransGen_eq hs
  exact ht

private theorem lookup_sorted {S : Type u} {P : Specification S} {Γ : List (Term S)}
    {n : Nat} {A : Term S} (hΓ : WellFormed P Γ) (hl : Lookup Γ n A) :
    ∃ s, Typing P Γ A (.sort s) := by
  induction hl with
  | here =>
      cases hΓ with
      | cons _ hA => exact ⟨_, hA.weaken hA⟩
  | there _ ih =>
      cases hΓ with
      | cons hΓ hD =>
          obtain ⟨_, hs⟩ := ih hΓ
          exact ⟨_, hs.weaken hD⟩

private theorem lookup_getElem?_rename {S : Type u} {Γ : List (Term S)} {n : Nat} {A : Term S}
    (hl : Lookup Γ n A) : ∃ A₀ ρ, Γ[n]? = some A₀ ∧ A = A₀.rename ρ := by
  induction hl with
  | @here _ A => exact ⟨A, Nat.succ, rfl, rfl⟩
  | there _ ih =>
      obtain ⟨A₀, ρ, hget, rfl⟩ := ih
      exact ⟨A₀, Nat.succ ∘ ρ, hget, Term.rename_rename Nat.succ ρ A₀⟩

/-! ### Kind spines, strata, computable classifiers, and erasure skeletons -/

/-- Syntactic spine of a lambda-cube kind: a nested dependent product ending in `star`. -/
inductive IsKindForm : Term CubeSort → Prop
  /-- The sort of types is a kind form. -/
  | star : IsKindForm (.sort .star)
  /-- A dependent product whose codomain is a kind form is a kind form. -/
  | pi {A B : Term CubeSort} : IsKindForm B → IsKindForm (.pi A B)

/-- A term is a kind at corner `C` when it inhabits `box`. -/
@[expose] def IsKind (C : Cube) (Γ : List (Term CubeSort)) (t : Term CubeSort) : Prop :=
  Typing C.specification Γ t (.sort .box)

/-- A term is a type constructor at corner `C` when it inhabits a kind. -/
@[expose] def IsConstructor (C : Cube) (Γ : List (Term CubeSort)) (t : Term CubeSort) : Prop :=
  ∃ K, Typing C.specification Γ t K ∧ Typing C.specification Γ K (.sort .box)

/-- A term is an object at corner `C` when it inhabits a type of sort `star`. -/
@[expose] def IsObject (C : Cube) (Γ : List (Term CubeSort)) (t : Term CubeSort) : Prop :=
  ∃ T, Typing C.specification Γ t T ∧ Typing C.specification Γ T (.sort .star)

/-- Decidable syntactic check for whether a term has a kind spine ending in `star`. -/
@[expose] def isKindHead : Term CubeSort → Bool
  | .sort .star => true
  | .pi _ B => isKindHead B
  | _ => false

/-- Computably classify whether a term in context `Γ` is a type constructor. -/
@[expose] def isConstructor (Γ : List (Term CubeSort)) : Term CubeSort → Bool
  | .sort _ => false
  | .bvar n => match Γ[n]? with | some A => isKindHead A | none => false
  | .pi _ B => !isKindHead B
  | .lam A b => isConstructor (A :: Γ) b
  | .app f _ => isConstructor Γ f

/-- Simple-type skeleton obtained by erasing term-level dependencies from a lambda-cube kind. -/
inductive KindSkel where
  /-- The base skeleton corresponding to `star`. -/
  | star
  /-- A higher-order kind arrow corresponding to a constructor-domain product. -/
  | arrow : KindSkel → KindSkel → KindSkel
  deriving DecidableEq

/-- Erase term-level dependencies from a kind into its simple-type skeleton. -/
@[expose] def skel : Term CubeSort → KindSkel
  | .pi A B => if isKindHead A then .arrow (skel A) (skel B) else skel B
  | _ => .star

/-- Computably infer the kind skeleton of a constructor in context `Γ`. -/
@[expose] def inferKind (Γ : List (Term CubeSort)) : Term CubeSort → KindSkel
  | .bvar n => match Γ[n]? with | some A => skel A | none => .star
  | .lam A b =>
      if isKindHead A then .arrow (skel A) (inferKind (A :: Γ) b) else inferKind (A :: Γ) b
  | .app f a =>
      if isConstructor Γ a then
        match inferKind Γ f with | .arrow _ κ => κ | .star => .star
      else inferKind Γ f
  | _ => .star

section RawLemmas

variable {K : Term CubeSort} {σ : Nat → Term CubeSort}

/-- A term passes `isKindHead` if and only if it has a kind spine (`IsKindForm`). -/
theorem isKindHead_eq_true_iff : isKindHead K = true ↔ IsKindForm K := by
  refine ⟨?_, ?_⟩
  · intro h
    induction K with
    | sort s =>
        cases s with
        | star => exact .star
        | box => cases h
    | bvar _ | app _ _ | lam _ _ => cases h
    | pi _ _ _ ihB => exact .pi (ihB h)
  · intro h
    induction h with
    | star => rfl
    | pi _ ih => exact ih

/-- Renaming preserves `isKindHead`. -/
theorem isKindHead_rename (ρ : Nat → Nat) (t : Term CubeSort) :
    isKindHead (t.rename ρ) = isKindHead t := by
  induction t generalizing ρ with
  | sort s => cases s <;> rfl
  | bvar _ | app _ _ | lam _ _ => rfl
  | pi _ _ _ ihB => exact ihB (Term.liftRen ρ)

private theorem isKindHead_liftSub (hσ : ∀ n, isKindHead (σ n) = false) :
    ∀ n, isKindHead (Term.liftSub σ n) = false
  | 0 => rfl
  | n + 1 => by simpa only [Term.liftSub_succ, isKindHead_rename] using hσ n

/-- Any substitution mapping variables to non-kind terms preserves `isKindHead` on all terms. -/
theorem isKindHead_subst_eq (t : Term CubeSort) (hσ : ∀ n, isKindHead (σ n) = false) :
    isKindHead (t.subst σ) = isKindHead t := by
  induction t generalizing σ with
  | sort s => cases s <;> rfl
  | bvar n => exact hσ n
  | app _ _ | lam _ _ => rfl
  | pi _ _ _ ihB => exact ihB (isKindHead_liftSub hσ)

/-- Renaming preserves kind-erasure skeletons. -/
theorem skel_rename (ρ : Nat → Nat) (t : Term CubeSort) : skel (t.rename ρ) = skel t := by
  induction t generalizing ρ with
  | sort _ | bvar _ | app _ _ | lam _ _ => rfl
  | pi _ _ ihA ihB =>
      simp only [Term.rename, skel, isKindHead_rename, ihA ρ, ihB (Term.liftRen ρ)]

/-- Any substitution of non-kind terms preserves the skeleton of a kind spine. -/
theorem skel_subst_of_isKindForm (hK : IsKindForm K) (hσ : ∀ n, isKindHead (σ n) = false) :
    skel (K.subst σ) = skel K := by
  induction K generalizing σ with
  | sort _ =>
      cases hK
      rfl
  | bvar _ | app _ _ | lam _ _ => cases hK
  | pi A _ ihA ihB =>
      cases hK with
      | pi hB =>
          simp only [Term.subst, skel, isKindHead_subst_eq A hσ]
          split
          · next hA =>
              rw [ihA (isKindHead_eq_true_iff.mp hA) hσ, ihB hB (isKindHead_liftSub hσ)]
          · exact ihB hB (isKindHead_liftSub hσ)

end RawLemmas

/-! ### Stratification, classifier soundness, and kind-erasure skeletons -/

namespace Cube

variable {Γ Γ₁ Γ₂ : List (Term CubeSort)}
  {t t₁ t₂ A B K K' K₁ K₂ T : Term CubeSort} {s : CubeSort}

/-- The top sort `box` is untypable at every corner of the lambda cube. -/
theorem not_typing_box {C : Cube} : ¬ Typing C.specification Γ (.sort .box) A := fun h => by
  cases h.generation with
  | sort ha _ => exact CubeSort.noConfusion ha.1

private theorem eq_box_of_conv_box {C : Cube}
    (h : Typing C.specification Γ t A) (hc : Conv A (.sort .box)) : A = .sort .box := by
  rcases h.type_correct with ⟨_, rfl⟩ | ⟨_, hA⟩
  · cases conv_sort_iff.mp hc
    rfl
  · exact (not_typing_box (hA.subject_reduction_star (red_of_conv_sort hc))).elim

/-- Any term whose type converts to a sort (including `box`) can be typed directly at that sort. -/
theorem conv_to_sort {C : Cube} (h : Typing C.specification Γ t A) (hc : Conv A (.sort s)) :
    Typing C.specification Γ t (.sort s) := by
  cases s with
  | star => exact .conv h (h.wellFormed.sort ⟨rfl, rfl⟩) hc
  | box => exact eq_box_of_conv_box h hc ▸ h

/-- Any derivable sort in the lambda cube is `star`, and its type is literally `box`. -/
theorem sort_type_eq_box {C : Cube} (h : Typing C.specification Γ (.sort s) A) :
    s = .star ∧ A = .sort .box := by
  cases h.generation with
  | sort ha hc =>
      rcases ha with ⟨rfl, rfl⟩
      exact ⟨rfl, eq_box_of_conv_box h hc⟩

/-- A sorted dependent product has the same sort as its codomain, witnessing a cube rule. -/
theorem pi_sort_eq {C : Cube} (h : Typing C.specification Γ (.pi A B) (.sort s)) :
    ∃ s₁, Typing C.specification Γ A (.sort s₁) ∧
      Typing C.specification (A :: Γ) B (.sort s) ∧ C.specification.rule s₁ s s := by
  cases h.generation with
  | pi hA hB hr hc =>
      cases conv_sort_iff.mp hc
      cases hr.1
      exact ⟨_, hA, hB, hr⟩

private theorem sort_eq_of_conv {C : Cube} {s₁ s₂ : CubeSort}
    (h₁ : Typing C.specification Γ A (.sort s₁)) (h₂ : Typing C.specification Γ B (.sort s₂))
    (hc : Conv A B) : s₁ = s₂ := by
  obtain ⟨_, h₁c, h₂c⟩ := beta_confluent.to_churchRosser hc
  exact conv_sort_iff.mp
    (Typing.unique C.functional (h₁.subject_reduction_star h₁c) (h₂.subject_reduction_star h₂c))

/-- Every derivable kind in the lambda cube has the exact syntactic spine `IsKindForm`. -/
theorem typing_box_isKindForm {C : Cube} (h : Typing C.specification Γ K (.sort .box)) :
    IsKindForm K := by
  induction K generalizing Γ with
  | sort _ =>
      obtain ⟨rfl, _⟩ := sort_type_eq_box h
      exact .star
  | bvar _ =>
      cases h.generation with
      | bvar hl hc =>
          obtain ⟨_, hA⟩ := lookup_sorted h.wellFormed hl
          exact (not_typing_box
            (hA.subject_reduction_star (red_of_conv_sort (.symm _ _ hc)))).elim
  | app _ _ _ _ =>
      cases h.generation with
      | app hf ha hc =>
          rcases hf.type_correct with ⟨_, hs⟩ | ⟨_, hpi⟩
          · cases hs
          · obtain ⟨_, _, hB, _⟩ := pi_sort_eq hpi
            exact (not_typing_box
              ((hB.instantiate ha).subject_reduction_star (red_of_conv_sort (.symm _ _ hc)))).elim
  | lam _ _ _ _ =>
      cases h.generation with
      | lam _ _ _ _ hc => exact (not_conv_sort_pi CubeSort.box _ _ hc).elim
  | pi _ _ _ ihB =>
      obtain ⟨_, _, hB, _⟩ := pi_sort_eq h
      exact .pi (ihB hB)

/-- Every well-typed lambda-cube term is a kind, a type constructor, or an object. -/
theorem classify {C : Cube} (h : Typing C.specification Γ t A) :
    IsKind C Γ t ∨ IsConstructor C Γ t ∨ IsObject C Γ t := by
  rcases h.type_correct with ⟨s, rfl⟩ | ⟨s, hA⟩
  · cases s with
    | star => exact .inr (.inl ⟨.sort .star, h, h.wellFormed.sort ⟨rfl, rfl⟩⟩)
    | box => exact .inl h
  · cases s with
    | star => exact .inr (.inr ⟨A, h, hA⟩)
    | box => exact .inr (.inl ⟨A, h, hA⟩)

private theorem not_kind_of_sorted_type {C : Cube} (hK : IsKind C Γ t)
    (htA : Typing C.specification Γ t A) (hA : Typing C.specification Γ A (.sort s)) : False :=
  not_typing_box
    (hA.subject_reduction_star (red_of_conv_sort (.symm _ _ (Typing.unique C.functional hK htA))))

/-- Every derivable kind passes `isKindHead`. -/
theorem isKindHead_eq_true_of_kind {C : Cube} (h : Typing C.specification Γ K (.sort .box)) :
    isKindHead K = true := isKindHead_eq_true_iff.mpr (typing_box_isKindForm h)

/-- Any well-typed term with a kind spine is a kind. -/
theorem isKind_of_isKindForm {C : Cube} (h : Typing C.specification Γ t A)
    (hK : IsKindForm t) : IsKind C Γ t := by
  induction hK generalizing Γ A with
  | star =>
      cases (sort_type_eq_box h).2
      exact h
  | pi _ ih =>
      cases h.generation with
      | pi _ hE hr hc =>
          cases conv_sort_iff.mp (Typing.unique C.functional hE (ih hE))
          cases hr.1
          exact conv_to_sort h hc

/-- Any term whose type is itself sorted (hence a constructor or an object) fails `isKindHead`. -/
theorem isKindHead_eq_false_of_sorted_type {C : Cube}
    (htA : Typing C.specification Γ t A) (hA : Typing C.specification Γ A (.sort s)) :
    isKindHead t = false := by
  cases hk : isKindHead t with
  | false => rfl
  | true =>
      exact (not_kind_of_sorted_type
        (isKind_of_isKindForm htA (isKindHead_eq_true_iff.mp hk)) htA hA).elim

/-- Every derivable type of sort `star` fails `isKindHead`. -/
theorem isKindHead_eq_false_of_type {C : Cube} (h : Typing C.specification Γ T (.sort .star)) :
    isKindHead T = false :=
  isKindHead_eq_false_of_sorted_type h (h.wellFormed.sort ⟨rfl, rfl⟩)

private theorem isKindHead_eq_of_sort {C : Cube} (h : Typing C.specification Γ A (.sort s)) :
    isKindHead A = decide (s = .box) := by
  cases s with
  | star => exact isKindHead_eq_false_of_type h
  | box => exact isKindHead_eq_true_of_kind h

/-- Beta-convertible well-typed terms have the same `isKindHead` classification, even across
distinct lambda-cube corners and contexts. -/
theorem isKindHead_conv {C₁ C₂ : Cube}
    (h₁ : Typing C₁.specification Γ₁ t₁ A) (h₂ : Typing C₂.specification Γ₂ t₂ B)
    (hc : Conv t₁ t₂) : isKindHead t₁ = isKindHead t₂ := by
  obtain ⟨_, h₁u, h₂u⟩ := beta_confluent.to_churchRosser hc
  have hred : ∀ {C : Cube} {Γ t u T}, Typing C.specification Γ t T → Red t u →
      isKindHead t = isKindHead u := by
    intro C Γ t u T ht hru
    rcases ht.type_correct with ⟨s, rfl⟩ | ⟨_, hT⟩
    · rw [isKindHead_eq_of_sort ht, isKindHead_eq_of_sort (ht.subject_reduction_star hru)]
    · rw [isKindHead_eq_false_of_sorted_type ht hT,
        isKindHead_eq_false_of_sorted_type (ht.subject_reduction_star hru) hT]
  exact (hred h₁ h₁u).trans (hred h₂ h₂u).symm

/-- No kind is beta-convertible to a type constructor. -/
theorem not_conv_kind_constructor {C : Cube} (hK : IsKind C Γ K) (hC : IsConstructor C Γ t) :
    ¬ Conv K t := fun hc => by
  rcases hC with ⟨_, htK', hK'box⟩
  have h := isKindHead_conv hK htK' hc
  rw [isKindHead_eq_true_of_kind hK, isKindHead_eq_false_of_sorted_type htK' hK'box] at h
  cases h

/-- No kind is beta-convertible to an object. -/
theorem not_conv_kind_object {C : Cube} (hK : IsKind C Γ K) (hO : IsObject C Γ t) : ¬ Conv K t :=
  fun hc => by
    rcases hO with ⟨_, htT, hTstar⟩
    have h := isKindHead_conv hK htT hc
    rw [isKindHead_eq_true_of_kind hK, isKindHead_eq_false_of_sorted_type htT hTstar] at h
    cases h

/-- No type constructor is beta-convertible to an object. -/
theorem not_conv_constructor_object {C : Cube} (hC : IsConstructor C Γ t₁)
    (hO : IsObject C Γ t₂) : ¬ Conv t₁ t₂ := fun hc => by
  obtain ⟨_, h₁u, h₂u⟩ := beta_confluent.to_churchRosser hc
  rcases hC with ⟨_, h₁K, hKbox⟩
  rcases hO with ⟨_, h₂T, hTstar⟩
  have hKT := Typing.unique C.functional
    (h₁K.subject_reduction_star h₁u) (h₂T.subject_reduction_star h₂u)
  exact CubeSort.noConfusion (sort_eq_of_conv hKbox hTstar hKT)

private theorem isConstructor_eq_of_sorted_type {C : Cube}
    (ht : Typing C.specification Γ t A) (hA : Typing C.specification Γ A (.sort s)) :
    isConstructor Γ t = decide (s = .box) := by
  induction t generalizing Γ A with
  | sort _ => exact (not_typing_box ((sort_type_eq_box ht).2 ▸ hA)).elim
  | bvar _ =>
      cases ht.generation with
      | bvar hl hc =>
          obtain ⟨_, hB⟩ := lookup_sorted ht.wellFormed hl
          cases sort_eq_of_conv hA hB hc
          obtain ⟨B₀, ρ, hget, rfl⟩ := lookup_getElem?_rename hl
          simp only [isConstructor, hget]
          rw [← isKindHead_rename ρ B₀]
          exact isKindHead_eq_of_sort hB
  | pi _ _ _ _ =>
      cases ht.generation with
      | pi _ hE hr hc =>
          cases hr.1
          obtain ⟨rfl, hbox⟩ := sort_type_eq_box (hA.subject_reduction_star (red_of_conv_sort hc))
          cases hbox
          simp only [isConstructor, isKindHead_eq_false_of_type hE]
          rfl
  | lam _ _ _ ihb =>
      cases ht.generation with
      | lam hD hE hr hb hc =>
          cases sort_eq_of_conv hA (.pi hD hE hr) hc
          cases hr.1
          exact ihb hb hE
  | app _ _ ihf _ =>
      cases ht.generation with
      | app hf ha hc =>
          rcases hf.type_correct with ⟨_, hs⟩ | ⟨_, hpi⟩
          · cases hs
          · obtain ⟨_, _, hB, _⟩ := pi_sort_eq hpi
            cases sort_eq_of_conv hA (hB.instantiate ha) hc
            exact ihf hf hpi

/-- Every derivable type constructor satisfies `isConstructor Γ t = true`. -/
theorem isConstructor_eq_true {C : Cube} : IsConstructor C Γ t → isConstructor Γ t = true
  | ⟨_, ht, hK⟩ => isConstructor_eq_of_sorted_type ht hK

/-- Every derivable kind satisfies `isConstructor Γ t = false`. -/
theorem isConstructor_eq_false_of_kind {C : Cube} (h : IsKind C Γ t) :
    isConstructor Γ t = false := by
  cases typing_box_isKindForm h with
  | star => rfl
  | pi hB => simp only [isConstructor, isKindHead_eq_true_iff.mpr hB, Bool.not_true]

/-- Every derivable object satisfies `isConstructor Γ t = false`. -/
theorem isConstructor_eq_false_of_object {C : Cube} : IsObject C Γ t → isConstructor Γ t = false
  | ⟨_, ht, hT⟩ => isConstructor_eq_of_sorted_type ht hT

/-- Instantiating a derivable kind with a well-typed argument preserves its skeleton. -/
theorem skel_instantiate {C : Cube} {a : Term CubeSort}
    (hK : Typing C.specification (A :: Γ) K (.sort .box)) (ha : Typing C.specification Γ a A) :
    skel (K.instantiate a) = skel K := by
  refine skel_subst_of_isKindForm (typing_box_isKindForm hK) fun n => ?_
  cases n with
  | zero =>
      cases hK.wellFormed with
      | cons _ hA => exact isKindHead_eq_false_of_sorted_type ha hA
  | succ _ => rfl

/-- Single beta reduction steps preserve the skeleton of every derivable kind. -/
theorem skel_beta {C : Cube} (hK : Typing C.specification Γ K (.sort .box)) (hb : Beta K K') :
    skel K' = skel K := by
  induction K generalizing Γ K' with
  | sort _ => cases hb
  | bvar _ | app _ _ | lam _ _ => cases typing_box_isKindForm hK
  | pi _ _ ihA ihB =>
      obtain ⟨s₁, hA, hB, _⟩ := pi_sort_eq hK
      cases hb with
      | piDomain hstep =>
          have hA' := hA.subject_reduction hstep
          simp only [skel, isKindHead_eq_of_sort hA, isKindHead_eq_of_sort hA']
          cases s₁ with
          | star => rfl
          | box => simp only [ihA hA hstep]
      | piBody hstep => simp only [skel, ihB hB hstep]

/-- Multistep beta reduction preserves the skeleton of every derivable kind. -/
theorem skel_red {C : Cube} (hK : Typing C.specification Γ K (.sort .box)) (hr : Red K K') :
    skel K' = skel K := by
  induction hr with
  | refl => rfl
  | tail hred hs ih => exact (skel_beta (hK.subject_reduction_star hred) hs).trans ih

/-- Beta-convertible derivable kinds have identical kind-erasure skeletons, even across distinct
lambda-cube corners and contexts. -/
theorem skel_conv {C₁ C₂ : Cube} (hK₁ : Typing C₁.specification Γ₁ K₁ (.sort .box))
    (hK₂ : Typing C₂.specification Γ₂ K₂ (.sort .box)) (hc : Conv K₁ K₂) : skel K₁ = skel K₂ := by
  obtain ⟨_, h₁, h₂⟩ := beta_confluent.to_churchRosser hc
  exact (skel_red hK₁ h₁).symm.trans (skel_red hK₂ h₂)

/-- For every derivable type constructor, `inferKind` recovers the skeleton of its kind. -/
theorem inferKind_eq_skel {C : Cube}
    (ht : Typing C.specification Γ t K) (hK : Typing C.specification Γ K (.sort .box)) :
    inferKind Γ t = skel K := by
  induction t generalizing Γ K with
  | sort _ => exact (not_typing_box ((sort_type_eq_box ht).2 ▸ hK)).elim
  | bvar _ =>
      cases ht.generation with
      | bvar hl hc =>
          obtain ⟨_, hA⟩ := lookup_sorted ht.wellFormed hl
          cases sort_eq_of_conv hK hA hc
          obtain ⟨A₀, ρ, hget, rfl⟩ := lookup_getElem?_rename hl
          simp only [inferKind, hget]
          rw [← skel_rename ρ A₀]
          exact (skel_conv hK hA hc).symm
  | pi _ _ _ _ =>
      cases ht.generation with
      | pi _ _ hr hc =>
          cases hr.1
          obtain ⟨rfl, _⟩ := sort_type_eq_box (hK.subject_reduction_star (red_of_conv_sort hc))
          exact (skel_conv hK (hK.wellFormed.sort ⟨rfl, rfl⟩) hc).symm
  | lam _ _ _ ihb =>
      cases ht.generation with
      | lam hA hB hr hb hc =>
          cases sort_eq_of_conv hK (.pi hA hB hr) hc
          cases hr.1
          rw [skel_conv hK (.pi hA hB hr) hc]
          simp only [inferKind, skel, ihb hb hB]
  | app _ _ ihf _ =>
      cases ht.generation with
      | app hf ha hc =>
          rcases hf.type_correct with ⟨_, hs⟩ | ⟨_, hpi⟩
          · cases hs
          · obtain ⟨s₁, hA, hB, _⟩ := pi_sort_eq hpi
            cases sort_eq_of_conv hK (hB.instantiate ha) hc
            rw [skel_conv hK (hB.instantiate ha) hc, skel_instantiate hB ha]
            cases s₁ with
            | star =>
                simp only [inferKind, isConstructor_eq_false_of_object ⟨_, ha, hA⟩,
                  Bool.false_eq_true, ↓reduceIte, ihf hf hpi, skel, isKindHead_eq_false_of_type hA]
            | box =>
                simp only [inferKind, isConstructor_eq_true ⟨_, ha, hA⟩, ↓reduceIte, ihf hf hpi,
                  skel, isKindHead_eq_true_of_kind hA]

end Cube

/-! ### Non-vacuity sanity checks -/

private example :
    isKindHead (.sort .star) = true ∧ isConstructor [.sort .star] Cube.identityType = true ∧
      isConstructor [.sort .star] Cube.identity = false ∧
      ¬ Conv (.sort CubeSort.star) (.lam (.sort CubeSort.star) (.bvar 0)) := by
  have hs : Typing Cube.lambdaArrow.specification [] (.sort .star) (.sort .box) := .sort ⟨rfl, rfl⟩
  have hA := Typing.var hs
  have hIdT : Typing Cube.lambdaArrow.specification [.sort .star] Cube.identityType (.sort .star) :=
    .pi hA (.weaken hA hA) ⟨rfl, trivial⟩
  have hsC : Typing Cube.lambdaC.specification [] (.sort .star) (.sort .box) := .sort ⟨rfl, rfl⟩
  have hK : Typing Cube.lambdaC.specification [] (.pi (.sort .star) (.sort .star)) (.sort .box) :=
    .pi hsC (hsC.weaken hsC) ⟨rfl, rfl⟩
  have hOp : Typing Cube.lambdaC.specification []
      (.lam (.sort .star) (.bvar 0)) (.pi (.sort .star) (.sort .star)) :=
    .lam hsC (hsC.weaken hsC) ⟨rfl, rfl⟩ (.var hsC)
  exact ⟨Cube.isKindHead_eq_true_of_kind hs,
    Cube.isConstructor_eq_true ⟨.sort .star, hIdT, hs.weaken hs⟩,
    Cube.isConstructor_eq_false_of_object ⟨Cube.identityType, Cube.identity_typing _, hIdT⟩,
    Cube.not_conv_kind_constructor hsC ⟨_, hOp, hK⟩⟩

private example :
    let Γ : List (Term CubeSort) := [.bvar 0, .sort .star]
    let fam : Term CubeSort := .lam (.bvar 1) (.lam (.sort .star) (.bvar 0))
    isConstructor Γ (.bvar 0) = false ∧
      inferKind Γ (.app fam (.bvar 0)) = .arrow .star .star ∧
      isConstructor Γ (.bvar 1) = true ∧
      inferKind Γ (.app (.app fam (.bvar 0)) (.bvar 1)) = .star := by
  have hs : Typing Cube.lambdaC.specification [] (.sort .star) (.sort .box) := .sort ⟨rfl, rfl⟩
  have hA := Typing.var hs
  have hK : Typing Cube.lambdaC.specification [] (.pi (.sort .star) (.sort .star)) (.sort .box) :=
    .pi hs (hs.weaken hs) ⟨rfl, rfl⟩
  have hOp : Typing Cube.lambdaC.specification []
      (.lam (.sort .star) (.bvar 0)) (.pi (.sort .star) (.sort .star)) :=
    .lam hs (hs.weaken hs) ⟨rfl, rfl⟩ (.var hs)
  have hK₂ := (hK.weaken hs).weaken hA
  have hOp₂ := (hOp.weaken hs).weaken hA
  have hFam : Typing Cube.lambdaC.specification [.sort .star]
      (.lam (.bvar 0) (.lam (.sort .star) (.bvar 0)))
      (.pi (.bvar 0) (.pi (.sort .star) (.sort .star))) :=
    .lam hA hK₂ ⟨rfl, rfl⟩ hOp₂
  have hx := Typing.var hA
  have hA₂ := hA.weaken hA
  have hAppObj : Typing Cube.lambdaC.specification [.bvar 0, .sort .star]
      (.app (.lam (.bvar 1) (.lam (.sort .star) (.bvar 0))) (.bvar 0))
      (.pi (.sort .star) (.sort .star)) :=
    .app (hFam.weaken hA) hx
  have hAppCon : Typing Cube.lambdaC.specification [.bvar 0, .sort .star]
      (.app (.app (.lam (.bvar 1) (.lam (.sort .star) (.bvar 0))) (.bvar 0)) (.bvar 1))
      (.sort .star) :=
    .app hAppObj hA₂
  exact ⟨Cube.isConstructor_eq_false_of_object ⟨.bvar 1, hx, hA₂⟩,
    Cube.inferKind_eq_skel hAppObj hK₂,
    Cube.isConstructor_eq_true ⟨.sort .star, hA₂, (hs.weaken hs).weaken hA⟩,
    Cube.inferKind_eq_skel hAppCon ((hs.weaken hs).weaken hA)⟩

end Cslib.LambdaCalculus.PureTypeSystem
