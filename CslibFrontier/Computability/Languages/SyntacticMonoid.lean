/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (additions to `Cslib/Computability/Languages/SyntacticMonoid.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Computability.Languages.LanguageHom
public import Cslib.Computability.Languages.SyntacticMonoid
public import CslibFrontier.Foundations.Computability.MyhillNerodeMinimalDFAAndSyntacticMonoid
public import Mathlib.Computability.MyhillNerode

/-!
# Syntactic monoid recognition, division, quotients, and alphabet changes

Extends CSLib's `Language.SyntacticMonoid` (`Cslib.Computability.Languages.SyntacticMonoid`) with
the core `A*` monoid-recognition theory from [Pin1997], Sections 2.3, 2.6, and 3.1–3.4,
complementing the nonempty-word `A+` ordered syntactic semigroup API in
`CslibFrontier.Computability.Languages.SyntacticSemigroup`:

1. **Monoid division** (`Cslib.MonoidDivides`): `N` divides `M` when `N` is a homomorphic image of
   a submonoid of `M`. Division is a quasi-order closed under products and preserves finiteness; on
   finite monoids mutual division implies isomorphism
   (`Cslib.MonoidDivides.nonempty_mulEquiv_of_antisymm`, with the converse
   `Cslib.MonoidDivides.of_mulEquiv`, [Pin1997, Section 2.3]).
2. **Right quotients and alphabet morphisms**: `Cslib.ForMathlib.Language.rightQuotient` pairs with
   Mathlib's `Language.leftQuotient` ([Pin1997, Section 2.6]), reusing
   `Language.Hom.equivFreeMonoidHom` from `CslibFrontier.Computability.Languages.LanguageHom` to
   transport recognition across CSLib's `Language.Hom α β`.
3. **Syntactic recognition and divisor closure**: a surjective morphism `φ : FreeMonoid α →* M`
   recognizes `L` iff `L.homSyntacticMonoid` factors through `φ`
   (`Cslib.ForMathlib.Language.recognizedByHom_iff_exists_factor`,
   [Pin1997, Proposition 3.5 & Corollary 3.6]); in general, a monoid `M` recognizes `L` iff
   `L.SyntacticMonoid` divides `M`
   (`Cslib.ForMathlib.Language.recognizedBy_iff_syntacticMonoid_divides`). Recognition and
   syntactic divisors are explicitly closed under Boolean operations, left and right quotients, and
   inverse language homomorphisms across arbitrary alphabets ([Pin1997, Propositions 3.1, 3.3,
   3.4]).
4. **Minimal DFA bridge**: for any finite reachable reduced DFA `D`, its computable transition
   monoid `D.TransMonoid` (`MyhillNerodeMinimalDFAAndSyntacticMonoid`) is canonically isomorphic to
   `D.accepts.SyntacticMonoid` (`Cslib.ForMathlib.DFA.transMonoidEquivSyntacticMonoid`,
   [Pin1997, Section 3.4]).

## Main definitions

* `Cslib.MonoidDivides`: monoid division (`N` is a quotient of a submonoid of `M`).
* `Cslib.ForMathlib.Language.rightQuotient`: the right quotient `L x⁻¹ = { y | y ++ x ∈ L }` of a
  language.
* `Cslib.ForMathlib.Language.RecognizedByHom`, `Cslib.ForMathlib.Language.RecognizedBy`:
  recognition of a language by a monoid homomorphism or a monoid.
* `Cslib.ForMathlib.DFA.wordToTransHom`: word evaluation as a surjective monoid morphism onto the
  transition monoid of a finite DFA.

## Main results

* `Cslib.MonoidDivides.refl`, `Cslib.MonoidDivides.trans`, `Cslib.MonoidDivides.prod`,
  `Cslib.MonoidDivides.pi`, `Cslib.MonoidDivides.nonempty_mulEquiv_of_antisymm`: structural
  properties of monoid division ([Pin1997, Section 2.3]).
* `Cslib.ForMathlib.Language.preimage_image_homSyntacticMonoid`,
  `Cslib.ForMathlib.Language.recognizedByHom_iff_exists_factor`,
  `Cslib.ForMathlib.Language.recognizedBy_iff_syntacticMonoid_divides`: universal property of the
  syntactic morphism and syntactic-divisor characterization of recognition ([Pin1997, Section 3.2]).
* `Cslib.ForMathlib.Language.RecognizedBy.compl`, `Cslib.ForMathlib.Language.RecognizedBy.add`,
  `Cslib.ForMathlib.Language.RecognizedBy.inf`, `Cslib.ForMathlib.Language.RecognizedBy.preimage`,
  `Cslib.ForMathlib.Language.RecognizedBy.leftQuotient`,
  `Cslib.ForMathlib.Language.RecognizedBy.rightQuotient`: closure of monoid recognition under
  Boolean operations, alphabet changes, and word quotients ([Pin1997, Propositions 3.1, 3.3, 3.4]).
* `Cslib.ForMathlib.Language.syntacticMonoid_preimage_divides`,
  `Cslib.ForMathlib.Language.syntacticMonoid_leftQuotient_divides`,
  `Cslib.ForMathlib.Language.syntacticMonoid_rightQuotient_divides`,
  `Cslib.ForMathlib.Language.syntacticMonoid_add_divides`,
  `Cslib.ForMathlib.Language.syntacticMonoid_inf_divides`,
  `Cslib.ForMathlib.Language.syntacticMonoidComplEquiv`: explicit syntactic-monoid divisor
  relations.
* `Cslib.ForMathlib.DFA.transMonoidEquivSyntacticMonoid`: isomorphism between the transition monoid
  of a finite minimal DFA and the syntactic monoid of its language ([Pin1997, Section 3.4]).

## References

* [J.-É. Pin, *Syntactic Semigroups*, Handbook of Formal Languages, Vol. 1, Ch. 10][Pin1997]
-/

public section

namespace Cslib

section MonoidDivides

variable {M N P M₁ M₂ N₁ N₂ : Type*}
  [Monoid M] [Monoid N] [Monoid P] [Monoid M₁] [Monoid M₂] [Monoid N₁] [Monoid N₂]

/-- A monoid `N` *divides* a monoid `M` if `N` is a quotient (surjective homomorphic image) of a
submonoid of `M` ([Pin1997, Section 2.3]). -/
@[expose] def MonoidDivides (N M : Type*) [Monoid N] [Monoid M] : Prop :=
  ∃ (S : Submonoid M) (π : S →* N), Function.Surjective π

/-- Every monoid divides itself. -/
theorem MonoidDivides.refl (M : Type*) [Monoid M] : MonoidDivides M M :=
  ⟨⊤, Submonoid.topEquiv.toMonoidHom, Submonoid.topEquiv.surjective⟩

/-- Any surjective monoid homomorphism exhibits the codomain as a divisor of the domain. -/
theorem MonoidDivides.of_surjective {φ : M →* N} (hφ : Function.Surjective φ) :
    MonoidDivides N M :=
  ⟨⊤, φ.comp Submonoid.topEquiv.toMonoidHom, hφ.comp Submonoid.topEquiv.surjective⟩

/-- Every submonoid divides the ambient monoid. -/
theorem MonoidDivides.of_submonoid (S : Submonoid M) : MonoidDivides S M :=
  ⟨S, MonoidHom.id S, Function.surjective_id⟩

/-- Any injective monoid homomorphism exhibits the domain as a divisor of the codomain. -/
theorem MonoidDivides.of_injective {φ : N →* M} (hφ : Function.Injective φ) :
    MonoidDivides N M :=
  let e : N ≃* MonoidHom.mrange φ := MulEquiv.ofBijective (MonoidHom.mrangeRestrict φ)
    ⟨fun _ _ h => hφ (congrArg Subtype.val h), MonoidHom.mrangeRestrict_surjective φ⟩
  ⟨MonoidHom.mrange φ, e.symm.toMonoidHom, e.symm.surjective⟩

/-- Isomorphic monoids divide each other. -/
theorem MonoidDivides.of_mulEquiv (e : N ≃* M) : MonoidDivides N M :=
  MonoidDivides.of_surjective (φ := e.symm.toMonoidHom) e.symm.surjective

/-- Monoid division is transitive ([Pin1997, Section 2.3]). -/
theorem MonoidDivides.trans (h₁ : MonoidDivides P N) (h₂ : MonoidDivides N M) :
    MonoidDivides P M := by
  obtain ⟨S, π, hπ⟩ := h₂
  obtain ⟨T, ρ, hρ⟩ := h₁
  let U : Submonoid M :=
    { carrier := { m | ∃ h : m ∈ S, π ⟨m, h⟩ ∈ T }
      one_mem' := ⟨S.one_mem, by
        change π (1 : S) ∈ T
        rw [map_one]
        exact T.one_mem⟩
      mul_mem' := fun ⟨hxS, hxT⟩ ⟨hyS, hyT⟩ =>
        ⟨S.mul_mem hxS hyS, by
          have hmul : π ⟨_, S.mul_mem hxS hyS⟩ = π ⟨_, hxS⟩ * π ⟨_, hyS⟩ :=
            map_mul π ⟨_, hxS⟩ ⟨_, hyS⟩
          rw [hmul]
          exact T.mul_mem hxT hyT⟩ }
  let ψ : U →* T :=
    { toFun := fun u => ⟨π ⟨u.val, u.property.1⟩, u.property.2⟩
      map_one' := Subtype.ext (map_one π)
      map_mul' := fun x y => Subtype.ext (map_mul π ⟨x.val, _⟩ ⟨y.val, _⟩) }
  refine ⟨U, ρ.comp ψ, hρ.comp fun t => ?_⟩
  obtain ⟨s, hs⟩ := hπ t.val
  refine ⟨⟨s.val, s.property, hs.symm ▸ t.property⟩, Subtype.ext ?_⟩
  exact hs

/-- Division preserves finiteness. -/
theorem MonoidDivides.finite (h : MonoidDivides N M) [Finite M] : Finite N := by
  obtain ⟨_, π, hπ⟩ := h
  exact Finite.of_surjective π hπ

/-- Division is compatible with binary direct products. -/
theorem MonoidDivides.prod (h₁ : MonoidDivides N₁ M₁) (h₂ : MonoidDivides N₂ M₂) :
    MonoidDivides (N₁ × N₂) (M₁ × M₂) := by
  obtain ⟨S₁, π₁, hπ₁⟩ := h₁
  obtain ⟨S₂, π₂, hπ₂⟩ := h₂
  let π : S₁.prod S₂ →* N₁ × N₂ :=
    { toFun := fun x => (π₁ ⟨x.val.fst, x.property.left⟩, π₂ ⟨x.val.snd, x.property.right⟩)
      map_one' := Prod.ext (map_one π₁) (map_one π₂)
      map_mul' := fun x y => Prod.ext
        (map_mul π₁ ⟨x.val.fst, x.property.left⟩ ⟨y.val.fst, y.property.left⟩)
        (map_mul π₂ ⟨x.val.snd, x.property.right⟩ ⟨y.val.snd, y.property.right⟩) }
  refine ⟨S₁.prod S₂, π, fun ⟨n₁, n₂⟩ => ?_⟩
  obtain ⟨s₁, hs₁⟩ := hπ₁ n₁
  obtain ⟨s₂, hs₂⟩ := hπ₂ n₂
  exact ⟨⟨(s₁.val, s₂.val), s₁.property, s₂.property⟩, Prod.ext hs₁ hs₂⟩

/-- Division is compatible with arbitrary direct products. -/
theorem MonoidDivides.pi {ι : Type*} {N M : ι → Type*} [∀ i, Monoid (N i)] [∀ i, Monoid (M i)]
    (h : ∀ i, MonoidDivides (N i) (M i)) :
    MonoidDivides (∀ i, N i) (∀ i, M i) := by
  classical
  choose S π hπ using h
  let P : Submonoid (∀ i, M i) := Submonoid.pi Set.univ S
  let ρ : P →* (∀ i, N i) :=
    { toFun := fun x i => π i ⟨x.val i, x.property i trivial⟩
      map_one' := funext fun i => map_one (π i)
      map_mul' := fun x y => funext fun i =>
        map_mul (π i) ⟨x.val i, x.property i trivial⟩ ⟨y.val i, y.property i trivial⟩ }
  refine ⟨P, ρ, fun f => ?_⟩
  choose g hg using fun i => hπ i (f i)
  exact ⟨⟨fun i => (g i).val, fun i _ => (g i).property⟩, funext hg⟩

/-- Antisymmetry of division on finite monoids: if two finite monoids divide each other, then they
are isomorphic ([Pin1997, Section 2.3]; the converse is `MonoidDivides.of_mulEquiv`). -/
theorem MonoidDivides.nonempty_mulEquiv_of_antisymm [Finite M] [Finite N]
    (h₁ : MonoidDivides N M) (h₂ : MonoidDivides M N) : Nonempty (N ≃* M) := by
  classical
  cases nonempty_fintype M
  cases nonempty_fintype N
  obtain ⟨S, π, hπ⟩ := h₁
  obtain ⟨T, ρ, hρ⟩ := h₂
  have hNM : Fintype.card N ≤ Fintype.card M :=
    (Fintype.card_le_of_surjective π hπ).trans
      (Fintype.card_le_of_injective _ Subtype.val_injective)
  have hMN : Fintype.card M ≤ Fintype.card N :=
    (Fintype.card_le_of_surjective ρ hρ).trans
      (Fintype.card_le_of_injective _ Subtype.val_injective)
  have hcard : Fintype.card N = Fintype.card M := le_antisymm hNM hMN
  have hSM : Fintype.card S = Fintype.card M :=
    le_antisymm (Fintype.card_le_of_injective _ Subtype.val_injective)
      (hcard ▸ Fintype.card_le_of_surjective π hπ)
  have hπBij : Function.Bijective π :=
    (Fintype.bijective_iff_surjective_and_card π).2 ⟨hπ, hSM.trans hcard.symm⟩
  have hSubBij : Function.Bijective S.subtype :=
    (Fintype.bijective_iff_injective_and_card S.subtype).2 ⟨Subtype.val_injective, hSM⟩
  exact ⟨(MulEquiv.ofBijective π hπBij).symm.trans (MulEquiv.ofBijective S.subtype hSubBij)⟩

end MonoidDivides

end Cslib

namespace Cslib.ForMathlib.Language

open Cslib FreeMonoid
open _root_.Language (Hom homSyntacticMonoid_iff_myhillCongruence IsRegular)

section RightQuotient

variable {α : Type*}

/-- The *right quotient* `L x⁻¹` of a language `L` by a word `x`: the set of prefixes `y` such
that `y ++ x ∈ L` ([Pin1997, Section 2.6]). Companion to Mathlib's `Language.leftQuotient`. -/
@[expose] def rightQuotient (L : Language α) (x : List α) : Language α :=
  { y | y ++ x ∈ L }

/-- Membership in `rightQuotient L x`. -/
@[simp] theorem mem_rightQuotient (L : Language α) (x y : List α) :
    y ∈ rightQuotient L x ↔ y ++ x ∈ L :=
  Iff.rfl

/-- Right quotient by the empty word is the identity. -/
@[simp] theorem rightQuotient_nil (L : Language α) : rightQuotient L [] = L := by
  ext y
  simp

/-- Right quotients compose in reverse word order: `L (x ++ y)⁻¹ = (L y⁻¹) x⁻¹`. -/
theorem rightQuotient_append (L : Language α) (x y : List α) :
    rightQuotient L (x ++ y) = rightQuotient (rightQuotient L y) x := by
  ext z
  simp [List.append_assoc]

/-- Left and right quotients commute: `(x⁻¹ L) y⁻¹ = x⁻¹ (L y⁻¹)`. -/
theorem leftQuotient_rightQuotient_comm (L : Language α) (x y : List α) :
    rightQuotient (L.leftQuotient x) y = (rightQuotient L y).leftQuotient x := by
  ext z
  simp [List.append_assoc]

end RightQuotient

section Recognition

variable {α β : Type*} {M N M₁ M₂ : Type*}
  [Monoid M] [Monoid N] [Monoid M₁] [Monoid M₂]

/-- A language `L` is *recognized by a monoid homomorphism* `φ : FreeMonoid α →* M` if `L` is the
preimage of some subset of `M` along `φ ∘ ofList` ([Pin1997, Section 3.1]). -/
@[expose] def RecognizedByHom (φ : FreeMonoid α →* M) (L : Language α) : Prop :=
  ∃ P : Set M, (φ ∘ ofList) ⁻¹' P = L

/-- A language `L` is *recognized by a monoid* `M` if some monoid homomorphism
`φ : FreeMonoid α →* M` recognizes `L` ([Pin1997, Sections 3.1 & 3.3]). -/
@[expose] def RecognizedBy (M : Type*) [Monoid M] (L : Language α) : Prop :=
  ∃ φ : FreeMonoid α →* M, RecognizedByHom φ L

/-- A homomorphism `φ` recognizes `L` iff `L` is saturated by `φ`, i.e., equals the preimage of
its own image under `φ ∘ ofList`. -/
theorem recognizedByHom_iff_preimage_image {φ : FreeMonoid α →* M} {L : Language α} :
    RecognizedByHom φ L ↔ (φ ∘ ofList) ⁻¹' ((φ ∘ ofList) '' L) = L := by
  constructor
  · rintro ⟨P, rfl⟩
    exact Set.preimage_image_preimage
  · intro h
    exact ⟨(φ ∘ ofList) '' L, h⟩

/-- Recognition is upward-closed under monoid division: if `N` divides `M` and `N` recognizes `L`,
then `M` recognizes `L`. -/
theorem RecognizedBy.of_divides {L : Language α} (hNM : MonoidDivides N M)
    (hN : RecognizedBy N L) : RecognizedBy M L := by
  obtain ⟨S, π, hπ⟩ := hNM
  obtain ⟨φ, P, hP⟩ := hN
  choose g hg using fun a : α => hπ (φ (of a))
  let ψ : FreeMonoid α →* S := lift g
  have hcomp : π.comp ψ = φ := by
    apply hom_eq
    intro a
    simp [ψ, hg a]
  refine ⟨S.subtype.comp ψ, S.subtype '' (π ⁻¹' P), ?_⟩
  ext w
  simp only [Set.mem_preimage, Function.comp_apply, MonoidHom.comp_apply, Set.mem_image,
    Submonoid.coe_subtype]
  constructor
  · rintro ⟨s, hs, hsw⟩
    have hEq : s = ψ (ofList w) := Subtype.ext hsw
    subst hEq
    have hφw : φ (ofList w) ∈ P := by simpa [← MonoidHom.comp_apply, hcomp] using hs
    rwa [← hP]
  · intro hw
    refine ⟨ψ (ofList w), ?_, rfl⟩
    rw [← MonoidHom.comp_apply, hcomp]
    rwa [← hP] at hw

/-- The empty language is recognized by any monoid (in particular `Unit`). -/
theorem recognizedBy_zero (M : Type*) [Monoid M] : RecognizedBy M (0 : Language α) :=
  ⟨1, ∅, rfl⟩

/-- The full language `⊤` is recognized by any monoid (in particular `Unit`). -/
theorem recognizedBy_top (M : Type*) [Monoid M] : RecognizedBy M (⊤ : Language α) :=
  ⟨1, Set.univ, rfl⟩

/-- Complementation preserves recognition by the same homomorphism ([Pin1997, Proposition 3.2]). -/
theorem RecognizedByHom.compl {φ : FreeMonoid α →* M} {L : Language α}
    (h : RecognizedByHom φ L) : RecognizedByHom φ Lᶜ := by
  obtain ⟨P, rfl⟩ := h
  exact ⟨Pᶜ, rfl⟩

/-- Complementation preserves recognition by the same monoid. -/
theorem RecognizedBy.compl {L : Language α} (h : RecognizedBy M L) : RecognizedBy M Lᶜ :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, hφ.compl⟩

/-- Union of languages recognized by `M₁` and `M₂` is recognized by `M₁ × M₂`
([Pin1997, Proposition 3.1]). -/
theorem RecognizedBy.add {L₁ L₂ : Language α} (h₁ : RecognizedBy M₁ L₁)
    (h₂ : RecognizedBy M₂ L₂) : RecognizedBy (M₁ × M₂) (L₁ + L₂) := by
  obtain ⟨φ₁, P₁, rfl⟩ := h₁
  obtain ⟨φ₂, P₂, rfl⟩ := h₂
  refine ⟨φ₁.prod φ₂, (Prod.fst ⁻¹' P₁) ∪ (Prod.snd ⁻¹' P₂), ?_⟩
  ext w
  rfl

/-- Intersection of languages recognized by `M₁` and `M₂` is recognized by `M₁ × M₂`
([Pin1997, Proposition 3.1]). -/
theorem RecognizedBy.inf {L₁ L₂ : Language α} (h₁ : RecognizedBy M₁ L₁)
    (h₂ : RecognizedBy M₂ L₂) : RecognizedBy (M₁ × M₂) (L₁ ⊓ L₂) := by
  obtain ⟨φ₁, P₁, rfl⟩ := h₁
  obtain ⟨φ₂, P₂, rfl⟩ := h₂
  refine ⟨φ₁.prod φ₂, (Prod.fst ⁻¹' P₁) ∩ (Prod.snd ⁻¹' P₂), ?_⟩
  ext w
  rfl

/-- Inverse language homomorphisms (alphabet changes) preserve recognition
([Pin1997, Proposition 3.3]). -/
theorem RecognizedByHom.preimage {φ : FreeMonoid β →* M} {L : Language β}
    (h : RecognizedByHom φ L) (f : Hom α β) :
    RecognizedByHom (φ.comp (Hom.equivFreeMonoidHom f)) (L.preimage f) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨P, ?_⟩
  ext w
  change φ (Hom.equivFreeMonoidHom f (ofList w)) ∈ P ↔ φ (ofList (f w)) ∈ P
  rw [Hom.equivFreeMonoidHom_apply, toList_ofList]

/-- Inverse language homomorphisms preserve recognition by a monoid `M`. -/
theorem RecognizedBy.preimage {L : Language β} (h : RecognizedBy M L) (f : Hom α β) :
    RecognizedBy M (L.preimage f) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ.comp (Hom.equivFreeMonoidHom f), hφ.preimage f⟩

/-- Left quotient by a word preserves recognition by the same homomorphism
([Pin1997, Proposition 3.4]). -/
theorem RecognizedByHom.leftQuotient {φ : FreeMonoid α →* M} {L : Language α}
    (h : RecognizedByHom φ L) (x : List α) : RecognizedByHom φ (L.leftQuotient x) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨{ m | φ (ofList x) * m ∈ P }, ?_⟩
  ext w
  change φ (ofList x) * φ (ofList w) ∈ P ↔ φ (ofList (x ++ w)) ∈ P
  rw [ofList_append, map_mul]

/-- Right quotient by a word preserves recognition by the same homomorphism
([Pin1997, Proposition 3.4]). -/
theorem RecognizedByHom.rightQuotient {φ : FreeMonoid α →* M} {L : Language α}
    (h : RecognizedByHom φ L) (x : List α) : RecognizedByHom φ (rightQuotient L x) := by
  obtain ⟨P, rfl⟩ := h
  refine ⟨{ m | m * φ (ofList x) ∈ P }, ?_⟩
  ext w
  change φ (ofList w) * φ (ofList x) ∈ P ↔ φ (ofList (w ++ x)) ∈ P
  rw [ofList_append, map_mul]

/-- Left quotient by a word preserves recognition by the same monoid. -/
theorem RecognizedBy.leftQuotient {L : Language α} (h : RecognizedBy M L) (x : List α) :
    RecognizedBy M (L.leftQuotient x) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, hφ.leftQuotient x⟩

/-- Right quotient by a word preserves recognition by the same monoid. -/
theorem RecognizedBy.rightQuotient {L : Language α} (h : RecognizedBy M L) (x : List α) :
    RecognizedBy M (rightQuotient L x) :=
  let ⟨φ, hφ⟩ := h
  ⟨φ, hφ.rightQuotient x⟩

end Recognition

section SyntacticMonoid

variable {α β : Type} {M : Type*} [Monoid M]

/-- The syntactic homomorphism `L.homSyntacticMonoid` is surjective. -/
theorem homSyntacticMonoid_surjective (L : Language α) :
    Function.Surjective L.homSyntacticMonoid :=
  L.MyhillCongruence.toCon.mk'_surjective

/-- A word belongs to `L` iff its syntactic image belongs to the syntactic image of `L`. -/
theorem preimage_image_homSyntacticMonoid (L : Language α) :
    (L.homSyntacticMonoid ∘ ofList) ⁻¹' ((L.homSyntacticMonoid ∘ ofList) '' L) = L := by
  apply le_antisymm
  · rintro x ⟨y, hy, heq⟩
    have h := (homSyntacticMonoid_iff_myhillCongruence.mp heq) [] []
    simp only [List.nil_append, List.append_nil] at h
    exact h.mp hy
  · exact Set.subset_preimage_image _ _

/-- The syntactic homomorphism recognizes `L`. -/
theorem homSyntacticMonoid_recognizes (L : Language α) :
    RecognizedByHom L.homSyntacticMonoid L :=
  ⟨(L.homSyntacticMonoid ∘ ofList) '' L, preimage_image_homSyntacticMonoid L⟩

/-- Every language is recognized by its syntactic monoid. -/
theorem recognizedBy_syntacticMonoid (L : Language α) :
    RecognizedBy L.SyntacticMonoid L :=
  ⟨L.homSyntacticMonoid, homSyntacticMonoid_recognizes L⟩

/-- **Universal property of the syntactic morphism** ([Pin1997, Proposition 3.5 & Corollary 3.6]):
a surjective monoid homomorphism `φ : FreeMonoid α →* M` recognizes `L` if and only if
`L.homSyntacticMonoid` factors through `φ` (surjectivity of any such factor is proved separately
in `factor_syntacticMonoid_surjective`). -/
theorem recognizedByHom_iff_exists_factor {φ : FreeMonoid α →* M}
    (hφ : Function.Surjective φ) (L : Language α) :
    RecognizedByHom φ L ↔ ∃ π : M →* L.SyntacticMonoid, π.comp φ = L.homSyntacticMonoid := by
  constructor
  · rintro ⟨P, hP⟩
    have hker : Con.ker φ ≤ Con.ker L.homSyntacticMonoid := by
      intro x y hxy
      change L.homSyntacticMonoid x = L.homSyntacticMonoid y
      rw [← ofList_toList x, ← ofList_toList y, homSyntacticMonoid_iff_myhillCongruence]
      intro w z
      have hmul : φ (ofList (w ++ x.toList ++ z)) = φ (ofList (w ++ y.toList ++ z)) := by
        simp only [ofList_append, map_mul, ofList_toList]
        exact congrArg (fun m => φ (ofList w) * m * φ (ofList z)) hxy
      change w ++ x.toList ++ z ∈ L ↔ w ++ y.toList ++ z ∈ L
      rw [← hP]
      exact congrArg (· ∈ P) hmul |> Eq.to_iff
    let e : (Con.ker φ).Quotient ≃* M := Con.quotientKerEquivOfSurjective φ hφ
    let liftHom : (Con.ker φ).Quotient →* L.SyntacticMonoid :=
      (Con.ker φ).lift L.homSyntacticMonoid hker
    refine ⟨liftHom.comp e.symm.toMonoidHom, MonoidHom.ext fun w => ?_⟩
    change liftHom (e.symm (φ w)) = L.homSyntacticMonoid w
    have hmk : e ((Con.ker φ).mk' w) = φ w := rfl
    rw [← hmk, e.symm_apply_apply]
    rfl
  · rintro ⟨π, hπ⟩
    refine ⟨π ⁻¹' ((L.homSyntacticMonoid ∘ ofList) '' L), ?_⟩
    have hpre : (φ ∘ ofList) ⁻¹' (π ⁻¹' ((L.homSyntacticMonoid ∘ ofList) '' L)) =
        (L.homSyntacticMonoid ∘ ofList) ⁻¹' ((L.homSyntacticMonoid ∘ ofList) '' L) := by
      ext w
      change π (φ (ofList w)) ∈ (L.homSyntacticMonoid ∘ ofList) '' L ↔
        L.homSyntacticMonoid (ofList w) ∈ (L.homSyntacticMonoid ∘ ofList) '' L
      rw [← MonoidHom.comp_apply, hπ]
    rw [hpre, preimage_image_homSyntacticMonoid]

/-- A factorization `π.comp φ = L.homSyntacticMonoid` through any morphism `φ` is surjective. -/
theorem factor_syntacticMonoid_surjective {φ : FreeMonoid α →* M} {L : Language α}
    {π : M →* L.SyntacticMonoid} (hπ : π.comp φ = L.homSyntacticMonoid) :
    Function.Surjective π := by
  intro s
  obtain ⟨w, rfl⟩ := homSyntacticMonoid_surjective L s
  exact ⟨φ w, by rw [← MonoidHom.comp_apply, hπ]⟩

/-- **Syntactic divisor theorem** ([Pin1997, Section 3.2]): a monoid `M` recognizes `L` if and
only if the syntactic monoid `L.SyntacticMonoid` divides `M`. -/
theorem recognizedBy_iff_syntacticMonoid_divides (M : Type*) [Monoid M] (L : Language α) :
    RecognizedBy M L ↔ MonoidDivides L.SyntacticMonoid M := by
  constructor
  · rintro ⟨φ, P, hP⟩
    have hrec : RecognizedByHom (MonoidHom.mrangeRestrict φ) L :=
      ⟨(MonoidHom.mrange φ).subtype ⁻¹' P, hP⟩
    obtain ⟨π, hπ⟩ :=
      (recognizedByHom_iff_exists_factor (MonoidHom.mrangeRestrict_surjective φ) L).mp hrec
    exact ⟨MonoidHom.mrange φ, π, factor_syntacticMonoid_surjective hπ⟩
  · exact fun hDiv => (recognizedBy_syntacticMonoid L).of_divides hDiv

/-- A language is regular if and only if it is recognized by a finite monoid
([Pin1997, Propositions 3.7 and 3.12, pp. 11 and 14]). -/
theorem isRegular_iff_exists_finite_recognizedBy (L : Language α) :
    L.IsRegular ↔ ∃ (M : Type) (_ : Monoid M) (_ : Finite M), RecognizedBy M L := by
  rw [IsRegular.iff_finite_monoid]
  rfl

/-- A language and its complement have canonically isomorphic syntactic monoids. -/
def syntacticMonoidComplEquiv (L : Language α) : Lᶜ.SyntacticMonoid ≃* L.SyntacticMonoid :=
  Con.congr (MulEquiv.refl _) (by
    ext x y
    change (∀ w z, w ++ x.toList ++ z ∈ Lᶜ ↔ w ++ y.toList ++ z ∈ Lᶜ) ↔
      (∀ w z, w ++ x.toList ++ z ∈ L ↔ w ++ y.toList ++ z ∈ L)
    exact forall₂_congr fun _ _ => not_iff_not)

/-- Forward evaluation of `syntacticMonoidComplEquiv` on syntactic classes. -/
@[simp] theorem syntacticMonoidComplEquiv_coe (L : Language α) (w : FreeMonoid α) :
    syntacticMonoidComplEquiv L (w : Lᶜ.SyntacticMonoid) = (w : L.SyntacticMonoid) := by
  rfl

/-- Inverse evaluation of `syntacticMonoidComplEquiv` on syntactic classes. -/
@[simp] theorem syntacticMonoidComplEquiv_symm_coe (L : Language α) (w : FreeMonoid α) :
    (syntacticMonoidComplEquiv L).symm (w : L.SyntacticMonoid) = (w : Lᶜ.SyntacticMonoid) := by
  rfl

/-- The syntactic monoid of an inverse-morphic preimage divides the original syntactic monoid. -/
theorem syntacticMonoid_preimage_divides (f : Hom α β) (L : Language β) :
    MonoidDivides (L.preimage f).SyntacticMonoid L.SyntacticMonoid :=
  (recognizedBy_iff_syntacticMonoid_divides _ _).mp ((recognizedBy_syntacticMonoid L).preimage f)

/-- The syntactic monoid of a left quotient divides the original syntactic monoid. -/
theorem syntacticMonoid_leftQuotient_divides (L : Language α) (x : List α) :
    MonoidDivides (L.leftQuotient x).SyntacticMonoid L.SyntacticMonoid :=
  (recognizedBy_iff_syntacticMonoid_divides _ _).mp
    ((recognizedBy_syntacticMonoid L).leftQuotient x)

/-- The syntactic monoid of a right quotient divides the original syntactic monoid. -/
theorem syntacticMonoid_rightQuotient_divides (L : Language α) (x : List α) :
    MonoidDivides (rightQuotient L x).SyntacticMonoid L.SyntacticMonoid :=
  (recognizedBy_iff_syntacticMonoid_divides _ _).mp
    ((recognizedBy_syntacticMonoid L).rightQuotient x)

/-- The syntactic monoid of a union divides the product of the syntactic monoids. -/
theorem syntacticMonoid_add_divides (L₁ L₂ : Language α) :
    MonoidDivides (L₁ + L₂).SyntacticMonoid (L₁.SyntacticMonoid × L₂.SyntacticMonoid) :=
  (recognizedBy_iff_syntacticMonoid_divides _ _).mp
    ((recognizedBy_syntacticMonoid L₁).add (recognizedBy_syntacticMonoid L₂))

/-- The syntactic monoid of an intersection divides the product of the syntactic monoids. -/
theorem syntacticMonoid_inf_divides (L₁ L₂ : Language α) :
    MonoidDivides (L₁ ⊓ L₂).SyntacticMonoid (L₁.SyntacticMonoid × L₂.SyntacticMonoid) :=
  (recognizedBy_iff_syntacticMonoid_divides _ _).mp
    ((recognizedBy_syntacticMonoid L₁).inf (recognizedBy_syntacticMonoid L₂))

end SyntacticMonoid

end Cslib.ForMathlib.Language

namespace Cslib.ForMathlib.DFA

open FreeMonoid

/-- The word-evaluation map `D.wordToTrans` as a monoid morphism from the free monoid onto the
transition monoid of `D`. -/
@[expose] def wordToTransHom {α : Type} {Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (D : DFA α Q) : FreeMonoid α →* D.TransMonoid where
  toFun w := D.wordToTrans w.toList
  map_one' := D.wordToTrans_nil
  map_mul' x y := D.wordToTrans_append x.toList y.toList

/-- `wordToTransHom D` is surjective. -/
theorem wordToTransHom_surjective {α : Type} {Q : Type*} [Fintype α] [Fintype Q]
    [DecidableEq Q] (D : DFA α Q) : Function.Surjective (wordToTransHom D) := fun f =>
  let ⟨w, hw⟩ := D.wordToTrans_surjective f
  ⟨ofList w, hw⟩

private theorem ker_wordToTransHom {α : Type} {Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (D : DFA α Q) (hReach : D.IsReachable) (hRed : D.IsReduced) :
    Con.ker (wordToTransHom D) = D.accepts.MyhillCongruence.toCon := by
  ext x y
  exact D.wordToTrans_eq_iff_syntactic hReach hRed x.toList y.toList

/-- The transition monoid of a finite reachable reduced DFA `D` is canonically isomorphic to
CSLib's syntactic monoid of `D.accepts`, intertwining `D.wordToTrans` with
`D.accepts.homSyntacticMonoid ∘ ofList` ([Pin1997, Section 3.4]). -/
noncomputable def transMonoidEquivSyntacticMonoid {α : Type} {Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    (hReach : D.IsReachable) (hRed : D.IsReduced) :
    D.TransMonoid ≃* D.accepts.SyntacticMonoid :=
  (Con.quotientKerEquivOfSurjective (wordToTransHom D) (wordToTransHom_surjective D)).symm.trans
    (Con.congr (MulEquiv.refl _) (ker_wordToTransHom D hReach hRed))

/-- The canonical isomorphism `transMonoidEquivSyntacticMonoid D` intertwines word evaluation
with the syntactic homomorphism. -/
theorem transMonoidEquivSyntacticMonoid_wordToTrans {α : Type} {Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    (hReach : D.IsReachable) (hRed : D.IsReduced) (w : List α) :
    transMonoidEquivSyntacticMonoid D hReach hRed (D.wordToTrans w) =
      D.accepts.homSyntacticMonoid (ofList w) := by
  change (Con.congr (MulEquiv.refl _) (ker_wordToTransHom D hReach hRed))
    ((Con.quotientKerEquivOfSurjective (wordToTransHom D)
      (wordToTransHom_surjective D)).symm (wordToTransHom D (ofList w))) =
    D.accepts.homSyntacticMonoid (ofList w)
  have hmk : Con.quotientKerEquivOfSurjective (wordToTransHom D) (wordToTransHom_surjective D)
      ((Con.ker (wordToTransHom D)).mk' (ofList w)) = wordToTransHom D (ofList w) := rfl
  rw [← hmk, MulEquiv.symm_apply_apply]
  rfl

/-- Inverse evaluation of `transMonoidEquivSyntacticMonoid D` on syntactic classes. -/
theorem transMonoidEquivSyntacticMonoid_symm_homSyntacticMonoid {α : Type} {Q : Type*}
    [Fintype α] [Fintype Q] [DecidableEq Q] (D : DFA α Q)
    (hReach : D.IsReachable) (hRed : D.IsReduced) (w : List α) :
    (transMonoidEquivSyntacticMonoid D hReach hRed).symm
        (D.accepts.homSyntacticMonoid (ofList w)) = D.wordToTrans w := by
  rw [← transMonoidEquivSyntacticMonoid_wordToTrans D hReach hRed w, MulEquiv.symm_apply_apply]

end Cslib.ForMathlib.DFA
