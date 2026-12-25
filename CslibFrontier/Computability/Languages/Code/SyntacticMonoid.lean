/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Hierarchy
public import Cslib.Computability.Languages.SyntacticMonoid
public import Mathlib.GroupTheory.Finiteness
import CslibFrontier.Computability.Languages.Code.Finiteness

/-!
# Syntactic monoids of codes

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §8] characterize the syntactic monoids
of codes in classes defined by invariant predicates on pointed monoids. A *pointed monoid* is a
pair `(M, A)` with `A ⊆ M`; a predicate on pointed monoids is *invariant*
(`PointedPredicate.IsInvariant`) if it is preserved by surjective pointed-monoid morphisms and
reflected by surjective non-erasing ones.

## Main results

* `PointedPredicate.IsInvariant.iff_syntacticMonoid` (Proposition 8.1(1)): for an invariant `P`
  and a language whose syntactic morphism is non-erasing, `P` holds on `(X*, L)` iff it holds on
  the syntactic monoid pointed by the image of `L`.
* `isInvariant_infixCondition` (Proposition 8.2 for the class of infix codes): the implicational
  condition is invariant and characterizes infix codes by `infixCondition_iff`.
* `exists_mulEquiv_syntacticMonoid_iff` (Theorem 8.1, (1) ⇔ (2)): for an invariant `P` whose
  languages `L ⊆ X⁺` over finite alphabets are infix codes, the syntactic monoids of the nonempty
  codes satisfying `P` are, up to isomorphism, the monoids with properties (M₀)–(M₃) whose
  distinguished element `c` satisfies `P`.
* `exists_mulEquiv_syntacticMonoid_isInfixFree_iff`: the case of infix codes.
* `exists_mulEquiv_syntacticMonoid_iff_core`, `exists_mulEquiv_syntacticMonoid_iff_mem_core`
  (Theorem 8.1, (1) ⇔ (3) and (1) ⇔ (4)): the characterizations through a disjunctive zero, the
  core, and the annihilators. As printed, (M₅) and (M₆) allow `c = 1`, and then the two-element
  monoid `{1, 0}` satisfies (3) and (4) without being a syntactic monoid of a code
  (`fin_two_core_conditions_not_syntacticMonoid`); the formal statements require `c ≠ 1`.
* `IsZeroElem.isDisjunctiveElem_iff_isSubdirectlyIrreducible`: the result of ref. [121] (Schein)
  quoted on p. 574: in a monoid with zero `0 ≠ 1` whose `M \ {1}` is nilpotent, the zero is
  disjunctive iff the monoid is subdirectly irreducible. The proof here is direct; ref. [121]
  itself was not consulted.
* `exists_mulEquiv_syntacticMonoid_isRegular_iff` (Corollary 8.1, with `c ≠ 1` added): for an
  invariant `P` whose codes are infix and outfix codes, the syntactic monoids of the nonempty
  regular codes satisfying `P` are, up to isomorphism, the finite subdirectly irreducible monoids
  with `M \ {1}` a nilpotent subsemigroup and an annihilator `c ≠ 1, 0` in the core satisfying
  `P`.
* `IsInfixFree.syntacticMonoid_conditions` (the argument of Example 8.1, for every infix code of
  nonempty words): the syntactic classes `{λ}` and `L`, and the properties of `c = σ_L(u)`.
* `syntacticMonoid_singleton_mulEquiv_not_isInfixFree` (Example 8.2): `{a}` and the non-infix
  code `b*ab*` have isomorphic syntactic monoids.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory FreeMonoid

/-- A predicate on pointed monoids `(M, A)`, `A ⊆ M` [JurgensenKonstantinidis1997, §8, p. 568].
The monoids range over `Type`, not over all universes. -/
abbrev PointedPredicate := ∀ (M : Type) [Monoid M], Set M → Prop

/-- A predicate `P` on pointed monoids is *invariant* [JurgensenKonstantinidis1997, §8, p. 568]
if it is preserved by surjective pointed-monoid morphisms and reflected by surjective non-erasing
ones. A pointed-monoid morphism `(M, φ⁻¹(A)) → (N, A)` is a morphism `φ : M →* N`; surjective
semigroup morphisms of monoids preserve the identity, so monoid morphisms suffice. -/
def PointedPredicate.IsInvariant (P : PointedPredicate) : Prop :=
  (∀ (M N : Type) [Monoid M] [Monoid N] (φ : M →* N), Function.Surjective φ →
    ∀ A : Set N, P M (φ ⁻¹' A) → P N A) ∧
  (∀ (M N : Type) [Monoid M] [Monoid N] (φ : M →* N), Function.Surjective φ →
    (∀ m, φ m = 1 → m = 1) → ∀ A : Set N, P N A → P M (φ ⁻¹' A))

/-- The implicational condition `I_i` of infix codes [JurgensenKonstantinidis1997, Table 8.1]:
`u ∈ A ∧ x u y ∈ A → x = 1 ∧ y = 1`. -/
def infixCondition : PointedPredicate :=
  fun M _ A => ∀ u ∈ A, ∀ x y : M, x * u * y ∈ A → x = 1 ∧ y = 1

/-- `z` is a zero of the monoid `M`. -/
def IsZeroElem {M : Type*} [Monoid M] (z : M) : Prop := ∀ m, z * m = z ∧ m * z = z

/-- `c` is a *disjunctive* element of `M` [JurgensenKonstantinidis1997, §8, p. 567]: the
principal congruence of `{c}` is the equality relation. -/
def IsDisjunctiveElem {M : Type*} [Monoid M] (c : M) : Prop :=
  ∀ m m' : M, (∀ x y, x * m * y = c ↔ x * m' * y = c) → m = m'

/-- **[JurgensenKonstantinidis1997, Proposition 8.2]** for `I_i`: the implicational condition of
infix codes is invariant. -/
theorem isInvariant_infixCondition : infixCondition.IsInvariant := by
  refine ⟨fun M N _ _ φ hφ A h u hu x y hxuy => ?_, fun M N _ _ φ _ hne A h u hu x y hxuy => ?_⟩
  · obtain ⟨u', rfl⟩ := hφ u
    obtain ⟨x', rfl⟩ := hφ x
    obtain ⟨y', rfl⟩ := hφ y
    obtain ⟨rfl, rfl⟩ := h u' hu x' y' (by simpa [map_mul] using hxuy)
    exact ⟨map_one φ, map_one φ⟩
  · have := h (φ u) hu (φ x) (φ y) (by simpa [map_mul] using hxuy)
    exact ⟨hne x this.1, hne y this.2⟩

section Presentation

variable {X : Type} {M : Type} [Monoid M]

/-- A surjective morphism whose kernel is the syntactic congruence of `L` identifies its target
with the syntactic monoid of `L`. -/
private noncomputable def mulEquivSyntacticMonoid {L : Language X} {ψ : FreeMonoid X →* M}
    (hs : Function.Surjective ψ)
    (hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔ ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L) :
    M ≃* L.SyntacticMonoid :=
  (Con.quotientKerEquivOfSurjective ψ hs).symm.trans (Con.congr (MulEquiv.refl _) (by
    ext a b
    rw [Con.ker_rel, ← ofList_toList a, ← ofList_toList b, hψ]
    rfl))

/-- An isomorphism with the syntactic monoid of `L` presents `M` by a surjective morphism whose
kernel is the syntactic congruence of `L`. -/
private theorem hom_of_mulEquiv {L : Language X} (e : M ≃* L.SyntacticMonoid) :
    Function.Surjective (e.symm.toMonoidHom.comp L.homSyntacticMonoid) ∧
      ∀ x y : List X, e.symm.toMonoidHom.comp L.homSyntacticMonoid (ofList x) =
          e.symm.toMonoidHom.comp L.homSyntacticMonoid (ofList y) ↔
        ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L := by
  refine ⟨e.symm.surjective.comp fun m => Con.mk'_surjective m, fun x y => ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm.injective.eq_iff]
  exact _root_.Language.homSyntacticMonoid_iff_myhillCongruence

private theorem mem_ctx_iff {L : Language X} (hL : IsInfixFree L) {v : List X} (hv : v ∈ L)
    (p q : List X) : p ++ v ++ q ∈ L ↔ p = [] ∧ q = [] := by
  refine ⟨fun h => ?_, by rintro ⟨rfl, rfl⟩; simpa using hv⟩
  have := congrArg List.length (hL v hv _ h ⟨p, q, rfl⟩)
  simp only [List.length_append] at this
  exact ⟨List.eq_nil_of_length_eq_zero (by omega), List.eq_nil_of_length_eq_zero (by omega)⟩

private theorem hom_eq_iff_mem {L : Language X} {ψ : FreeMonoid X →* M}
    (hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔ ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L)
    (hL : IsInfixFree L) {u : List X} (hu : u ∈ L) (w : List X) :
    ψ (ofList w) = ψ (ofList u) ↔ w ∈ L := by
  refine ⟨fun h => by simpa using ((hψ w u).mp h [] []).mpr (by simpa using hu), fun hw => ?_⟩
  refine (hψ w u).mpr fun p q => ?_
  rw [mem_ctx_iff hL hw, mem_ctx_iff hL hu]

/-- The syntactic monoid of a nonempty infix code of nonempty words, presented by a surjective
morphism with the syntactic congruence as kernel, satisfies (M₁)–(M₃). -/
private theorem syntacticConditions_of_hom {L : Language X} {ψ : FreeMonoid X →* M}
    (hs : Function.Surjective ψ)
    (hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔ ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L)
    (hL : IsInfixFree L) (hnil : [] ∉ L) {u : List X} (hu : u ∈ L) :
    (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ IsZeroElem (ψ (ofList (u ++ u))) ∧
      IsDisjunctiveElem (ψ (ofList u)) ∧ ψ (ofList u) ≠ 1 ∧
      (∀ z, IsZeroElem z → ψ (ofList u) ≠ z) ∧
      ∀ x y, ψ (ofList u) = x * ψ (ofList u) * y → x = 1 ∧ y = 1 := by
  have hmul : ∀ a b : List X, ψ (ofList a) * ψ (ofList b) = ψ (ofList (a ++ b)) := by
    intro a b; rw [ofList_append, map_mul]
  have hsurj : ∀ m, ∃ w : List X, ψ (ofList w) = m := fun m => by
    obtain ⟨a, rfl⟩ := hs m
    exact ⟨a.toList, by rw [ofList_toList]⟩
  have hmem := hom_eq_iff_mem hψ hL hu
  have hu0 : u ≠ [] := fun h => hnil (h ▸ hu)
  have hone : ∀ w, ψ (ofList w) = 1 ↔ w = [] := by
    refine fun w => ⟨fun h => ?_, by rintro rfl; simp⟩
    have h' : ψ (ofList w) = ψ (ofList []) := by simpa using h
    have := ((hψ w []).mp h' u []).mpr (by simpa using hu)
    exact ((mem_ctx_iff hL hu [] w).mp (by simpa using this)).2
  have hres : ∀ a b, ψ (ofList (a ++ (u ++ u) ++ b)) = ψ (ofList (u ++ u)) := by
    intro a b
    have hno : ∀ a b p q, p ++ (a ++ (u ++ u) ++ b) ++ q ∉ L := fun a b p q h => by
      have := (mem_ctx_iff hL hu (p ++ a) (u ++ b ++ q)).mp
        (by simpa only [List.append_assoc] using h)
      exact hu0 (List.append_eq_nil_iff.mp (List.append_eq_nil_iff.mp this.2).1).1
    refine (hψ _ _).mpr fun p q => ⟨fun h => (hno a b p q h).elim, fun h => ?_⟩
    exact (hno [] [] p q (by simpa using h)).elim
  refine ⟨fun x y hxy => ?_, fun m => ?_, fun m m' h => ?_,
    fun h => hu0 ((hone u).mp h), fun z hz hcz => ?_, fun x y h => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [hmul, hone, List.append_eq_nil_iff] at hxy
    rwa [hone, hone]
  · obtain ⟨w, rfl⟩ := hsurj m
    rw [hmul, hmul]
    exact ⟨by simpa using hres [] w, by simpa using hres w []⟩
  · obtain ⟨a, rfl⟩ := hsurj m
    obtain ⟨b, rfl⟩ := hsurj m'
    refine (hψ a b).mpr fun p q => ?_
    rw [← hmem, ← hmem, ← hmul, ← hmul, ← hmul, ← hmul]
    exact h _ _
  · have := (hz (ψ (ofList u))).1
    rw [← hcz, hmul, hmem] at this
    exact hu0 ((mem_ctx_iff hL hu [] u).mp (by simpa using this)).2
  · obtain ⟨p, rfl⟩ := hsurj x
    obtain ⟨q, rfl⟩ := hsurj y
    rw [hmul, hmul, eq_comm, hmem, mem_ctx_iff hL hu] at h
    simp [h.1, h.2]

/-- The converse direction of Theorem 8.1: a finitely generated monoid with (M₁) and a
disjunctive element `c ≠ 1` on which `P` holds is the syntactic monoid of `L = φ⁻¹(c)` for the
morphism `φ` from the free monoid on the generators other than `1`. -/
private theorem exists_syntacticMonoid_of_conditions {P : PointedPredicate} (hP : P.IsInvariant)
    (hfg : IsMulFG M) (h1 : ∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) {c : M}
    (hd : IsDisjunctiveElem c) (hc1 : c ≠ 1) (hPc : P M {c}) :
    ∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧
      P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ∧ Nonempty (M ≃* L.SyntacticMonoid) := by
  obtain ⟨S, hS⟩ := Monoid.exists_of_isMulFG M
  let X : Type := {m : M // m ∈ S ∧ m ≠ 1}
  have hX : Finite X := Finite.of_injective (fun x : X => (⟨x.val, x.property.1⟩ : S))
    fun _ _ h => Subtype.ext (by simpa [Subtype.ext_iff] using h)
  let ψ : FreeMonoid X →* M := FreeMonoid.lift fun x => x.val
  have hs : Function.Surjective ψ := by
    rw [← MonoidHom.mrange_eq_top, FreeMonoid.mrange_lift, eq_top_iff, ← hS,
      Submonoid.closure_le]
    intro m hm
    by_cases hm1 : m = 1
    · subst hm1
      exact Submonoid.one_mem _
    · exact Submonoid.subset_closure ⟨⟨m, hm, hm1⟩, rfl⟩
  have hne : ∀ w : FreeMonoid X, ψ w = 1 → w = 1 := by
    intro w hw
    rw [← ofList_toList w] at hw ⊢
    cases h : w.toList with
    | nil => rfl
    | cons a l =>
      rw [h, ofList_cons, map_mul] at hw
      exact (a.property.2 (h1 _ _ hw).1).elim
  let L : Language X := {w | ψ (ofList w) = c}
  have hmul : ∀ a b : List X, ψ (ofList a) * ψ (ofList b) = ψ (ofList (a ++ b)) := by
    intro a b; rw [ofList_append, map_mul]
  have hψ : ∀ x y : List X, ψ (ofList x) = ψ (ofList y) ↔
      ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L := by
    refine fun x y => ⟨fun h w z => ?_, fun h => hd _ _ fun m₁ m₂ => ?_⟩
    · change ψ (ofList (w ++ x ++ z)) = c ↔ ψ (ofList (w ++ y ++ z)) = c
      rw [← hmul, ← hmul, h, hmul, hmul]
    · obtain ⟨w, rfl⟩ := hs m₁
      obtain ⟨z, rfl⟩ := hs m₂
      rw [← ofList_toList w, ← ofList_toList z, hmul, hmul, hmul, hmul]
      exact h w.toList z.toList
  obtain ⟨a, ha⟩ := hs c
  refine ⟨X, hX, L, ⟨a.toList, show ψ (ofList a.toList) = c by rw [ofList_toList]; exact ha⟩,
    fun h => hc1 ?_, ?_,
    ⟨mulEquivSyntacticMonoid hs hψ⟩⟩
  · simpa [L] using h.symm
  · convert hP.2 _ _ ψ hs hne {c} hPc using 1
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, L, Set.mem_ofPred_eq]

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (2)]**: let `P` be an invariant predicate
on pointed monoids such that every language `L ⊆ X⁺` over a finite alphabet `X` on which `P`
holds is an infix code (`hPi`, the source's `L_P ⊆ L_i`; the classes `L_P` are classes of subsets
of `X⁺`, pp. 548, 573). A monoid `M` is isomorphic to the syntactic monoid of a nonempty code
`L ⊆ X⁺` (over a finite alphabet `X`) on which `P` holds iff `M` is finitely generated (M₀),
`M \ {1}` is a subsemigroup (M₁), `M` has a zero (M₂), and `M` has a disjunctive element
`c ≠ 1, 0` with `c = x c y → x = y = 1` (M₃) such that `P` holds on `(M, {c})`. The element `c`
is the image of `L`.

The source fixes one finite alphabet `X` with `|X| > 1` (p. 522) and varies it only in the proof
(p. 573), which takes `X` to be a finite generating set of `M`. Here `X` ranges over finite types
in `hPi` and in (1), and `|X| > 1` is dropped. `hPi` constrains only languages with `[] ∉ L`, which
weakens the hypothesis compared with a premise over all of `X*`. -/
theorem exists_mulEquiv_syntacticMonoid_iff {P : PointedPredicate} (hP : P.IsInvariant)
    (hPi : ∀ (X : Type) [Finite X] (L : Language X), [] ∉ L →
      P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) → IsInfixFree L) (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧
        P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ∧ Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ (∃ z : M, IsZeroElem z) ∧
        ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧ (∀ z, IsZeroElem z → c ≠ z) ∧
          (∀ x y, c = x * c * y → x = 1 ∧ y = 1) ∧ P M {c} := by
  constructor
  · rintro ⟨X, hX, L, ⟨u, hu⟩, hnil, hPL, ⟨e⟩⟩
    obtain ⟨hs, hψ⟩ := hom_of_mulEquiv e
    obtain ⟨h1, hz, hd, hc1, hcz, hcxy⟩ :=
      syntacticConditions_of_hom hs hψ (hPi X L hnil hPL) hnil hu
    refine ⟨IsMulFG.of_surjective _ hs, h1, ⟨_, hz⟩, _, hd, hc1, hcz, hcxy, hP.1 _ _ _ hs _ ?_⟩
    convert hPL using 1
    ext a
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← ofList_toList a]
    exact hom_eq_iff_mem hψ (hPi X L hnil hPL) hu a.toList
  · rintro ⟨hfg, h1, -, c, hd, hc1, -, -, hPc⟩
    exact exists_syntacticMonoid_of_conditions hP hfg h1 hd hc1 hPc

/-- In the free monoid, `I_i` defines exactly the infix codes. -/
theorem infixCondition_iff {L : Language X} :
    infixCondition (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ↔ IsInfixFree L := by
  constructor
  · intro h
    rintro u hu v hv ⟨p, q, rfl⟩
    obtain ⟨hp, hq⟩ := h (ofList u) hu (ofList p) (ofList q) hv
    have hp' : p = [] := by simpa using congrArg FreeMonoid.toList hp
    have hq' : q = [] := by simpa using congrArg FreeMonoid.toList hq
    simp [hp', hq']
  · intro hL u hu x y hxuy
    have := (mem_ctx_iff hL hu x.toList y.toList).mp hxuy
    rw [← ofList_toList x, ← ofList_toList y, this.1, this.2]
    exact ⟨rfl, rfl⟩

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (2), for `P = I_i`]**: a monoid is
isomorphic to the syntactic monoid of a nonempty infix code over a finite alphabet iff it has
the properties (M₀)–(M₃). -/
theorem exists_mulEquiv_syntacticMonoid_isInfixFree_iff (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧ IsInfixFree L ∧
        Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ (∃ z : M, IsZeroElem z) ∧
        ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧ (∀ z, IsZeroElem z → c ≠ z) ∧
          ∀ x y, c = x * c * y → x = 1 ∧ y = 1 := by
  have h := exists_mulEquiv_syntacticMonoid_iff isInvariant_infixCondition
    (fun _ _ _ _ => infixCondition_iff.mp) M
  constructor
  · rintro ⟨X, hX, L, hne, hnil, hL, he⟩
    obtain ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy, -⟩ :=
      h.mp ⟨X, hX, L, hne, hnil, infixCondition_iff.mpr hL, he⟩
    exact ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy⟩
  · rintro ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy⟩
    obtain ⟨X, hX, L, hne, hnil, hL, he⟩ := h.mpr ⟨hfg, h1, hz, c, hd, hc1, hcz, hcxy,
      fun u hu x y hxuy => by
        rw [Set.mem_singleton_iff] at hu hxuy
        subst hu
        exact hcxy x y hxuy.symm⟩
    exact ⟨X, hX, L, hne, hnil, infixCondition_iff.mp hL, he⟩

/-- **[JurgensenKonstantinidis1997, Proposition 8.1(1)]**: if the syntactic morphism of `L` is
non-erasing, then an invariant predicate holds on `(X*, L)` iff it holds on the syntactic monoid
pointed by the image of `L`. -/
theorem PointedPredicate.IsInvariant.iff_syntacticMonoid {P : PointedPredicate}
    (hP : P.IsInvariant) {L : Language X}
    (hne : ∀ w, L.homSyntacticMonoid w = 1 → w = 1) :
    P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ↔
      P L.SyntacticMonoid (L.homSyntacticMonoid '' (FreeMonoid.toList ⁻¹' L)) := by
  have hs : Function.Surjective L.homSyntacticMonoid := fun m => Con.mk'_surjective m
  have hsat : L.homSyntacticMonoid ⁻¹' (L.homSyntacticMonoid '' (FreeMonoid.toList ⁻¹' L)) =
      FreeMonoid.toList ⁻¹' L := by
    refine Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)
    rintro a ⟨b, hb, hab⟩
    rw [← ofList_toList a, ← ofList_toList b,
      _root_.Language.homSyntacticMonoid_iff_myhillCongruence] at hab
    have := (hab [] []).mp (by rw [List.nil_append, List.append_nil]; exact hb)
    rw [List.nil_append, List.append_nil] at this
    exact this
  constructor
  · intro h
    exact hP.1 _ _ _ hs _ (by rw [hsat]; exact h)
  · intro h
    have := hP.2 _ _ _ hs hne _ h
    rwa [hsat] at this

end Presentation

/-! ### Conditions (3) and (4): core and annihilators -/

variable {M : Type*} [Monoid M]

/-- A (two-sided) ideal of `M`. -/
def IsMonoidIdeal (N : Set M) : Prop := N.Nonempty ∧ ∀ n ∈ N, ∀ m, m * n ∈ N ∧ n * m ∈ N

/-- The intersection of all ideals of `M` other than `{z}`; for a zero `z`, this is the *core* of
`M` [JurgensenKonstantinidis1997, §8, p. 567] when it differs from `{z}`. -/
def monoidCore (z : M) : Set M := ⋂₀ {N | IsMonoidIdeal N ∧ N ≠ {z}}

/-- `c` is an *annihilator* [JurgensenKonstantinidis1997, §8, p. 567] relative to the zero `z`:
`c x = x c = z` for every `x ≠ 1`. -/
def IsAnnihilator (z c : M) : Prop := ∀ x, x ≠ 1 → c * x = z ∧ x * c = z

/-- A monoid has at most one zero. -/
theorem IsZeroElem.eq {z z' : M} (hz : IsZeroElem z) (hz' : IsZeroElem z') : z = z' :=
  ((hz z').1).symm.trans (hz' z).2

/-- For a zero `z` and an annihilator `c`, the set `{c, z}` is an ideal. -/
private theorem mem_pair_mul {z c : M} (hz : IsZeroElem z) (hann : IsAnnihilator z c) {n : M}
    (hn : n ∈ ({c, z} : Set M)) (m : M) : m * n ∈ ({c, z} : Set M) ∧ n * m ∈ ({c, z} : Set M) := by
  rcases hn with rfl | rfl
  · rcases eq_or_ne m 1 with rfl | hm
    · simp
    · exact ⟨Or.inr (hann m hm).2, Or.inr (hann m hm).1⟩
  · exact ⟨Or.inr (hz m).2, Or.inr (hz m).1⟩

/-- (M₂) ∧ (M₃) imply (M₄) ∧ (M₅): the zero is disjunctive, `c` is an annihilator, and the core
is `{c, 0}`. -/
private theorem core_of_disjunctive {z : M} (hz : IsZeroElem z) (Q : M → Prop)
    (h1 : ∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) :
    (∃ c, IsDisjunctiveElem c ∧ c ≠ 1 ∧ c ≠ z ∧ (∀ x y, c = x * c * y → x = 1 ∧ y = 1) ∧ Q c) →
      IsDisjunctiveElem z ∧
        ∃ c, c ≠ 1 ∧ c ≠ z ∧ IsAnnihilator z c ∧ monoidCore z = {c, z} ∧ Q c := by
  rintro ⟨c, hd, hc1, hcz, hcxy, hQ⟩
  have hreach : ∀ a, a ≠ z → ∃ x y, x * a * y = c := by
    intro a ha
    by_contra hno
    push Not at hno
    exact ha (hd a z fun x y => ⟨fun h => (hno x y h).elim, fun h => by
      rw [(hz x).2, (hz y).1] at h
      exact (hcz h.symm).elim⟩)
  have hann : IsAnnihilator z c := by
    intro m hm
    by_contra hne
    rw [not_and_or] at hne
    rcases hne with hne | hne
    · obtain ⟨x, y, hxy⟩ := hreach _ hne
      have := hcxy x (m * y) (hxy.symm.trans (by simp only [mul_assoc]))
      exact hm (h1 m y this.2).1
    · obtain ⟨x, y, hxy⟩ := hreach _ hne
      have := hcxy (x * m) y (hxy.symm.trans (by simp only [mul_assoc]))
      exact hm (h1 x m this.1).2
  have key : ∀ a b : M, (∀ x y, x * a * y = z ↔ x * b * y = z) →
      ∀ x y, x * a * y = c → x * b * y = c := by
    intro a b hab x y ha
    by_contra hb
    have hbz : x * b * y ≠ z := fun h => hcz (ha ▸ (hab x y).mpr h)
    obtain ⟨x', y', h'⟩ := hreach _ hbz
    have hxy' : x' ≠ 1 ∨ y' ≠ 1 := by
      by_contra! h
      exact hb (by rwa [h.1, h.2, one_mul, mul_one] at h')
    have hzc : x' * c * y' = z := by
      rcases hxy' with hx | hy
      · rw [(hann x' hx).2, (hz y').1]
      · rw [mul_assoc, (hann y' hy).1, (hz x').2]
    have := (hab (x' * x) (y * y')).mp (by
      rw [← hzc, ← ha]
      simp only [mul_assoc])
    refine hcz (h'.symm.trans ?_)
    rw [← this]
    simp only [mul_assoc]
  refine ⟨fun a b hab => hd a b fun x y =>
      ⟨key a b hab x y, key b a (fun x y => (hab x y).symm) x y⟩,
    c, hc1, hcz, hann, Set.Subset.antisymm
      (Set.sInter_subset_of_mem ⟨⟨⟨c, Or.inl rfl⟩, ?_⟩, ?_⟩)
      fun t ht => Set.mem_sInter.mpr fun N ⟨hN, hNz⟩ => ?_, hQ⟩
  · exact fun n hn m => mem_pair_mul hz hann hn m
  · exact fun h => hcz (Set.mem_singleton_iff.mp (h ▸ Or.inl rfl))
  · obtain ⟨n₀, hn₀⟩ := hN.1
    have hzN : z ∈ N := (hz n₀).1 ▸ (hN.2 n₀ hn₀ z).1
    obtain ⟨a, haN, haz⟩ : ∃ a ∈ N, a ≠ z := by
      by_contra h
      push Not at h
      exact hNz (Set.eq_singleton_iff_unique_mem.mpr ⟨hzN, h⟩)
    obtain ⟨x, y, hxy⟩ := hreach a haz
    rcases ht with rfl | rfl
    · exact hxy ▸ (hN.2 _ (hN.2 a haN x).1 y).2
    · exact hzN

/-- (M₄) ∧ (M₆) imply (M₃): an annihilator in the core, relative to a disjunctive zero, is
disjunctive and satisfies `c = x c y → x = y = 1`. -/
private theorem cond2_of_cond4 {z : M} (hz : IsZeroElem z) (hzd : IsDisjunctiveElem z) {c : M}
    (hcz : c ≠ z) (hann : IsAnnihilator z c) (hcore : c ∈ monoidCore z) :
    IsDisjunctiveElem c ∧ ∀ x y, c = x * c * y → x = 1 ∧ y = 1 := by
  have key : ∀ a b : M, (∀ x y, x * a * y = c ↔ x * b * y = c) →
      ∀ x y, x * a * y = z → x * b * y = z := by
    intro a b hab x y ha
    by_contra hb
    let N : Set M := {t | ∃ m m', t = m * (x * b * y) * m'}
    have hN : IsMonoidIdeal N := ⟨⟨x * b * y, 1, 1, by simp⟩, fun n ⟨m, m', hn⟩ m'' =>
      ⟨⟨m'' * m, m', by rw [hn]; simp only [mul_assoc]⟩,
        ⟨m, m' * m'', by rw [hn]; simp only [mul_assoc]⟩⟩⟩
    have hNz : N ≠ {z} := fun h => hb (Set.mem_singleton_iff.mp (h ▸ ⟨1, 1, by simp⟩))
    obtain ⟨m, m', hc⟩ := Set.mem_sInter.mp hcore N ⟨hN, hNz⟩
    have := (hab (m * x) (y * m')).mpr
      ((by simp only [mul_assoc] : _ = m * (x * b * y) * m').trans hc.symm)
    refine hcz (this.symm.trans ?_)
    calc m * x * a * (y * m') = m * (x * a * y) * m' := by simp only [mul_assoc]
      _ = z := by rw [ha, (hz m).2, (hz m').1]
  refine ⟨fun a b hab => hzd a b fun x y =>
    ⟨key a b hab x y, key b a (fun x y => (hab x y).symm) x y⟩, fun x y h => ?_⟩
  by_cases hx : x = 1
  · subst hx
    refine ⟨rfl, ?_⟩
    by_contra hy
    rw [one_mul, (hann y hy).1] at h
    exact hcz h
  · rw [(hann x hx).2, (hz y).1] at h
    exact (hcz h).elim

/-- The conditions (M₂) ∧ (M₃), (M₄) ∧ (M₅), and (M₄) ∧ (M₆) of
[JurgensenKonstantinidis1997, Theorem 8.1] are equivalent in a monoid with (M₁), provided the
element `c` of (M₅) and (M₆) is required to differ from `1`. -/
private theorem zero_disjunctive_iff_core
    (h1 : ∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) (Q : M → Prop) :
    ((∃ z : M, IsZeroElem z) ∧ ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧
        (∀ z, IsZeroElem z → c ≠ z) ∧ (∀ x y, c = x * c * y → x = 1 ∧ y = 1) ∧ Q c) ↔
      ∃ z, IsZeroElem z ∧ IsDisjunctiveElem z ∧
        ∃ c, c ≠ 1 ∧ c ≠ z ∧ IsAnnihilator z c ∧ monoidCore z = {c, z} ∧ Q c := by
  constructor
  · rintro ⟨⟨z, hz⟩, c, hd, hc1, hcz, hcxy, hQ⟩
    exact ⟨z, hz, core_of_disjunctive hz Q h1 ⟨c, hd, hc1, hcz z hz, hcxy, hQ⟩⟩
  · rintro ⟨z, hz, hzd, c, hc1, hcz, hann, hcore, hQ⟩
    obtain ⟨hd, hcxy⟩ := cond2_of_cond4 hz hzd hcz hann (hcore ▸ Or.inl rfl)
    exact ⟨⟨z, hz⟩, c, hd, hc1, fun z' hz' => hz'.eq hz ▸ hcz, hcxy, hQ⟩

/-- The variant of `zero_disjunctive_iff_core` with (M₆) in place of (M₅). -/
private theorem zero_disjunctive_iff_mem_core (h1 : ∀ x y : M, x * y = 1 → x = 1 ∧ y = 1)
    (Q : M → Prop) :
    ((∃ z : M, IsZeroElem z) ∧ ∃ c : M, IsDisjunctiveElem c ∧ c ≠ 1 ∧
        (∀ z, IsZeroElem z → c ≠ z) ∧ (∀ x y, c = x * c * y → x = 1 ∧ y = 1) ∧ Q c) ↔
      ∃ z, IsZeroElem z ∧ IsDisjunctiveElem z ∧
        ∃ c, c ≠ 1 ∧ c ≠ z ∧ IsAnnihilator z c ∧ c ∈ monoidCore z ∧ Q c := by
  rw [zero_disjunctive_iff_core h1]
  constructor
  · rintro ⟨z, hz, hzd, c, hc1, hcz, hann, hcore, hQ⟩
    exact ⟨z, hz, hzd, c, hc1, hcz, hann, hcore ▸ Or.inl rfl, hQ⟩
  · rintro ⟨z, hz, hzd, c, hc1, hcz, hann, hcore, hQ⟩
    obtain ⟨hd, hcxy⟩ := cond2_of_cond4 hz hzd hcz hann hcore
    exact ⟨z, hz, core_of_disjunctive hz Q h1 ⟨c, hd, hc1, hcz, hcxy, hQ⟩⟩

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (3)]**, with `c ≠ 1` added to (M₅) (see
`fin_two_core_conditions_not_syntacticMonoid`). -/
theorem exists_mulEquiv_syntacticMonoid_iff_core {P : PointedPredicate} (hP : P.IsInvariant)
    (hPi : ∀ (X : Type) [Finite X] (L : Language X), [] ∉ L →
      P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) → IsInfixFree L) (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧
        P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ∧ Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ ∃ z, IsZeroElem z ∧
        IsDisjunctiveElem z ∧ ∃ c, c ≠ 1 ∧ c ≠ z ∧ IsAnnihilator z c ∧
          monoidCore z = {c, z} ∧ P M {c} := by
  rw [exists_mulEquiv_syntacticMonoid_iff hP hPi M]
  exact and_congr_right fun _ => and_congr_right fun h1 => zero_disjunctive_iff_core h1 _

/-- **[JurgensenKonstantinidis1997, Theorem 8.1, (1) ⇔ (4)]**, with `c ≠ 1` added to (M₆) (see
`fin_two_core_conditions_not_syntacticMonoid`). -/
theorem exists_mulEquiv_syntacticMonoid_iff_mem_core {P : PointedPredicate}
    (hP : P.IsInvariant)
    (hPi : ∀ (X : Type) [Finite X] (L : Language X), [] ∉ L →
      P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) → IsInfixFree L) (M : Type) [Monoid M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧
        P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ∧ Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsMulFG M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ ∃ z, IsZeroElem z ∧
        IsDisjunctiveElem z ∧ ∃ c, c ≠ 1 ∧ c ≠ z ∧ IsAnnihilator z c ∧
          c ∈ monoidCore z ∧ P M {c} := by
  rw [exists_mulEquiv_syntacticMonoid_iff hP hPi M]
  exact and_congr_right fun _ => and_congr_right fun h1 => zero_disjunctive_iff_mem_core h1 _

/-- **[JurgensenKonstantinidis1997, Example 8.1]**, the argument for an arbitrary infix code
`L` of nonempty words with `u ∈ L` (the source carries it out for `{0ⁿ1ⁿ2ⁿ | n ≥ 1}`, p. 568). In
the syntactic monoid of `L`, the class of the empty word is `{λ}`, so `syn L \ {1}` is a
subsemigroup; `L` is the class of `u`; and `c = σ_L(u)` is a disjunctive element distinct from
`1` and from the zero `z` with `c = x c y → x = y = 1`, an annihilator, and `core(syn L) = {c, z}`.
The source states only that `c` lies in the core. -/
theorem IsInfixFree.syntacticMonoid_conditions {X : Type} {L : Language X} (hL : IsInfixFree L)
    (hnil : [] ∉ L) {u : List X} (hu : u ∈ L) :
    (∀ w, L.homSyntacticMonoid (ofList w) = 1 ↔ w = []) ∧
      (∀ x y : L.SyntacticMonoid, x * y = 1 → x = 1 ∧ y = 1) ∧
      (∀ w, L.homSyntacticMonoid (ofList w) = L.homSyntacticMonoid (ofList u) ↔ w ∈ L) ∧
      ∃ z, IsZeroElem z ∧ IsDisjunctiveElem (L.homSyntacticMonoid (ofList u)) ∧
        L.homSyntacticMonoid (ofList u) ≠ 1 ∧ L.homSyntacticMonoid (ofList u) ≠ z ∧
        (∀ x y, L.homSyntacticMonoid (ofList u) = x * L.homSyntacticMonoid (ofList u) * y →
          x = 1 ∧ y = 1) ∧
        IsAnnihilator z (L.homSyntacticMonoid (ofList u)) ∧
        monoidCore z = {L.homSyntacticMonoid (ofList u), z} := by
  have hψ : ∀ x y : List X, L.homSyntacticMonoid (ofList x) = L.homSyntacticMonoid (ofList y) ↔
      ∀ w z, w ++ x ++ z ∈ L ↔ w ++ y ++ z ∈ L := fun _ _ =>
    _root_.Language.homSyntacticMonoid_iff_myhillCongruence
  obtain ⟨h1, hz, hd, hc1, hcz, hcxy⟩ :=
    syntacticConditions_of_hom (ψ := L.homSyntacticMonoid) (fun m => Con.mk'_surjective m) hψ hL
      hnil hu
  obtain ⟨-, c, -, hcz', hann, hcore, rfl⟩ := core_of_disjunctive hz
    (· = L.homSyntacticMonoid (ofList u)) h1 ⟨_, hd, hc1, hcz _ hz, hcxy, rfl⟩
  refine ⟨fun w => ⟨fun h => ?_, by rintro rfl; rfl⟩, h1, hom_eq_iff_mem hψ hL hu, _, hz, hd,
    hc1, hcz', hcxy, hann, hcore⟩
  have := ((hψ w []).mp (by simpa using h) [] u).mpr (by simpa using hu)
  exact ((mem_ctx_iff hL hu w []).mp (by simpa using this)).1

/-! ### Subdirect irreducibility and nilpotency -/

/-- A monoid is *subdirectly irreducible* [JurgensenKonstantinidis1997, §8, p. 574] if some
congruence other than the equality is contained in every congruence other than the equality.
Such a congruence is unique, and its existence forces at least two elements. -/
def IsSubdirectlyIrreducible (M : Type*) [Mul M] : Prop :=
  ∃ μ : Con M, μ ≠ ⊥ ∧ ∀ ρ : Con M, ρ ≠ ⊥ → μ ≤ ρ

/-- `M \ {1}` is *nilpotent* with zero `z` [JurgensenKonstantinidis1997, §8, p. 574]: for some
`n`, every product of `n` elements other than `1` is `z`, that is, `(M \ {1})ⁿ = {z}`. -/
def IsNilpotentExceptOne (z : M) : Prop :=
  ∃ n, ∀ l : List M, l.length = n → (∀ x ∈ l, x ≠ 1) → l.prod = z

/-- A congruence other than the equality relates two distinct elements. -/
private theorem exists_rel_ne_of_ne_bot {ρ : Con M} (hρ : ρ ≠ ⊥) : ∃ a b, ρ a b ∧ a ≠ b := by
  by_contra! h
  exact hρ (Con.ext fun a b => ⟨h a b, fun hab => hab ▸ ρ.refl a⟩)

/-- Below every element other than the zero `z` of a monoid with `M \ {1}` nilpotent lies an
annihilator other than `z`. -/
private theorem exists_annihilator {z : M} (hz : IsZeroElem z) (hnil : IsNilpotentExceptOne z)
    {t : M} (ht : t ≠ z) : ∃ x y, x * t * y ≠ z ∧ IsAnnihilator z (x * t * y) := by
  obtain ⟨n, hn⟩ := hnil
  suffices h : ∀ d (l : List M), (∀ x ∈ l, x ≠ 1) → n ≤ l.length + d → l.prod ≠ z →
      ∃ x y, x * l.prod * y ≠ z ∧ IsAnnihilator z (x * l.prod * y) by
    by_cases ht1 : t = 1
    · simpa [ht1] using h n [] (by simp) (by simp) (by simpa [ht1] using ht)
    · simpa using h n [t] (by simpa using ht1) (by simp) (by simpa using ht)
  intro d
  induction d with
  | zero =>
    intro l hl hlen hlz
    refine (hlz ?_).elim
    rw [← List.take_append_drop n l, List.prod_append,
      hn _ (by simp only [List.length_take]; omega) fun x hx => hl x (List.mem_of_mem_take hx),
      (hz _).1]
  | succ d ih =>
    intro l hl hlen hlz
    by_cases ha : IsAnnihilator z l.prod
    · exact ⟨1, 1, by simpa using hlz, by simpa using ha⟩
    simp only [IsAnnihilator, not_forall, not_and_or] at ha
    obtain ⟨m, hm, hm' | hm'⟩ := ha
    · obtain ⟨x, y, h⟩ := ih (l ++ [m]) (by simpa [or_imp, forall_and] using ⟨hl, hm⟩)
        (by simp only [List.length_append, List.length_singleton]; omega) (by simpa using hm')
      exact ⟨x, m * y, by simpa only [List.prod_append, List.prod_singleton, mul_assoc] using h⟩
    · obtain ⟨x, y, h⟩ := ih (m :: l) (by simpa using ⟨hm, hl⟩)
        (by simp only [List.length_cons]; omega)
        (by simpa using hm')
      exact ⟨x * m, y, by simpa only [List.prod_cons, mul_assoc] using h⟩

/-- For an annihilator `c ≠ z`, `x c y = z` unless `x = y = 1`. -/
private theorem mul_annihilator_mul_eq_iff {z c : M} (hz : IsZeroElem z) (hc : c ≠ z)
    (hann : IsAnnihilator z c) (x y : M) : x * c * y = z ↔ ¬(x = 1 ∧ y = 1) := by
  by_cases hx : x = 1
  · subst hx
    by_cases hy : y = 1
    · simpa [hy] using hc
    · simp [(hann y hy).1, hy]
  · simp [(hann x hx).2, (hz y).1, hx]

/-- The principal congruence `P_z` of `{z}`: `z` is disjunctive iff it is the equality. -/
private def zeroCon (z : M) : Con M where
  r a b := ∀ x y, x * a * y = z ↔ x * b * y = z
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h x y => (h x y).symm,
    fun h₁ h₂ x y => (h₁ x y).trans (h₂ x y)⟩
  mul' {a b c d} h₁ h₂ x y := by
    calc x * (a * c) * y = z ↔ x * a * (c * y) = z := by simp only [mul_assoc]
      _ ↔ x * b * (c * y) = z := h₁ x (c * y)
      _ ↔ x * b * c * y = z := by simp only [mul_assoc]
      _ ↔ x * b * d * y = z := h₂ (x * b) y
      _ ↔ x * (b * d) * y = z := by simp only [mul_assoc]

/-- The Rees congruence of the ideal `{c, z}`, which identifies `c` with the zero `z`. -/
private def reesCon {z c : M} (hz : IsZeroElem z) (hann : IsAnnihilator z c) : Con M where
  r a b := a = b ∨ a ∈ ({c, z} : Set M) ∧ b ∈ ({c, z} : Set M)
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm And.symm, fun h₁ h₂ => by
    rcases h₁ with rfl | ⟨ha, hb⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨-, hd⟩
      exacts [Or.inr ⟨ha, hb⟩, Or.inr ⟨ha, hd⟩]⟩
  mul' {a b a' b'} h₁ h₂ := by
    rcases h₁ with rfl | ⟨ha, hb⟩
    · rcases h₂ with rfl | ⟨ha', hb'⟩
      exacts [Or.inl rfl,
        Or.inr ⟨(mem_pair_mul hz hann ha' a).1, (mem_pair_mul hz hann hb' a).1⟩]
    · exact Or.inr ⟨(mem_pair_mul hz hann ha a').2, (mem_pair_mul hz hann hb b').2⟩

/-- **The result of [JurgensenKonstantinidis1997, ref. 121] quoted on p. 574**: in a monoid with
zero `z ≠ 1` such that `M \ {1}` is nilpotent, the zero is disjunctive iff the monoid is
subdirectly irreducible. The source asks `M \ {1}` to be a subsemigroup with at least two elements;
here neither (M₁) nor `|M \ {1}| ≥ 2` is assumed, only `|M| ≥ 2`. -/
theorem IsZeroElem.isDisjunctiveElem_iff_isSubdirectlyIrreducible {z : M} (hz : IsZeroElem z)
    (hz1 : z ≠ 1) (hnil : IsNilpotentExceptOne z) :
    IsDisjunctiveElem z ↔ IsSubdirectlyIrreducible M := by
  obtain ⟨x₀, y₀, hcz, hann⟩ := exists_annihilator hz hnil hz1.symm
  generalize x₀ * 1 * y₀ = c at hcz hann
  have hR : reesCon hz hann ≠ ⊥ := fun h => hcz (show (⊥ : Con M) c z from
    h ▸ (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩ : reesCon hz hann c z))
  constructor
  · intro hzd
    -- every congruence `ρ` other than the equality identifies `c` with `z`
    refine ⟨_, hR, fun ρ hρ => ?_⟩
    obtain ⟨a, b, hab, hne⟩ := exists_rel_ne_of_ne_bot hρ
    obtain ⟨x, y, hxy⟩ : ∃ x y, ¬(x * a * y = z ↔ x * b * y = z) := by
      by_contra! h
      exact hne (hzd a b h)
    have hρxy : ρ (x * a * y) (x * b * y) := ρ.mul (ρ.mul (ρ.refl x) hab) (ρ.refl y)
    obtain ⟨t, ht, hρt⟩ : ∃ t, t ≠ z ∧ ρ z t := by
      by_cases ha : x * a * y = z
      · exact ⟨_, fun h => hxy (iff_of_true ha h), by rw [← ha]; exact hρxy⟩
      · have hb : x * b * y = z := by
          by_contra hb
          exact hxy (iff_of_false ha hb)
        exact ⟨_, ha, by rw [← hb]; exact ρ.symm hρxy⟩
    obtain ⟨x', y', ht', hann'⟩ := exists_annihilator hz hnil ht
    have hz' : x' * z * y' = z := by rw [(hz x').2, (hz y').1]
    have hc' : x' * t * y' = c := hzd _ _ fun x y => by
      rw [mul_annihilator_mul_eq_iff hz ht' hann', mul_annihilator_mul_eq_iff hz hcz hann]
    have hzc : ρ z c := by
      have h := ρ.mul (ρ.mul (ρ.refl x') hρt) (ρ.refl y')
      rwa [hz', hc'] at h
    rintro a b (rfl | ⟨rfl | rfl, rfl | rfl⟩)
    exacts [ρ.refl _, ρ.refl _, ρ.symm hzc, hzc, ρ.refl _]
  · rintro ⟨μ, hμ, hle⟩ a₀ b₀ hab
    by_contra hne
    have hP : zeroCon z ≠ ⊥ := fun h => hne (show (⊥ : Con M) a₀ b₀ from
      h ▸ (hab : zeroCon z a₀ b₀))
    obtain ⟨a, b, hμab, hne⟩ := exists_rel_ne_of_ne_bot hμ
    have h1 : ∀ x y, x * a * y = z ↔ x * b * y = z := hle _ hP hμab
    have h11 := h1 1 1
    rcases hle _ hR hμab with h | ⟨rfl | rfl, rfl | rfl⟩
    · exact hne h
    all_goals simp_all

/-! ### Corollary 8.1: finite monoids -/

/-- In a monoid presenting the syntactic monoid of a finite language, `M \ {1}` is nilpotent: the
words longer than every word of `L` are syntactically congruent, and their image is the zero. -/
private theorem isNilpotentExceptOne_of_finite {X M : Type} [Monoid M] {L : Language X}
    (e : M ≃* L.SyntacticMonoid) (hL : (L : Set (List X)).Finite) {z : M} (hz : IsZeroElem z) :
    IsNilpotentExceptOne z := by
  obtain ⟨hs, hψ⟩ := hom_of_mulEquiv e
  set ψ := e.symm.toMonoidHom.comp L.homSyntacticMonoid
  have hmul : ∀ a b : List X, ψ (ofList a) * ψ (ofList b) = ψ (ofList (a ++ b)) := by
    intro a b; rw [ofList_append, map_mul]
  have hsurj : ∀ m, ∃ w : List X, ψ (ofList w) = m := fun m => by
    obtain ⟨a, rfl⟩ := hs m
    exact ⟨a.toList, by rw [ofList_toList]⟩
  obtain ⟨N, hN⟩ := (hL.image List.length).bddAbove
  have hlong : ∀ v v' : List X, N < v.length → N < v'.length → ψ (ofList v) = ψ (ofList v') :=
    fun v v' hv hv' => (hψ v v').mpr fun p q => iff_of_false
      (fun h => by have := hN ⟨_, h, rfl⟩; simp only [List.length_append] at this; omega)
      (fun h => by have := hN ⟨_, h, rfl⟩; simp only [List.length_append] at this; omega)
  have hword : ∀ l : List M, (∀ x ∈ l, x ≠ 1) →
      ∃ w : List X, l.length ≤ w.length ∧ ψ (ofList w) = l.prod := by
    intro l hl
    induction l with
    | nil => exact ⟨[], le_rfl, by simp⟩
    | cons m l ih =>
      obtain ⟨w, hw, hwl⟩ := ih fun x hx => hl x (List.mem_cons_of_mem _ hx)
      obtain ⟨a, rfl⟩ := hsurj m
      have ha : a ≠ [] := fun h => hl _ (List.mem_cons.mpr (Or.inl rfl)) (by simp [h])
      refine ⟨a ++ w, ?_, by rw [← hmul, hwl, List.prod_cons]⟩
      have := List.length_pos_of_ne_nil ha
      simp only [List.length_append, List.length_cons]
      omega
  refine ⟨N + 1, fun l hlen hl => ?_⟩
  obtain ⟨w, hw, hwl⟩ := hword l hl
  rw [← hwl]
  refine IsZeroElem.eq (fun m => ?_) hz
  obtain ⟨a, rfl⟩ := hsurj m
  rw [hmul, hmul]
  exact ⟨hlong _ _ (by simp only [List.length_append]; omega) (by omega),
    hlong _ _ (by simp only [List.length_append]; omega) (by omega)⟩

/-- **[JurgensenKonstantinidis1997, Corollary 8.1]**, with `c ≠ 1` added: let `P` be an invariant
predicate on pointed monoids such that every language `L ⊆ X⁺` over a finite alphabet on which `P`
holds is an infix code and an outfix code (`hPio`, the source's `L_P ⊆ L_i ∩ L_o`). A finite
monoid `M` is isomorphic to the syntactic monoid of a nonempty regular code `L ⊆ X⁺` on which `P`
holds iff `M` is subdirectly irreducible, `M \ {1}` is a nilpotent subsemigroup, and some element
`c ≠ 1, 0` of the core is an annihilator such that `P` holds on `(M, {c})`.

The proof combines Theorem 8.1, (1) ⇔ (4) (`exists_mulEquiv_syntacticMonoid_iff_mem_core`), the
finiteness of regular outfix codes (Theorem 6.2(a), `IsOutfixFree.finite_of_isRegular`), and the
equivalence of a disjunctive zero with subdirect irreducibility
(`IsZeroElem.isDisjunctiveElem_iff_isSubdirectlyIrreducible`, the result of ref. [121]). As
printed, `c` may be `1`; the monoid `{1, 0}` with `c = 1` then satisfies the conditions without
being such a syntactic monoid (`fin_two_core_conditions_not_syntacticMonoid`). Since `M` is
finite, the regularity of `L` is automatic. The alphabet conventions are those of
`exists_mulEquiv_syntacticMonoid_iff`. -/
theorem exists_mulEquiv_syntacticMonoid_isRegular_iff {P : PointedPredicate}
    (hP : P.IsInvariant)
    (hPio : ∀ (X : Type) [Finite X] (L : Language X), [] ∉ L →
      P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) → IsInfixFree L ∧ IsOutfixFree L)
    (M : Type) [Monoid M] [Finite M] :
    (∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧ L.IsRegular ∧
        P (FreeMonoid X) (FreeMonoid.toList ⁻¹' L) ∧ Nonempty (M ≃* L.SyntacticMonoid)) ↔
      IsSubdirectlyIrreducible M ∧ (∀ x y : M, x * y = 1 → x = 1 ∧ y = 1) ∧ ∃ z, IsZeroElem z ∧
        IsNilpotentExceptOne z ∧ ∃ c, c ≠ 1 ∧ c ≠ z ∧ IsAnnihilator z c ∧ c ∈ monoidCore z ∧
          P M {c} := by
  have h81 := exists_mulEquiv_syntacticMonoid_iff_mem_core hP
    (fun X _ L hL hPL => (hPio X L hL hPL).1) M
  have hz1 : ∀ {z c : M}, IsZeroElem z → c ≠ 1 → z ≠ 1 := fun {z c} hz hc1 h =>
    hc1 (by rw [← mul_one c, ← h, (hz c).2])
  constructor
  · rintro ⟨X, hX, L, hne, hnil, hreg, hPL, ⟨e⟩⟩
    obtain ⟨-, h1, z, hz, hzd, c, hc1, hcz, hann, hcore, hPc⟩ :=
      h81.mp ⟨X, hX, L, hne, hnil, hPL, ⟨e⟩⟩
    have hnz := isNilpotentExceptOne_of_finite e
      ((hPio X L hnil hPL).2.finite_of_isRegular hreg) hz
    exact ⟨(hz.isDisjunctiveElem_iff_isSubdirectlyIrreducible (hz1 hz hc1) hnz).mp hzd, h1, z, hz,
      hnz, c, hc1, hcz, hann, hcore, hPc⟩
  · rintro ⟨hsi, h1, z, hz, hnz, c, hc1, hcz, hann, hcore, hPc⟩
    obtain ⟨X, hX, L, hne, hnil, hPL, ⟨e⟩⟩ := h81.mpr ⟨inferInstance, h1, z, hz,
      (hz.isDisjunctiveElem_iff_isSubdirectlyIrreducible (hz1 hz hc1) hnz).mpr hsi, c, hc1, hcz,
      hann, hcore, hPc⟩
    exact ⟨X, hX, L, hne, hnil, (_root_.Language.IsRegular.iff_finite_syntacticMonoid L).mpr
      (Finite.of_equiv M e.toEquiv), hPL, ⟨e⟩⟩

/-- The source's conditions (3) and (4) of Theorem 8.1 and Corollary 8.1 need `c ≠ 1`: the
two-element monoid `{1, 0}` (here `Fin 2`) with `c = 1` satisfies (M₀), (M₁), (M₄), (M₅), and `I_i`
on `(M, {c})`; it is also subdirectly irreducible and `M \ {1} = {0}` is nilpotent. Yet it is not
the syntactic monoid of a nonempty infix code, so neither of any code in a class `L_P ⊆ L_i`.
For Corollary 8.1 this refutes the printed statement for every admissible `P` (`L_P ⊆ L_i ∩ L_o`)
that holds on `({1, 0}, {1})`, for instance `I_h`: in `{1, 0}` a product is `1` only if all its
factors are (this instance of `I_h` is checked by hand, not formalized). -/
theorem fin_two_core_conditions_not_syntacticMonoid :
    (IsMulFG (Fin 2) ∧ IsSubdirectlyIrreducible (Fin 2) ∧
      (∀ x y : Fin 2, x * y = 1 → x = 1 ∧ y = 1) ∧
      ∃ z : Fin 2, IsZeroElem z ∧ IsDisjunctiveElem z ∧ IsNilpotentExceptOne z ∧ ∃ c, c ≠ z ∧
        IsAnnihilator z c ∧ monoidCore z = {c, z} ∧ infixCondition (Fin 2) {c}) ∧
    ¬ ∃ (X : Type) (_ : Finite X) (L : Language X), (∃ u, u ∈ L) ∧ [] ∉ L ∧ IsInfixFree L ∧
      Nonempty (Fin 2 ≃* L.SyntacticMonoid) := by
  have hall : ∀ t : Fin 2, t ∈ ({1, 0} : Set (Fin 2)) := fun t => by fin_cases t <;> simp
  have h1 : ∀ x y : Fin 2, x * y = 1 → x = 1 ∧ y = 1 := by decide
  have hz : IsZeroElem (0 : Fin 2) := fun m => by simp
  have hd : IsDisjunctiveElem (0 : Fin 2) := by unfold IsDisjunctiveElem; decide
  have hnil : IsNilpotentExceptOne (0 : Fin 2) := ⟨1, fun l hl hne => by
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hl
    have := hne x (by simp)
    fin_cases x <;> simp_all⟩
  refine ⟨⟨inferInstance,
    (hz.isDisjunctiveElem_iff_isSubdirectlyIrreducible (by decide) hnil).mp hd, h1, 0, hz, hd, hnil,
    1,
    by decide, by unfold IsAnnihilator; decide, Set.Subset.antisymm
      (Set.sInter_subset_of_mem ⟨⟨⟨1, Or.inl rfl⟩, fun n _ m => ⟨hall _, hall _⟩⟩, ?_⟩)
      fun t _ => Set.mem_sInter.mpr fun N ⟨hN, hNz⟩ => ?_,
    fun u hu x y h => h1 x y (by simpa [Set.mem_singleton_iff.mp hu] using h)⟩, ?_⟩
  · intro h
    have : (1 : Fin 2) ∈ ({0} : Set (Fin 2)) := h ▸ Or.inl rfl
    simp at this
  · obtain ⟨a, haN, ha0⟩ : ∃ a ∈ N, a ≠ 0 := by
      by_contra h
      push Not at h
      obtain ⟨n₀, hn₀⟩ := hN.1
      exact hNz (Set.eq_singleton_iff_unique_mem.mpr
        ⟨by simpa using (hN.2 n₀ hn₀ 0).1, h⟩)
    have ha1 : a = 1 := by fin_cases a <;> simp_all
    subst ha1
    have h0 : (0 : Fin 2) ∈ N := by simpa using (hN.2 1 haN 0).1
    fin_cases t <;> simpa
  · rintro ⟨X, hX, L, hne, hnil, hL, he⟩
    obtain ⟨-, -, -, c, -, hc1, hcz, -⟩ :=
      (exists_mulEquiv_syntacticMonoid_isInfixFree_iff (Fin 2)).mp ⟨X, hX, L, hne, hnil, hL, he⟩
    have := hcz 0 fun m => by simp
    fin_cases c <;> simp_all

/-- **[JurgensenKonstantinidis1997, Example 8.2]**: the syntactic monoid of the infix code `{a}`
over `{a}` is also the syntactic monoid of `b*ab*` over `{a, b}`, which is not an infix code; the
syntactic morphism of `b*ab*` erases `b`. So Theorem 8.1 characterizes the monoids, not the
languages, and its proof needs a non-erasing presentation. Here `{a}` is `Unit`, and `{a, b}` is
`Bool` with `a = true` and `b = false`, so `b*ab*` is the set of words with exactly one `true`. The
source identifies both monoids with `{1, c, 0}`, `c² = 0`; that description is not formalized. -/
theorem syntacticMonoid_singleton_mulEquiv_not_isInfixFree :
    Nonempty (({[()]} : Language Unit).SyntacticMonoid ≃*
      _root_.Language.SyntacticMonoid {w : List Bool | w.count true = 1}) ∧
    IsInfixFree ({[()]} : Language Unit) ∧
    ¬ IsInfixFree ({w | w.count true = 1} : Language Bool) ∧
    _root_.Language.homSyntacticMonoid {w : List Bool | w.count true = 1} (of false) = 1 := by
  let f : FreeMonoid Bool →* FreeMonoid Unit := FreeMonoid.lift fun b => if b then of () else 1
  have hf : ∀ w : List Bool, f (ofList w) = ofList (List.replicate (w.count true) ()) := by
    intro w
    induction w with
    | nil => rfl
    | cons b w ih => cases b <;> simp [f, ofList_cons, ih, List.replicate_succ]
  have hU : ∀ l : List Unit, l ∈ ({[()]} : Language Unit) ↔ l.length = 1 := fun l =>
    ⟨fun h => by rw [Set.mem_singleton_iff.mp h]; rfl, fun h => by
      obtain ⟨⟨⟩, rfl⟩ := List.length_eq_one_iff.mp h; rfl⟩
  have hs : Function.Surjective (({[()]} : Language Unit).homSyntacticMonoid.comp f) := by
    intro m
    obtain ⟨v, rfl⟩ := Con.mk'_surjective m
    refine ⟨ofList (List.replicate v.toList.length true), ?_⟩
    rw [MonoidHom.comp_apply, hf, List.count_replicate_self]
    congr 1
    rw [← ofList_toList v]
    exact congrArg ofList (List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩).symm
  refine ⟨⟨mulEquivSyntacticMonoid hs fun x y => ?_⟩, fun x hx y hy _ =>
    (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm,
    fun h => absurd (h [true] rfl [false, true] rfl ⟨[false], [], rfl⟩) (by simp), ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hf, hf,
      _root_.Language.homSyntacticMonoid_iff_myhillCongruence]
    change (∀ p q : List Unit, _ ↔ _) ↔
      ∀ w z : List Bool, (w ++ x ++ z).count true = 1 ↔ (w ++ y ++ z).count true = 1
    simp only [hU, List.length_append, List.length_replicate, List.count_append]
    constructor
    · intro h w z
      simpa using h (List.replicate (w.count true) ()) (List.replicate (z.count true) ())
    · intro h p q
      simpa using h (List.replicate p.length true) (List.replicate q.length true)
  · change _ = _root_.Language.homSyntacticMonoid {w : List Bool | w.count true = 1} (ofList [])
    exact _root_.Language.homSyntacticMonoid_iff_myhillCongruence.mpr fun w z =>
      show (w ++ [false] ++ z).count true = 1 ↔ (w ++ [] ++ z).count true = 1 by
        simp [List.count_append]

end Cslib.Language
