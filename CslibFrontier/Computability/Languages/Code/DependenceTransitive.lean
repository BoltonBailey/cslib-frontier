/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Languages.Code.Dependence
public import CslibFrontier.Computability.Languages.SardinasPatterson
public import Mathlib.Order.Closure

/-!
# Transitive dependence systems and closure operators

Jürgensen and Konstantinidis [JurgensenKonstantinidis1997, §6, pp. 547–548] call a dependence
system `D` *transitive* if its span `⟨X⟩` (`depSpan D X`) is idempotent (Definition 6.4).
Theorem 6.1 characterizes these spans: they are exactly the algebraic closure operators with the
exchange property

  `y ∉ σ(X) ∧ y ∈ σ(X ∪ {z}) → z ∈ σ(X ∪ {y})`,

where a closure operator `σ` on `2^S` is *algebraic* if every `a ∈ σ(X)` lies in `σ(X')` for a
finite `X' ⊆ X` (p. 547). Closure operators are Mathlib's `ClosureOperator (Set S)`; algebraicity
and the exchange property are stated as explicit hypotheses.

## Main definitions

* `Cslib.Language.IsTransitiveDependence`: Definition 6.4.
* `Cslib.Language.spanClosure`: the closure operator of the closure system of closed sets
  (Lemma 6.1(c)).
* `Cslib.Language.IsTransitiveDependence.closureOperator`: the span of a transitive dependence as
  a closure operator.
* `Cslib.Language.closureDependence`: the dependence system of a closure operator, whose dependent
  sets contain an element in the closure of the other elements.

## Main results

* `Cslib.Language.spanClosure_exists_finite`: the closure system of closed sets is algebraic, the
  remaining part of Lemma 6.1(c).
* `Cslib.Language.depSpan_exchange`: the span of every dependence system has the exchange
  property.
* `Cslib.Language.IsTransitiveDependence.exists_closureOperator` (Theorem 6.1(1)) and
  `Cslib.Language.exists_isTransitiveDependence_depSpan_eq` (Theorem 6.1(2)).
* `Cslib.Language.notCode_transitivity_counterexample` (Example 6.2) and
  `Cslib.Language.not_isTransitiveDependence_notCode`: code dependence is not transitive.

## References

* [H. Jürgensen, S. Konstantinidis, *Codes*][JurgensenKonstantinidis1997], in *Handbook of Formal
  Languages*, Vol. 1, Ch. 8, pp. 511–607, 1997.
-/

@[expose] public section

namespace Cslib.Language

open InformationTheory

section Closure

variable {S : Type*} {D : Set (Set S)}

/-- Definition 6.4: a dependence `D` is *transitive* if `⟨⟨X⟩⟩ = ⟨X⟩` for every `X`. -/
def IsTransitiveDependence (D : Set (Set S)) : Prop :=
  ∀ X, depSpan D (depSpan D X) = depSpan D X

/-- Lemma 6.1(c): the closure operator of the closure system of closed sets, sending `X` to the
least closed superset of `X`. -/
def spanClosure (D : Set (Set S)) : ClosureOperator (Set S) :=
  .ofCompletePred (IsSpanClosed D) fun _ => isSpanClosed_sInter

/-- **Lemma 6.1(c), algebraicity.** The closure system of closed sets is algebraic: every element
of the closure of `X` lies in the closure of a finite subset of `X`. -/
theorem spanClosure_exists_finite (hD : IsDependenceSystem D) {X : Set S} {a : S}
    (ha : a ∈ spanClosure D X) : ∃ X' ⊆ X, X'.Finite ∧ a ∈ spanClosure D X' := by
  let V := {b | ∃ X' ⊆ X, X'.Finite ∧ b ∈ spanClosure D X'}
  have hV : IsSpanClosed D V := by
    refine Set.Subset.antisymm (fun b hb => ?_) (subset_depSpan _)
    obtain ⟨Y, hYV, hYfin, -, hbY⟩ := hb.exists_finite hD
    choose! F hFX hFfin hF using fun y (hy : y ∈ Y) =>
      (hYV hy : ∃ X' ⊆ X, X'.Finite ∧ y ∈ spanClosure D X')
    refine ⟨⋃ y ∈ Y, F y, Set.iUnion₂_subset hFX, hYfin.biUnion hFfin, ?_⟩
    have hY : Y ⊆ spanClosure D (⋃ y ∈ Y, F y) := fun y hy =>
      (spanClosure D).monotone (Set.subset_biUnion_of_mem (u := F) hy) (hF y hy)
    have hcl : IsSpanClosed D (spanClosure D (⋃ y ∈ Y, F y)) :=
      (spanClosure D).isClosed_closure _
    exact hcl ▸ depSpan_mono hY hbY
  refine (spanClosure D).closure_min (fun b hb => ?_) hV ha
  exact ⟨{b}, Set.singleton_subset_iff.mpr hb, Set.finite_singleton b,
    (spanClosure D).le_closure _ rfl⟩

/-- For a transitive dependence the span is idempotent, so it is a closure operator. -/
def IsTransitiveDependence.closureOperator (hD : IsTransitiveDependence D) :
    ClosureOperator (Set S) :=
  .mk' (depSpan D) (fun _ _ => depSpan_mono) subset_depSpan fun X => (hD X).le

@[simp]
theorem IsTransitiveDependence.closureOperator_apply (hD : IsTransitiveDependence D) (X : Set S) :
    hD.closureOperator X = depSpan D X :=
  rfl

/-- For a transitive dependence, the span is the closure of Lemma 6.1(c). -/
theorem IsTransitiveDependence.spanClosure_eq (hD : IsTransitiveDependence D) :
    spanClosure D = hD.closureOperator :=
  ClosureOperator.ext_isClosed _ _ fun _ => Iff.rfl

/-- The exchange property of Theorem 6.1(1): if `y` is not in the span of `X` but is in the span
of `X ∪ {z}`, then `z` is in the span of `X ∪ {y}`. It holds for every dependence system. -/
theorem depSpan_exchange (hD : IsDependenceSystem D) {X : Set S} {y z : S}
    (hy : y ∉ depSpan D X) (hyz : y ∈ depSpan D (insert z X)) :
    z ∈ depSpan D (insert y X) := by
  rcases hyz with hyz | ⟨X', hX', hind, hdep⟩
  · rcases hyz with rfl | hyX
    · exact Or.inl (Set.mem_insert _ _)
    · exact (hy (Or.inl hyX)).elim
  by_cases hzX : z ∈ X
  · exact Or.inl (Set.mem_insert_of_mem _ hzX)
  have hX'' : X' \ {z} ⊆ X := fun x hx =>
    (Set.mem_insert_iff.mp (hX' hx.1)).resolve_left hx.2
  have hzX' : z ∈ X' := by
    by_contra h
    exact hy (Or.inr ⟨X', fun x hx => hX'' ⟨hx, fun hxz => h (hxz ▸ hx)⟩, hind, hdep⟩)
  have hind' : insert y (X' \ {z}) ∉ D := fun h =>
    hy (Or.inr ⟨X' \ {z}, hX'', fun h' => hind (hD.mem_of_subset h' Set.sdiff_subset), h⟩)
  refine Or.inr ⟨insert y (X' \ {z}), Set.insert_subset_insert hX'', hind', ?_⟩
  rwa [Set.insert_comm, Set.insert_sdiff_singleton, Set.insert_eq_of_mem hzX']

/-- **Jürgensen–Konstantinidis, Theorem 6.1(1).** The span of a transitive dependence system is
an algebraic closure operator with the exchange property. -/
theorem IsTransitiveDependence.exists_closureOperator (hD : IsDependenceSystem D)
    (ht : IsTransitiveDependence D) :
    ∃ σ : ClosureOperator (Set S), ⇑σ = depSpan D ∧
      (∀ X a, a ∈ σ X → ∃ X' ⊆ X, X'.Finite ∧ a ∈ σ X') ∧
      ∀ X y z, y ∉ σ X → y ∈ σ (insert z X) → z ∈ σ (insert y X) :=
  ⟨ht.closureOperator, rfl, fun _ _ ha =>
    let ⟨X', hX', hfin, _, ha'⟩ := DependsOn.exists_finite hD ha
    ⟨X', hX', hfin, ha'⟩, fun _ _ _ => depSpan_exchange hD⟩

/-- The dependence of a closure operator `σ`: a set is dependent if one of its elements lies in the
closure of the others. -/
def closureDependence (σ : ClosureOperator (Set S)) : Set (Set S) :=
  {L | ∃ a ∈ L, a ∈ σ (L \ {a})}

variable {σ : ClosureOperator (Set S)}

/-- The dependence of an algebraic closure operator is a dependence system. -/
theorem isDependenceSystem_closureDependence
    (halg : ∀ X a, a ∈ σ X → ∃ X' ⊆ X, X'.Finite ∧ a ∈ σ X') :
    IsDependenceSystem (closureDependence σ) := by
  intro L
  constructor
  · rintro ⟨a, haL, ha⟩
    obtain ⟨F, hF, hfin, haF⟩ := halg _ a ha
    refine ⟨insert a F, Set.insert_subset haL fun x hx => (hF hx).1, hfin.insert a,
      Set.insert_nonempty _ _, a, Set.mem_insert _ _, σ.monotone (fun x hx => ?_) haF⟩
    exact ⟨Set.mem_insert_of_mem _ hx, (hF hx).2⟩
  · rintro ⟨L', hL', -, -, b, hb, hbL'⟩
    exact ⟨b, hL' hb, σ.monotone (Set.sdiff_subset_sdiff_left hL') hbL'⟩

/-- The span of the dependence of an algebraic closure operator with the exchange property is the
closure operator itself. -/
theorem depSpan_closureDependence
    (halg : ∀ X a, a ∈ σ X → ∃ X' ⊆ X, X'.Finite ∧ a ∈ σ X')
    (hex : ∀ X y z, y ∉ σ X → y ∈ σ (insert z X) → z ∈ σ (insert y X)) (X : Set S) :
    depSpan (closureDependence σ) X = σ X := by
  refine Set.Subset.antisymm ?_ fun a ha => ?_
  · rintro a (ha | ⟨X', hX', hind, b, hb, hbX'⟩)
    · exact σ.le_closure X ha
    rcases eq_or_ne b a with rfl | hba
    · refine σ.monotone (show insert b X' \ {b} ⊆ X from fun x hx => ?_) hbX'
      exact hX' ((Set.mem_insert_iff.mp hx.1).resolve_left hx.2)
    have hbX : b ∈ X' := (Set.mem_insert_iff.mp hb).resolve_left hba
    rw [Set.insert_sdiff_of_notMem _ (Ne.symm hba)] at hbX'
    have := hex _ b a (fun h => hind ⟨b, hbX, h⟩) hbX'
    rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hbX] at this
    exact σ.monotone hX' this
  by_cases haX : a ∈ X
  · exact Or.inl haX
  obtain ⟨F, hFX, hFfin, haF⟩ := halg X a ha
  have hfin : {G | G ⊆ F ∧ a ∈ σ G}.Finite := hFfin.finite_subsets.subset fun G hG => hG.1
  obtain ⟨G, hGF, hG⟩ :=
    hfin.exists_le_minimal (show F ∈ {G | G ⊆ F ∧ a ∈ σ G} from ⟨le_rfl, haF⟩)
  have haG : a ∉ G := fun h => haX (hFX (hGF h))
  refine Or.inr ⟨G, hGF.trans hFX, fun ⟨b, hbG, hb⟩ => ?_, a, Set.mem_insert _ _, ?_⟩
  · have hsub : G ⊆ σ (G \ {b}) := fun x hx => by
      by_cases hxb : x = b
      · exact hxb ▸ hb
      · exact σ.le_closure _ ⟨hx, hxb⟩
    have := hG.2 (y := G \ {b}) ⟨Set.sdiff_subset.trans hG.1.1,
      σ.le_closure_iff.mp hsub hG.1.2⟩ Set.sdiff_subset hbG
    exact this.2 rfl
  · rw [Set.insert_sdiff_self_of_notMem haG]
    exact hG.1.2

/-- **Jürgensen–Konstantinidis, Theorem 6.1(2).** Every algebraic closure operator with the
exchange property is the span of a transitive dependence system. -/
theorem exists_isTransitiveDependence_depSpan_eq
    (halg : ∀ X a, a ∈ σ X → ∃ X' ⊆ X, X'.Finite ∧ a ∈ σ X')
    (hex : ∀ X y z, y ∉ σ X → y ∈ σ (insert z X) → z ∈ σ (insert y X)) :
    ∃ D : Set (Set S), IsDependenceSystem D ∧ IsTransitiveDependence D ∧
      ∀ X, depSpan D X = σ X :=
  ⟨closureDependence σ, isDependenceSystem_closureDependence halg,
    fun X => by simp only [depSpan_closureDependence halg hex, ClosureOperator.idempotent],
    depSpan_closureDependence halg hex⟩

/-- Non-vacuity: on `Bool`, the dependence whose only dependent set is `{0, 1}` is a transitive
`3`-dependence system whose span is not the identity (`⟨0⟩ = {0, 1}`). -/
private example :
    IsNDependenceSystem 3 ({Set.univ} : Set (Set Bool)) ∧
      IsTransitiveDependence ({Set.univ} : Set (Set Bool)) ∧
      depSpan {Set.univ} {false} = Set.univ := by
  have h₁ : ∀ X : Set Bool, X.Nonempty → depSpan {Set.univ} X = Set.univ := by
    rintro X ⟨b, hb⟩
    refine Set.eq_univ_of_forall fun a => ?_
    by_cases hab : a = b
    · exact Or.inl (hab ▸ hb)
    refine Or.inr ⟨{b}, Set.singleton_subset_iff.mpr hb, ?_, ?_⟩
    · cases b <;> simp [Set.ext_iff]
    · cases a <;> cases b <;> simp_all [Set.ext_iff]
  have h₀ : depSpan {Set.univ} (∅ : Set Bool) = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun a => ?_
    rintro (h | ⟨X', hX', -, h⟩)
    · exact h
    · rw [Set.subset_empty_iff.mp hX'] at h
      cases a <;> simp [Set.ext_iff] at h
  refine ⟨fun L => ⟨fun h => ⟨L, le_rfl, ?_, ?_, h⟩, fun ⟨L', hL', _, _, h⟩ => ?_⟩,
    fun X => ?_, h₁ _ (Set.singleton_nonempty _)⟩
  · rw [Set.mem_singleton_iff.mp h, Set.encard_univ]
    rw [ENat.card_eq_coe_fintype_card, Fintype.card_bool]
    exact_mod_cast (by decide : 2 < 3)
  · exact (Set.mem_singleton_iff.mp h) ▸ Set.univ_nonempty
  · exact Set.mem_singleton_iff.mpr
      (Set.eq_univ_of_univ_subset (Set.mem_singleton_iff.mp h ▸ hL'))
  · rcases X.eq_empty_or_nonempty with rfl | hX
    · rw [h₀, h₀]
    · rw [h₁ X hX, h₁ _ Set.univ_nonempty]

end Closure

section Codes

/-- **Jürgensen–Konstantinidis, Example 6.2.** For `v = 01`, `w = 0110`, `u = 100110` and
`z = 010110` over `{0, 1}` (written `false`, `true`), the sets `{u, v}`, `{v, w}` and `{u, v, z}`
are codes and `{u, v, w}` and `{v, w, z}` are not. Hence, for code dependence,
`w ∈ ⟨u, v⟩` and `z ∉ ⟨u, v⟩`, but `z ∈ ⟨⟨u, v⟩⟩`. -/
theorem notCode_transitivity_counterexample :
    let D : Set (Set (List Bool)) := {L | ¬ IsUniquelyDecodable L}
    let v := [false, true]
    let w := [false, true, true, false]
    let u := [true, false, false, true, true, false]
    let z := [false, true, false, true, true, false]
    IsUniquelyDecodable {u, v} ∧ IsUniquelyDecodable {v, w} ∧ IsUniquelyDecodable {u, v, z} ∧
      ¬ IsUniquelyDecodable {u, v, w} ∧ ¬ IsUniquelyDecodable {v, w, z} ∧
      w ∈ depSpan D {u, v} ∧ z ∉ depSpan D {u, v} ∧ z ∈ depSpan D (depSpan D {u, v}) := by
  intro D v w u z
  have key : IsUniquelyDecodable (({u, v} : Finset (List Bool)) : Set (List Bool)) ∧
      IsUniquelyDecodable (({v, w} : Finset (List Bool)) : Set (List Bool)) ∧
      IsUniquelyDecodable (({u, v, z} : Finset (List Bool)) : Set (List Bool)) ∧
      ¬ IsUniquelyDecodable (({u, v, w} : Finset (List Bool)) : Set (List Bool)) ∧
      ¬ IsUniquelyDecodable (({v, w, z} : Finset (List Bool)) : Set (List Bool)) := by
    decide
  simp only [Finset.coe_insert, Finset.coe_singleton] at key
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := key
  have hw : w ∈ depSpan D {u, v} :=
    Or.inr ⟨{u, v}, le_rfl, not_not_intro h₁, by
      rwa [Set.insert_comm, Set.pair_comm w v]⟩
  refine ⟨h₁, h₂, h₃, h₄, h₅, hw, ?_, Or.inr ⟨{v, w}, ?_, not_not_intro h₂, ?_⟩⟩
  · rintro (h | ⟨X', hX', -, hdep⟩)
    · simp [z, u, v] at h
    · refine hdep (h₃.anti (Set.insert_subset (by simp) (hX'.trans ?_)))
      exact Set.insert_subset_insert (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  · exact Set.insert_subset (Or.inl (Set.mem_insert_of_mem _ rfl))
      (Set.singleton_subset_iff.mpr hw)
  · rwa [Set.insert_comm z v, Set.pair_comm z w]

/-- **Jürgensen–Konstantinidis, p. 548.** Code dependence (Example 6.1) is not transitive. -/
theorem not_isTransitiveDependence_notCode :
    ¬ IsTransitiveDependence {L : Set (List Bool) | ¬ IsUniquelyDecodable L} := fun h => by
  obtain ⟨-, -, -, -, -, -, hz, hz'⟩ := notCode_transitivity_counterexample
  exact hz (h _ ▸ hz')

end Codes

end Cslib.Language
