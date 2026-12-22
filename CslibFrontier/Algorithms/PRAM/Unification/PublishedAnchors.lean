/-
Copyright (c) 2026 Win Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Win Wang
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.PRAM.Unification.Publication
public import CslibFrontier.Foundations.TermRewriting.RankedTermGraph.Synchronous

/-!
# Published descriptors as Huet class anchors

Positive constructor codes, injective on occurring ranked heads, identify
the tag test with graph clash freedom. On a clash-free partition the published
IDs therefore supply the graph's anchors.

## Main results

* `homogeneous_iff_clashFree` equates agreement of encoded tags with compatibility
  of constructor symbols in each class.
* `exists_published_anchors` realizes the class anchors by the published IDs.
-/

public section

namespace Cslib.TermRewriting.RankedTermGraph.Parallel

open FirstOrder PRAM

universe u v

variable {L : Language.{u, v}} {n : ℕ}

/-- Zero marks variables. Two constructors receive the same tag exactly
when their ranked heads agree. No numbering of unused symbols is needed. -/
structure TagEncoding (G : RankedTermGraph L (Fin n)) (tag : Fin n → ℕ) : Prop where
  /-- The zero tag distinguishes variables from constructors. -/
  zero (i : Fin n) : tag i = 0 ↔ G.node i = .var
  /-- Tags represent exactly the equality relation on occurring ranked heads. -/
  same {i j : Fin n} {arity arity' : ℕ} {f : L.Functions arity} {g : L.Functions arity'}
    {xs : Fin arity → Fin n} {ys : Fin arity' → Fin n} :
    G.node i = .app f xs → G.node j = .app g ys →
      (tag i = tag j ↔ (⟨arity, f⟩ : Σ a, L.Functions a) = ⟨arity', g⟩)

/-- A constructor lane follows the nonzero branch of the tag test. -/
theorem TagEncoding.nonzero {G : RankedTermGraph L (Fin n)} {tag : Fin n → ℕ}
    (encoding : TagEncoding G tag) {i : Fin n} {arity : ℕ} {f : L.Functions arity}
    {xs : Fin arity → Fin n} (hi : G.node i = .app f xs) : tag i ≠ 0 := by
  rw [ne_eq, encoding.zero, hi]
  simp

/-- The clash test can read every occupied constructor class's published anchor.
The retrieved vertex is a constructor with the expected class label. -/
theorem published_bounds {input : ClashFlags.Inputs n}
    (published : input.Published) :
    ∃ bounds : ClashFlags.Bounds input, ∀ i (hi : input.tag i ≠ 0),
      input.tag (bounds.anchorOf i hi) ≠ 0 ∧
      input.label (bounds.anchorOf i hi) = input.label i := by
  have vertex (i : Fin n) (hi : input.tag i ≠ 0) :
      ∃ v : Fin n, input.label v = input.label i ∧ input.tag v ≠ 0 ∧
        input.anchor (input.label i) = v.val := by
    obtain ⟨v, hv, ⟨hl, ht⟩, _⟩ := published.minimum ⟨i, rfl, hi⟩
    exact ⟨v, hl, ht, hv⟩
  let bounds : ClashFlags.Bounds input := ⟨fun i hi => by
    obtain ⟨v, _, _, hv⟩ := vertex i hi
    exact hv.symm ▸ v.isLt⟩
  refine ⟨bounds, fun i hi => ?_⟩
  obtain ⟨v, hlabel, htag, hval⟩ := vertex i hi
  rw [show bounds.anchorOf i hi = v from Fin.ext hval]
  exact ⟨htag, hlabel⟩

/-- Homogeneous constructor tags are exactly the graph's clash-free condition
when the tags faithfully encode ranked heads. -/
theorem homogeneous_iff_clashFree {G : RankedTermGraph L (Fin n)} {input : ClashFlags.Inputs n}
    (encoding : TagEncoding G input.tag) :
    ClashFlags.Homogeneous input ↔ G.ClashFree (Setoid.ker input.label) := by
  constructor
  · intro homogeneous i j arity arity' f g xs ys hi hj hlabel
    exact (encoding.same hi hj).mp
      (homogeneous i j (encoding.nonzero hi) (encoding.nonzero hj) hlabel)
  · intro clashFree i j hti htj hlabel
    cases hi : G.node i with
    | var => exact (hti ((encoding.zero _).mpr hi)).elim
    | app f xs =>
      cases hj : G.node j with
      | var => exact (htj ((encoding.zero _).mpr hj)).elim
      | app g ys =>
        exact (encoding.same hi hj).mpr (clashFree hi hj hlabel)

/-- The concrete published IDs give a lawful Huet anchor map on a clash-free
flat partition. Variable-only classes use the flat label itself. -/
theorem exists_published_anchors {G : RankedTermGraph L (Fin n)}
    {input : ClashFlags.Inputs n} (encoding : TagEncoding G input.tag)
    (flat : ∀ i, input.label (input.label i) = input.label i)
    (published : input.Published)
    (clashFree : G.ClashFree (Setoid.ker input.label)) :
    ∃ anchor : G.Anchors (Setoid.ker input.label),
      (∀ i, input.tag i ≠ 0 →
        input.anchor (input.label i) =
          (anchor.vertex (Quotient.mk (Setoid.ker input.label) i)).val) ∧
      ∀ i, (∀ v, input.label v = input.label i → input.tag v = 0) →
        anchor.vertex (Quotient.mk (Setoid.ker input.label) i) = input.label i := by
  classical
  let pick (c : Fin n) : Fin n := if h : input.anchor c < n then ⟨input.anchor c, h⟩ else c
  have occupied {c : Fin n} (h : ∃ v, input.label v = c ∧ input.tag v ≠ 0) :
      input.label (pick c) = c ∧ input.tag (pick c) ≠ 0 ∧ input.anchor c = (pick c).val := by
    obtain ⟨v, hval, ⟨hlabel, htag⟩, _⟩ := published.minimum h
    have hvalid : input.anchor c < n := hval.symm ▸ v.isLt
    have hpick : pick c = v := by
      dsimp only [pick]
      rw [dite_eq_left hvalid]
      exact Fin.ext hval
    rw [hpick]
    exact ⟨hlabel, htag, hval⟩
  have empty {c : Fin n} (h : ∀ v, input.label v = c → input.tag v = 0) :
      pick c = c := by
    rw [show pick c = (if hz : input.anchor c < n then ⟨input.anchor c, hz⟩ else c) from rfl]
    simp [published.empty c h]
  let vertex : Quotient (Setoid.ker input.label) → Fin n :=
    pick ∘ Setoid.kerLift input.label
  have hclass (i : Fin n) : input.label (pick (input.label i)) = input.label i := by
    by_cases h : ∃ v, input.label v = input.label i ∧ input.tag v ≠ 0
    · exact (occupied h).1
    · have hpick := empty (c := input.label i) (fun v hv => by
        by_contra hn
        exact h ⟨v, hv, hn⟩)
      rw [hpick, flat]
  have belongs (q : Quotient (Setoid.ker input.label)) :
      Quotient.mk (Setoid.ker input.label) (vertex q) = q := by
    induction q using Quotient.inductionOn
    apply Quotient.sound
    exact hclass _
  have pickedConstructor (i : Fin n) (hi : input.tag i ≠ 0) :
      input.tag (pick (input.label i)) ≠ 0 ∧
        input.anchor (input.label i) = (pick (input.label i)).val :=
    (occupied ⟨i, rfl, hi⟩).2
  refine ⟨{ vertex := vertex, mem := belongs, app := ?_ }, ?_, ?_⟩
  · intro i arity f xs hi
    have hti := encoding.nonzero hi
    change ∃ ys, G.node (pick (input.label i)) = .app f ys
    cases hv : G.node (pick (input.label i)) with
    | var => exact ((pickedConstructor i hti).1 ((encoding.zero _).mpr hv)).elim
    | app g ys =>
      have hsym := clashFree hi hv (hclass i).symm
      have harity := congrArg Sigma.fst hsym
      cases harity
      have hg := eq_of_heq (Sigma.mk.inj hsym).2
      subst g
      exact ⟨ys, rfl⟩
  · exact fun i hi => (pickedConstructor i hi).2
  · exact fun _ h => empty h

end Cslib.TermRewriting.RankedTermGraph.Parallel
