/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.Basic

/-!
# Restricting the information-set types of an extensive game

`ExtensiveTree ι H Act` allows information-set types `H i` of any size, while only finitely many
information sets occur in a finite tree (`ExtensiveTree.finite_occursInfoSet`). Restricting each
`H i` to a predicate holding at every occurring information set
(`ExtensiveTree.restrictInfoSet`) keeps the shape, chance nodes, actions and payoffs of the tree.
It keeps perfect recall (`ExtensiveTree.PerfectRecall.restrictInfoSet`) and the value of every
behavior profile (`ExtensiveTree.evalBehavior_restrictInfoSet`). Restricting to the occurring
information sets therefore reduces statements about behavior strategies to trees with finite
information-set types.

## Main definitions

* `Cslib.GameTheory.Extensive.ExtensiveTree.restrictInfoSet`: the tree over the information-set
  types `{h : H i // P i h}`.

## Main results

* `Cslib.GameTheory.Extensive.ExtensiveTree.finite_occursInfoSet`: only finitely many information
  sets of each player occur in a tree with finite action types.
* `Cslib.GameTheory.Extensive.ExtensiveTree.PerfectRecall.restrictInfoSet`: restriction keeps
  perfect recall.
* `Cslib.GameTheory.Extensive.ExtensiveTree.evalBehavior_restrictInfoSet`: restriction keeps the
  value of a behavior profile.
-/

public section

namespace Cslib.GameTheory.Extensive

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type}

/-- In a tree with finite action types, only finitely many information sets of player `i`
occur. -/
theorem ExtensiveTree.finite_occursInfoSet [∀ j h, Finite (Act j h)] (T : ExtensiveTree ι H Act)
    (i : ι) : Finite {h : H i // T.OccursInfoSet i h} := by
  suffices {h : H i | T.OccursInfoSet i h}.Finite from this.to_subtype
  induction T with
  | leaf w =>
    refine Set.finite_empty.subset ?_
    rintro h ⟨⟨⟩, hv⟩
    exact hv
  | chance prob hprob next ih =>
    refine (Set.finite_iUnion ih).subset ?_
    rintro h ⟨_ | ⟨c, v⟩, hv⟩
    · exact hv.elim
    · exact Set.mem_iUnion.2 ⟨c, v, hv⟩
  | decision j h' next ih =>
    have hs : {h : H i | (⟨j, h'⟩ : Σ k, H k) = ⟨i, h⟩}.Subsingleton :=
      fun _ h₁ _ h₂ => sigma_mk_injective (h₁.symm.trans h₂)
    refine ((Set.finite_iUnion ih).union hs.finite).subset ?_
    rintro h ⟨v, hv⟩
    cases v with
    | here => exact Or.inr hv
    | decision a v => exact Or.inl (Set.mem_iUnion.2 ⟨a, v, hv⟩)

/-- The tree `T` with the information-set types of each player `i` restricted to
`{h : H i // P i h}`, for a predicate `P` holding at every occurring information set. Shape,
chance nodes, actions and payoffs are unchanged. -/
def ExtensiveTree.restrictInfoSet (P : ∀ i, H i → Prop) :
    (T : ExtensiveTree ι H Act) → (∀ i h, T.OccursInfoSet i h → P i h) →
    ExtensiveTree ι (fun i => {h : H i // P i h}) (fun i h => Act i h.val)
  | .leaf w, _ => .leaf w
  | @ExtensiveTree.chance _ _ _ _ _ prob hprob next, hP =>
      .chance prob hprob fun c =>
        (next c).restrictInfoSet P fun i h ⟨v, hv⟩ => hP i h ⟨.chance c v, hv⟩
  | .decision i h next, hP =>
      .decision i ⟨h, hP i h ⟨.here, rfl⟩⟩ fun a =>
        (next a).restrictInfoSet P fun j h' ⟨v, hv⟩ => hP j h' ⟨.decision a v, hv⟩

/-- The node of `T` with the same path as a node of `T.restrictInfoSet P hP`. -/
private def Node.ofRestrictInfoSet {P : ∀ i, H i → Prop} :
    {T : ExtensiveTree ι H Act} → {hP : ∀ i h, T.OccursInfoSet i h → P i h} →
    Node (T.restrictInfoSet P hP) → Node T
  | .leaf _, _, .here => .here
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, _, .here => .here
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, _, .chance c sub => .chance c (ofRestrictInfoSet sub)
  | .decision _ _ _, _, .here => .here
  | .decision _ _ _, _, .decision a sub => .decision a (ofRestrictInfoSet sub)

/-- A node of the restricted tree decides at `h` iff its node in `T` decides at `h.val`. -/
private theorem Node.isDecisionOf_ofRestrictInfoSet_iff {P : ∀ i, H i → Prop} {i : ι}
    (h : {h : H i // P i h}) :
    {T : ExtensiveTree ι H Act} → {hP : ∀ i h, T.OccursInfoSet i h → P i h} →
    (v : Node (T.restrictInfoSet P hP)) →
    (v.ofRestrictInfoSet.IsDecisionOf i h.val ↔ v.IsDecisionOf i h)
  | .leaf _, _, .here => Iff.rfl
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, _, .here => Iff.rfl
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, _, .chance _ sub =>
      isDecisionOf_ofRestrictInfoSet_iff h sub
  | .decision j h' _, _, .here =>
      (Function.injective_id.sigma_map fun _ => Subtype.val_injective).eq_iff
        (a := (⟨j, ⟨h', _⟩⟩ : Σ k, {h : H k // P k h})) (b := ⟨i, h⟩)
  | .decision _ _ _, _, .decision _ sub => isDecisionOf_ofRestrictInfoSet_iff h sub

/-- The history of the node in `T` is the history in the restricted tree with each information
set forgotten to `H i`. -/
private theorem Node.playerSeq_ofRestrictInfoSet [DecidableEq ι] {P : ∀ i, H i → Prop} (i : ι) :
    {T : ExtensiveTree ι H Act} → {hP : ∀ i h, T.OccursInfoSet i h → P i h} →
    (v : Node (T.restrictInfoSet P hP)) →
    v.ofRestrictInfoSet.playerSeq i = (v.playerSeq i).map (Sigma.map Subtype.val fun _ a => a)
  | .leaf _, _, .here => rfl
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, _, .here => rfl
  | .decision _ _ _, _, .here => rfl
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _, _, .chance _ sub => playerSeq_ofRestrictInfoSet i sub
  | .decision j h' next, _, .decision a sub => by
      change (Node.decision a sub.ofRestrictInfoSet).playerSeq i = List.map _ (Node.playerSeq
        (T := .decision (H := fun k => {h : H k // P k h}) (Act := fun k h => Act k h.val) j
          ⟨h', _⟩ fun a => (next a).restrictInfoSet P _) i (.decision a sub))
      by_cases hij : j = i
      · subst hij
        simp only [playerSeq_decision_self, playerSeq_ofRestrictInfoSet j sub, List.map_cons]
        rfl
      · simp only [playerSeq_decision_ne hij, playerSeq_ofRestrictInfoSet i sub]

/-- Restricting the information-set types keeps perfect recall. -/
theorem ExtensiveTree.PerfectRecall.restrictInfoSet [DecidableEq ι] {P : ∀ i, H i → Prop}
    {T : ExtensiveTree ι H Act} {hP : ∀ i h, T.OccursInfoSet i h → P i h} {i : ι}
    (hpr : T.PerfectRecall i) : (T.restrictInfoSet P hP).PerfectRecall i := by
  intro h v₁ v₂ hv₁ hv₂
  have := hpr ((Node.isDecisionOf_ofRestrictInfoSet_iff h v₁).2 hv₁)
    ((Node.isDecisionOf_ofRestrictInfoSet_iff h v₂).2 hv₂)
  rw [Node.playerSeq_ofRestrictInfoSet, Node.playerSeq_ofRestrictInfoSet] at this
  exact List.map_injective_iff.2
    (Subtype.val_injective.sigma_map fun _ => Function.injective_id) this

/-- Restricting the information-set types does not change the value of a behavior profile. -/
theorem ExtensiveTree.evalBehavior_restrictInfoSet [∀ i h, Fintype (Act i h)]
    {P : ∀ i, H i → Prop} (T : ExtensiveTree ι H Act) (hP : ∀ i h, T.OccursInfoSet i h → P i h)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    (T.restrictInfoSet P hP).evalBehavior (fun i (h : {h : H i // P i h}) => β i h.val) =
      T.evalBehavior β := by
  induction T with
  | leaf w => simp only [restrictInfoSet, evalBehavior_leaf]
  | chance prob hprob next ih =>
    funext j
    simp only [restrictInfoSet, evalBehavior_chance, ih]
  | decision i h next ih =>
    funext j
    simp only [restrictInfoSet, evalBehavior_decision, ih]

end Cslib.GameTheory.Extensive
