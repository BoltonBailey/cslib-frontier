/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.SequenceFormLP

/-!
# The strategic game of behavior strategies

An extensive-form game `T` induces the strategic game `T.toBehaviorGame` in which player `i`
chooses a behavior strategy (`IsBehaviorStrategy`) and pays minus its expected payoff
`T.evalBehavior`. Players randomize independently at each information set, and different players
independently of each other. Notions of equilibrium for strategic games (`CostGame.IsPureNash`, the
coalitional notions of `CostGame.IsStrongNash` and `CostGame.IsStrongEquilibrium`) then apply to
profiles of behavior strategies. Its pure Nash equilibria are the behavioral Nash equilibria of `T`
(`ExtensiveTree.isPureNash_toBehaviorGame_iff`).

## Main definitions

* `Cslib.GameTheory.Extensive.BehaviorStrategy`: a behavior strategy of one player, bundled.
* `Cslib.GameTheory.Extensive.ExtensiveTree.toBehaviorGame`: the strategic game whose strategies
  are behavior strategies.

## Main results

* `Cslib.GameTheory.Extensive.ExtensiveTree.isPureNash_toBehaviorGame_iff`: a profile is a pure
  Nash equilibrium of `T.toBehaviorGame` iff it is a behavioral Nash equilibrium of `T`.
-/

@[expose] public section

namespace Cslib.GameTheory.Extensive

variable {ι : Type*} {H : ι → Type*} {Act : ∀ i, H i → Type} [∀ i h, Fintype (Act i h)]

/-- A behavior strategy of player `i`, bundled: weights `β : ∀ h : H i, Act i h → ℝ` with
`IsBehaviorStrategy β`. -/
abbrev BehaviorStrategy (H : ι → Type*) (Act : ∀ i, H i → Type) [∀ i h, Fintype (Act i h)]
    (i : ι) : Type _ :=
  {β : ∀ h : H i, Act i h → ℝ // IsBehaviorStrategy β}

/-- The strategic game in cost-minimization form whose strategies are the behavior strategies of
`T`: player `i` chooses a `BehaviorStrategy H Act i` and pays minus its expected payoff under the
profile. -/
noncomputable def ExtensiveTree.toBehaviorGame (T : ExtensiveTree ι H Act) :
    CostGame ι (BehaviorStrategy H Act) where
  cost i b := -T.evalBehavior (fun j => (b j).val) i

@[simp]
theorem ExtensiveTree.toBehaviorGame_cost (T : ExtensiveTree ι H Act) (i : ι)
    (b : ∀ j, BehaviorStrategy H Act j) :
    T.toBehaviorGame.cost i b = -T.evalBehavior (fun j => (b j).val) i :=
  rfl

/-- A profile of behavior strategies is a **pure Nash equilibrium of `T.toBehaviorGame`** iff it
is a **behavioral Nash equilibrium** of `T`. -/
theorem ExtensiveTree.isPureNash_toBehaviorGame_iff [DecidableEq ι] (T : ExtensiveTree ι H Act)
    {b : ∀ i, BehaviorStrategy H Act i} :
    T.toBehaviorGame.IsPureNash b ↔ T.IsBehaviorNash (fun j => (b j).val) := by
  have hupd (i : ι) (a : BehaviorStrategy H Act i) :
      (fun j => (Function.update b i a j).val) = Function.update (fun j => (b j).val) i a.val :=
    funext fun j => Function.apply_update (fun _ x => x.val) b i a j
  constructor
  · intro h
    refine ⟨fun j => (b j).property, fun i β' hβ' => ?_⟩
    simpa [CostGame.IsPureNash, hupd] using h i ⟨β', hβ'⟩
  · intro h i a
    simpa [hupd] using h.2 i a.val a.property

end Cslib.GameTheory.Extensive
