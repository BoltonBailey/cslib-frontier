/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.SequenceFormLP
public import CslibFrontier.GameTheory.Extensive.TreeIso
import CslibFrontier.GameTheory.Extensive.BehaviorValue
import CslibFrontier.GameTheory.Extensive.SubgamePerfect

/-!
# Behavior Nash equilibria across chance nodes and along tree isomorphisms

Two ways to build a behavior Nash equilibrium of a game from equilibria of its parts.

* **Across a chance node.** A profile at equilibrium in every child that chance reaches with
  positive probability is at equilibrium in the chance node (`ExtensiveTree.isBehaviorNash_chance`).
  Conversely, when no information set occurs in two children, an equilibrium of the chance node is
  one of every child reached with positive probability (`ExtensiveTree.IsBehaviorNash.of_chance`):
  a profitable deviation in one child, made only at that child's information sets, would be
  profitable in the whole game. Both rest on the value depending on a profile only at the
  information sets occurring in the tree (`ExtensiveTree.evalBehavior_congr_occursInfoSet`).
* **Along a tree isomorphism.** When every information set of both trees is at a single decision
  node, a tree isomorphism carries a behavior Nash equilibrium of the first tree to one of the
  second (`ExtensiveTree.TreeIso.isBehaviorNash_transport`), with the same probability on matched
  terminal paths (`ExtensiveTree.TreeIso.terminalProbBehavior_transport`). The profile is carried
  player by player (`ExtensiveTree.TreeIso.transport`), so a unilateral deviation on the second
  tree is carried back to a unilateral deviation on the first.

## Main results

* `Cslib.GameTheory.Extensive.ExtensiveTree.isBehaviorNash_chance`,
  `Cslib.GameTheory.Extensive.ExtensiveTree.IsBehaviorNash.of_chance`: equilibria across a chance
  node.
* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.evalBehavior_transport`: the carried profile
  has the same value.
* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.isBehaviorNash_transport`: equilibria along a
  tree isomorphism between trees with singleton information sets.
-/

public section

namespace Cslib.GameTheory.Extensive

open Finset

universe u v

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type} [∀ i h, Fintype (Act i h)]

namespace ExtensiveTree

/-! ### Across a chance node -/

/-- **Equilibria of the children give an equilibrium of a chance node**: a profile at equilibrium
in every child that chance reaches with positive probability is at equilibrium in the chance
node. -/
theorem isBehaviorNash_chance [DecidableEq ι] {C : Type} [Fintype C] {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    {β : ∀ i, ∀ h : H i, Act i h → ℝ} (hnext : ∀ c, 0 < prob c → (next c).IsBehaviorNash β) :
    (ExtensiveTree.chance prob hprob next).IsBehaviorNash β := by
  obtain ⟨c₀, hc₀⟩ := hprob.exists_pos
  refine ⟨(hnext c₀ hc₀).1, fun i β' hβ' => ?_⟩
  simp only [evalBehavior_chance]
  refine sum_le_sum fun c _ => ?_
  rcases (hprob.nonneg c).eq_or_lt with hc | hc
  · simp [← hc]
  · exact mul_le_mul_of_nonneg_left ((hnext c hc).2 i β' hβ') hc.le

/-- **An equilibrium of a chance node is one of its children**: when no information set occurs in
two children, an equilibrium of the chance node is at equilibrium in every child that chance
reaches with positive probability. -/
theorem IsBehaviorNash.of_chance [DecidableEq ι] {C : Type} [Fintype C] {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    {β : ∀ i, ∀ h : H i, Act i h → ℝ}
    (hdisj : ∀ i (h : H i) c c', (next c).OccursInfoSet i h → (next c').OccursInfoSet i h → c = c')
    (hβ : (ExtensiveTree.chance prob hprob next).IsBehaviorNash β) {c : C} (hc : 0 < prob c) :
    (next c).IsBehaviorNash β := by
  classical
  refine ⟨hβ.1, fun i b hb => ?_⟩
  -- the deviation `b`, made only at the information sets of the child `c`
  let b' : ∀ h : H i, Act i h → ℝ := fun h => if (next c).OccursInfoSet i h then b h else β i h
  have hb' : IsBehaviorStrategy b' := fun h => by
    simp only [b']
    split
    · exact hb h
    · exact hβ.1 i h
  have hother (c' : C) (hc' : c' ≠ c) :
      (next c').evalBehavior (Function.update β i b') i = (next c').evalBehavior β i := by
    refine congrFun (evalBehavior_congr_occursInfoSet _ fun j h hh => ?_) i
    by_cases hj : j = i
    · subst hj
      have hn : ¬ (next c).OccursInfoSet j h := fun hc => hc' (hdisj j h c' c hh hc)
      simp only [Function.update_self, b', hn, ite_false]
    · exact Function.update_of_ne hj _ _ ▸ rfl
  have hself : (next c).evalBehavior (Function.update β i b') i =
      (next c).evalBehavior (Function.update β i b) i := by
    refine congrFun (evalBehavior_congr_occursInfoSet _ fun j h hh => ?_) i
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, b', hh, ite_true]
    · simp only [Function.update_of_ne hj]
  have hle := hβ.2 i b' hb'
  simp only [evalBehavior_chance] at hle
  rw [← add_sum_erase _ _ (mem_univ c), ← add_sum_erase _ _ (mem_univ c),
    sum_congr rfl fun c' hc' => by rw [hother c' (ne_of_mem_erase hc')], hself] at hle
  exact le_of_mul_le_mul_left (by linarith) hc

/-! ### Along a tree isomorphism -/

namespace TreeIso

/-- **The carried profile has the same value** on the second tree as the original on the first,
when every information set of the second tree is at a single decision node. -/
theorem evalBehavior_transport {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂)
    (hT₂ : T₂.HasSingletonInfoSets) (β : ∀ i, ∀ h : H i, Act i h → ℝ) (j : ι) :
    T₂.evalBehavior (φ.transport β) j = T₁.evalBehavior β j := by
  rw [evalBehavior_eq_sum_terminal, evalBehavior_eq_sum_terminal,
    ← φ.terminalEquiv.sum_comp]
  exact sum_congr rfl fun z _ => by
    rw [terminalProbBehavior_transport β φ hT₂ z, payoff_terminalEquiv]

/-- **Equilibria move along a tree isomorphism** between trees in which every information set is
at a single decision node: the profile carried from a behavior Nash equilibrium of the first tree
(`ExtensiveTree.TreeIso.transport`) is a behavior Nash equilibrium of the second, and it gives
matched terminal paths the same probability
(`ExtensiveTree.TreeIso.terminalProbBehavior_transport`).

A unilateral deviation on the second tree is carried back along the inverse isomorphism; since the
profile is carried player by player and carrying there and back recovers the other players'
strategies at the information sets of the first tree, it becomes a unilateral deviation on the
first tree with the same value. -/
theorem isBehaviorNash_transport [DecidableEq ι] {T₁ T₂ : ExtensiveTree ι H Act}
    (φ : TreeIso T₁ T₂) (hT₁ : T₁.HasSingletonInfoSets) (hT₂ : T₂.HasSingletonInfoSets)
    {β : ∀ i, ∀ h : H i, Act i h → ℝ} (hβ : T₁.IsBehaviorNash β) :
    T₂.IsBehaviorNash (φ.transport β) := by
  refine ⟨fun j => isBehaviorStrategy_transport (hβ.1 j) φ, fun i b hb => ?_⟩
  set γ := Function.update (φ.transport β) i b
  have hγ : ∀ j, IsBehaviorStrategy (γ j) :=
    isBehaviorStrategy_update (fun j => isBehaviorStrategy_transport (hβ.1 j) φ) hb
  -- the deviation carried back is a unilateral deviation from `β` on the first tree
  have hback : T₁.evalBehavior (φ.symm.transport γ) i =
      T₁.evalBehavior (Function.update β i (φ.symm.transport γ i)) i := by
    refine congrFun (evalBehavior_congr_occursInfoSet _ fun j h hh => ?_) i
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
    · rw [Function.update_of_ne hj,
        transport_congr_player (β' := φ.transport β) (Function.update_of_ne hj _ _),
        transport_symm_transport β φ hT₂ j h hh]
  rw [← φ.symm.evalBehavior_transport hT₁ γ i, hback, φ.evalBehavior_transport hT₂ β i]
  exact hβ.2 i _ (isBehaviorStrategy_transport (hγ i) φ.symm)

end TreeIso

end ExtensiveTree

end Cslib.GameTheory.Extensive
