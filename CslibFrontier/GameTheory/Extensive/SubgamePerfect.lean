/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.ZeroSum
import CslibFrontier.Foundations.Data.Finset.Update
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Subgames, subgame-perfect equilibria, and Algorithm 3.9 for imperfect-information extensive games

This module develops subgame perfection for general finite extensive-form games with imperfect
information and chance nodes ([vonStengel2007], Section 3.8, pp. 68–69):

* A node `v : Node T` is a **subgame root** (`Node.IsSubgameRoot v`) iff every information set
  containing a decision node in `v.subtree` has all of its decision nodes inside `v.subtree`
  ([vonStengel2007], §3.8, p. 68).
* A behavioral strategy profile `β` is a **subgame-perfect equilibrium**
  (`ExtensiveTree.IsBehaviorSPE`) iff `β` induces a behavioral Nash equilibrium
  (`ExtensiveTree.IsBehaviorNash`) in every subgame `v.subtree` rooted at a subgame root
  `v : Node T` ([vonStengel2007], §3.8, p. 68).
* Replacing a subgame `v.subtree` by a terminal leaf carrying its equilibrium payoffs
  (`ExtensiveTree.replaceSubtree v pay`) produces a strictly smaller extensive game whose
  occurring information sets are disjoint from `v.subtree`
  (`Node.IsSubgameRoot.not_occursInfoSet_replaceSubtree`), and gluing a subgame SPE with an SPE of
  the replaced game yields an SPE of `T` (`isBehaviorSPE_glueSubgameStrategy`).
* **Algorithm 3.9** (`subgamePerfectSolve`, `isBehaviorSPE_subgamePerfectSolve`,
  [vonStengel2007], §3.8, p. 68): given any behavioral Nash equilibrium solver for minimal
  subgames, iteratively solves a minimal proper non-leaf subgame, replaces it by a terminal leaf
  with its equilibrium payoffs, recurses, and glues the strategies to produce a behavioral SPE.
* **Existence of subgame-perfect equilibria** (`exists_isBehaviorSPE`; a step after Selten's
  theorem, [vonStengel2007], §3.8 & §3.12, not checked against the source, #7789): every finite
  extensive-form game with perfect recall admits a behavioral subgame-perfect equilibrium, for
  player and information-set types of any size.
* **Perfect-information specialization** (`PerfectInfoTree.toExtensiveTree_isSubgameRoot`,
  `PerfectInfoTree.isBehaviorSPE_iff_toExtensiveTree_isBehaviorSPE`, [vonStengel2007], §3.8, p. 69):
  every node of an embedded `PerfectInfoTree` is a subgame root, and `ExtensiveTree.IsBehaviorSPE`
  coincides with `PerfectInfoTree.IsBehaviorSPE`.

## Main definitions

* `Cslib.GameTheory.Extensive.Node.subtree`: subtree rooted at a node `v : Node T`.
* `Cslib.GameTheory.Extensive.Node.append`: path concatenation from `v : Node T` into `v.subtree`.
* `Cslib.GameTheory.Extensive.Node.IsSubgameRoot`: subgame root predicate.
* `Cslib.GameTheory.Extensive.ExtensiveTree.IsBehaviorSPE`: behavioral subgame-perfect equilibrium.
* `Cslib.GameTheory.Extensive.ExtensiveTree.replaceSubtree`: replace a subtree by a terminal leaf.
* `Cslib.GameTheory.Extensive.ExtensiveTree.treeSize`: total node count of a game tree.
* `Cslib.GameTheory.Extensive.ExtensiveTree.glueSubgameStrategy`: disjoint-info-set strategy gluing.
* `Cslib.GameTheory.Extensive.ExtensiveTree.subgamePerfectSolve`: Algorithm 3.9 bottom-up solver.

## Main results

* `Cslib.GameTheory.Extensive.ExtensiveTree.evalBehavior_sub_replaceSubtree`: exact difference
  formula between `T.evalBehavior β` and `(T.replaceSubtree v pay).evalBehavior β`.
* `Cslib.GameTheory.Extensive.ExtensiveTree.isBehaviorNash_glueSubgameStrategy`: Nash gluing across
  subgame replacement.
* `Cslib.GameTheory.Extensive.ExtensiveTree.isBehaviorSPE_glueSubgameStrategy`: SPE gluing across
  subgame replacement.
* `Cslib.GameTheory.Extensive.ExtensiveTree.isBehaviorSPE_subgamePerfectSolve`: correctness of
  Algorithm 3.9 ([vonStengel2007], §3.8, p. 68).
* `Cslib.GameTheory.Extensive.ExtensiveTree.exists_isBehaviorSPE`: every finite extensive-form game
  with perfect recall has a behavioral subgame-perfect equilibrium (a step after Selten's theorem,
  Selten 1975; [vonStengel2007], §3.8; not checked against the source, #7789).
* `Cslib.GameTheory.Extensive.PerfectInfoTree.toExtensiveTree_isSubgameRoot`,
  `Cslib.GameTheory.Extensive.PerfectInfoTree.isBehaviorSPE_iff_toExtensiveTree_isBehaviorSPE`:
  agreement with perfect-information subgames and `PerfectInfoTree.IsBehaviorSPE`.

## References

* [B. von Stengel, *Equilibrium Computation for Two-Player Games in Strategic and Extensive
  Form*][vonStengel2007], Section 3.8 and Algorithm 3.9 (pp. 68–69).
-/

public section

namespace Cslib.GameTheory.Extensive

open Finset

universe u v

section SubtreesAndSubgames

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

private theorem Node.chance_eq_chance_iff {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    {c₁ c₂ : C} {s₁ : Node (next c₁)} {s₂ : Node (next c₂)} :
    (Node.chance (prob := prob) (hprob := hprob) c₁ s₁ =
      Node.chance (prob := prob) (hprob := hprob) c₂ s₂) ↔
      ∃ h : c₁ = c₂, h ▸ s₁ = s₂ := by
  constructor
  · intro heq
    cases heq
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem Node.decision_eq_decision_iff {i : ι} {h : H i}
    {next : Act i h → ExtensiveTree ι H Act}
    {a₁ a₂ : Act i h} {s₁ : Node (next a₁)} {s₂ : Node (next a₂)} :
    (Node.decision a₁ s₁ = Node.decision a₂ s₂) ↔ ∃ h : a₁ = a₂, h ▸ s₁ = s₂ := by
  constructor
  · intro heq
    cases heq
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Transport a `Node` across a tree equality. -/
private def Node.cast {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂) : Node T₁ → Node T₂ :=
  fun v => h ▸ v

private theorem Node.isDecisionOf_cast {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂)
    (v : Node T₁) (i : ι) (hi : H i) :
    (v.cast h).IsDecisionOf i hi ↔ v.IsDecisionOf i hi := by
  subst h; rfl

private theorem Node.playerSeq_cast [DecidableEq ι] {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂)
    (v : Node T₁) (i : ι) :
    (v.cast h).playerSeq i = v.playerSeq i := by
  subst h; rfl

private theorem Node.cast_cast_symm {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂) (v : Node T₁) :
    (v.cast h).cast h.symm = v := by
  subst h; rfl

/-- The subtree of `T` rooted at node `v`. -/
@[expose] def Node.subtree : {T : ExtensiveTree ι H Act} → Node T → ExtensiveTree ι H Act
  | T, .here => T
  | _, .chance _ sub => sub.subtree
  | _, .decision _ sub => sub.subtree

@[simp]
theorem Node.subtree_here (T : ExtensiveTree ι H Act) :
    (Node.here (T := T)).subtree = T := rfl

@[simp]
theorem Node.subtree_chance {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    (c : C) (sub : Node (next c)) :
    (Node.chance (prob := prob) (hprob := hprob) c sub).subtree = sub.subtree := rfl

@[simp]
theorem Node.subtree_decision {i : ι} {h : H i} {next : Act i h → ExtensiveTree ι H Act}
    (a : Act i h) (sub : Node (next a)) :
    (Node.decision a sub).subtree = sub.subtree := rfl

private theorem Node.subtree_cast {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂) (v : Node T₁) :
    (v.cast h).subtree = v.subtree := by
  subst h; rfl

/-- Append a node `u` inside `v.subtree` onto `v` to obtain a node of `T`. -/
@[expose] def Node.append :
    {T : ExtensiveTree ι H Act} → (v : Node T) → Node v.subtree → Node T
  | _, .here, u => u
  | _, .chance c sub, u => .chance c (sub.append u)
  | _, .decision a sub, u => .decision a (sub.append u)

@[simp]
theorem Node.append_here_left {T : ExtensiveTree ι H Act} (u : Node T) :
    (Node.here (T := T)).append u = u := rfl

@[simp]
theorem Node.append_chance {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    (c : C) (sub : Node (next c)) (u : Node sub.subtree) :
    (Node.chance (prob := prob) (hprob := hprob) c sub).append u =
      .chance c (sub.append u) := rfl

@[simp]
theorem Node.append_decision {i : ι} {h : H i} {next : Act i h → ExtensiveTree ι H Act}
    (a : Act i h) (sub : Node (next a)) (u : Node sub.subtree) :
    (Node.decision a sub).append u = .decision a (sub.append u) := rfl

@[simp]
theorem Node.append_here_right :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T), v.append .here = v
  | _, .here => rfl
  | _, .chance c sub => congrArg (Node.chance c) (append_here_right sub)
  | _, .decision a sub => congrArg (Node.decision a) (append_here_right sub)

theorem Node.append_ne_here :
    ∀ {T : ExtensiveTree ι H Act} {v : Node T}, v ≠ .here → ∀ u : Node v.subtree,
      v.append u ≠ .here
  | _, .here, hv, _ => absurd rfl hv
  | _, .chance _ _, _, _ => fun h => by cases h
  | _, .decision _ _, _, _ => fun h => by cases h

@[simp]
theorem Node.subtree_append :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) (u : Node v.subtree),
      (v.append u).subtree = u.subtree
  | _, .here, _ => rfl
  | _, .chance _ sub, u => subtree_append sub u
  | _, .decision _ sub, u => subtree_append sub u

theorem Node.append_injective :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T), Function.Injective v.append
  | _, .here, _, _, h => h
  | _, .chance _ sub, _, _, h => by
      obtain ⟨_, hs⟩ := Node.chance_eq_chance_iff.1 h
      exact append_injective sub hs
  | _, .decision _ sub, _, _, h => by
      obtain ⟨_, hs⟩ := Node.decision_eq_decision_iff.1 h
      exact append_injective sub hs

theorem Node.isDecisionOf_append (i : ι) (h : H i) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) (u : Node v.subtree),
      (v.append u).IsDecisionOf i h ↔ u.IsDecisionOf i h
  | _, .here, _ => Iff.rfl
  | _, .chance _ sub, u => isDecisionOf_append i h sub u
  | _, .decision _ sub, u => isDecisionOf_append i h sub u

theorem Node.playerSeq_append [DecidableEq ι] (i : ι) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) (u : Node v.subtree),
      (v.append u).playerSeq i = v.playerSeq i ++ u.playerSeq i
  | _, .here, _ => rfl
  | _, .chance _ sub, u => playerSeq_append i sub u
  | .decision j _ _, .decision a sub, u => by
      by_cases hij : j = i
      · subst hij
        simp only [Node.append, Node.playerSeq, ↓reduceDIte, List.cons_append]
        exact congrArg (List.cons _) (playerSeq_append j sub u)
      · simp only [Node.append, Node.playerSeq, hij, ↓reduceDIte]
        exact playerSeq_append i sub u

private theorem Node.append_assoc :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) (u : Node v.subtree) (z : Node u.subtree),
      (v.append u).append (z.cast (Node.subtree_append v u).symm) = v.append (u.append z)
  | _, .here, _, _ => rfl
  | _, .chance c sub, u, z => congrArg (Node.chance c) (append_assoc sub u z)
  | _, .decision a sub, u, z => congrArg (Node.decision a) (append_assoc sub u z)

theorem Node.exists_append_append {T : ExtensiveTree ι H Act}
    (v : Node T) (u : Node v.subtree) (w : Node T) :
    (∃ z : Node (v.append u).subtree, (v.append u).append z = w) ↔
      ∃ z : Node u.subtree, v.append (u.append z) = w :=
  ⟨fun ⟨z, hz⟩ => ⟨z.cast (Node.subtree_append v u), by
      rw [← Node.append_assoc, Node.cast_cast_symm, hz]⟩,
   fun ⟨z, hz⟩ => ⟨z.cast (Node.subtree_append v u).symm, by
      rw [Node.append_assoc, hz]⟩⟩

private theorem Node.exists_append_cast {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂)
    (v w : Node T₁) :
    (∃ u : Node (v.cast h).subtree, (v.cast h).append u = w.cast h) ↔
      ∃ u : Node v.subtree, v.append u = w := by
  subst h; rfl

theorem Node.occursInfoSet_of_subtree {T : ExtensiveTree ι H Act} (v : Node T)
    {i : ι} {h : H i} (hh : v.subtree.OccursInfoSet i h) :
    T.OccursInfoSet i h := by
  obtain ⟨u, hu⟩ := hh
  exact ⟨v.append u, (Node.isDecisionOf_append i h v u).2 hu⟩

/-- Any subtree of a game tree with perfect recall for player `i` inherits perfect recall. -/
theorem ExtensiveTree.PerfectRecall.subtree [DecidableEq ι]
    {T : ExtensiveTree ι H Act} {i : ι} (hpr : T.PerfectRecall i) (v : Node T) :
    v.subtree.PerfectRecall i := fun h u₁ u₂ hu₁ hu₂ => by
  have heq := hpr ((Node.isDecisionOf_append i h v u₁).2 hu₁)
    ((Node.isDecisionOf_append i h v u₂).2 hu₂)
  rw [Node.playerSeq_append, Node.playerSeq_append] at heq
  exact List.append_cancel_left heq

/-- Node `v : Node T` is the root of a **subgame** of `T` ([vonStengel2007], Section 3.8, p. 68)
iff every information set containing a decision node in `v.subtree` has all of its decision nodes
inside `v.subtree`. -/
@[expose] def Node.IsSubgameRoot {T : ExtensiveTree ι H Act} (v : Node T) : Prop :=
  ∀ (i : ι) (h : H i), v.subtree.OccursInfoSet i h →
    ∀ w : Node T, w.IsDecisionOf i h → ∃ u : Node v.subtree, v.append u = w

private theorem Node.isSubgameRoot_cast {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂)
    (v : Node T₁) : (v.cast h).IsSubgameRoot ↔ v.IsSubgameRoot := by
  subst h
  rfl

theorem Node.isSubgameRoot_here (T : ExtensiveTree ι H Act) :
    (Node.here (T := T)).IsSubgameRoot :=
  fun _ _ _ w _ => ⟨w, rfl⟩

theorem Node.isSubgameRoot_of_leaf {T : ExtensiveTree ι H Act} {v : Node T} {w : ι → ℝ}
    (hv : v.subtree = .leaf w) : v.IsSubgameRoot := fun i h ⟨u, hu⟩ => by
  have hu' : (u.cast hv).IsDecisionOf i h := (Node.isDecisionOf_cast hv u i h).2 hu
  cases hcast : u.cast hv
  rw [hcast] at hu'
  exact False.elim hu'

theorem Node.IsSubgameRoot.of_append {T : ExtensiveTree ι H Act} {v : Node T}
    {u : Node v.subtree} (hvu : (v.append u).IsSubgameRoot) : u.IsSubgameRoot :=
  fun i h hu w hw => by
    have hu' : (v.append u).subtree.OccursInfoSet i h := by
      rwa [Node.subtree_append]
    obtain ⟨z, hz⟩ := (Node.exists_append_append v u (v.append w)).1
      (hvu i h hu' (v.append w) ((Node.isDecisionOf_append i h v w).2 hw))
    exact ⟨z, Node.append_injective v hz⟩

theorem Node.IsSubgameRoot.append {T : ExtensiveTree ι H Act} {v : Node T}
    {u : Node v.subtree} (hv : v.IsSubgameRoot) (hu : u.IsSubgameRoot) :
    (v.append u).IsSubgameRoot := fun i h hocc w hw => by
  rw [Node.subtree_append] at hocc
  obtain ⟨w', rfl⟩ := hv i h (Node.occursInfoSet_of_subtree u hocc) w hw
  obtain ⟨z, hz⟩ := hu i h hocc w' ((Node.isDecisionOf_append i h v w').1 hw)
  exact (Node.exists_append_append v u (v.append w')).2 ⟨z, congrArg v.append hz⟩

/-- A behavioral strategy profile `β` is a **subgame-perfect equilibrium (SPE)** of `T`
([vonStengel2007], Section 3.8, p. 68) iff it induces a behavioral Nash equilibrium in every
subgame of `T`. -/
@[expose] def ExtensiveTree.IsBehaviorSPE [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    (T : ExtensiveTree ι H Act) (β : ∀ i, ∀ h : H i, Act i h → ℝ) : Prop :=
  ∀ v : Node T, v.IsSubgameRoot → v.subtree.IsBehaviorNash β

theorem ExtensiveTree.IsBehaviorSPE.isBehaviorNash [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    {T : ExtensiveTree ι H Act} {β : ∀ i, ∀ h : H i, Act i h → ℝ}
    (hspe : T.IsBehaviorSPE β) : T.IsBehaviorNash β :=
  hspe .here (Node.isSubgameRoot_here T)

theorem ExtensiveTree.IsBehaviorSPE.subtree [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    {T : ExtensiveTree ι H Act} {β : ∀ i, ∀ h : H i, Act i h → ℝ}
    (hspe : T.IsBehaviorSPE β) {v : Node T} (hv : v.IsSubgameRoot) :
    v.subtree.IsBehaviorSPE β := fun u hu => by
  have hsub := hspe (v.append u) (hv.append hu)
  rwa [Node.subtree_append] at hsub

theorem ExtensiveTree.isBehaviorNash_leaf [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    (w : ι → ℝ) {β : ∀ i, ∀ h : H i, Act i h → ℝ} (hbeh : ∀ i, IsBehaviorStrategy (β i)) :
    (@ExtensiveTree.leaf ι H Act w).IsBehaviorNash β :=
  ⟨hbeh, fun _ _ _ => by simp⟩

/-- Behavioral evaluation depends only on the strategies at information sets occurring in `T`. -/
theorem ExtensiveTree.evalBehavior_congr_occursInfoSet [∀ i h, Fintype (Act i h)] :
    ∀ (T : ExtensiveTree ι H Act) {β₁ β₂ : ∀ i, ∀ h : H i, Act i h → ℝ},
      (∀ i h, T.OccursInfoSet i h → β₁ i h = β₂ i h) →
      T.evalBehavior β₁ = T.evalBehavior β₂
  | .leaf _, _, _, _ => by simp
  | @ExtensiveTree.chance _ _ _ _ instF prob _ next, β₁, β₂, hcongr => by
      let _ := instF
      ext j
      simp only [evalBehavior_chance]
      refine sum_congr rfl fun c _ => congrArg (prob c * ·) ?_
      have hc := evalBehavior_congr_occursInfoSet (next c) fun i h ⟨v, hv⟩ =>
        hcongr i h ⟨.chance c v, hv⟩
      exact congrFun hc j
  | .decision i h next, β₁, β₂, hcongr => by
      ext j
      simp only [evalBehavior_decision]
      have hroot : β₁ i h = β₂ i h := hcongr i h ⟨.here, rfl⟩
      refine sum_congr rfl fun a _ => ?_
      have ha := evalBehavior_congr_occursInfoSet (next a) fun k h' ⟨v, hv⟩ =>
        hcongr k h' ⟨.decision a v, hv⟩
      rw [hroot, congrFun ha j]

/-- Congruence of `IsBehaviorNash` for valid behavior profiles agreeing on all occurring
information sets of `T`. -/
theorem ExtensiveTree.isBehaviorNash_congr_occursInfoSet [DecidableEq ι]
    [∀ i h, Fintype (Act i h)] {T : ExtensiveTree ι H Act}
    {β₁ β₂ : ∀ i, ∀ h : H i, Act i h → ℝ}
    (hbeh₂ : ∀ i, IsBehaviorStrategy (β₂ i))
    (hcongr : ∀ i h, T.OccursInfoSet i h → β₁ i h = β₂ i h)
    (hnash₁ : T.IsBehaviorNash β₁) : T.IsBehaviorNash β₂ := by
  refine ⟨hbeh₂, fun i β' hβ' => ?_⟩
  have heq₁ : T.evalBehavior β₁ = T.evalBehavior β₂ :=
    evalBehavior_congr_occursInfoSet T hcongr
  have heq₂ : T.evalBehavior (Function.update β₁ i β') =
      T.evalBehavior (Function.update β₂ i β') := by
    refine evalBehavior_congr_occursInfoSet T fun k h hk => ?_
    by_cases hki : k = i
    · subst hki; simp
    · simp [Function.update_of_ne hki, hcongr k h hk]
  rw [← congrFun heq₁ i, ← congrFun heq₂ i]
  exact hnash₁.2 i β' hβ'

end SubtreesAndSubgames

section SubgameReplacement

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

open Classical in
/-- Replace the subtree rooted at node `v` of `T` by a terminal leaf with payoff vector `pay`
([vonStengel2007], Algorithm 3.9, p. 68). -/
noncomputable def ExtensiveTree.replaceSubtree :
    {T : ExtensiveTree ι H Act} → Node T → (ι → ℝ) → ExtensiveTree ι H Act
  | _, .here, pay => .leaf pay
  | _, @Node.chance _ _ _ C instF prob hprob next c sub, pay =>
      @ExtensiveTree.chance ι H Act C instF prob hprob
        (Function.update next c (ExtensiveTree.replaceSubtree sub pay))
  | _, @Node.decision _ _ _ i h next a sub, pay =>
      .decision i h (Function.update next a (ExtensiveTree.replaceSubtree sub pay))

private theorem ExtensiveTree.replaceSubtree_cast {T₁ T₂ : ExtensiveTree ι H Act} (h : T₁ = T₂)
    (v : Node T₁) (pay : ι → ℝ) :
    T₂.replaceSubtree (v.cast h) pay = T₁.replaceSubtree v pay := by
  subst h
  rfl

open Classical in
private theorem replaceSubtree_chance {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    (c : C) (sub : Node (next c)) (pay : ι → ℝ) :
    ExtensiveTree.replaceSubtree (Node.chance (prob := prob) (hprob := hprob) c sub) pay =
      @ExtensiveTree.chance ι H Act C instF prob hprob
        (Function.update next c (ExtensiveTree.replaceSubtree sub pay)) := rfl

open Classical in
private theorem replaceSubtree_decision {i : ι} {h : H i}
    {next : Act i h → ExtensiveTree ι H Act} (a : Act i h) (sub : Node (next a)) (pay : ι → ℝ) :
    ExtensiveTree.replaceSubtree (Node.decision a sub) pay =
      .decision i h (Function.update next a (ExtensiveTree.replaceSubtree sub pay)) := rfl

/-- Probability of reaching node `v` from the root under behavior strategy profile `β`. -/
def Node.reachProbBehavior (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    {T : ExtensiveTree ι H Act} → Node T → ℝ
  | _, .here => 1
  | _, @Node.chance _ _ _ _ _ prob _ _ c sub => prob c * sub.reachProbBehavior β
  | _, @Node.decision _ _ _ i h _ a sub => β i h a * sub.reachProbBehavior β

theorem Node.reachProbBehavior_nonneg [∀ i h, Fintype (Act i h)]
    {β : ∀ i, ∀ h : H i, Act i h → ℝ} (hβ : ∀ i, IsBehaviorStrategy (β i)) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T), 0 ≤ v.reachProbBehavior β
  | _, .here => zero_le_one
  | _, @Node.chance _ _ _ _ _ _ hprob _ c sub =>
      mul_nonneg (hprob.nonneg c) (reachProbBehavior_nonneg hβ sub)
  | _, @Node.decision _ _ _ i h _ a sub =>
      mul_nonneg ((hβ i h).nonneg a) (reachProbBehavior_nonneg hβ sub)

open Classical in
/-- **Exact payoff difference under subtree replacement**: replacing `v.subtree` by `.leaf pay`
shifts player `k`'s expected payoff by
`v.reachProbBehavior β * (v.subtree.evalBehavior β k - pay k)`. -/
theorem ExtensiveTree.evalBehavior_sub_replaceSubtree [∀ i h, Fintype (Act i h)]
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) (pay : ι → ℝ) (k : ι) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T),
      T.evalBehavior β k - (T.replaceSubtree v pay).evalBehavior β k =
        v.reachProbBehavior β * (v.subtree.evalBehavior β k - pay k)
  | _, .here => by
      simp [ExtensiveTree.replaceSubtree, Node.reachProbBehavior]
  | _, @Node.chance _ _ _ C instF prob hprob next c sub => by
      let _ := instF
      simp only [ExtensiveTree.replaceSubtree, evalBehavior_chance, Node.reachProbBehavior,
        Node.subtree_chance, ← sum_sub_distrib, ← mul_sub]
      rw [sum_eq_single c
        (fun c' _ hc' => by simp [Function.update_of_ne hc'])
        (fun hm => absurd (mem_univ c) hm)]
      rw [Function.update_self, evalBehavior_sub_replaceSubtree β pay k sub, mul_assoc]
  | _, @Node.decision _ _ _ i h next a sub => by
      simp only [ExtensiveTree.replaceSubtree, evalBehavior_decision, Node.reachProbBehavior,
        Node.subtree_decision, ← sum_sub_distrib, ← mul_sub]
      rw [sum_eq_single a
        (fun a' _ ha' => by simp [Function.update_of_ne ha'])
        (fun hm => absurd (mem_univ a) hm)]
      rw [Function.update_self, evalBehavior_sub_replaceSubtree β pay k sub, mul_assoc]

open Classical in
/-- Lift a node of `T.replaceSubtree v pay` to the corresponding node of `T` along the same path. -/
private noncomputable def Node.liftReplace :
    {T : ExtensiveTree ι H Act} → (v : Node T) → {pay : ι → ℝ} →
    Node (T.replaceSubtree v pay) → Node T
  | _, .here, _, .here => .here
  | _, @Node.chance _ _ _ C instF prob hprob next c sub, pay, w' =>
      match w'.cast (replaceSubtree_chance c sub pay) with
      | .here => .here
      | .chance c' sub' =>
          if hc : c' = c then
            .chance c (sub.liftReplace
              (sub'.cast (by subst hc; exact Function.update_self c' _ next)))
          else
            .chance c' (sub'.cast (Function.update_of_ne hc _ next))
  | _, @Node.decision _ _ _ i h next a sub, pay, w' =>
      match w'.cast (replaceSubtree_decision a sub pay) with
      | .here => .here
      | .decision a' sub' =>
          if ha : a' = a then
            .decision a (sub.liftReplace
              (sub'.cast (by subst ha; exact Function.update_self a' _ next)))
          else
            .decision a' (sub'.cast (Function.update_of_ne ha _ next))

open Classical in
private theorem Node.liftReplace_chance_of_here {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    (c : C) (sub : Node (next c)) (pay : ι → ℝ)
    (w' : Node (ExtensiveTree.replaceSubtree
      (Node.chance (prob := prob) (hprob := hprob) c sub) pay))
    (hwc : w'.cast (replaceSubtree_chance c sub pay) = .here) :
    (Node.chance (prob := prob) (hprob := hprob) c sub).liftReplace w' = .here := by
  conv_lhs => unfold Node.liftReplace
  rw [hwc]

open Classical in
private theorem Node.liftReplace_chance_of_chance {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    (c : C) (sub : Node (next c)) (pay : ι → ℝ)
    (w' : Node (ExtensiveTree.replaceSubtree
      (Node.chance (prob := prob) (hprob := hprob) c sub) pay))
    (c' : C) (sub' : Node (Function.update next c (ExtensiveTree.replaceSubtree sub pay) c'))
    (hwc : w'.cast (replaceSubtree_chance c sub pay) = .chance c' sub') :
    (Node.chance (prob := prob) (hprob := hprob) c sub).liftReplace w' =
      if hc : c' = c then
        .chance c (sub.liftReplace
          (sub'.cast (by subst hc; exact Function.update_self c' _ next)))
      else
        .chance c' (sub'.cast (Function.update_of_ne hc _ next)) := by
  conv_lhs => unfold Node.liftReplace
  rw [hwc]
  rfl

open Classical in
private theorem Node.liftReplace_decision_of_here {i : ι} {h : H i}
    {next : Act i h → ExtensiveTree ι H Act} (a : Act i h) (sub : Node (next a)) (pay : ι → ℝ)
    (w' : Node (ExtensiveTree.replaceSubtree (Node.decision a sub) pay))
    (hwc : w'.cast (replaceSubtree_decision a sub pay) = .here) :
    (Node.decision a sub).liftReplace w' = .here := by
  conv_lhs => unfold Node.liftReplace
  rw [hwc]

open Classical in
private theorem Node.liftReplace_decision_of_decision {i : ι} {h : H i}
    {next : Act i h → ExtensiveTree ι H Act} (a : Act i h) (sub : Node (next a)) (pay : ι → ℝ)
    (w' : Node (ExtensiveTree.replaceSubtree (Node.decision a sub) pay))
    (a' : Act i h) (sub' : Node (Function.update next a (ExtensiveTree.replaceSubtree sub pay) a'))
    (hwc : w'.cast (replaceSubtree_decision a sub pay) = .decision a' sub') :
    (Node.decision a sub).liftReplace w' =
      if ha : a' = a then
        .decision a (sub.liftReplace
          (sub'.cast (by subst ha; exact Function.update_self a' _ next)))
      else
        .decision a' (sub'.cast (Function.update_of_ne ha _ next)) := by
  conv_lhs => unfold Node.liftReplace
  rw [hwc]
  rfl

open Classical in
/-- Uniform branching-node interface shared by `ExtensiveTree.chance` and
`ExtensiveTree.decision` for subtree replacement, node lifting, and subgame proofs. -/
private structure BranchingStep (ι : Type u) (H : ι → Type v) (Act : ∀ i, H i → Type) where
  Idx : Type
  mkTree : (Idx → ExtensiveTree ι H Act) → ExtensiveTree ι H Act
  mkNode : ∀ {next : Idx → ExtensiveTree ι H Act} (k : Idx), Node (next k) → Node (mkTree next)
  cases_node : ∀ {next : Idx → ExtensiveTree ι H Act} (w : Node (mkTree next)),
    w = .here ∨ ∃ (k : Idx) (sub : Node (next k)), w = mkNode k sub
  mkNode_eq_iff : ∀ {next : Idx → ExtensiveTree ι H Act} {k₁ k₂ : Idx}
    {s₁ : Node (next k₁)} {s₂ : Node (next k₂)},
    mkNode k₁ s₁ = mkNode k₂ s₂ ↔ ∃ h : k₁ = k₂, h ▸ s₁ = s₂
  mkNode_ne_here : ∀ {next : Idx → ExtensiveTree ι H Act} (k : Idx) (sub : Node (next k)),
    mkNode k sub ≠ .here
  subtree_mkNode : ∀ {next : Idx → ExtensiveTree ι H Act} (k : Idx) (sub : Node (next k)),
    (mkNode k sub).subtree = sub.subtree
  append_mkNode : ∀ {next : Idx → ExtensiveTree ι H Act} (k : Idx) (sub : Node (next k))
    (u : Node (mkNode k sub).subtree),
    (mkNode k sub).append u = mkNode k (sub.append (u.cast (subtree_mkNode k sub)))
  isDecisionOf_here : ∀ {next₁ next₂ : Idx → ExtensiveTree ι H Act} (i : ι) (h : H i),
    (Node.here (T := mkTree next₁)).IsDecisionOf i h →
      (Node.here (T := mkTree next₂)).IsDecisionOf i h
  isDecisionOf_mkNode : ∀ {next : Idx → ExtensiveTree ι H Act} (i : ι) (h : H i)
    (k : Idx) (sub : Node (next k)),
    (mkNode k sub).IsDecisionOf i h ↔ sub.IsDecisionOf i h
  replaceSubtree_mk : ∀ {next : Idx → ExtensiveTree ι H Act} (k : Idx) (sub : Node (next k))
    (pay : ι → ℝ),
    (mkTree next).replaceSubtree (mkNode k sub) pay =
      mkTree (Function.update next k ((next k).replaceSubtree sub pay))
  liftReplace_here : ∀ {next : Idx → ExtensiveTree ι H Act} (k : Idx) (sub : Node (next k))
    (pay : ι → ℝ) (w' : Node ((mkTree next).replaceSubtree (mkNode k sub) pay)),
    w'.cast (replaceSubtree_mk k sub pay) = .here →
    (mkNode k sub).liftReplace w' = .here
  liftReplace_child : ∀ {next : Idx → ExtensiveTree ι H Act} (k : Idx) (sub : Node (next k))
    (pay : ι → ℝ) (w' : Node ((mkTree next).replaceSubtree (mkNode k sub) pay))
    (k' : Idx) (sub' : Node (Function.update next k ((next k).replaceSubtree sub pay) k')),
    w'.cast (replaceSubtree_mk k sub pay) = mkNode k' sub' →
    (mkNode k sub).liftReplace w' =
      if hk : k' = k then
        mkNode k (sub.liftReplace
          (sub'.cast (by subst hk; exact Function.update_self k' _ next)))
      else
        mkNode k' (sub'.cast (Function.update_of_ne hk _ next))

open Classical in
private def BranchingStep.chance {C : Type} (instF : Fintype C) (prob : C → ℝ)
    (hprob : IsMixedStrategy prob) : BranchingStep ι H Act where
  Idx := C
  mkTree := fun next => @ExtensiveTree.chance ι H Act C instF prob hprob next
  mkNode := fun c sub => Node.chance (prob := prob) (hprob := hprob) c sub
  cases_node := fun
    | .here => Or.inl rfl
    | .chance c sub => Or.inr ⟨c, sub, rfl⟩
  mkNode_eq_iff := Node.chance_eq_chance_iff
  mkNode_ne_here := fun _ _ h => by cases h
  subtree_mkNode := fun _ _ => rfl
  append_mkNode := fun _ _ _ => rfl
  isDecisionOf_here := fun _ _ hw => hw
  isDecisionOf_mkNode := fun _ _ _ _ => Iff.rfl
  replaceSubtree_mk := fun c sub pay => replaceSubtree_chance c sub pay
  liftReplace_here := fun c sub pay w' hwc => Node.liftReplace_chance_of_here c sub pay w' hwc
  liftReplace_child := fun c sub pay w' c' sub' hwc =>
    Node.liftReplace_chance_of_chance c sub pay w' c' sub' hwc

open Classical in
private def BranchingStep.decision (j : ι) (h₀ : H j) : BranchingStep ι H Act where
  Idx := Act j h₀
  mkTree := ExtensiveTree.decision j h₀
  mkNode := Node.decision
  cases_node := fun
    | .here => Or.inl rfl
    | .decision a sub => Or.inr ⟨a, sub, rfl⟩
  mkNode_eq_iff := Node.decision_eq_decision_iff
  mkNode_ne_here := fun _ _ h => by cases h
  subtree_mkNode := fun _ _ => rfl
  append_mkNode := fun _ _ _ => rfl
  isDecisionOf_here := fun _ _ hw => hw
  isDecisionOf_mkNode := fun _ _ _ _ => Iff.rfl
  replaceSubtree_mk := fun a sub pay => replaceSubtree_decision a sub pay
  liftReplace_here := fun a sub pay w' hwc => Node.liftReplace_decision_of_here a sub pay w' hwc
  liftReplace_child := fun a sub pay w' a' sub' hwc =>
    Node.liftReplace_decision_of_decision a sub pay w' a' sub' hwc

private theorem BranchingStep.mkNode_inj_right (step : BranchingStep ι H Act)
    {next : step.Idx → ExtensiveTree ι H Act} {k : step.Idx} {s₁ s₂ : Node (next k)}
    (h : step.mkNode k s₁ = step.mkNode k s₂) : s₁ = s₂ :=
  (step.mkNode_eq_iff.1 h).2

private theorem BranchingStep.isSubgameRoot_child (step : BranchingStep ι H Act)
    {next : step.Idx → ExtensiveTree ι H Act} {k : step.Idx} {sub : Node (next k)}
    (hw : (step.mkNode k sub).IsSubgameRoot) : sub.IsSubgameRoot := fun i h hocc x hx => by
  obtain ⟨u, hu⟩ := hw i h (by rwa [step.subtree_mkNode]) (step.mkNode k x)
    ((step.isDecisionOf_mkNode i h k x).2 hx)
  rw [step.append_mkNode] at hu
  exact ⟨u.cast (step.subtree_mkNode k sub), step.mkNode_inj_right hu⟩

private theorem BranchingStep.exists_append_cast_mkNode (step : BranchingStep ι H Act)
    {T' Tsub : ExtensiveTree ι H Act} {next' : step.Idx → ExtensiveTree ι H Act}
    (h1 : T' = step.mkTree next') (k : step.Idx) (h2 : next' k = Tsub)
    (sw' : Node Tsub) (x' : Node T') (sx' : Node (next' k))
    (hxc : x'.cast h1 = step.mkNode k sx')
    (hsub : ∃ y : Node sw'.subtree, sw'.append y = sx'.cast h2) :
    ∃ u : Node ((step.mkNode k (sw'.cast h2.symm)).cast h1.symm).subtree,
      ((step.mkNode k (sw'.cast h2.symm)).cast h1.symm).append u = x' := by
  obtain ⟨y', hy'⟩ := (Node.exists_append_cast h2.symm sw' (sx'.cast h2)).2 hsub
  rw [Node.cast_cast_symm h2 sx'] at hy'
  have happ : (step.mkNode k (sw'.cast h2.symm)).append
      (y'.cast (step.subtree_mkNode k _).symm) = x'.cast h1 := by
    rw [step.append_mkNode, Node.cast_cast_symm (step.subtree_mkNode _ _).symm, hxc, hy']
  rw [← Node.cast_cast_symm h1 x']
  exact (Node.exists_append_cast h1.symm _ _).2 ⟨_, happ⟩

open Classical in
private theorem BranchingStep.isDecisionOf_liftReplace_step (step : BranchingStep ι H Act)
    {next : step.Idx → ExtensiveTree ι H Act} (k : step.Idx) (sub : Node (next k))
    {pay : ι → ℝ} (i : ι) (h : H i)
    (ih : ∀ w : Node ((next k).replaceSubtree sub pay),
      w.IsDecisionOf i h → (sub.liftReplace w).IsDecisionOf i h)
    (w' : Node ((step.mkTree next).replaceSubtree (step.mkNode k sub) pay))
    (hw : w'.IsDecisionOf i h) :
    ((step.mkNode k sub).liftReplace w').IsDecisionOf i h := by
  have hw1 := (Node.isDecisionOf_cast (step.replaceSubtree_mk k sub pay) w' i h).2 hw
  rcases step.cases_node (w'.cast (step.replaceSubtree_mk k sub pay)) with hwc | ⟨k', sub', hwc⟩
  · rw [hwc] at hw1
    rw [step.liftReplace_here k sub pay w' hwc]
    exact step.isDecisionOf_here i h hw1
  · rw [hwc] at hw1
    rw [step.liftReplace_child k sub pay w' k' sub' hwc]
    have hw' := (step.isDecisionOf_mkNode i h k' sub').1 hw1
    split_ifs with hk
    · exact (step.isDecisionOf_mkNode i h k _).2
        (ih _ ((Node.isDecisionOf_cast _ sub' i h).2 hw'))
    · exact (step.isDecisionOf_mkNode i h k' _).2 ((Node.isDecisionOf_cast _ sub' i h).2 hw')

open Classical in
private theorem Node.isDecisionOf_liftReplace (i : ι) (h : H i) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) {pay : ι → ℝ}
      (w' : Node (T.replaceSubtree v pay)),
      w'.IsDecisionOf i h → (v.liftReplace w').IsDecisionOf i h
  | _, .here, _, .here, hw => False.elim hw
  | _, @Node.chance _ _ _ _ instF prob hprob _ c sub, _, w', hw =>
      (BranchingStep.chance instF prob hprob).isDecisionOf_liftReplace_step c sub i h
        (isDecisionOf_liftReplace i h sub) w' hw
  | _, @Node.decision _ _ _ j h' _ a sub, _, w', hw =>
      (BranchingStep.decision j h').isDecisionOf_liftReplace_step a sub i h
        (isDecisionOf_liftReplace i h sub) w' hw

open Classical in
private theorem BranchingStep.playerSeq_liftReplace_step [DecidableEq ι]
    (step : BranchingStep ι H Act) {next : step.Idx → ExtensiveTree ι H Act}
    (k : step.Idx) (sub : Node (next k)) {pay : ι → ℝ} (i : ι)
    (f : step.Idx → Seq H Act i → Seq H Act i)
    (hseq : ∀ {next' : step.Idx → ExtensiveTree ι H Act} (k' : step.Idx) (s : Node (next' k')),
      (step.mkNode k' s).playerSeq i = f k' (s.playerSeq i))
    (ih : ∀ w : Node ((next k).replaceSubtree sub pay),
      (sub.liftReplace w).playerSeq i = w.playerSeq i)
    (w' : Node ((step.mkTree next).replaceSubtree (step.mkNode k sub) pay)) :
    ((step.mkNode k sub).liftReplace w').playerSeq i = w'.playerSeq i := by
  rw [← Node.playerSeq_cast (step.replaceSubtree_mk k sub pay) w' i]
  rcases step.cases_node (w'.cast (step.replaceSubtree_mk k sub pay)) with hwc | ⟨k', sub', hwc⟩
  · rw [step.liftReplace_here k sub pay w' hwc, hwc]
    rfl
  · rw [step.liftReplace_child k sub pay w' k' sub' hwc, hwc, hseq]
    split_ifs with hk
    · subst hk
      rw [hseq, ih, Node.playerSeq_cast]
    · rw [hseq, Node.playerSeq_cast]

open Classical in
private theorem Node.playerSeq_liftReplace [DecidableEq ι] (i : ι) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) {pay : ι → ℝ}
      (w' : Node (T.replaceSubtree v pay)),
      (v.liftReplace w').playerSeq i = w'.playerSeq i
  | _, .here, _, .here => rfl
  | _, @Node.chance _ _ _ _ instF prob hprob _ c sub, _, w' =>
      (BranchingStep.chance instF prob hprob).playerSeq_liftReplace_step c sub i
        (fun _ s => s) (fun _ _ => rfl) (playerSeq_liftReplace i sub) w'
  | _, @Node.decision _ _ _ j h' _ a sub, _, w' =>
      (BranchingStep.decision j h').playerSeq_liftReplace_step a sub i
        (fun a => if hij : j = i then List.cons (match hij with | rfl => ⟨h', a⟩) else id)
        (fun _ _ => by
          dsimp only [BranchingStep.decision, Node.playerSeq]
          split_ifs <;> rfl)
        (playerSeq_liftReplace i sub) w'

open Classical in
private theorem BranchingStep.not_isInSubtree_liftReplace_step (step : BranchingStep ι H Act)
    {next : step.Idx → ExtensiveTree ι H Act} (k : step.Idx) (sub : Node (next k))
    {pay : ι → ℝ} {i : ι} {h : H i}
    (ih : ∀ (w : Node ((next k).replaceSubtree sub pay)),
      w.IsDecisionOf i h → ∀ u : Node sub.subtree, sub.append u ≠ sub.liftReplace w)
    (w' : Node ((step.mkTree next).replaceSubtree (step.mkNode k sub) pay))
    (hw : w'.IsDecisionOf i h) (u : Node (step.mkNode k sub).subtree) :
    (step.mkNode k sub).append u ≠ (step.mkNode k sub).liftReplace w' := by
  have hw1 := (Node.isDecisionOf_cast (step.replaceSubtree_mk k sub pay) w' i h).2 hw
  rw [step.append_mkNode]
  rcases step.cases_node (w'.cast (step.replaceSubtree_mk k sub pay)) with hwc | ⟨k', sub', hwc⟩
  · rw [step.liftReplace_here k sub pay w' hwc]
    exact step.mkNode_ne_here _ _
  · rw [hwc] at hw1
    rw [step.liftReplace_child k sub pay w' k' sub' hwc]
    have hw' := (step.isDecisionOf_mkNode i h k' sub').1 hw1
    split_ifs with hk
    · intro heq
      exact ih _ ((Node.isDecisionOf_cast _ sub' i h).2 hw') _ (step.mkNode_inj_right heq)
    · intro heq
      obtain ⟨hkk, _⟩ := step.mkNode_eq_iff.1 heq
      exact hk hkk.symm

open Classical in
private theorem Node.not_isInSubtree_liftReplace_of_isDecisionOf {i : ι} {h : H i} :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T) {pay : ι → ℝ}
      (w' : Node (T.replaceSubtree v pay)),
      w'.IsDecisionOf i h → ∀ u : Node v.subtree, v.append u ≠ v.liftReplace w'
  | _, .here, _, .here, hw, _ => False.elim hw
  | _, @Node.chance _ _ _ _ instF prob hprob _ c sub, _, w', hw, u =>
      (BranchingStep.chance instF prob hprob).not_isInSubtree_liftReplace_step c sub
        (not_isInSubtree_liftReplace_of_isDecisionOf sub) w' hw u
  | _, @Node.decision _ _ _ j h' _ a sub, _, w', hw, u =>
      (BranchingStep.decision j h').not_isInSubtree_liftReplace_step a sub
        (not_isInSubtree_liftReplace_of_isDecisionOf sub) w' hw u

/-- Every information set occurring in `T.replaceSubtree v pay` also occurs in `T`. -/
theorem ExtensiveTree.occursInfoSet_of_replaceSubtree {T : ExtensiveTree ι H Act}
    (v : Node T) (pay : ι → ℝ) {i : ι} {h : H i}
    (hh : (T.replaceSubtree v pay).OccursInfoSet i h) : T.OccursInfoSet i h := by
  obtain ⟨w', hw'⟩ := hh
  exact ⟨v.liftReplace w', Node.isDecisionOf_liftReplace i h v w' hw'⟩

/-- **Information-set disjointness under subgame replacement**: if `v` is a subgame root of `T`,
no information set occurring in `v.subtree` occurs in `T.replaceSubtree v pay`. -/
theorem Node.IsSubgameRoot.not_occursInfoSet_replaceSubtree {T : ExtensiveTree ι H Act}
    {v : Node T} (hv : v.IsSubgameRoot) (pay : ι → ℝ) {i : ι} {h : H i}
    (hsub : v.subtree.OccursInfoSet i h) :
    ¬ (T.replaceSubtree v pay).OccursInfoSet i h := by
  rintro ⟨w', hw'⟩
  obtain ⟨u, hu⟩ := hv i h hsub (v.liftReplace w') (Node.isDecisionOf_liftReplace i h v w' hw')
  exact Node.not_isInSubtree_liftReplace_of_isDecisionOf v w' hw' u hu

/-- Replacing a subtree preserves perfect recall for every player. -/
theorem ExtensiveTree.PerfectRecall.replaceSubtree [DecidableEq ι]
    {T : ExtensiveTree ι H Act} {i : ι} (hpr : T.PerfectRecall i)
    (v : Node T) (pay : ι → ℝ) :
    (T.replaceSubtree v pay).PerfectRecall i := fun h w₁ w₂ hw₁ hw₂ => by
  rw [← Node.playerSeq_liftReplace i v w₁, ← Node.playerSeq_liftReplace i v w₂]
  exact hpr (Node.isDecisionOf_liftReplace i h v w₁ hw₁)
    (Node.isDecisionOf_liftReplace i h v w₂ hw₂)

open Classical in
/-- Glue a subgame strategy profile `β_sub` (used at information sets occurring in `v.subtree`)
with a strategy profile `β_top` for the replaced tree (used everywhere else). -/
noncomputable def ExtensiveTree.glueSubgameStrategy {T : ExtensiveTree ι H Act} (v : Node T)
    (β_sub β_top : ∀ i, ∀ h : H i, Act i h → ℝ) (i : ι) (h : H i) : Act i h → ℝ :=
  if v.subtree.OccursInfoSet i h then β_sub i h else β_top i h

theorem ExtensiveTree.isBehaviorStrategy_glueSubgameStrategy [∀ i h, Fintype (Act i h)]
    {T : ExtensiveTree ι H Act} (v : Node T)
    {β_sub β_top : ∀ i, ∀ h : H i, Act i h → ℝ}
    (hsub : ∀ i, IsBehaviorStrategy (β_sub i)) (htop : ∀ i, IsBehaviorStrategy (β_top i)) (i : ι) :
    IsBehaviorStrategy (T.glueSubgameStrategy v β_sub β_top i) := fun h => by
  dsimp only [glueSubgameStrategy]
  split_ifs
  · exact hsub i h
  · exact htop i h

/-- **Nash equilibrium gluing across subgame replacement** ([vonStengel2007], §3.8, Algorithm 3.9):
if `v` is a subgame root, `β_sub` is a behavioral Nash equilibrium of `v.subtree` with payoff vector
`pay := v.subtree.evalBehavior β_sub`, and `β_top` is a behavioral Nash equilibrium of
`T.replaceSubtree v pay`, then `T.glueSubgameStrategy v β_sub β_top` is a behavioral Nash
equilibrium of `T` with the same expected payoff as `β_top` on `T.replaceSubtree v pay`. -/
theorem ExtensiveTree.isBehaviorNash_glueSubgameStrategy [DecidableEq ι]
    [∀ i h, Fintype (Act i h)] {T : ExtensiveTree ι H Act} {v : Node T}
    (hv : v.IsSubgameRoot) {β_sub β_top : ∀ i, ∀ h : H i, Act i h → ℝ}
    (hsub : v.subtree.IsBehaviorNash β_sub)
    (htop : (T.replaceSubtree v (v.subtree.evalBehavior β_sub)).IsBehaviorNash β_top) :
    T.IsBehaviorNash (T.glueSubgameStrategy v β_sub β_top) ∧
      T.evalBehavior (T.glueSubgameStrategy v β_sub β_top) =
        (T.replaceSubtree v (v.subtree.evalBehavior β_sub)).evalBehavior β_top := by
  let pay := v.subtree.evalBehavior β_sub
  let β := T.glueSubgameStrategy v β_sub β_top
  have hbeh : ∀ i, IsBehaviorStrategy (β i) :=
    isBehaviorStrategy_glueSubgameStrategy v hsub.1 htop.1
  have hsub_eq : v.subtree.evalBehavior β = pay :=
    evalBehavior_congr_occursInfoSet v.subtree fun i h hh => by
      simp [β, glueSubgameStrategy, hh]
  have htop_eq : (T.replaceSubtree v pay).evalBehavior β =
      (T.replaceSubtree v pay).evalBehavior β_top :=
    evalBehavior_congr_occursInfoSet (T.replaceSubtree v pay) fun i h hh => by
      have hnot : ¬ v.subtree.OccursInfoSet i h := fun hocc =>
        hv.not_occursInfoSet_replaceSubtree pay hocc hh
      simp [β, glueSubgameStrategy, hnot]
  have heval_eq : T.evalBehavior β = (T.replaceSubtree v pay).evalBehavior β_top := by
    ext k
    have hdiff := T.evalBehavior_sub_replaceSubtree β pay k v
    rw [hsub_eq, sub_self, mul_zero, sub_eq_zero] at hdiff
    rw [hdiff, congrFun htop_eq k]
  refine ⟨⟨hbeh, fun i β' hβ' => ?_⟩, heval_eq⟩
  let βdev := Function.update β i β'
  have hbeh_dev : ∀ j, IsBehaviorStrategy (βdev j) := fun j => by
    by_cases hji : j = i
    · subst hji; simpa [βdev] using hβ'
    · simpa [βdev, Function.update_of_ne hji] using hbeh j
  have hsub_dev : v.subtree.evalBehavior βdev =
      v.subtree.evalBehavior (Function.update β_sub i β') := by
    refine evalBehavior_congr_occursInfoSet v.subtree fun j h hj => ?_
    by_cases hji : j = i
    · subst hji; simp [βdev]
    · simp [βdev, β, Function.update_of_ne hji, glueSubgameStrategy, hj]
  have htop_dev : (T.replaceSubtree v pay).evalBehavior βdev =
      (T.replaceSubtree v pay).evalBehavior (Function.update β_top i β') := by
    refine evalBehavior_congr_occursInfoSet (T.replaceSubtree v pay) fun j h hj => ?_
    by_cases hji : j = i
    · subst hji; simp [βdev]
    · have hnot : ¬ v.subtree.OccursInfoSet j h := fun hocc =>
        hv.not_occursInfoSet_replaceSubtree pay hocc hj
      simp [βdev, β, Function.update_of_ne hji, glueSubgameStrategy, hnot]
  have hdiff := T.evalBehavior_sub_replaceSubtree βdev pay i v
  have hsub_le : v.subtree.evalBehavior βdev i ≤ pay i := by
    rw [congrFun hsub_dev i]
    exact hsub.2 i β' hβ'
  have hreach : 0 ≤ v.reachProbBehavior βdev := Node.reachProbBehavior_nonneg hbeh_dev v
  have hprod_le : v.reachProbBehavior βdev * (v.subtree.evalBehavior βdev i - pay i) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hreach (sub_nonpos.2 hsub_le)
  have htop_le : (T.replaceSubtree v pay).evalBehavior βdev i ≤
      (T.replaceSubtree v pay).evalBehavior β_top i := by
    rw [congrFun htop_dev i]
    exact htop.2 i β' hβ'
  have hroot_eq : T.evalBehavior β i = (T.replaceSubtree v pay).evalBehavior β_top i :=
    congrFun heval_eq i
  linarith

open Classical in
private theorem BranchingStep.isSubgameRoot_replace_same (step : BranchingStep ι H Act)
    {next : step.Idx → ExtensiveTree ι H Act} (k₁ : step.Idx) (sw sv : Node (next k₁))
    (pay : ι → ℝ) (hw : (step.mkNode k₁ sw).IsSubgameRoot)
    (sw' : Node ((next k₁).replaceSubtree sv pay)) (hsw'_root : sw'.IsSubgameRoot)
    (hocc_sub : ∀ i h, sw'.subtree.OccursInfoSet i h → sw.subtree.OccursInfoSet i h) :
    let hupd : Function.update next k₁ ((next k₁).replaceSubtree sv pay) k₁ =
      (next k₁).replaceSubtree sv pay := Function.update_self _ _ _
    (Node.cast (step.replaceSubtree_mk k₁ sv pay).symm
      (step.mkNode k₁ (sw'.cast hupd.symm))).IsSubgameRoot := by
  intro hupd i h hocc x' hx'
  rw [Node.subtree_cast, step.subtree_mkNode, Node.subtree_cast] at hocc
  obtain ⟨z, hz⟩ := hw i h (by rw [step.subtree_mkNode]; exact hocc_sub i h hocc)
    ((step.mkNode k₁ sv).liftReplace x')
    (Node.isDecisionOf_liftReplace i h (step.mkNode k₁ sv) x' hx')
  rw [step.append_mkNode] at hz
  have hx1 := (Node.isDecisionOf_cast (step.replaceSubtree_mk k₁ sv pay) x' i h).2 hx'
  rcases step.cases_node (x'.cast (step.replaceSubtree_mk k₁ sv pay)) with hxc | ⟨kx, sx', hxc⟩
  · rw [step.liftReplace_here k₁ sv pay x' hxc] at hz
    exact absurd hz (step.mkNode_ne_here _ _)
  · rw [hxc] at hx1
    rw [step.liftReplace_child k₁ sv pay x' kx sx' hxc] at hz
    split_ifs at hz with hkx
    · subst kx
      have hx_sub :=
        (Node.isDecisionOf_cast hupd sx' i h).2 ((step.isDecisionOf_mkNode i h k₁ sx').1 hx1)
      exact step.exists_append_cast_mkNode (step.replaceSubtree_mk k₁ sv pay) k₁ hupd sw' x' sx' hxc
        (hsw'_root i h hocc (sx'.cast hupd) hx_sub)
    · obtain ⟨hkk, _⟩ := step.mkNode_eq_iff.1 hz
      exact absurd hkk.symm hkx

open Classical in
private theorem BranchingStep.exists_subgameRoot_replaceSubtree_step (step : BranchingStep ι H Act)
    {next : step.Idx → ExtensiveTree ι H Act} (k₁ : step.Idx) (sw : Node (next k₁))
    (v : Node (step.mkTree next)) (pay : ι → ℝ)
    (hv : v.IsSubgameRoot) (hw : (step.mkNode k₁ sw).IsSubgameRoot)
    (hnot : ∀ u : Node v.subtree, v.append u ≠ step.mkNode k₁ sw)
    (ih : ∀ sv : Node (next k₁), sv.IsSubgameRoot → sw.IsSubgameRoot →
      (∀ u : Node sv.subtree, sv.append u ≠ sw) →
      (∃ sw' : Node ((next k₁).replaceSubtree sv pay),
          sw'.IsSubgameRoot ∧ sw'.subtree = sw.subtree ∧
          ∀ i h, sw.subtree.OccursInfoSet i h → ¬ sv.subtree.OccursInfoSet i h) ∨
        (∃ (u : Node sw.subtree) (sw' : Node ((next k₁).replaceSubtree sv pay)),
          sw.append u = sv ∧ u.IsSubgameRoot ∧ sw'.IsSubgameRoot ∧
          sw'.subtree = sw.subtree.replaceSubtree u pay)) :
    (∃ w' : Node ((step.mkTree next).replaceSubtree v pay),
        w'.IsSubgameRoot ∧ w'.subtree = (step.mkNode k₁ sw).subtree ∧
        ∀ i h, (step.mkNode k₁ sw).subtree.OccursInfoSet i h → ¬ v.subtree.OccursInfoSet i h) ∨
      (∃ (u : Node (step.mkNode k₁ sw).subtree)
          (w' : Node ((step.mkTree next).replaceSubtree v pay)),
        (step.mkNode k₁ sw).append u = v ∧ u.IsSubgameRoot ∧ w'.IsSubgameRoot ∧
        w'.subtree = (step.mkNode k₁ sw).subtree.replaceSubtree u pay) := by
  rcases step.cases_node v with rfl | ⟨k₂, sv, rfl⟩
  · exact False.elim (hnot (step.mkNode k₁ sw) rfl)
  · by_cases hk : k₁ = k₂
    · subst hk
      have hnot' : ∀ u : Node sv.subtree, sv.append u ≠ sw := fun u hu =>
        hnot (u.cast (step.subtree_mkNode k₁ sv).symm) (by
          rw [step.append_mkNode, Node.cast_cast_symm (step.subtree_mkNode _ _).symm, hu])
      have hupd : Function.update next k₁ ((next k₁).replaceSubtree sv pay) k₁ =
          (next k₁).replaceSubtree sv pay := Function.update_self _ _ _
      rcases ih sv (step.isSubgameRoot_child hv) (step.isSubgameRoot_child hw) hnot' with
        ⟨sw', hsw'_root, hsw'_sub, hdisj⟩ | ⟨u, sw', happ, hu_root, hsw'_root, hsw'_sub⟩
      · refine Or.inl ⟨Node.cast (step.replaceSubtree_mk k₁ sv pay).symm
            (step.mkNode k₁ (sw'.cast hupd.symm)),
          step.isSubgameRoot_replace_same k₁ sw sv pay hw sw' hsw'_root
            (fun _ _ h => hsw'_sub ▸ h), ?_, ?_⟩
        · rw [Node.subtree_cast, step.subtree_mkNode, Node.subtree_cast, hsw'_sub,
            step.subtree_mkNode]
        · simpa only [step.subtree_mkNode] using hdisj
      · refine Or.inr ⟨u.cast (step.subtree_mkNode k₁ sw).symm,
          Node.cast (step.replaceSubtree_mk k₁ sv pay).symm (step.mkNode k₁ (sw'.cast hupd.symm)),
          ?_, (Node.isSubgameRoot_cast _ u).2 hu_root,
          step.isSubgameRoot_replace_same k₁ sw sv pay hw sw' hsw'_root
            (fun _ _ h => ExtensiveTree.occursInfoSet_of_replaceSubtree u pay (hsw'_sub ▸ h)), ?_⟩
        · rw [step.append_mkNode, Node.cast_cast_symm (step.subtree_mkNode _ _).symm, happ]
        · rw [Node.subtree_cast, step.subtree_mkNode, Node.subtree_cast, hsw'_sub,
            ExtensiveTree.replaceSubtree_cast]
    · have hupd : Function.update next k₂ ((next k₂).replaceSubtree sv pay) k₁ = next k₁ :=
        Function.update_of_ne hk _ _
      refine Or.inl ⟨Node.cast (step.replaceSubtree_mk k₂ sv pay).symm
          (step.mkNode k₁ (sw.cast hupd.symm)), ?_, ?_, ?_⟩
      · intro i h hocc x' hx'
        rw [Node.subtree_cast, step.subtree_mkNode, Node.subtree_cast] at hocc
        obtain ⟨z, hz⟩ := hw i h (by rwa [step.subtree_mkNode])
          ((step.mkNode k₂ sv).liftReplace x')
          (Node.isDecisionOf_liftReplace i h (step.mkNode k₂ sv) x' hx')
        rw [step.append_mkNode] at hz
        rcases step.cases_node (x'.cast (step.replaceSubtree_mk k₂ sv pay)) with
          hxc | ⟨kx, sx', hxc⟩
        · rw [step.liftReplace_here k₂ sv pay x' hxc] at hz
          exact absurd hz (step.mkNode_ne_here _ _)
        · rw [step.liftReplace_child k₂ sv pay x' kx sx' hxc] at hz
          split_ifs at hz with hkx
          · obtain ⟨hkk, _⟩ := step.mkNode_eq_iff.1 hz
            exact absurd hkk hk
          · obtain ⟨rfl, hsubz⟩ := step.mkNode_eq_iff.1 hz
            exact step.exists_append_cast_mkNode (step.replaceSubtree_mk k₂ sv pay) k₁ hupd sw
              x' sx' hxc ⟨_, hsubz⟩
      · rw [Node.subtree_cast, step.subtree_mkNode, Node.subtree_cast, step.subtree_mkNode]
      · intro i h hocc_w hocc_v
        rw [step.subtree_mkNode] at hocc_w
        obtain ⟨u, hu⟩ := hocc_w
        obtain ⟨z, hz⟩ := hv i h hocc_v (step.mkNode k₁ (sw.append u))
          ((step.isDecisionOf_mkNode i h k₁ _).2 ((Node.isDecisionOf_append i h sw u).2 hu))
        rw [step.append_mkNode] at hz
        obtain ⟨hkk, _⟩ := step.mkNode_eq_iff.1 hz
        exact hk hkk.symm

open Classical in
/-- Helper: when a node `w` of `T` does not lie in `v.subtree`, `w` either is disjoint from `v`
(giving an unchanged subgame in `T.replaceSubtree v pay`) or is a strict ancestor of `v` (giving
a subgame in `T.replaceSubtree v pay` whose subtree equals `w.subtree.replaceSubtree u pay`). -/
private theorem exists_subgameRoot_replaceSubtree :
    ∀ {T : ExtensiveTree ι H Act} (w v : Node T) (pay : ι → ℝ),
      v.IsSubgameRoot → w.IsSubgameRoot →
      (∀ u : Node v.subtree, v.append u ≠ w) →
      (∃ w' : Node (T.replaceSubtree v pay),
          w'.IsSubgameRoot ∧ w'.subtree = w.subtree ∧
          ∀ i h, w.subtree.OccursInfoSet i h → ¬ v.subtree.OccursInfoSet i h) ∨
        (∃ (u : Node w.subtree) (w' : Node (T.replaceSubtree v pay)),
          w.append u = v ∧ u.IsSubgameRoot ∧ w'.IsSubgameRoot ∧
          w'.subtree = w.subtree.replaceSubtree u pay)
  | _, .here, v, _, hv, _, _ =>
      Or.inr ⟨v, .here, rfl, hv, Node.isSubgameRoot_here _, rfl⟩
  | _, @Node.chance _ _ _ _ instF prob hprob _ c₁ sw, v, pay, hv, hw, hnot =>
      (BranchingStep.chance instF prob hprob).exists_subgameRoot_replaceSubtree_step c₁ sw v pay
        hv hw hnot (fun sv => exists_subgameRoot_replaceSubtree sw sv pay)
  | _, @Node.decision _ _ _ j h₀ _ a₁ sw, v, pay, hv, hw, hnot =>
      (BranchingStep.decision j h₀).exists_subgameRoot_replaceSubtree_step a₁ sw v pay
        hv hw hnot (fun sv => exists_subgameRoot_replaceSubtree sw sv pay)

private theorem BranchingStep.isBehaviorSPE_iff_of_all_subgameRoot [DecidableEq ι]
    [∀ i h, Fintype (Act i h)] (step : BranchingStep ι H Act)
    {T : ExtensiveTree ι H Act} (next : step.Idx → ExtensiveTree ι H Act)
    (hT : T = step.mkTree next) (hroots : ∀ v : Node T, v.IsSubgameRoot)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    T.IsBehaviorSPE β ↔ T.IsBehaviorNash β ∧ ∀ k : step.Idx, (next k).IsBehaviorSPE β := by
  subst hT
  constructor
  · intro hspe
    refine ⟨hspe.isBehaviorNash, fun k u _ => ?_⟩
    simpa only [step.subtree_mkNode] using hspe (step.mkNode k u) (hroots _)
  · rintro ⟨hroot, hchildren⟩ v hv
    rcases step.cases_node v with rfl | ⟨k, sub, rfl⟩
    · exact hroot
    · rw [step.subtree_mkNode]
      exact hchildren k sub (step.isSubgameRoot_child hv)

/-- **SPE gluing across subgame replacement** ([vonStengel2007], §3.8, Algorithm 3.9):
if `v` is a subgame root of `T`, `β_sub` is a behavioral SPE of `v.subtree` with payoff vector
`pay := v.subtree.evalBehavior β_sub`, and `β_top` is a behavioral SPE of `T.replaceSubtree v pay`,
then `T.glueSubgameStrategy v β_sub β_top` is a behavioral SPE of `T`. -/
theorem ExtensiveTree.isBehaviorSPE_glueSubgameStrategy [DecidableEq ι]
    [∀ i h, Fintype (Act i h)] {T : ExtensiveTree ι H Act} {v : Node T}
    (hv : v.IsSubgameRoot) {β_sub β_top : ∀ i, ∀ h : H i, Act i h → ℝ}
    (hsub : v.subtree.IsBehaviorSPE β_sub)
    (htop : (T.replaceSubtree v (v.subtree.evalBehavior β_sub)).IsBehaviorSPE β_top) :
    T.IsBehaviorSPE (T.glueSubgameStrategy v β_sub β_top) := by
  let pay := v.subtree.evalBehavior β_sub
  let β := T.glueSubgameStrategy v β_sub β_top
  have hbeh : ∀ i, IsBehaviorStrategy (β i) :=
    isBehaviorStrategy_glueSubgameStrategy v hsub.isBehaviorNash.1 htop.isBehaviorNash.1
  intro w hw
  by_cases hin : ∃ u : Node v.subtree, v.append u = w
  · obtain ⟨u, rfl⟩ := hin
    have hu_root : u.IsSubgameRoot := Node.IsSubgameRoot.of_append hw
    have hu_nash : u.subtree.IsBehaviorNash β_sub := hsub u hu_root
    rw [Node.subtree_append]
    exact isBehaviorNash_congr_occursInfoSet hbeh
      (fun i h hh => by
        have hv_occ : v.subtree.OccursInfoSet i h := Node.occursInfoSet_of_subtree u hh
        simp [glueSubgameStrategy, hv_occ]) hu_nash
  · push Not at hin
    rcases exists_subgameRoot_replaceSubtree w v pay hv hw hin with
      ⟨w', hw'_root, hw'_sub, hdisj⟩ | ⟨u, w', happ, hu_root, hw'_root, hw'_sub⟩
    · have hw'_nash : w.subtree.IsBehaviorNash β_top := by
        simpa only [hw'_sub] using htop w' hw'_root
      exact isBehaviorNash_congr_occursInfoSet hbeh
        (fun i h hh => by simp [glueSubgameStrategy, hdisj i h hh]) hw'_nash
    · have hu_sub : u.subtree = v.subtree :=
        (Node.subtree_append w u).symm.trans (congrArg Node.subtree happ)
      have hglue_eq : w.subtree.glueSubgameStrategy u β_sub β_top =
          T.glueSubgameStrategy v β_sub β_top := by
        funext i h a
        dsimp only [glueSubgameStrategy]
        rw [hu_sub]
      have hsub_u : u.subtree.IsBehaviorNash β_sub := by
        rw [hu_sub]
        exact hsub.isBehaviorNash
      have htop_u :
          (w.subtree.replaceSubtree u (u.subtree.evalBehavior β_sub)).IsBehaviorNash β_top := by
        have h1 : w'.subtree.IsBehaviorNash β_top := htop w' hw'_root
        rw [hw'_sub] at h1
        have hpay : u.subtree.evalBehavior β_sub = pay := by rw [hu_sub]
        rwa [hpay]
      rw [← hglue_eq]
      exact (isBehaviorNash_glueSubgameStrategy hu_root hsub_u htop_u).1

end SubgameReplacement

section Algorithm39AndSelten

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

/-- Total number of nodes (leaves, chance nodes, and decision nodes) in `T`. -/
def ExtensiveTree.treeSize [∀ i h, Fintype (Act i h)] : ExtensiveTree ι H Act → ℕ
  | .leaf _ => 1
  | @ExtensiveTree.chance _ _ _ _ instF _ _ next =>
      let _ := instF
      1 + ∑ c, (next c).treeSize
  | .decision _ _ next => 1 + ∑ a, (next a).treeSize

theorem ExtensiveTree.one_le_treeSize [∀ i h, Fintype (Act i h)] :
    ∀ (T : ExtensiveTree ι H Act), 1 ≤ T.treeSize
  | .leaf _ => le_rfl
  | @ExtensiveTree.chance _ _ _ _ _ _ _ _ => Nat.le_add_right 1 _
  | .decision _ _ _ => Nat.le_add_right 1 _

private theorem lt_one_add_sum {α : Type*} [Fintype α] (f : α → ℕ) (a : α) :
    f a < 1 + ∑ x, f x := by
  have hle : f a ≤ ∑ x, f x := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
  omega

theorem ExtensiveTree.treeSize_eq_one_iff [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)] :
    ∀ (T : ExtensiveTree ι H Act), T.treeSize = 1 ↔ ∃ w, T = .leaf w
  | .leaf w => ⟨fun _ => ⟨w, rfl⟩, fun _ => rfl⟩
  | @ExtensiveTree.chance _ _ _ _ instF _ hprob next => by
      let _ := instF
      obtain ⟨c, _⟩ := hprob.exists_pos
      have h1 := one_le_treeSize (next c)
      have h2 := lt_one_add_sum (fun c' => (next c').treeSize) c
      simp only [treeSize, reduceCtorEq, exists_false, iff_false]
      omega
  | .decision i h next => by
      let a := Classical.arbitrary (Act i h)
      have h1 := one_le_treeSize (next a)
      have h2 := lt_one_add_sum (fun a' => (next a').treeSize) a
      simp only [treeSize, reduceCtorEq, exists_false, iff_false]
      omega

theorem ExtensiveTree.subtree_treeSize_le [∀ i h, Fintype (Act i h)] :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T), v.subtree.treeSize ≤ T.treeSize
  | _, .here => le_rfl
  | _, @Node.chance _ _ _ _ instF _ _ next c sub =>
      let _ := instF
      (subtree_treeSize_le sub).trans (lt_one_add_sum (fun c' => (next c').treeSize) c).le
  | _, @Node.decision _ _ _ _ _ next a sub =>
      (subtree_treeSize_le sub).trans (lt_one_add_sum (fun a' => (next a').treeSize) a).le

theorem ExtensiveTree.subtree_treeSize_lt [∀ i h, Fintype (Act i h)] :
    ∀ {T : ExtensiveTree ι H Act} {v : Node T}, v ≠ .here → v.subtree.treeSize < T.treeSize
  | _, .here, hne => absurd rfl hne
  | _, @Node.chance _ _ _ _ instF _ _ next c sub, _ =>
      let _ := instF
      lt_of_le_of_lt (subtree_treeSize_le sub) (lt_one_add_sum (fun c' => (next c').treeSize) c)
  | _, @Node.decision _ _ _ _ _ next a sub, _ =>
      lt_of_le_of_lt (subtree_treeSize_le sub) (lt_one_add_sum (fun a' => (next a').treeSize) a)

private theorem sum_update_treeSize {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℕ) (a : α) (val sub : ℕ) (hval : val + sub = f a + 1) :
    (∑ x : α, Function.update f a val x) + sub = (∑ x : α, f x) + 1 := by
  have := Finset.sum_apply_update_add_of_mem (mem_univ a) (fun _ x => x) f val
  omega

open Classical in
theorem ExtensiveTree.replaceSubtree_treeSize [∀ i h, Fintype (Act i h)] (pay : ι → ℝ) :
    ∀ {T : ExtensiveTree ι H Act} (v : Node T),
      (T.replaceSubtree v pay).treeSize + v.subtree.treeSize = T.treeSize + 1
  | _, .here => by
      simp [replaceSubtree, treeSize, Nat.add_comm]
  | _, @Node.chance _ _ _ C instF _ _ next c sub => by
      let _ := instF
      have hsum := sum_update_treeSize (fun c' : C => (next c').treeSize) c
        ((next c).replaceSubtree sub pay).treeSize sub.subtree.treeSize
        (replaceSubtree_treeSize pay sub)
      dsimp only [replaceSubtree, treeSize, Node.subtree]
      simp_rw [Function.apply_update (fun _ (t : ExtensiveTree ι H Act) => t.treeSize)]
      omega
  | _, @Node.decision _ _ _ i h next a sub => by
      have hsum := sum_update_treeSize (fun a' : Act i h => (next a').treeSize) a
        ((next a).replaceSubtree sub pay).treeSize sub.subtree.treeSize
        (replaceSubtree_treeSize pay sub)
      dsimp only [replaceSubtree, treeSize, Node.subtree]
      simp_rw [Function.apply_update (fun _ (t : ExtensiveTree ι H Act) => t.treeSize)]
      omega

private theorem isBehaviorSPE_of_no_proper_subgame [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)] {T : ExtensiveTree ι H Act}
    {β : ∀ i, ∀ h : H i, Act i h → ℝ} (hnash : T.IsBehaviorNash β)
    (hmin : ∀ v : Node T, v ≠ .here → v.IsSubgameRoot → v.subtree.treeSize ≤ 1) :
    T.IsBehaviorSPE β := fun v hv => by
  by_cases hhere : v = .here
  · subst hhere; exact hnash
  · have hsz : v.subtree.treeSize = 1 :=
      le_antisymm (hmin v hhere hv) (ExtensiveTree.one_le_treeSize _)
    obtain ⟨w, hw⟩ := (ExtensiveTree.treeSize_eq_one_iff v.subtree).1 hsz
    rw [hw]
    exact ExtensiveTree.isBehaviorNash_leaf w hnash.1

open Classical in
/-- Auxiliary strong-recursion step for **Algorithm 3.9** ([vonStengel2007], §3.8, p. 68). -/
private noncomputable def subgamePerfectSolveAux [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)]
    (solver : ∀ (S : ExtensiveTree ι H Act), (∀ i, S.PerfectRecall i) →
      {β : ∀ i, ∀ h : H i, Act i h → ℝ // S.IsBehaviorNash β})
    (n : ℕ) :
    ∀ (T : ExtensiveTree ι H Act), T.treeSize ≤ n → (∀ i, T.PerfectRecall i) →
      {β : ∀ i, ∀ h : H i, Act i h → ℝ // T.IsBehaviorSPE β} :=
  Nat.strongRecOn (motive := fun n => ∀ (T : ExtensiveTree ι H Act),
    T.treeSize ≤ n → (∀ i, T.PerfectRecall i) →
    {β : ∀ i, ∀ h : H i, Act i h → ℝ // T.IsBehaviorSPE β}) n fun n ih T hlen hpr =>
    if hex : ∃ m : ℕ, ∃ v : Node T, v ≠ .here ∧ v.IsSubgameRoot ∧ 1 < v.subtree.treeSize ∧
        v.subtree.treeSize = m then
      let m := Nat.find hex
      let hspec := Nat.find_spec hex
      let v : Node T := hspec.choose
      have hv_ne : v ≠ .here := hspec.choose_spec.left
      have hv_rest := hspec.choose_spec.right
      have hv_root : v.IsSubgameRoot := hv_rest.left
      have hv_rest₂ := hv_rest.right
      have hv_gt : 1 < v.subtree.treeSize := hv_rest₂.left
      have hv_sz : v.subtree.treeSize = m := hv_rest₂.right
      let hpr_sub : ∀ i, v.subtree.PerfectRecall i := fun i => (hpr i).subtree v
      let β_sub := solver v.subtree hpr_sub
      let hspe_sub : v.subtree.IsBehaviorSPE β_sub.val :=
        isBehaviorSPE_of_no_proper_subgame β_sub.property fun u hu_ne hu_root => by
          by_contra hgt
          push Not at hgt
          have hlt_m : u.subtree.treeSize < m := by
            rw [← hv_sz]
            exact ExtensiveTree.subtree_treeSize_lt hu_ne
          exact Nat.find_min hex hlt_m
            ⟨v.append u, Node.append_ne_here hv_ne u, hv_root.append hu_root,
              by rwa [Node.subtree_append],
              congrArg ExtensiveTree.treeSize (Node.subtree_append v u)⟩
      let pay := v.subtree.evalBehavior β_sub.val
      let T' := T.replaceSubtree v pay
      have hT'_lt : T'.treeSize < n := by
        have hsz : T'.treeSize + v.subtree.treeSize = T.treeSize + 1 :=
          T.replaceSubtree_treeSize pay v
        omega
      let hpr_top : ∀ i, T'.PerfectRecall i := fun i => (hpr i).replaceSubtree v pay
      let β_top := ih T'.treeSize hT'_lt T' le_rfl hpr_top
      ⟨T.glueSubgameStrategy v β_sub.val β_top.val,
        ExtensiveTree.isBehaviorSPE_glueSubgameStrategy hv_root hspe_sub β_top.property⟩
    else
      let β := solver T hpr
      ⟨β.val, isBehaviorSPE_of_no_proper_subgame β.property fun v hv_ne hv_root => by
        by_contra hgt
        push Not at hgt
        exact hex ⟨v.subtree.treeSize, v, hv_ne, hv_root, hgt, rfl⟩⟩

/-- **Algorithm 3.9** ([vonStengel2007], Section 3.8, p. 68): given any Nash equilibrium solver
for minimal subgames of extensive-form games with perfect recall, bottom-up replacement of minimal
subgames by their equilibrium payoffs produces a behavioral subgame-perfect equilibrium. -/
noncomputable def ExtensiveTree.subgamePerfectSolve [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)]
    (solver : ∀ (S : ExtensiveTree ι H Act), (∀ i, S.PerfectRecall i) →
      {β : ∀ i, ∀ h : H i, Act i h → ℝ // S.IsBehaviorNash β})
    (T : ExtensiveTree ι H Act) (hpr : ∀ i, T.PerfectRecall i) :
    ∀ i, ∀ h : H i, Act i h → ℝ :=
  (subgamePerfectSolveAux solver T.treeSize T le_rfl hpr).val

/-- **Correctness of Algorithm 3.9** ([vonStengel2007], Section 3.8, p. 68): `subgamePerfectSolve`
always returns a behavioral subgame-perfect equilibrium of `T`. -/
theorem ExtensiveTree.isBehaviorSPE_subgamePerfectSolve [DecidableEq ι] [∀ i h, Fintype (Act i h)]
    [∀ i h, Nonempty (Act i h)]
    (solver : ∀ (S : ExtensiveTree ι H Act), (∀ i, S.PerfectRecall i) →
      {β : ∀ i, ∀ h : H i, Act i h → ℝ // S.IsBehaviorNash β})
    (T : ExtensiveTree ι H Act) (hpr : ∀ i, T.PerfectRecall i) :
    T.IsBehaviorSPE (T.subgamePerfectSolve solver hpr) :=
  (subgamePerfectSolveAux solver T.treeSize T le_rfl hpr).property

/-- **Existence of a behavioral subgame-perfect equilibrium.** A step after Selten's theorem
(Selten 1975; [vonStengel2007], Section 3.8, Algorithm 3.9, pp. 68–69), not registered as that
result: this statement has not been checked against the sources (#7789). Every finite
extensive-form game with perfect recall admits a behavioral subgame-perfect equilibrium, for
player and information-set types of any size. -/
theorem ExtensiveTree.exists_isBehaviorSPE [DecidableEq ι]
    [∀ i h, Fintype (Act i h)] [∀ i h, Nonempty (Act i h)]
    {T : ExtensiveTree ι H Act} (hpr : ∀ i, T.PerfectRecall i) :
    ∃ β : ∀ i, ∀ h : H i, Act i h → ℝ, T.IsBehaviorSPE β := by
  classical
  let solver : ∀ (S : ExtensiveTree ι H Act), (∀ i, S.PerfectRecall i) →
      {β : ∀ i, ∀ h : H i, Act i h → ℝ // S.IsBehaviorNash β} := fun S hS =>
    ⟨(exists_isBehaviorNash hS).choose, (exists_isBehaviorNash hS).choose_spec⟩
  exact ⟨T.subgamePerfectSolve solver hpr, T.isBehaviorSPE_subgamePerfectSolve solver hpr⟩

end Algorithm39AndSelten

section PerfectInfoCompatibility

variable {ι : Type u}

/-- Every node of an embedded perfect-information tree is the root of a subgame
([vonStengel2007], Section 3.8, p. 69). -/
theorem PerfectInfoTree.toExtensiveTree_isSubgameRoot (T : PerfectInfoTree ι)
    (v : Node T.toExtensiveTree) : v.IsSubgameRoot := fun i h ⟨u, hu⟩ w hw => by
  have huniq := T.toExtensiveTree_isSingletonInfoSet
    ((Node.isDecisionOf_append i h v u).2 hu) hw
  exact ⟨u, huniq⟩

private theorem evalBehavior_toExtensiveTreeOn_congr_act {p : ι} {A : Type}
    {instF : Fintype A} {instN : Nonempty A} {next : A → PerfectInfoTree ι}
    {H : ι → Type*} {Act : ∀ i, H i → Type} [∀ i h, Fintype (Act i h)]
    (f : ∀ i, (@PerfectInfoTree.decision ι p A instF instN next).InfoSet i → H i)
    (eqv : ∀ i (h : (@PerfectInfoTree.decision ι p A instF instN next).InfoSet i),
      Act i (f i h) ≃ h.Act)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) {a₁ a₂ : A} (ha : a₁ = a₂) :
    ((next a₁).toExtensiveTreeOn (fun i h => f i (.decision a₁ h))
      (fun i h => eqv i (.decision a₁ h))).evalBehavior β =
    ((next a₂).toExtensiveTreeOn (fun i h => f i (.decision a₂ h))
      (fun i h => eqv i (.decision a₂ h))).evalBehavior β := by
  subst ha
  rfl

private theorem evalBehavior_toExtensiveTreeOn_eq {H₁ : ι → Type v} {Act₁ : ∀ i, H₁ i → Type}
    {H₂ : ι → Type*} {Act₂ : ∀ i, H₂ i → Type}
    [∀ i h, Fintype (Act₁ i h)] [∀ i h, Fintype (Act₂ i h)] :
    ∀ (T : PerfectInfoTree ι)
      (f₁ : ∀ i, T.InfoSet i → H₁ i) (eqv₁ : ∀ i (h : T.InfoSet i), Act₁ i (f₁ i h) ≃ h.Act)
      (f₂ : ∀ i, T.InfoSet i → H₂ i) (eqv₂ : ∀ i (h : T.InfoSet i), Act₂ i (f₂ i h) ≃ h.Act)
      (β₁ : ∀ i, ∀ h : H₁ i, Act₁ i h → ℝ) (β₂ : ∀ i, ∀ h : H₂ i, Act₂ i h → ℝ),
      (∀ i (h : T.InfoSet i) (a : h.Act),
        β₁ i (f₁ i h) ((eqv₁ i h).symm a) = β₂ i (f₂ i h) ((eqv₂ i h).symm a)) →
      (T.toExtensiveTreeOn f₁ eqv₁).evalBehavior β₁ =
        (T.toExtensiveTreeOn f₂ eqv₂).evalBehavior β₂
  | .leaf _, _, _, _, _, _, _, _ => by
      simp
  | @PerfectInfoTree.chance _ _ instF prob _ next, f₁, eqv₁, f₂, eqv₂, β₁, β₂, hagree => by
      let _ := instF
      ext j
      simp only [PerfectInfoTree.toExtensiveTreeOn_chance, ExtensiveTree.evalBehavior_chance]
      refine sum_congr rfl fun c _ => congrArg (prob c * ·) ?_
      exact congrFun (evalBehavior_toExtensiveTreeOn_eq (next c)
        (fun i h => f₁ i (.chance c h)) (fun i h => eqv₁ i (.chance c h))
        (fun i h => f₂ i (.chance c h)) (fun i h => eqv₂ i (.chance c h))
        β₁ β₂ fun i h a => hagree i (.chance c h) a) j
  | @PerfectInfoTree.decision _ p A instF instN next, f₁, eqv₁, f₂, eqv₂, β₁, β₂, hagree => by
      let _ := instF
      let _ := instN
      ext j
      simp only [PerfectInfoTree.toExtensiveTreeOn_decision, ExtensiveTree.evalBehavior_decision]
      refine Fintype.sum_equiv ((eqv₁ p .here).trans (eqv₂ p .here).symm) _ _ fun a => ?_
      have hcoef : β₁ p (f₁ p .here) a =
          β₂ p (f₂ p .here) (((eqv₁ p .here).trans (eqv₂ p .here).symm) a) := by
        simpa using hagree p .here (eqv₁ p .here a)
      rw [hcoef]
      congr 1
      have hsub := evalBehavior_toExtensiveTreeOn_eq (next (eqv₁ p .here a))
        (fun i h => f₁ i (.decision (eqv₁ p .here a) h))
        (fun i h => eqv₁ i (.decision (eqv₁ p .here a) h))
        (fun i h => f₂ i (.decision (eqv₁ p .here a) h))
        (fun i h => eqv₂ i (.decision (eqv₁ p .here a) h))
        β₁ β₂ fun i h b => hagree i (.decision (eqv₁ p .here a) h) b
      have hcongr := evalBehavior_toExtensiveTreeOn_congr_act f₂ eqv₂ β₂
        ((eqv₂ p .here).apply_symm_apply (eqv₁ p .here a)).symm
      exact (congrFun hsub j).trans (congrFun hcongr j)

private theorem evalBehavior_toExtensiveTreeOn {H : ι → Type v} {Act : ∀ i, H i → Type}
    [∀ i h, Fintype (Act i h)] (T : PerfectInfoTree ι) (f : ∀ i, T.InfoSet i → H i)
    (eqv : ∀ i (h : T.InfoSet i), Act i (f i h) ≃ h.Act)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    (T.toExtensiveTreeOn f eqv).evalBehavior β =
      T.toExtensiveTree.evalBehavior fun i h a => β i (f i h) ((eqv i h).symm a) := by
  rw [PerfectInfoTree.toExtensiveTree_def]
  exact evalBehavior_toExtensiveTreeOn_eq T f eqv (fun _ h => h) (fun _ _ => Equiv.refl _)
    β (fun i h a => β i (f i h) ((eqv i h).symm a)) fun _ _ _ => rfl

private theorem eq_rec_infoSet_eqv {H : ι → Type v} {Act : ∀ i, H i → Type}
    {T : PerfectInfoTree ι} {f : ∀ i, T.InfoSet i → H i}
    {eqv : ∀ i (h : T.InfoSet i), Act i (f i h) ≃ h.Act} {i : ι}
    (β' : ∀ h : T.InfoSet i, h.Act → ℝ) {h₁ h₂ : T.InfoSet i} (heq : h₁ = h₂)
    (hp : f i h₁ = f i h₂) (a : Act i (f i h₂)) :
    β' h₁ (eqv i h₁ (hp.symm ▸ a)) = β' h₂ (eqv i h₂ a) := by
  subst heq
  rfl

private theorem isBehaviorNash_toExtensiveTreeOn_iff {H : ι → Type v} {Act : ∀ i, H i → Type}
    [DecidableEq ι] [∀ i h, Fintype (Act i h)] (T : PerfectInfoTree ι)
    (f : ∀ i, T.InfoSet i → H i) (hf : ∀ i, Function.Injective (f i))
    (eqv : ∀ i (h : T.InfoSet i), Act i (f i h) ≃ h.Act)
    {β : ∀ i, ∀ h : H i, Act i h → ℝ} (hbeh : ∀ i, IsBehaviorStrategy (β i)) :
    (T.toExtensiveTreeOn f eqv).IsBehaviorNash β ↔
      T.toExtensiveTree.IsBehaviorNash (fun i h a => β i (f i h) ((eqv i h).symm a)) := by
  classical
  have hbeh_pull : ∀ i, IsBehaviorStrategy (fun h a => β i (f i h) ((eqv i h).symm a)) :=
    fun i h => isMixedStrategy_iff.2
      ⟨fun a => (hbeh i (f i h)).nonneg _,
       (Fintype.sum_equiv (eqv i h).symm _ _ fun _ => rfl).trans (hbeh i (f i h)).sum_eq_one⟩
  constructor
  · intro hnash
    refine ⟨hbeh_pull, fun i β' hβ' => ?_⟩
    let γ : ∀ h : H i, Act i h → ℝ := fun h a =>
      if hex : ∃ h₀ : T.InfoSet i, f i h₀ = h then
        β' hex.choose ((eqv i hex.choose) (hex.choose_spec.symm ▸ a))
      else β i h a
    have hγ_apply : ∀ (h₀ : T.InfoSet i) (a : Act i (f i h₀)),
        γ (f i h₀) a = β' h₀ (eqv i h₀ a) := fun h₀ a => by
      have hex : ∃ h' : T.InfoSet i, f i h' = f i h₀ := ⟨h₀, rfl⟩
      dsimp only [γ]
      rw [dite_eq_left_of_eq_true (eq_true hex)]
      exact eq_rec_infoSet_eqv β' (hf i hex.choose_spec) hex.choose_spec a
    have hγ : IsBehaviorStrategy γ := fun h => by
      by_cases hex : ∃ h₀ : T.InfoSet i, f i h₀ = h
      · obtain ⟨h₀, rfl⟩ := hex
        refine isMixedStrategy_iff.2 ⟨fun a => ?_, ?_⟩
        · rw [hγ_apply]; exact (hβ' h₀).nonneg _
        · simp_rw [hγ_apply]
          exact (Fintype.sum_equiv (eqv i h₀) _ _ fun _ => rfl).trans (hβ' h₀).sum_eq_one
      · have hfun : γ h = β i h := funext fun a => by
          dsimp only [γ]
          exact dite_eq_right_of_eq_false (eq_false hex)
        rw [hfun]
        exact hbeh i h
    have hdev := hnash.2 i γ hγ
    rw [congrFun (evalBehavior_toExtensiveTreeOn T f eqv β) i,
      congrFun (evalBehavior_toExtensiveTreeOn T f eqv (Function.update β i γ)) i] at hdev
    convert hdev using 2
    ext k h a
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, hγ_apply, Equiv.apply_symm_apply]
    · simp [Function.update_of_ne hki]
  · intro hnash
    refine ⟨hbeh, fun i γ hγ => ?_⟩
    let β' : ∀ h : T.InfoSet i, h.Act → ℝ := fun h a => γ (f i h) ((eqv i h).symm a)
    have hβ' : IsBehaviorStrategy β' := fun h => isMixedStrategy_iff.2
      ⟨fun a => (hγ (f i h)).nonneg _,
       (Fintype.sum_equiv (eqv i h).symm _ _ fun _ => rfl).trans (hγ (f i h)).sum_eq_one⟩
    have hdev := hnash.2 i β' hβ'
    rw [congrFun (evalBehavior_toExtensiveTreeOn T f eqv β) i,
      congrFun (evalBehavior_toExtensiveTreeOn T f eqv (Function.update β i γ)) i]
    convert hdev using 2
    ext k h a
    by_cases hki : k = i
    · subst hki; simp [β']
    · simp [Function.update_of_ne hki]

private theorem isSubgameRoot_toExtensiveTreeOn {H : ι → Type v} {Act : ∀ i, H i → Type}
    {T : PerfectInfoTree ι} {f : ∀ i, T.InfoSet i → H i} (hf : ∀ i, Function.Injective (f i))
    {eqv : ∀ i (h : T.InfoSet i), Act i (f i h) ≃ h.Act}
    (v : Node (T.toExtensiveTreeOn f eqv)) : v.IsSubgameRoot :=
  fun i h ⟨z, hz⟩ _ hw =>
    ⟨z, PerfectInfoTree.eq_of_isDecisionOf_toExtensiveTreeOn hf
      ((Node.isDecisionOf_append i h v z).2 hz) hw⟩

private theorem isBehaviorSPE_toExtensiveTreeOn_iff {H : Bool → Type v} {Act : ∀ i, H i → Type}
    [∀ i h, Fintype (Act i h)] :
    ∀ (T : PerfectInfoTree Bool) (f : ∀ i, T.InfoSet i → H i)
      (_hf : ∀ i, Function.Injective (f i))
      (eqv : ∀ i (h : T.InfoSet i), Act i (f i h) ≃ h.Act)
      {β : ∀ i, ∀ h : H i, Act i h → ℝ},
      (∀ i, IsBehaviorStrategy (β i)) →
      ((T.toExtensiveTreeOn f eqv).IsBehaviorSPE β ↔
        T.IsBehaviorSPE (fun i h a => β i (f i h) ((eqv i h).symm a)))
  | .leaf w, _, _, _, β, hbeh => by
      simp only [PerfectInfoTree.toExtensiveTreeOn_leaf, PerfectInfoTree.IsBehaviorSPE, iff_true]
      intro v _
      cases v
      exact ExtensiveTree.isBehaviorNash_leaf w hbeh
  | @PerfectInfoTree.decision _ p A instF instN next, f, hf, eqv, β, hbeh => by
      let _ := instF
      let _ := instN
      rw [(BranchingStep.decision p (f p .here)).isBehaviorSPE_iff_of_all_subgameRoot _
        (PerfectInfoTree.toExtensiveTreeOn_decision p next f eqv)
        (isSubgameRoot_toExtensiveTreeOn hf)]
      refine and_congr (isBehaviorNash_toExtensiveTreeOn_iff _ f hf eqv hbeh)
        ((eqv p .here).forall_congr fun a₀ => ?_)
      exact isBehaviorSPE_toExtensiveTreeOn_iff (next (eqv p .here a₀))
        (fun i h => f i (.decision (eqv p .here a₀) h))
        (fun i h₁ h₂ heq => by have := hf i heq; cases this; rfl)
        (fun i h => eqv i (.decision (eqv p .here a₀) h)) hbeh
  | @PerfectInfoTree.chance _ C instF prob hprob next, f, hf, eqv, β, hbeh => by
      let _ := instF
      rw [(BranchingStep.chance instF prob hprob).isBehaviorSPE_iff_of_all_subgameRoot _
        (PerfectInfoTree.toExtensiveTreeOn_chance prob hprob next f eqv)
        (isSubgameRoot_toExtensiveTreeOn hf)]
      refine and_congr (isBehaviorNash_toExtensiveTreeOn_iff _ f hf eqv hbeh)
        (forall_congr' fun c => ?_)
      exact isBehaviorSPE_toExtensiveTreeOn_iff (next c)
        (fun i h => f i (.chance c h))
        (fun i h₁ h₂ heq => by have := hf i heq; cases this; rfl)
        (fun i h => eqv i (.chance c h)) hbeh

/-- General `ExtensiveTree.IsBehaviorSPE` coincides with `PerfectInfoTree.IsBehaviorSPE` on every
embedded two-player finite perfect-information game tree. -/
theorem PerfectInfoTree.isBehaviorSPE_iff_toExtensiveTree_isBehaviorSPE
    (T : PerfectInfoTree Bool) (β : ∀ i, ∀ h : T.InfoSet i, h.Act → ℝ) :
    T.IsBehaviorSPE β ↔ T.toExtensiveTree.IsBehaviorSPE β := by
  constructor
  · intro hspe
    have hbeh : ∀ i, IsBehaviorStrategy (β i) := hspe.isBehaviorNash.1
    rw [PerfectInfoTree.toExtensiveTree_def]
    exact (isBehaviorSPE_toExtensiveTreeOn_iff T (fun _ h => h) (fun _ _ _ h => h)
      (fun _ _ => Equiv.refl _) hbeh).2 hspe
  · intro hspe
    have hbeh : ∀ i, IsBehaviorStrategy (β i) := hspe.isBehaviorNash.1
    rw [PerfectInfoTree.toExtensiveTree_def] at hspe
    exact (isBehaviorSPE_toExtensiveTreeOn_iff T (fun _ h => h) (fun _ _ _ h => h)
      (fun _ _ => Equiv.refl _) hbeh).1 hspe

end PerfectInfoCompatibility

end Cslib.GameTheory.Extensive
