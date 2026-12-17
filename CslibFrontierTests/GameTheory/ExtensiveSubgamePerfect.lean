/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.GameTheory.Extensive.SubgamePerfect
public import CslibFrontier.GameTheory.Extensive.DelayedInfoTree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Checked tests for `SubgamePerfect` and `DelayedInfoTree`

Non-vacuous checked witnesses exercising [vonStengel2007], Chapter 3 (§3.8, Algorithm 3.9,
Figure 3.3, and Exercise 3.12):

* **Figure 3.3** ([vonStengel2007], pp. 67–69): two-player imperfect-information extensive game
  with a proper subgame after `L` (`fig33_subgame_isSubgameRoot`) whose second-level nodes fail
  `Node.IsSubgameRoot` (`fig33_not_isSubgameRoot_secondInfoSet`).
  * The mixed behavioral profile `fig33SPE` (playing `L` at the root, `S` with probability `1/3`
    and `T` with probability `2/3` at the second information set, and `l` with probability `1/3`,
    `r` with probability `2/3` for player `true`) is a behavioral subgame-perfect equilibrium
    (`fig33SPE_isBehaviorSPE`) with payoff `(4, 8 / 3)`.
  * The pure profile `fig33NonSPE = ((R, S), l)` is a behavioral Nash equilibrium with payoff
    `(3, 3)` (`fig33NonSPE_isBehaviorNash_not_isBehaviorSPE`) that fails `IsBehaviorSPE` because
    player `true` strictly prefers `r` (`6 > 2`) inside the subgame after `L`.
* **Exercise 3.12** ([vonStengel2007], p. 78): concrete evaluation of `delayedInfoTree L` at
  `L = 0, 4, 6, 8`, confirming `2^L` leaves, linear sequence-form size `2^L + 2`, and
  doubly-exponential reduced-strategy counts (`16` and `128` at `L = 6`; `256` and `32768` at
  `L = 8`, already far exceeding the `258` sequences), together with external-module checks for
  leaf-payoff sensitivity (`L = 0` and `L = 1`), `ExtensiveTree.reducedStrategyEquivRange`, and
  `DelayedInfoSet.equivSigma` without `import all`.
* **Three-player perfect-information subgame check**: verifies `exists_isBehaviorSPE` and
  `PerfectInfoTree.toExtensiveTree_isSubgameRoot` on a 3-player (`Fin 3`) tree.
-/

public section

namespace CslibFrontierTests.GameTheory.ExtensiveSubgamePerfect

open Cslib.GameTheory Cslib.GameTheory.Extensive Finset

/-! ### 1. Figure 3.3 (von Stengel 2007, pp. 67–69): Subgame perfection vs. non-SPE Nash -/

/-- Information sets for Figure 3.3: player `false` acts at `false` (`{L, R}`) and `true`
(`{S, T}`); player `true` acts at `()` (`{l, r}`). -/
abbrev Fig33H : Bool → Type
  | false => Bool
  | true => Unit

instance (i : Bool) : Fintype (Fig33H i) := by cases i <;> infer_instance
instance (i : Bool) : DecidableEq (Fig33H i) := by cases i <;> infer_instance

/-- Binary actions at every information set of Figure 3.3:
`false` encodes `L` / `S` / `l`, and `true` encodes `R` / `T` / `r`. -/
abbrev Fig33Act : ∀ i : Bool, Fig33H i → Type := fun _ _ => Bool

instance (i : Bool) (h : Fig33H i) : Fintype (Fig33Act i h) := by
  dsimp [Fig33Act]; infer_instance
instance (i : Bool) (h : Fig33H i) : DecidableEq (Fig33Act i h) := by
  dsimp [Fig33Act]; infer_instance
instance (i : Bool) (h : Fig33H i) : Nonempty (Fig33Act i h) := by
  dsimp [Fig33Act]; exact ⟨false⟩

/-- Proper subgame of Figure 3.3 starting at player `true`'s decision node after `L`. -/
abbrev fig33Sub : ExtensiveTree Bool Fig33H Fig33Act :=
  .decision true () fun
    | false =>
      .decision false true fun
        | false => .leaf (fun | false => 2 | true => 2)
        | true => .leaf (fun | false => 0 | true => 3)
    | true =>
      .decision false true fun
        | false => .leaf (fun | false => 5 | true => 6)
        | true => .leaf (fun | false => 6 | true => 1)

/-- Extensive-form game tree of Figure 3.3 ([vonStengel2007], p. 67). -/
abbrev fig33Tree : ExtensiveTree Bool Fig33H Fig33Act :=
  .decision false false fun
    | false => fig33Sub
    | true => .leaf (fun | false => 3 | true => 3)

theorem fig33Tree_perfectRecall : ∀ i, fig33Tree.PerfectRecall i := by
  intro i
  cases i
  · intro h v₁ v₂ hv₁ hv₂
    cases h
    · rcases v₁ with _ | ⟨⟩ | ⟨_ | _, s₁⟩
      · rcases v₂ with _ | ⟨⟩ | ⟨_ | _, s₂⟩
        · rfl
        · rcases s₂ with _ | ⟨⟩ | ⟨_ | _, s₂'⟩
          · simp at hv₂
          · rcases s₂' with _ | ⟨⟩ | ⟨_ | _, s₂''⟩
            · simp at hv₂
            · cases s₂''; simp at hv₂
            · cases s₂''; simp at hv₂
          · rcases s₂' with _ | ⟨⟩ | ⟨_ | _, s₂''⟩
            · simp at hv₂
            · cases s₂''; simp at hv₂
            · cases s₂''; simp at hv₂
        · cases s₂; simp at hv₂
      · rcases s₁ with _ | ⟨⟩ | ⟨_ | _, s₁'⟩
        · simp at hv₁
        · rcases s₁' with _ | ⟨⟩ | ⟨_ | _, s₁''⟩
          · simp at hv₁
          · cases s₁''; simp at hv₁
          · cases s₁''; simp at hv₁
        · rcases s₁' with _ | ⟨⟩ | ⟨_ | _, s₁''⟩
          · simp at hv₁
          · cases s₁''; simp at hv₁
          · cases s₁''; simp at hv₁
      · cases s₁; simp at hv₁
    · have hseq : ∀ v : Node fig33Tree,
          v.IsDecisionOf false true → v.playerSeq false = [⟨false, false⟩] := by
        intro v hv
        rcases v with _ | ⟨⟩ | ⟨_ | _, s₁⟩
        · simp at hv
        · rcases s₁ with _ | ⟨⟩ | ⟨_ | _, s₁'⟩
          · simp at hv
          · rcases s₁' with _ | ⟨⟩ | ⟨_ | _, s₁''⟩
            · rfl
            · cases s₁''; simp at hv
            · cases s₁''; simp at hv
          · rcases s₁' with _ | ⟨⟩ | ⟨_ | _, s₁''⟩
            · rfl
            · cases s₁''; simp at hv
            · cases s₁''; simp at hv
        · cases s₁; simp at hv
      rw [hseq v₁ hv₁, hseq v₂ hv₂]
  · intro h v₁ v₂ hv₁ hv₂
    cases h
    have hseq : ∀ v : Node fig33Tree, v.IsDecisionOf true () → v.playerSeq true = [] := by
      intro v hv
      rcases v with _ | ⟨⟩ | ⟨_ | _, s₁⟩
      · simp at hv
      · rcases s₁ with _ | ⟨⟩ | ⟨_ | _, s₁'⟩
        · rfl
        · rcases s₁' with _ | ⟨⟩ | ⟨_ | _, s₁''⟩
          · simp at hv
          · cases s₁''; simp at hv
          · cases s₁''; simp at hv
        · rcases s₁' with _ | ⟨⟩ | ⟨_ | _, s₁''⟩
          · simp at hv
          · cases s₁''; simp at hv
          · cases s₁''; simp at hv
      · cases s₁; simp at hv
    rw [hseq v₁ hv₁, hseq v₂ hv₂]

/-- The decision node of player `true` after `L` is the root of a proper subgame of Figure 3.3
([vonStengel2007], §3.8, p. 68). -/
theorem fig33_subgame_isSubgameRoot :
    (Node.decision false Node.here : Node fig33Tree).IsSubgameRoot := by
  intro i h hocc w hw
  cases i
  · cases h
    · exfalso
      obtain ⟨u, hu⟩ := hocc
      rcases u with _ | ⟨⟩ | ⟨_ | _, u'⟩
      · simp at hu
      · rcases u' with _ | ⟨⟩ | ⟨_ | _, u''⟩
        · simp at hu
        · cases u''; simp at hu
        · cases u''; simp at hu
      · rcases u' with _ | ⟨⟩ | ⟨_ | _, u''⟩
        · simp at hu
        · cases u''; simp at hu
        · cases u''; simp at hu
    · rcases w with _ | ⟨⟩ | ⟨_ | _, sw⟩
      · simp at hw
      · exact ⟨sw, rfl⟩
      · cases sw; simp at hw
  · cases h
    rcases w with _ | ⟨⟩ | ⟨_ | _, sw⟩
    · simp at hw
    · exact ⟨sw, rfl⟩
    · cases sw; simp at hw

/-- Neither node in player `false`'s second information set `{S, T}` is the root of a subgame
([vonStengel2007], §3.8, p. 68). -/
theorem fig33_not_isSubgameRoot_secondInfoSet :
    ¬ (Node.decision false (Node.decision false Node.here) : Node fig33Tree).IsSubgameRoot ∧
      ¬ (Node.decision false (Node.decision true Node.here) : Node fig33Tree).IsSubgameRoot := by
  constructor
  · intro hroot
    have hocc :
        (Node.decision false (Node.decision false Node.here) : Node fig33Tree).subtree.OccursInfoSet
          false true := ⟨.here, rfl⟩
    have hw : (Node.decision false (Node.decision true Node.here) : Node fig33Tree).IsDecisionOf
        false true := rfl
    obtain ⟨u, hu⟩ := hroot false true hocc _ hw
    cases hu
  · intro hroot
    have hocc :
        (Node.decision false (Node.decision true Node.here) : Node fig33Tree).subtree.OccursInfoSet
          false true := ⟨.here, rfl⟩
    have hw : (Node.decision false (Node.decision false Node.here) : Node fig33Tree).IsDecisionOf
        false true := rfl
    obtain ⟨u, hu⟩ := hroot false true hocc _ hw
    cases hu

/-- Unique subgame-perfect behavioral strategy profile of Figure 3.3 ([vonStengel2007], p. 68):
player `false` plays `L` deterministically at the root and mixes `(1/3, 2/3)` on `(S, T)`;
player `true` mixes `(1/3, 2/3)` on `(l, r)`. -/
@[expose] noncomputable def fig33SPE : ∀ i : Bool, ∀ h : Fig33H i, Fig33Act i h → ℝ
  | false, false => fun | false => 1 | true => 0
  | false, true => fun | false => 1 / 3 | true => 2 / 3
  | true, () => fun | false => 1 / 3 | true => 2 / 3

private theorem fig33SPE_isBehavior : ∀ i, IsBehaviorStrategy (fig33SPE i) := by
  intro i h
  cases i
  · cases h
    · refine isMixedStrategy_iff.2 ⟨fun a => by cases a <;> norm_num [fig33SPE], ?_⟩
      simp [fig33SPE]
    · refine isMixedStrategy_iff.2 ⟨fun a => by cases a <;> norm_num [fig33SPE], ?_⟩
      simp [fig33SPE]; norm_num
  · cases h
    refine isMixedStrategy_iff.2 ⟨fun a => by cases a <;> norm_num [fig33SPE], ?_⟩
    simp [fig33SPE]; norm_num

private theorem fig33Sub_isBehaviorNash_fig33SPE : fig33Sub.IsBehaviorNash fig33SPE := by
  refine ⟨fig33SPE_isBehavior, fun i β' hβ' => ?_⟩
  cases i
  · have hsum : β' true true + β' true false = 1 := by
      simpa using (hβ' true).sum_eq_one
    simp only [ExtensiveTree.evalBehavior_decision, ExtensiveTree.evalBehavior_leaf,
      Fintype.sum_bool, Function.update_self,
      Function.update_of_ne (by decide : (true : Bool) ≠ false), fig33SPE]
    linarith
  · have hsum : β' () true + β' () false = 1 := by
      simpa using (hβ' ()).sum_eq_one
    simp only [ExtensiveTree.evalBehavior_decision, ExtensiveTree.evalBehavior_leaf,
      Fintype.sum_bool, Function.update_self,
      Function.update_of_ne (by decide : (false : Bool) ≠ true), fig33SPE]
    linarith

private theorem fig33Tree_isBehaviorNash_fig33SPE : fig33Tree.IsBehaviorNash fig33SPE := by
  refine ⟨fig33SPE_isBehavior, fun i β' hβ' => ?_⟩
  cases i
  · have hsum0 : β' false true + β' false false = 1 := by
      simpa using (hβ' false).sum_eq_one
    have hnn0 : 0 ≤ β' false true := (hβ' false).nonneg true
    have hsum1 : β' true true + β' true false = 1 := by
      simpa using (hβ' true).sum_eq_one
    simp only [ExtensiveTree.evalBehavior_decision, ExtensiveTree.evalBehavior_leaf,
      Fintype.sum_bool, Function.update_self,
      Function.update_of_ne (by decide : (true : Bool) ≠ false), fig33SPE]
    nlinarith
  · have hsum : β' () true + β' () false = 1 := by
      simpa using (hβ' ()).sum_eq_one
    simp only [ExtensiveTree.evalBehavior_decision, ExtensiveTree.evalBehavior_leaf,
      Fintype.sum_bool, Function.update_self,
      Function.update_of_ne (by decide : (false : Bool) ≠ true), fig33SPE]
    linarith

/-- `fig33SPE` is a behavioral subgame-perfect equilibrium of Figure 3.3 with expected payoff
`(4, 8 / 3)` ([vonStengel2007], §3.8, p. 68). -/
theorem fig33SPE_isBehaviorSPE :
    fig33Tree.IsBehaviorSPE fig33SPE ∧
      fig33Tree.evalBehavior fig33SPE false = 4 ∧
      fig33Tree.evalBehavior fig33SPE true = 8 / 3 := by
  refine ⟨fun v hv => ?_, ?_, ?_⟩
  · rcases v with _ | ⟨⟩ | ⟨_ | _, s₁⟩
    · exact fig33Tree_isBehaviorNash_fig33SPE
    · rcases s₁ with _ | ⟨⟩ | ⟨_ | _, s₂⟩
      · exact fig33Sub_isBehaviorNash_fig33SPE
      · rcases s₂ with _ | ⟨⟩ | ⟨_ | _, s₃⟩
        · exact False.elim (fig33_not_isSubgameRoot_secondInfoSet.1 hv)
        · cases s₃; exact ExtensiveTree.isBehaviorNash_leaf _ fig33SPE_isBehavior
        · cases s₃; exact ExtensiveTree.isBehaviorNash_leaf _ fig33SPE_isBehavior
      · rcases s₂ with _ | ⟨⟩ | ⟨_ | _, s₃⟩
        · exact False.elim (fig33_not_isSubgameRoot_secondInfoSet.2 hv)
        · cases s₃; exact ExtensiveTree.isBehaviorNash_leaf _ fig33SPE_isBehavior
        · cases s₃; exact ExtensiveTree.isBehaviorNash_leaf _ fig33SPE_isBehavior
    · cases s₁
      exact ExtensiveTree.isBehaviorNash_leaf _ fig33SPE_isBehavior
  · simp [fig33SPE]; norm_num
  · simp [fig33SPE]; norm_num

/-- Non-subgame-perfect pure Nash equilibrium `((R, S), l)` of Figure 3.3
([vonStengel2007], §3.9, p. 69). -/
@[expose] def fig33NonSPE : ∀ i : Bool, ∀ h : Fig33H i, Fig33Act i h → ℝ
  | false, false => fun | false => 0 | true => 1
  | false, true => fun | false => 1 | true => 0
  | true, () => fun | false => 1 | true => 0

private theorem fig33NonSPE_isBehavior : ∀ i, IsBehaviorStrategy (fig33NonSPE i) := by
  intro i h
  cases i
  · cases h
    · refine isMixedStrategy_iff.2 ⟨fun a => by cases a <;> norm_num [fig33NonSPE], ?_⟩
      simp [fig33NonSPE]
    · refine isMixedStrategy_iff.2 ⟨fun a => by cases a <;> norm_num [fig33NonSPE], ?_⟩
      simp [fig33NonSPE]
  · cases h
    refine isMixedStrategy_iff.2 ⟨fun a => by cases a <;> norm_num [fig33NonSPE], ?_⟩
    simp [fig33NonSPE]

/-- `((R, S), l)` is a behavioral Nash equilibrium of Figure 3.3 with payoff `(3, 3)`, yet fails
`IsBehaviorSPE` because player `true` has a strict improvement (`r`, payoff `6 > 2`) in the
subgame after `L` ([vonStengel2007], §3.9, p. 69). -/
theorem fig33NonSPE_isBehaviorNash_not_isBehaviorSPE :
    fig33Tree.IsBehaviorNash fig33NonSPE ∧
      ¬ fig33Tree.IsBehaviorSPE fig33NonSPE ∧
      fig33Tree.evalBehavior fig33NonSPE false = 3 ∧
      fig33Tree.evalBehavior fig33NonSPE true = 3 := by
  refine ⟨⟨fig33NonSPE_isBehavior, fun i β' hβ' => ?_⟩, ?_, ?_, ?_⟩
  · cases i
    · have hsum0 : β' false true + β' false false = 1 := by
        simpa using (hβ' false).sum_eq_one
      have hnn0 : 0 ≤ β' false false := (hβ' false).nonneg false
      have hsum1 : β' true true + β' true false = 1 := by
        simpa using (hβ' true).sum_eq_one
      have hnn1 : 0 ≤ β' true false := (hβ' true).nonneg false
      have hnn1' : 0 ≤ β' true true := (hβ' true).nonneg true
      simp only [ExtensiveTree.evalBehavior_decision, ExtensiveTree.evalBehavior_leaf,
        Fintype.sum_bool, Function.update_self,
        Function.update_of_ne (by decide : (true : Bool) ≠ false), fig33NonSPE]
      nlinarith
    · simp [fig33NonSPE]
  · intro hspe
    have hsub := hspe (.decision false .here) fig33_subgame_isSubgameRoot
    let dev : ∀ h : Fig33H true, Fig33Act true h → ℝ := fun _ a => if a then 1 else 0
    have hdev : IsBehaviorStrategy dev := fun h => by
      cases h
      refine isMixedStrategy_iff.2 ⟨fun a => by cases a <;> norm_num [dev], ?_⟩
      simp [dev]
    have hle := hsub.2 true dev hdev
    simp only [Node.subtree_decision, Node.subtree_here, ExtensiveTree.evalBehavior_decision,
      ExtensiveTree.evalBehavior_leaf, Fintype.sum_bool, Function.update_self,
      Function.update_of_ne (by decide : (false : Bool) ≠ true), fig33NonSPE, dev] at hle
    norm_num at hle
  · simp [fig33NonSPE]
  · simp [fig33NonSPE]

/-- The subgame-perfect existence step (`exists_isBehaviorSPE`) applies to Figure 3.3. -/
theorem fig33Tree_exists_isBehaviorSPE :
    ∃ β : ∀ i, ∀ h : Fig33H i, Fig33Act i h → ℝ, fig33Tree.IsBehaviorSPE β :=
  fig33Tree.exists_isBehaviorSPE fig33Tree_perfectRecall

/-! ### 2. Exercise 3.12 (`delayedInfoTree`): Concrete counts vs. linear sequence form -/

/-- Zero payoff function used to instantiate `delayedInfoTree` structural cardinality checks. -/
def zeroPayoff (L : ℕ) : (Fin L → Bool) → Bool → ℝ := fun _ _ => 0

/-- Concrete Exercise 3.12 witnesses at `L = 0, 4, 6, 8`: at `L = 6` (`64` leaves) the total
sequence-form size is `66` while player `true` already has `128` reduced strategies; at `L = 8`
(`256` leaves) the sequence form has `258` sequences while player `true` has `32768 = 2^15`
reduced strategies ([vonStengel2007], Exercise 3.12, p. 78). -/
theorem delayedInfoTree_concrete_counts :
    Fintype.card (Terminal (delayedInfoTree 0 (zeroPayoff 0))) = 1 ∧
    Fintype.card ((delayedInfoTree 0 (zeroPayoff 0)).ReducedStrategy false) = 1 ∧
    Fintype.card ((delayedInfoTree 0 (zeroPayoff 0)).ReducedStrategy true) = 1 ∧
    Fintype.card (Terminal (delayedInfoTree 4 (zeroPayoff 4))) = 16 ∧
    Fintype.card (SeqVar (delayedInfoTree 4 (zeroPayoff 4)) false) +
      Fintype.card (SeqVar (delayedInfoTree 4 (zeroPayoff 4)) true) = 18 ∧
    Fintype.card ((delayedInfoTree 4 (zeroPayoff 4)).ReducedStrategy false) = 4 ∧
    Fintype.card ((delayedInfoTree 4 (zeroPayoff 4)).ReducedStrategy true) = 8 ∧
    Fintype.card (Terminal (delayedInfoTree 6 (zeroPayoff 6))) = 64 ∧
    Fintype.card (SeqVar (delayedInfoTree 6 (zeroPayoff 6)) false) +
      Fintype.card (SeqVar (delayedInfoTree 6 (zeroPayoff 6)) true) = 66 ∧
    Fintype.card ((delayedInfoTree 6 (zeroPayoff 6)).ReducedStrategy false) = 16 ∧
    Fintype.card ((delayedInfoTree 6 (zeroPayoff 6)).ReducedStrategy true) = 128 ∧
    Fintype.card (Terminal (delayedInfoTree 8 (zeroPayoff 8))) = 256 ∧
    Fintype.card (SeqVar (delayedInfoTree 8 (zeroPayoff 8)) false) +
      Fintype.card (SeqVar (delayedInfoTree 8 (zeroPayoff 8)) true) = 258 ∧
    Fintype.card ((delayedInfoTree 8 (zeroPayoff 8)).ReducedStrategy false) = 256 ∧
    Fintype.card ((delayedInfoTree 8 (zeroPayoff 8)).ReducedStrategy true) = 32768 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [delayedInfoTree_card_terminal, delayedInfoTree_card_seqVar_add,
      delayedInfoTree_card_reducedStrategy_false, delayedInfoTree_card_reducedStrategy_true]

/-- `delayedInfoTree 0` faithfully propagates `payoff` at its single leaf and separates distinct
payoff functions. -/
theorem delayedInfoTree_zero_payoff_distinction :
    let p₀ : (Fin 0 → Bool) → Bool → ℝ := fun _ _ => 0
    let p₁ : (Fin 0 → Bool) → Bool → ℝ := fun _ i => if i then 7 else 3
    let z₁ := (delayedInfoTreeTerminalEquiv 0 p₁).symm Fin.elim0
    z₁.payoff false = 3 ∧ z₁.payoff true = 7 ∧
      delayedInfoTree 0 p₀ ≠ delayedInfoTree 0 p₁ := by
  intro p₀ p₁ z₁
  refine ⟨?_, ?_, ?_⟩
  · simp [z₁, p₁]
  · simp [z₁, p₁]
  · intro heq
    rw [delayedInfoTree_zero, delayedInfoTree_zero] at heq
    have h3 := congrFun (ExtensiveTree.leaf.inj heq) false
    simp only [p₀, p₁, Bool.false_eq_true, ↓reduceIte] at h3
    norm_num at h3

/-- Concrete `L = 1` leaf-payoff sensitivity check: distinct move histories produce distinct
terminal payoffs and distinct pure-strategy evaluations. -/
theorem delayedInfoTree_one_payoff_distinction :
    let payoff₁ : (Fin 1 → Bool) → Bool → ℝ :=
      fun hist i => if hist 0 then (if i then 5 else 2) else (if i then 1 else 4)
    let sFalse : ∀ i, PureStrategy (DelayedInfoSet 1) (DelayedAct 1) i := fun _ _ => false
    let sTrue : ∀ i, PureStrategy (DelayedInfoSet 1) (DelayedAct 1) i := fun _ _ => true
    ((delayedInfoTreeTerminalEquiv 1 payoff₁).symm (fun _ => false)).payoff false = 4 ∧
      ((delayedInfoTreeTerminalEquiv 1 payoff₁).symm (fun _ => true)).payoff false = 2 ∧
      (delayedInfoTree 1 payoff₁).evalPure sFalse false = 4 ∧
      (delayedInfoTree 1 payoff₁).evalPure sTrue false = 2 := by
  intro payoff₁ sFalse sTrue
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [payoff₁]
  · simp [payoff₁]
  · rw [delayedInfoTree_succ 0 payoff₁, ExtensiveTree.evalPure_decision]
    dsimp only [sFalse]
    rw [delayedInfoSubtree_of_eq 1 payoff₁ (fun _ => false), ExtensiveTree.evalPure_leaf]
    simp [payoff₁]
  · rw [delayedInfoTree_succ 0 payoff₁, ExtensiveTree.evalPure_decision]
    dsimp only [sTrue]
    rw [delayedInfoSubtree_of_eq 1 payoff₁ (fun _ => true), ExtensiveTree.evalPure_leaf]
    simp [payoff₁]

/-- External evaluation of `ExtensiveTree.reducedStrategyEquivRange` and `delayedInfoTree_infoSeq`
without `import all`. -/
theorem delayedInfoTree_reducedStrategyEquivRange_eval :
    let payoff₁ : (Fin 1 → Bool) → Bool → ℝ :=
      fun hist i => if hist 0 then (if i then 5 else 2) else (if i then 1 else 4)
    let T := delayedInfoTree 1 payoff₁
    let h₀ : DelayedInfoSet 1 false := ⟨0, Nat.zero_lt_succ 0, rfl, Fin.elim0⟩
    let sFalse : PureStrategy (DelayedInfoSet 1) (DelayedAct 1) false := fun _ => false
    let sTrue : PureStrategy (DelayedInfoSet 1) (DelayedAct 1) false := fun _ => true
    let σ₀ : SeqVar T false :=
      SeqVar.infoSeqExt (delayedInfoTree_perfectRecall 1 payoff₁ false)
        (delayedInfoTree_occursInfoSet 1 payoff₁ false h₀) false
    let rFalse := (T.reducedStrategyEquivRange false) (Quotient.mk (T.reducedSetoid false) sFalse)
    let rTrue := (T.reducedStrategyEquivRange false) (Quotient.mk (T.reducedSetoid false) sTrue)
    T.infoSeq false h₀ = [] ∧ rFalse.val σ₀ = 1 ∧ rTrue.val σ₀ = 0 ∧
      (T.reducedStrategyEquivRange false).symm
        ⟨T.pureToRealizationPlan false sFalse, ⟨sFalse, rfl⟩⟩ ≠
        (T.reducedStrategyEquivRange false).symm
          ⟨T.pureToRealizationPlan false sTrue, ⟨sTrue, rfl⟩⟩ := by
  intro payoff₁ T h₀ sFalse sTrue σ₀ rFalse rTrue
  have hinfo : T.infoSeq false h₀ = [] := by
    rw [delayedInfoTree_infoSeq, delayedInfoExpectedSeq_ge h₀ le_rfl]
  have h1 : rFalse.val σ₀ = 1 := by
    dsimp only [rFalse]
    rw [ExtensiveTree.reducedStrategyEquivRange_mk_val, ExtensiveTree.pureToRealizationPlan_def,
      SeqVar.infoSeqExt_val, hinfo]
    simp [MatchesSeq, sFalse]
  have h0 : rTrue.val σ₀ = 0 := by
    dsimp only [rTrue]
    rw [ExtensiveTree.reducedStrategyEquivRange_mk_val, ExtensiveTree.pureToRealizationPlan_def,
      SeqVar.infoSeqExt_val, hinfo]
    simp [MatchesSeq, sTrue]
  refine ⟨hinfo, h1, h0, ?_⟩
  simp only [ExtensiveTree.reducedStrategyEquivRange_symm_pure]
  intro hq
  have hval := congrArg (fun q => (T.reducedStrategyEquivRange false q).val σ₀) hq
  change rFalse.val σ₀ = rTrue.val σ₀ at hval
  rw [h1, h0] at hval
  norm_num at hval

/-- External coordinate checks for `DelayedInfoSet.equivSigma` without `import all`. -/
theorem delayedInfoSet_equivSigma_coords :
    let vis : Fin (2 - 1) → Bool := fun _ => true
    let h : DelayedInfoSet 3 false := ⟨2, by omega, by decide, vis⟩
    let d₀ : {d : Fin 3 // decide (d.val % 2 = 1) = false} := ⟨⟨2, by omega⟩, by decide⟩
    let p : Σ d : {d : Fin 3 // decide (d.val % 2 = 1) = false}, (Fin (d.val.val - 1) → Bool) :=
      ⟨d₀, fun _ => true⟩
    (DelayedInfoSet.equivSigma 3 false h).fst.val.val = 2 ∧
      (DelayedInfoSet.equivSigma 3 false h).snd ⟨0, by simp [h]⟩ = true ∧
      ((DelayedInfoSet.equivSigma 3 false).symm p).depth = 2 ∧
      ((DelayedInfoSet.equivSigma 3 false).symm p).visible ⟨0, by simp [p, d₀]⟩ = true := by
  intro vis h d₀ p
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [h]
  · simp [h, vis]
  · simp [p, d₀]
  · simp [p, d₀]

/-- Even under constant `zeroPayoff`, `delayedInfoTreeTerminalEquiv` preserves the exact move
history along `Terminal.seq` (ruling out branch-swapping equivalences). -/
theorem delayedInfoTree_terminalEquiv_seq_zeroPayoff :
    let hist₁ : Fin 2 → Bool := fun _ => false
    let hist₂ : Fin 2 → Bool := fun k => if k.val = 0 then true else false
    let z₁ := (delayedInfoTreeTerminalEquiv 2 (zeroPayoff 2)).symm hist₁
    let z₂ := (delayedInfoTreeTerminalEquiv 2 (zeroPayoff 2)).symm hist₂
    let h₀ : DelayedInfoSet 2 false := ⟨0, by omega, rfl, Fin.elim0⟩
    let h₁ : DelayedInfoSet 2 true := ⟨1, by omega, rfl, Fin.elim0⟩
    (⟨h₀, false⟩ : Choice (DelayedInfoSet 2) (DelayedAct 2) false) ∈ z₁.seq false ∧
      (⟨h₀, false⟩ : Choice (DelayedInfoSet 2) (DelayedAct 2) false) ∉ z₂.seq false ∧
      (⟨h₁, false⟩ : Choice (DelayedInfoSet 2) (DelayedAct 2) true) ∈ z₂.seq true ∧
      z₁.seq false ≠ z₂.seq false := by
  intro hist₁ hist₂ z₁ z₂ h₀ h₁
  have hz₁ :
      (⟨h₀, false⟩ : Choice (DelayedInfoSet 2) (DelayedAct 2) false) ∈ z₁.seq false :=
    (mem_delayedInfoTree_symm_seq_iff 2 (zeroPayoff 2) hist₁ false h₀ false).2
      ⟨fun k => Fin.elim0 k, rfl⟩
  have hz₂ :
      (⟨h₀, false⟩ : Choice (DelayedInfoSet 2) (DelayedAct 2) false) ∉ z₂.seq false := by
    intro hmem
    have hfalse := ((mem_delayedInfoTree_symm_seq_iff 2 (zeroPayoff 2) hist₂ false h₀ false).1
      hmem).2
    simp [hist₂, h₀] at hfalse
  refine ⟨hz₁, hz₂, ?_, ?_⟩
  · exact (mem_delayedInfoTree_symm_seq_iff 2 (zeroPayoff 2) hist₂ true h₁ false).2
      ⟨fun k => Fin.elim0 k, by simp [hist₂, h₁]⟩
  · intro heq
    exact hz₂ (heq ▸ hz₁)

/-- Non-trivial `infoSeq` evaluation at `depth = 2` in `delayedInfoTree 3`, recovering player
`false`'s visible depth-`0` move. -/
theorem delayedInfoTree_infoSeq_depth_two :
    let vis : Fin (2 - 1) → Bool := fun _ => true
    let h₀ : DelayedInfoSet 3 false := ⟨0, by omega, by decide, Fin.elim0⟩
    let h₂ : DelayedInfoSet 3 false := ⟨2, by omega, by decide, vis⟩
    (delayedInfoTree 3 (zeroPayoff 3)).infoSeq false h₂ = [⟨h₀, true⟩] := by
  intro vis h₀ h₂
  rw [delayedInfoTree_infoSeq,
    delayedInfoExpectedSeq_of_lt_turn h₂ (by decide : 0 < 2) (by decide),
    delayedInfoExpectedSeq_of_lt_ne h₂ (by decide : 1 < 2) (by decide),
    delayedInfoExpectedSeq_ge h₂ le_rfl]
  have hh0 : (⟨0, by have := h₂.depth_lt; omega, by decide,
      fun k => h₂.visible ⟨k.val, by have := k.isLt; omega⟩⟩ :
        DelayedInfoSet 3 false) = h₀ := by
    dsimp only [h₀]
    congr 1
    funext k
    exact Fin.elim0 k
  have ha0 : h₂.visible ⟨0, by dsimp only [h₂]; omega⟩ = true := rfl
  rw [ha0]
  exact congrArg (fun q => ([⟨q, true⟩] : Seq (DelayedInfoSet 3) (DelayedAct 3) false)) hh0

/-! ### 3. Three-player (`Fin 3`) subgame-perfect equilibrium non-vacuity check -/

/-- Simple three-player sequential perfect-information tree exercising general-`ι`
`exists_isBehaviorSPE` and `PerfectInfoTree.toExtensiveTree_isSubgameRoot`. -/
abbrev threePlayerTree : PerfectInfoTree (Fin 3) :=
  .decision 0 fun
    | false => .leaf (fun _ => 1)
    | true =>
      .decision 1 fun
        | false => .leaf (fun i => if i = 1 then 2 else 0)
        | true =>
          .decision 2 fun
            | false => .leaf (fun _ => 3)
            | true => .leaf (fun _ => 0)

theorem threePlayerTree_spe_and_subgameRoots :
    (∀ v : Node threePlayerTree.toExtensiveTree, v.IsSubgameRoot) ∧
      ∃ β : ∀ i : Fin 3, ∀ h : threePlayerTree.InfoSet i, h.Act → ℝ,
        threePlayerTree.toExtensiveTree.IsBehaviorSPE β :=
  ⟨threePlayerTree.toExtensiveTree_isSubgameRoot,
    threePlayerTree.toExtensiveTree.exists_isBehaviorSPE
      threePlayerTree.toExtensiveTree_perfectRecall⟩

end CslibFrontierTests.GameTheory.ExtensiveSubgamePerfect
