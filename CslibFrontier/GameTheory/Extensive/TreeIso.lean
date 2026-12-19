/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Extensive.Basic
import CslibFrontier.GameTheory.Extensive.BehaviorValue

/-!
# Isomorphisms of game trees

A tree isomorphism `ExtensiveTree.TreeIso T₁ T₂` matches the two trees node by node: leaves with
equal payoffs, chance nodes with the same distribution, and decision nodes of the same player whose
choices are matched by an equivalence. It does not preserve information sets: the information set
of each decision node is relabelled on its own, so the isomorphism says nothing about which nodes
share an information set, and two isomorphic trees can have different equilibria. Equilibria move
along it when every information set of both trees is at a single decision node
(`ExtensiveTree.HasSingletonInfoSets`; `ExtensiveTree.TreeIso.isBehaviorNash_transport` in
`CslibFrontier.GameTheory.Extensive.NashTransport`). It is data, not a proposition: the matching of
choices is what carries paths and strategies across.

A tree isomorphism matches the terminal paths (`ExtensiveTree.TreeIso.terminalEquiv`), keeping
their payoffs. When every information set of the second tree is at a single
decision node, a profile of behavior strategies on the first tree is carried to the second
(`ExtensiveTree.TreeIso.transport`), player by player, with the same probability on matched paths
(`ExtensiveTree.TreeIso.terminalProbBehavior_transport`), and carrying it back recovers it at the
information sets of the first tree (`ExtensiveTree.TreeIso.transport_symm_transport`).

## Main definitions

* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso`: an isomorphism of game trees, with
  inverse `TreeIso.symm`.
* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.terminalEquiv`: the matching of terminal paths.
* `Cslib.GameTheory.Extensive.ExtensiveTree.HasSingletonInfoSets`: every information set is at
  most one decision node.
* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.transport`: a profile of behavior strategies
  carried along a tree isomorphism.

## Main results

* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.payoff_terminalEquiv` shows that matched paths
  have the same payoff.
* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.terminalEquiv_symm`: the inverse isomorphism
  matches the paths back.
* `Cslib.GameTheory.Extensive.ExtensiveTree.HasSingletonInfoSets.perfectRecall`: singleton
  information sets give perfect recall.
* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.terminalProbBehavior_transport`: the carried
  profile gives matched paths the same probability.
* `Cslib.GameTheory.Extensive.ExtensiveTree.TreeIso.transport_symm_transport`: carrying a profile
  there and back recovers it at the information sets of the first tree.
-/

@[expose] public section

namespace Cslib.GameTheory.Extensive

universe u v

variable {ι : Type u} {H : ι → Type v} {Act : ∀ i, H i → Type}

namespace ExtensiveTree

/-- An **isomorphism of game trees**; it does not preserve information sets, and equilibria are
carried along it by `isBehaviorNash_transport`, which assumes that every information set of both
trees is at a single decision node
(`ExtensiveTree.HasSingletonInfoSets`). It matches leaves with equal payoffs, chance nodes with the
same distribution and matched children, and decision nodes of the same player, whose information
sets may differ, with the choices matched by an equivalence and the children of matched choices
matched.

The chance constructor matches the outcomes by the identity on one type of outcomes, while the
decision constructor matches choices by an equivalence; the first is enough for the trees of debate
protocols, where matched chance nodes have the same distribution. -/
inductive TreeIso : ExtensiveTree ι H Act → ExtensiveTree ι H Act → Type (max u v 1)
  | leaf (w : ι → ℝ) : TreeIso (.leaf w) (.leaf w)
  | chance {C : Type} {instF : Fintype C} {prob : C → ℝ} {hprob : IsMixedStrategy prob}
      {next next' : C → ExtensiveTree ι H Act} (f : ∀ c, TreeIso (next c) (next' c)) :
      TreeIso (@ExtensiveTree.chance ι H Act C instF prob hprob next)
        (@ExtensiveTree.chance ι H Act C instF prob hprob next')
  | decision {i : ι} {h h' : H i} {next : Act i h → ExtensiveTree ι H Act}
      {next' : Act i h' → ExtensiveTree ι H Act} (e : Act i h ≃ Act i h')
      (f : ∀ a, TreeIso (next a) (next' (e a))) :
      TreeIso (.decision i h next) (.decision i h' next')

namespace TreeIso

/-- The inverse of a tree isomorphism: the inverse equivalences of choices. -/
def symm : {T₁ T₂ : ExtensiveTree ι H Act} → TreeIso T₁ T₂ → TreeIso T₂ T₁
  | _, _, .leaf w => .leaf w
  | _, _, .chance f => .chance fun c => (f c).symm
  | _, _, @decision _ _ _ _ _ _ _ next' e f => .decision e.symm fun a' =>
      (congrArg next' (e.apply_symm_apply a')) ▸ (f (e.symm a')).symm

/-- The **terminal paths matched by a tree isomorphism**: the same outcomes at chance nodes, and
the matched choices at decision nodes. -/
def terminalEquiv : {T₁ T₂ : ExtensiveTree ι H Act} → TreeIso T₁ T₂ → (Terminal T₁ ≃ Terminal T₂)
  | _, _, .leaf _ => Equiv.refl _
  | _, _, .chance f => chanceTerminalEquiv.symm.trans
      ((Equiv.sigmaCongrRight fun c => (f c).terminalEquiv).trans chanceTerminalEquiv)
  | _, _, .decision e f => decisionTerminalEquiv.symm.trans
      ((Equiv.sigmaCongr e fun a => (f a).terminalEquiv).trans decisionTerminalEquiv)

/-- At a chance node, the matched path takes the same outcome and continues with the path matched
in the child. -/
@[simp]
theorem terminalEquiv_chance {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next next' : C → ExtensiveTree ι H Act}
    (f : ∀ c, TreeIso (next c) (next' c)) (c : C) (sub : Terminal (next c)) :
    (TreeIso.chance (instF := instF) (hprob := hprob) f).terminalEquiv (.chance c sub) =
      .chance c ((f c).terminalEquiv sub) :=
  rfl

/-- At a decision node, the matched path takes the matched choice and continues with the path
matched in the child. -/
@[simp]
theorem terminalEquiv_decision {i : ι} {h h' : H i} {next : Act i h → ExtensiveTree ι H Act}
    {next' : Act i h' → ExtensiveTree ι H Act} (e : Act i h ≃ Act i h')
    (f : ∀ a, TreeIso (next a) (next' (e a))) (a : Act i h) (sub : Terminal (next a)) :
    (TreeIso.decision e f).terminalEquiv (.decision a sub) =
      .decision (e a) ((f a).terminalEquiv sub) :=
  rfl

/-- Matched terminal paths have the same payoff. -/
theorem payoff_terminalEquiv :
    ∀ {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂) (z : Terminal T₁),
      (φ.terminalEquiv z).payoff = z.payoff
  | _, _, .leaf _, .leaf => rfl
  | _, _, .chance f, .chance c sub => by
    rw [terminalEquiv_chance, Terminal.payoff_chance, Terminal.payoff_chance,
      (f c).payoff_terminalEquiv sub]
  | _, _, .decision e f, .decision a sub => by
    rw [terminalEquiv_decision, Terminal.payoff_decision, Terminal.payoff_decision,
      (f a).payoff_terminalEquiv sub]

/-- A tree isomorphism rewritten along an equality of its first tree matches a path as the original
matches the path rewritten back. -/
private theorem terminalEquiv_cast {T₁ T₁' T₂ : ExtensiveTree ι H Act} (hT : T₁ = T₁')
    (φ : TreeIso T₁ T₂) (z : Terminal T₁') :
    (hT ▸ φ : TreeIso T₁' T₂).terminalEquiv z = φ.terminalEquiv (hT ▸ z) := by
  subst hT
  rfl

/-- A decision path whose choice is rewritten along an equality of choices. -/
private theorem decision_cast {i : ι} {h : H i} {next : Act i h → ExtensiveTree ι H Act}
    {a b : Act i h} (hab : a = b) (sub : Terminal (next b)) :
    Terminal.decision (next := next) a ((congrArg next hab) ▸ sub) = .decision b sub := by
  subst hab
  rfl

/-- The inverse isomorphism undoes the matching of paths. -/
private theorem terminalEquiv_terminalEquiv_symm :
    ∀ {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂) (z : Terminal T₂),
      φ.terminalEquiv (φ.symm.terminalEquiv z) = z
  | _, _, .leaf _, .leaf => rfl
  | _, _, .chance f, .chance c sub =>
    congrArg (Terminal.chance c) (terminalEquiv_terminalEquiv_symm (f c) sub)
  | _, _, @decision _ _ _ _ _ _ next next' e f, .decision a' sub => by
    change Terminal.decision (e (e.symm a')) ((f (e.symm a')).terminalEquiv
      ((congrArg next' (e.apply_symm_apply a') ▸ (f (e.symm a')).symm :
        TreeIso (next' a') (next (e.symm a'))).terminalEquiv sub)) = _
    rw [terminalEquiv_cast, terminalEquiv_terminalEquiv_symm]
    exact decision_cast (e.apply_symm_apply a') sub

/-- **The inverse isomorphism matches the paths back**: its matching of terminal paths is the
inverse of the original's. -/
theorem terminalEquiv_symm {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂) :
    φ.symm.terminalEquiv = φ.terminalEquiv.symm :=
  Equiv.ext fun z => (Equiv.eq_symm_apply _).2 (terminalEquiv_terminalEquiv_symm φ z)

end TreeIso

/-! ### Singleton information sets -/

/-- **Every information set of `T` is at most one decision node**: two decision nodes in the same
information set of the same player are equal. Perfect-information trees embedded in
`ExtensiveTree` have this property (`PerfectInfoTree.toExtensiveTree_isSingletonInfoSet`). -/
def HasSingletonInfoSets (T : ExtensiveTree ι H Act) : Prop :=
  ∀ i (h : H i) (v w : Node T), v.IsDecisionOf i h → w.IsDecisionOf i h → v = w

/-- A tree with singleton information sets has perfect recall for every player. -/
theorem HasSingletonInfoSets.perfectRecall [DecidableEq ι] {T : ExtensiveTree ι H Act}
    (hT : T.HasSingletonInfoSets) (i : ι) : T.PerfectRecall i := fun _ _ _ hv₁ hv₂ => by
  rw [hT i _ _ _ hv₁ hv₂]

/-- Every child of a chance node with singleton information sets has singleton information sets. -/
theorem HasSingletonInfoSets.of_chance {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    (hT : (@ExtensiveTree.chance ι H Act C instF prob hprob next).HasSingletonInfoSets) (c : C) :
    (next c).HasSingletonInfoSets := fun i h v w hv hw =>
  eq_of_heq (Node.chance.inj (hT i h (.chance c v) (.chance c w) hv hw)).2

/-- In a chance node with singleton information sets, no information set occurs in two
children. -/
theorem HasSingletonInfoSets.eq_of_chance {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act}
    (hT : (@ExtensiveTree.chance ι H Act C instF prob hprob next).HasSingletonInfoSets)
    {i : ι} {h : H i} {c c' : C} (hc : (next c).OccursInfoSet i h)
    (hc' : (next c').OccursInfoSet i h) : c = c' := by
  obtain ⟨v, hv⟩ := hc
  obtain ⟨w, hw⟩ := hc'
  exact (Node.chance.inj (hT i h (.chance c v) (.chance c' w) hv hw)).1

private theorem HasSingletonInfoSets.of_decision {i : ι} {h : H i}
    {next : Act i h → ExtensiveTree ι H Act} (hT : (decision i h next).HasSingletonInfoSets)
    (a : Act i h) : (next a).HasSingletonInfoSets := fun j k v w hv hw =>
  eq_of_heq (Node.decision.inj (hT j k (.decision a v) (.decision a w) hv hw)).2

private theorem HasSingletonInfoSets.eq_of_decision {i : ι} {h : H i}
    {next : Act i h → ExtensiveTree ι H Act} (hT : (decision i h next).HasSingletonInfoSets)
    {j : ι} {k : H j} {a b : Act i h} (ha : (next a).OccursInfoSet j k)
    (hb : (next b).OccursInfoSet j k) : a = b := by
  obtain ⟨v, hv⟩ := ha
  obtain ⟨w, hw⟩ := hb
  exact (Node.decision.inj (hT j k (.decision a v) (.decision b w) hv hw)).1

private theorem HasSingletonInfoSets.ne_of_decision {i : ι} {h : H i}
    {next : Act i h → ExtensiveTree ι H Act} (hT : (decision i h next).HasSingletonInfoSets)
    {j : ι} {k : H j} {a : Act i h} (ha : (next a).OccursInfoSet j k) :
    (⟨i, h⟩ : Σ j, H j) ≠ ⟨j, k⟩ := fun hk => by
  obtain ⟨v, hv⟩ := ha
  cases hT j k .here (.decision a v) hk hv

/-! ### Carrying a profile along a tree isomorphism -/

private theorem occursInfoSet_chance_iff {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next : C → ExtensiveTree ι H Act} {i : ι} {h : H i} :
    (@ExtensiveTree.chance ι H Act C instF prob hprob next).OccursInfoSet i h ↔
      ∃ c, (next c).OccursInfoSet i h := by
  refine ⟨fun ⟨v, hv⟩ => ?_, fun ⟨c, v, hv⟩ => ⟨.chance c v, hv⟩⟩
  cases v with
  | here => exact hv.elim
  | chance c w => exact ⟨c, w, hv⟩

private theorem occursInfoSet_decision_iff {j : ι} {k : H j}
    {next : Act j k → ExtensiveTree ι H Act} {i : ι} {h : H i} :
    (decision j k next).OccursInfoSet i h ↔
      (⟨j, k⟩ : Σ j, H j) = ⟨i, h⟩ ∨ ∃ a, (next a).OccursInfoSet i h := by
  refine ⟨fun ⟨v, hv⟩ => ?_, ?_⟩
  · cases v with
    | here => exact .inl hv
    | decision a w => exact .inr ⟨a, w, hv⟩
  · rintro (hk | ⟨a, v, hv⟩)
    · exact ⟨.here, hk⟩
    · exact ⟨.decision a v, hv⟩

namespace TreeIso

open Classical in
/-- **A profile of behavior strategies carried along a tree isomorphism** `φ : TreeIso T₁ T₂`: at
an information set of a decision node of `T₂` it plays as `β` plays at the matched node of `T₁`,
with the choices matched; at an information set occurring in no decision node of `T₂` it plays as
`β`. Each player's carried strategy depends only on that player's strategy in `β`
(`TreeIso.transport_congr_player`), so carrying commutes with a unilateral deviation. It is meant
for a second tree with singleton information sets (`ExtensiveTree.HasSingletonInfoSets`); otherwise
it picks one of the matched nodes. -/
noncomputable def transport :
    {T₁ T₂ : ExtensiveTree ι H Act} → TreeIso T₁ T₂ → (∀ i, ∀ h : H i, Act i h → ℝ) →
      ∀ i, ∀ h : H i, Act i h → ℝ
  | _, _, .leaf _, β => β
  | _, _, @chance _ _ _ _ _ _ _ _ next' f, β => fun i h =>
      if hk : ∃ c, (next' c).OccursInfoSet i h then (f hk.choose).transport β i h else β i h
  | _, _, @decision _ _ _ j k k' _ next' e f, β => fun i h =>
      if hk : (⟨j, k'⟩ : Σ j, H j) = ⟨i, h⟩ then
        Eq.rec (motive := fun x _ => Act x.1 x.2 → ℝ) (fun a' => β j k (e.symm a')) hk
      else if hk' : ∃ a, (next' (e a)).OccursInfoSet i h then (f hk'.choose).transport β i h
      else β i h

private theorem transport_chance_of_occursInfoSet {C : Type} {instF : Fintype C} {prob : C → ℝ}
    {hprob : IsMixedStrategy prob} {next next' : C → ExtensiveTree ι H Act}
    {f : ∀ c, TreeIso (next c) (next' c)}
    (hT₂ : (@ExtensiveTree.chance ι H Act C instF prob hprob next').HasSingletonInfoSets)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) {i : ι} {h : H i} {c : C}
    (hocc : (next' c).OccursInfoSet i h) :
    (TreeIso.chance (instF := instF) (hprob := hprob) f).transport β i h =
      (f c).transport β i h := by
  have key : ∀ c', c' = c → (f c').transport β i h = (f c).transport β i h := by
    rintro _ rfl; rfl
  have hk : ∃ c, (next' c).OccursInfoSet i h := ⟨c, hocc⟩
  simp only [transport, hk, dite_true]
  exact key _ (hT₂.eq_of_chance hk.choose_spec hocc)

private theorem transport_decision_of_occursInfoSet {j : ι} {k k' : H j}
    {next : Act j k → ExtensiveTree ι H Act} {next' : Act j k' → ExtensiveTree ι H Act}
    {e : Act j k ≃ Act j k'} {f : ∀ a, TreeIso (next a) (next' (e a))}
    (hT₂ : (ExtensiveTree.decision j k' next').HasSingletonInfoSets)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) {i : ι} {h : H i} {a : Act j k}
    (hocc : (next' (e a)).OccursInfoSet i h) :
    (TreeIso.decision e f).transport β i h = (f a).transport β i h := by
  have key : ∀ a', a' = a → (f a').transport β i h = (f a).transport β i h := by
    rintro _ rfl; rfl
  have hk' : ∃ a, (next' (e a)).OccursInfoSet i h := ⟨a, hocc⟩
  simp only [transport, hT₂.ne_of_decision hocc, hk', dite_true]
  exact key _ (e.injective (hT₂.eq_of_decision hk'.choose_spec hocc))

private theorem transport_decision_root {j : ι} {k k' : H j}
    {next : Act j k → ExtensiveTree ι H Act} {next' : Act j k' → ExtensiveTree ι H Act}
    (e : Act j k ≃ Act j k') (f : ∀ a, TreeIso (next a) (next' (e a)))
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    (TreeIso.decision e f).transport β j k' = fun a' => β j k (e.symm a') := by
  simp only [transport, dite_true]

private theorem transport_cast {T₁ T₁' T₂ : ExtensiveTree ι H Act} (hT : T₁ = T₁')
    (φ : TreeIso T₁ T₂) (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    (hT ▸ φ : TreeIso T₁' T₂).transport β = φ.transport β := by
  subst hT
  rfl

/-- At an information set occurring in no decision node of the second tree, the carried profile
plays as the original. -/
theorem transport_of_not_occursInfoSet {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂)
    (β : ∀ i, ∀ h : H i, Act i h → ℝ) {i : ι} {h : H i} (hh : ¬ T₂.OccursInfoSet i h) :
    φ.transport β i h = β i h := by
  cases φ with
  | leaf w => rfl
  | chance f =>
    have hk : ¬ ∃ c, (_ : ExtensiveTree ι H Act).OccursInfoSet i h :=
      fun hk => hh (occursInfoSet_chance_iff.2 hk)
    simp only [transport, hk, dite_false]
  | @decision j k k' next next' e f =>
    have hk : (⟨j, k'⟩ : Σ j, H j) ≠ ⟨i, h⟩ := fun hk => hh (occursInfoSet_decision_iff.2 (.inl hk))
    have hk' : ¬ ∃ a, (next' (e a)).OccursInfoSet i h :=
      fun ⟨a, ha⟩ => hh (occursInfoSet_decision_iff.2 (.inr ⟨_, ha⟩))
    simp only [transport, hk, hk', dite_false]

/-- A player's carried strategy is a behavior strategy when the player's strategy is. -/
theorem isBehaviorStrategy_transport [∀ i h, Fintype (Act i h)]
    {β : ∀ i, ∀ h : H i, Act i h → ℝ} {i : ι} (hβ : IsBehaviorStrategy (β i)) :
    ∀ {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂), IsBehaviorStrategy (φ.transport β i)
  | _, _, .leaf _ => hβ
  | _, _, .chance f => fun h => by
    simp only [transport]
    split
    · exact isBehaviorStrategy_transport hβ _ h
    · exact hβ h
  | _, _, @decision _ _ _ j k k' _ _ e f => fun h => by
    simp only [transport]
    split
    · rename_i hk
      cases hk
      rw [isMixedStrategy_iff]
      exact ⟨fun a' => (hβ k).nonneg _, by rw [e.symm.sum_comp]; exact (hβ k).sum_eq_one⟩
    · split
      · exact isBehaviorStrategy_transport hβ _ h
      · exact hβ h

/-- **Each player's carried strategy depends only on that player's strategy.** -/
theorem transport_congr_player {β β' : ∀ i, ∀ h : H i, Act i h → ℝ} {i : ι}
    (hβ : β i = β' i) :
    ∀ {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂), φ.transport β i = φ.transport β' i
  | _, _, .leaf _ => hβ
  | _, _, .chance f => funext fun h => by
    simp only [transport]
    split
    · exact congrFun (transport_congr_player hβ _) h
    · exact congrFun hβ h
  | _, _, @decision _ _ _ j k k' _ _ e f => funext fun h => by
    simp only [transport]
    split
    · rename_i hk
      cases hk
      simp only [hβ]
    · split
      · exact congrFun (transport_congr_player hβ _) h
      · exact congrFun hβ h

/-- The carried profile depends only on the profile at the information sets of the first tree,
at the information sets of the second. -/
private theorem transport_congr {β β' : ∀ i, ∀ h : H i, Act i h → ℝ} :
    ∀ {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂),
      (∀ i h, T₁.OccursInfoSet i h → β i h = β' i h) →
      ∀ i h, T₂.OccursInfoSet i h → φ.transport β i h = φ.transport β' i h
  | _, _, .leaf _, _, _, _, ⟨v, hv⟩ => by cases v; exact hv.elim
  | _, _, .chance f, hβ, i, h, hh => by
    have hk := occursInfoSet_chance_iff.1 hh
    simp only [transport, hk, dite_true]
    exact transport_congr (f hk.choose)
      (fun i h hh => hβ i h (occursInfoSet_chance_iff.2 ⟨_, hh⟩)) i h hk.choose_spec
  | _, _, @decision _ _ _ j k k' _ next' e f, hβ, i, h, hh => by
    by_cases hk : (⟨j, k'⟩ : Σ j, H j) = ⟨i, h⟩
    · cases hk
      rw [transport_decision_root, transport_decision_root,
        hβ _ _ (occursInfoSet_decision_iff.2 (.inl rfl))]
    · have hk' : ∃ a, (next' (e a)).OccursInfoSet i h := by
        rcases occursInfoSet_decision_iff.1 hh with h' | ⟨a', ha'⟩
        · exact absurd h' hk
        · exact ⟨e.symm a', by rw [e.apply_symm_apply]; exact ha'⟩
      simp only [transport, hk, hk', dite_true, dite_false]
      exact transport_congr (f hk'.choose)
        (fun i h hh => hβ i h (occursInfoSet_decision_iff.2 (.inr ⟨_, hh⟩))) i h hk'.choose_spec

/-- **The carried profile gives matched paths the same probability**, when every information set
of the second tree is at a single decision node. -/
theorem terminalProbBehavior_transport (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    ∀ {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂), T₂.HasSingletonInfoSets →
      ∀ z : Terminal T₁,
        terminalProbBehavior (φ.transport β) (φ.terminalEquiv z) = terminalProbBehavior β z
  | _, _, .leaf _, _, .leaf => rfl
  | _, _, @chance _ _ _ C _ _ _ _ next' f, hT₂, .chance c sub => by
    rw [terminalEquiv_chance, terminalProbBehavior_chance, terminalProbBehavior_chance,
      ← terminalProbBehavior_transport β (f c) (hT₂.of_chance c) sub]
    congr 1
    exact terminalProbBehavior_congr_occursInfoSet _ fun i h hocc =>
      transport_chance_of_occursInfoSet hT₂ β hocc
  | _, _, @decision _ _ _ i h h' next next' e f, hT₂, .decision a sub => by
    rw [terminalEquiv_decision, terminalProbBehavior_decision, terminalProbBehavior_decision,
      ← terminalProbBehavior_transport β (f a) (hT₂.of_decision (e a)) sub]
    congr 1
    · rw [transport_decision_root]
      exact congrArg (β i h) (e.symm_apply_apply a)
    exact terminalProbBehavior_congr_occursInfoSet _ fun j k hocc =>
      transport_decision_of_occursInfoSet hT₂ β hocc

/-- **Carrying a profile there and back recovers it** at the information sets of the first tree,
when every information set of the second tree is at a single decision node. -/
theorem transport_symm_transport (β : ∀ i, ∀ h : H i, Act i h → ℝ) :
    ∀ {T₁ T₂ : ExtensiveTree ι H Act} (φ : TreeIso T₁ T₂), T₂.HasSingletonInfoSets →
      ∀ i h, T₁.OccursInfoSet i h → φ.symm.transport (φ.transport β) i h = β i h
  | _, _, .leaf _, _, _, _, ⟨v, hv⟩ => by cases v; exact hv.elim
  | _, _, .chance f, hT₂, i, h, hh => by
    have hk := occursInfoSet_chance_iff.1 hh
    have hagree : ∀ j k, (_ : ExtensiveTree ι H Act).OccursInfoSet j k →
        (TreeIso.chance f).transport β j k = (f hk.choose).transport β j k :=
      fun j k hh => transport_chance_of_occursInfoSet hT₂ β hh
    generalize (TreeIso.chance f).transport β = γ at hagree
    change (TreeIso.chance fun c => (f c).symm).transport _ i h = _
    simp only [transport, hk, dite_true]
    rw [transport_congr (f hk.choose).symm (β' := (f hk.choose).transport β) hagree i h
      hk.choose_spec]
    exact transport_symm_transport β (f hk.choose) (hT₂.of_chance _) i h hk.choose_spec
  | _, _, @decision _ _ _ j k k' next next' e f, hT₂, i, h, hh => by
    change (TreeIso.decision e.symm fun a' => (congrArg next' (e.apply_symm_apply a')) ▸
      (f (e.symm a')).symm).transport _ i h = _
    by_cases hk : (⟨j, k⟩ : Σ j, H j) = ⟨i, h⟩
    · cases hk
      rw [transport_decision_root, transport_decision_root]
      funext a
      simp
    · have hk' : ∃ a', (next (e.symm a')).OccursInfoSet i h := by
        rcases occursInfoSet_decision_iff.1 hh with h' | ⟨a, ha⟩
        · exact absurd h' hk
        · exact ⟨e a, by rw [e.symm_apply_apply]; exact ha⟩
      have hagree : ∀ j k, (next' (e (e.symm hk'.choose))).OccursInfoSet j k →
          (TreeIso.decision e f).transport β j k = (f (e.symm hk'.choose)).transport β j k :=
        fun j k hh => transport_decision_of_occursInfoSet hT₂ β hh
      generalize (TreeIso.decision e f).transport β = γ at hagree
      simp only [transport, hk, hk', dite_true, dite_false]
      rw [transport_cast, transport_congr (f (e.symm hk'.choose)).symm
        (β' := (f (e.symm hk'.choose)).transport β) hagree i h hk'.choose_spec]
      exact transport_symm_transport β (f (e.symm hk'.choose)) (hT₂.of_decision _) i h
        hk'.choose_spec

end TreeIso

end ExtensiveTree

end Cslib.GameTheory.Extensive
