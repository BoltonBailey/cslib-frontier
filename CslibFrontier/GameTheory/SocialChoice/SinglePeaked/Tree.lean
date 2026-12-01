/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Convex
public import CslibFrontier.GameTheory.Mechanism.FacilityLocation.ThreeLeafTree
public import CslibFrontier.GameTheory.SocialChoice.Ranking
import CslibFrontier.Foundations.Data.Fintype.UpdateInduction
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Linarith

/-!
# Ordinal single-peaked social choice on tree metric graphs

This module develops the full ordinal domain of single-peaked preferences over a finite tree metric
graph `MetricGraph W` (`W.graph.IsTree`), closing the ordinal tree-single-peaked characterization
posed in [SchummerVohra2007], Exercise 10.5 (p. 265), and lifting the `TreeEMVS` characterization
of [SchummerVohra2002], Theorem 1 (and `ThreeLeafTree.lean`) from symmetric path-distance utilities
to arbitrary ordinal tree-single-peaked weak orders.

Each agent holds a complete preorder `WeakRanking (MetricGraph W)` with a unique most-preferred
point `peak` such that moving strictly along the unique shortest path toward `peak` strictly
improves preference (`y ∈ interval peak x → y ≠ x → y ≻ x`, matching [SchummerVohra2007],
Exercise 10.5, p. 265, with strict decrease as in §10.2, p. 245 footnote 4).

## Main definitions

* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Preference`: an ordinal single-peaked weak order
  on `MetricGraph W` with its unique `peak`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Preference.symmetric`,
  `Preference.preferStar`: symmetric path-distance and star-shaped-set-prioritizing ordinal
  single-peaked preference constructors.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Profile`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Rule`: profiles and social choice rules on
  `MetricGraph W`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Rule.IsStrategyProof`,
  `Rule.IsGroupStrategyProof`, `Rule.IsAnonymous`, `Rule.IsUnanimous`, `Rule.IsParetoOptimal`,
  `Rule.IsStrongParetoOptimal`, `Rule.IsPeaksOnly`, `Rule.optionSet`: axioms and option sets.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.ofTreeEMVS`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.ofThreeLeafScheme`: lifts of `TreeEMVS` and
  `ThreeLeafScheme` to ordinal tree-single-peaked rules.

## Main results

* `Tree.Rule.isParetoOptimal_iff_no_branch_all_peaks`,
  `Tree.Rule.isParetoOptimal_iff_isStrongParetoOptimal`: Pareto-optimality on trees characterizes
  outcomes with no branch containing all peaks, and coincides with strong Pareto-optimality.
* `Tree.Rule.IsStrategyProof.surjective_iff_isUnanimous`,
  `Tree.Rule.IsStrategyProof.surjective_iff_isParetoOptimal`,
  `Tree.Rule.IsStrategyProof.isUnanimous_iff_isParetoOptimal`: tree generalization of Lemma 10.1
  ([SchummerVohra2007], §10.2, pp. 245–246).
* `Tree.Rule.IsStrategyProof.isClosed_optionSet`,
  `Tree.Rule.IsStrategyProof.isConvex_optionSet`,
  `Tree.Rule.IsStrategyProof.apply_eq_gate_optionSet`: option sets of strategy-proof onto rules on
  trees are closed and convex, and every agent selects the metric gate of its peak onto its option
  set.
* `Tree.Rule.IsStrategyProof.isPeaksOnly_of_surjective`: peaks-only theorem for ordinal
  tree-single-peaked preferences.
* `Tree.isStrategyProof_and_surjective_iff_exists_treeEMVS`: full ordinal `TreeEMVS`
  characterization on any finite tree metric graph (lifting [SchummerVohra2002], Theorem 1).
* `Tree.isGroupStrategyProof_of_isStrategyProof_of_surjective`: automatic strong group
  strategy-proofness on ordinal tree-single-peaked preferences.
* `Tree.isStrategyProof_surjective_anonymous_iff_threeLeafScheme`: **Exercise 10.5**
  ([SchummerVohra2007], p. 265): complete characterization of ordinal strategy-proof, surjective,
  anonymous `3`-agent rules on a `3`-leaved tree (`Tripod W`) as lifts of `ThreeLeafScheme T`.

## References

* [J. Schummer and R. V. Vohra, *Strategy-proof Location on a Network*][SchummerVohra2002]
* [J. Schummer and R. V. Vohra, *Mechanism Design without Money*][SchummerVohra2007]
-/

public section

open SimpleGraph SimpleGraph.MetricGraph Cslib.GameTheory.FacilityLocation

namespace Cslib.GameTheory.SocialChoice.SinglePeaked.Tree

/-! ### Ordinal single-peaked preferences on a tree metric graph -/

/-- An ordinal **single-peaked preference** on a tree metric graph `MetricGraph W`
([SchummerVohra2007], Exercise 10.5, p. 265, with strict decrease away from the peak as in §10.2,
p. 245 footnote 4): a complete preorder (`WeakRanking`) with a unique most-preferred point `peak`
such that every point strictly between `peak` and `x` along the unique geodesic is strictly
preferred to `x`. -/
structure Preference {V : Type*} (W : WeightedGraph V) [Finite V] where
  /-- The underlying complete preorder on `MetricGraph W`. -/
  ranking : WeakRanking (MetricGraph W)
  /-- The unique most-preferred point (peak) of the preference relation. -/
  peak : MetricGraph W
  /-- Moving strictly toward `peak` along a shortest path strictly improves preference. -/
  prefers_of_mem_interval : ∀ {x y : MetricGraph W},
    y ∈ interval peak x → y ≠ x → ranking.Prefers y x

namespace Preference

variable {V : Type*} {W : WeightedGraph V} [Finite V]

/-- Weak preference `x ⪰ y` under `R`. -/
@[expose] def AtLeast (R : Preference W) (x y : MetricGraph W) : Prop :=
  R.ranking.AtLeast x y

/-- Strict preference `x ≻ y` under `R`. -/
@[expose] def Prefers (R : Preference W) (x y : MetricGraph W) : Prop :=
  R.ranking.Prefers x y

theorem refl (R : Preference W) (x : MetricGraph W) : R.AtLeast x x :=
  R.ranking.refl x

theorem total (R : Preference W) (x y : MetricGraph W) : R.AtLeast x y ∨ R.AtLeast y x :=
  R.ranking.total x y

theorem trans (R : Preference W) {x y z : MetricGraph W}
    (hxy : R.AtLeast x y) (hyz : R.AtLeast y z) : R.AtLeast x z :=
  R.ranking.trans x y z hxy hyz

theorem atLeast_of_prefers (R : Preference W) {x y : MetricGraph W} (h : R.Prefers x y) :
    R.AtLeast x y :=
  R.ranking.atLeast_of_prefers h

theorem prefers_irrefl (R : Preference W) (x : MetricGraph W) : ¬ R.Prefers x x :=
  R.ranking.prefers_irrefl x

theorem prefers_asymm (R : Preference W) {x y : MetricGraph W} (h : R.Prefers x y) :
    ¬ R.Prefers y x :=
  R.ranking.prefers_asymm h

theorem prefers_trans (R : Preference W) {x y z : MetricGraph W}
    (hxy : R.Prefers x y) (hyz : R.Prefers y z) : R.Prefers x z :=
  R.ranking.prefers_trans hxy hyz

theorem prefers_iff_not_atLeast (R : Preference W) {x y : MetricGraph W} :
    R.Prefers x y ↔ ¬ R.AtLeast y x :=
  Iff.rfl

theorem atLeast_iff_not_prefers (R : Preference W) {x y : MetricGraph W} :
    R.AtLeast x y ↔ ¬ R.Prefers y x :=
  not_not.symm

/-- Weak betweenness monotonicity ([SchummerVohra2007], Exercise 10.5, p. 265): any point `y` on
the shortest path between `R.peak` and `x` is weakly preferred to `x`. -/
theorem atLeast_of_mem_interval (R : Preference W) {x y : MetricGraph W}
    (hy : y ∈ interval R.peak x) : R.AtLeast y x := by
  by_cases h : y = x
  · subst h; exact R.refl _
  · exact R.atLeast_of_prefers (R.prefers_of_mem_interval hy h)

/-- The peak is strictly preferred to every other point of `MetricGraph W`. -/
theorem prefers_peak (R : Preference W) {x : MetricGraph W} (hx : x ≠ R.peak) :
    R.Prefers R.peak x :=
  R.prefers_of_mem_interval (left_mem_interval R.peak x) hx.symm

theorem atLeast_peak (R : Preference W) (x : MetricGraph W) : R.AtLeast R.peak x :=
  R.atLeast_of_mem_interval (left_mem_interval R.peak x)

theorem eq_peak_of_atLeast_peak (R : Preference W) {x : MetricGraph W}
    (h : R.AtLeast x R.peak) : x = R.peak := by
  by_contra hx
  exact R.prefers_peak hx h

/-- Two tree-single-peaked preferences with the same underlying weak ranking are equal. -/
@[ext] theorem ext {R₁ R₂ : Preference W} (h : R₁.ranking = R₂.ranking) : R₁ = R₂ := by
  have hpeak : R₁.peak = R₂.peak := by_contra fun hne =>
    R₁.ranking.prefers_asymm (R₁.prefers_peak (Ne.symm hne)) (h ▸ R₂.prefers_peak hne)
  cases R₁
  cases R₂
  simp only at h hpeak
  subst h hpeak
  rfl

/-! ### Standard tree-single-peaked preference constructors -/

/-- The **symmetric** (path-distance) single-peaked preference with peak `p`: `x ⪰ y` iff
`dist x p ≤ dist y p`. -/
noncomputable def symmetric (p : MetricGraph W) : Preference W where
  ranking :=
    { AtLeast := fun x y => dist x p ≤ dist y p
      total := fun _ _ => le_total _ _
      trans := fun _ _ _ h1 h2 => h1.trans h2 }
  peak := p
  prefers_of_mem_interval := fun {x y} hy hne => by
    change ¬ dist x p ≤ dist y p
    rw [mem_interval_iff, _root_.dist_comm p y, _root_.dist_comm p x] at hy
    linarith [dist_pos.mpr hne]

@[simp] theorem symmetric_peak (p : MetricGraph W) : (symmetric p).peak = p := by
  unfold symmetric; rfl

@[simp] theorem symmetric_atLeast_iff (p x y : MetricGraph W) :
    (symmetric p).AtLeast x y ↔ dist x p ≤ dist y p := by
  unfold symmetric AtLeast; rfl

@[simp] theorem symmetric_prefers_iff (p x y : MetricGraph W) :
    (symmetric p).Prefers x y ↔ dist x p < dist y p := by
  unfold symmetric Prefers WeakRanking.Prefers; exact not_le

/-- An asymmetric ordinal single-peaked preference with peak `p` that ranks every point in a
star-shaped set `C` (satisfying `∀ x ∈ C, interval p x ⊆ C`) strictly above every point outside
`C`, ordered by path distance from `p` within each tier. -/
noncomputable def preferStar (p : MetricGraph W) (C : Set (MetricGraph W))
    (hC : ∀ x ∈ C, interval p x ⊆ C) : Preference W where
  ranking :=
    { AtLeast := fun x y =>
        (x ∈ C ∧ y ∉ C) ∨
        (x ∈ C ∧ y ∈ C ∧ dist p x ≤ dist p y) ∨
        (x ∉ C ∧ y ∉ C ∧ dist p x ≤ dist p y)
      total := fun x y => by
        by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
        · rcases le_total (dist p x) (dist p y) with h | h
          · exact Or.inl (Or.inr (Or.inl ⟨hx, hy, h⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨hy, hx, h⟩))
        · exact Or.inl (Or.inl ⟨hx, hy⟩)
        · exact Or.inr (Or.inl ⟨hy, hx⟩)
        · rcases le_total (dist p x) (dist p y) with h | h
          · exact Or.inl (Or.inr (Or.inr ⟨hx, hy, h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨hy, hx, h⟩))
      trans := fun x y z hxy hyz => by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy, h1⟩ | ⟨hx, hy, h1⟩ <;>
          rcases hyz with ⟨hy', hz⟩ | ⟨hy', hz, h2⟩ | ⟨hy', hz, h2⟩
        · exact absurd hy' hy
        · exact absurd hy' hy
        · exact Or.inl ⟨hx, hz⟩
        · exact Or.inl ⟨hx, hz⟩
        · exact Or.inr (Or.inl ⟨hx, hz, h1.trans h2⟩)
        · exact absurd hy hy'
        · exact absurd hy' hy
        · exact absurd hy' hy
        · exact Or.inr (Or.inr ⟨hx, hz, h1.trans h2⟩) }
  peak := p
  prefers_of_mem_interval := fun {x y} hy hne => by
    have hlt : dist p y < dist p x := by
      rw [mem_interval_iff] at hy
      linarith [dist_pos.mpr hne]
    change ¬ ((x ∈ C ∧ y ∉ C) ∨
      (x ∈ C ∧ y ∈ C ∧ dist p x ≤ dist p y) ∨
      (x ∉ C ∧ y ∉ C ∧ dist p x ≤ dist p y))
    rintro (⟨hxC, hyC⟩ | ⟨_, _, hle⟩ | ⟨_, _, hle⟩)
    · exact hyC (hC x hxC hy)
    · exact hlt.not_ge hle
    · exact hlt.not_ge hle

@[simp] theorem preferStar_peak (p : MetricGraph W) (C : Set (MetricGraph W))
    (hC : ∀ x ∈ C, interval p x ⊆ C) : (preferStar p C hC).peak = p := by
  unfold preferStar; rfl

theorem preferStar_prefers_of_mem_of_notMem {p : MetricGraph W} {C : Set (MetricGraph W)}
    {hC : ∀ x ∈ C, interval p x ⊆ C} {x y : MetricGraph W} (hx : x ∈ C) (hy : y ∉ C) :
    (preferStar p C hC).Prefers x y := by
  change ¬ ((y ∈ C ∧ x ∉ C) ∨
    (y ∈ C ∧ x ∈ C ∧ dist p y ≤ dist p x) ∨
    (y ∉ C ∧ x ∉ C ∧ dist p y ≤ dist p x))
  rintro (⟨hyC, _⟩ | ⟨hyC, _, _⟩ | ⟨_, hxC, _⟩)
  · exact hy hyC
  · exact hy hyC
  · exact hxC hx

theorem preferStar_mem_of_atLeast {p : MetricGraph W} {C : Set (MetricGraph W)}
    {hC : ∀ x ∈ C, interval p x ⊆ C} {x y : MetricGraph W}
    (hy : y ∈ C) (hxy : (preferStar p C hC).AtLeast x y) : x ∈ C :=
  by_contra fun hx => preferStar_prefers_of_mem_of_notMem (hC := hC) hy hx hxy

theorem preferStar_dist_le_of_atLeast {p : MetricGraph W} {C : Set (MetricGraph W)}
    {hC : ∀ x ∈ C, interval p x ⊆ C} {x y : MetricGraph W}
    (hy : y ∈ C) (hxy : (preferStar p C hC).AtLeast x y) : dist p x ≤ dist p y := by
  rcases hxy with ⟨_, hny⟩ | ⟨_, _, hle⟩ | ⟨_, hny, _⟩
  · exact absurd hy hny
  · exact hle
  · exact absurd hy hny

end Preference

/-! ### Profiles, rules, and axioms -/

/-- A profile of ordinal tree-single-peaked preferences over `MetricGraph W`. -/
abbrev Profile {V : Type*} (W : WeightedGraph V) [Finite V] (ι : Type*) :=
  ι → Preference W

/-- A social choice rule on ordinal tree-single-peaked profiles over `MetricGraph W`. -/
abbrev Rule {V : Type*} (W : WeightedGraph V) [Finite V] (ι : Type*) :=
  Profile W ι → MetricGraph W

namespace Rule

variable {V : Type*} {W : WeightedGraph V} [Finite V] {ι : Type*} (f : Rule W ι)

/-- `f` is **strategy-proof**: no agent can obtain a strictly preferred outcome by misreporting
its preference relation ([SchummerVohra2007], Exercise 10.5, p. 265). -/
@[expose] def IsStrategyProof : Prop :=
  ∀ (P Q : Profile W ι) (i : ι), (∀ j, j ≠ i → P j = Q j) → (P i).AtLeast (f P) (f Q)

/-- `f` is **strongly group strategy-proof**: no coalition `A` can jointly misreport so that
every member of `A` is weakly better off and at least one member is strictly better off. -/
@[expose] def IsGroupStrategyProof : Prop :=
  ∀ (P Q : Profile W ι) (A : Set ι), (∀ j, j ∉ A → P j = Q j) →
    ¬ ((∀ i ∈ A, (P i).AtLeast (f Q) (f P)) ∧ ∃ i ∈ A, (P i).Prefers (f Q) (f P))

/-- `f` is **anonymous**: permuting the agents leaves the outcome unchanged
([SchummerVohra2007], Exercise 10.5, p. 265). -/
@[expose] def IsAnonymous : Prop :=
  ∀ (σ : Equiv.Perm ι) (P : Profile W ι), f (P ∘ σ) = f P

/-- `f` is **unanimous**: whenever every agent has peak `x`, the outcome is `x`. -/
@[expose] def IsUnanimous : Prop :=
  ∀ (P : Profile W ι) (x : MetricGraph W), (∀ i, (P i).peak = x) → f P = x

/-- `f` is **Pareto-optimal** (weak Pareto): at no profile is there an outcome strictly preferred
to `f P` by every agent. -/
@[expose] def IsParetoOptimal : Prop :=
  ∀ (P : Profile W ι) (x : MetricGraph W), ¬ ∀ i, (P i).Prefers x (f P)

/-- `f` is **strongly Pareto-optimal**: at no profile is there an outcome weakly preferred by
every agent and strictly preferred by at least one agent. -/
@[expose] def IsStrongParetoOptimal : Prop :=
  ∀ (P : Profile W ι) (x : MetricGraph W),
    ¬ ((∀ i, (P i).AtLeast x (f P)) ∧ ∃ i, (P i).Prefers x (f P))

/-- `f` is **peaks-only**: its outcome depends only on the profile of peaks. -/
@[expose] def IsPeaksOnly : Prop :=
  ∀ P Q : Profile W ι, (∀ i, (P i).peak = (Q i).peak) → f P = f Q

/-- The **option set** of agent `i` at profile `P`: the outcomes obtainable by varying agent `i`'s
preference while keeping all other agents fixed. -/
@[expose] def optionSet (P : Profile W ι) (i : ι) : Set (MetricGraph W) :=
  { x | ∃ Q : Profile W ι, (∀ j, j ≠ i → P j = Q j) ∧ f Q = x }

variable {f}

theorem mem_optionSet_iff_update [DecidableEq ι] (P : Profile W ι) (i : ι) (x : MetricGraph W) :
    x ∈ f.optionSet P i ↔ ∃ R' : Preference W, f (Function.update P i R') = x :=
  ⟨fun ⟨Q, hQ, h⟩ => ⟨Q i, h ▸ congrArg f (funext fun j => by
    by_cases hj : j = i <;> simp [hj, hQ])⟩,
   fun ⟨R', h⟩ => ⟨Function.update P i R', fun _ hji => (Function.update_of_ne hji R' P).symm, h⟩⟩

theorem IsGroupStrategyProof.isStrategyProof (hf : f.IsGroupStrategyProof) : f.IsStrategyProof :=
  fun P Q i hPQ => by_contra fun hnot =>
    hf P Q {i} (fun j hj => hPQ j hj) ⟨fun _ hj =>
      Set.mem_singleton_iff.mp hj ▸ (P i).atLeast_of_prefers hnot, i, Set.mem_singleton i, hnot⟩

theorem IsStrategyProof.atLeast_update [DecidableEq ι] (hf : f.IsStrategyProof)
    (P : Profile W ι) (i : ι) (R' : Preference W) :
    (P i).AtLeast (f P) (f (Function.update P i R')) :=
  hf P (Function.update P i R') i fun _ hji => (Function.update_of_ne hji R' P).symm

theorem IsStrategyProof.atLeast_of_mem_optionSet (hf : f.IsStrategyProof)
    (P : Profile W ι) (i : ι) {x : MetricGraph W} (hx : x ∈ f.optionSet P i) :
    (P i).AtLeast (f P) x := by
  rcases hx with ⟨Q, hQ, rfl⟩
  exact hf P Q i hQ

private theorem IsStrategyProof.atLeast_update_rev [DecidableEq ι] (hf : f.IsStrategyProof)
    (P : Profile W ι) (i : ι) (R' : Preference W) :
    R'.AtLeast (f (Function.update P i R')) (f P) := by
  simpa only [Function.update_self] using
    hf (Function.update P i R') P i fun _ hji => Function.update_of_ne hji R' P

private theorem IsStrategyProof.eq_of_update_comparisons [Finite ι] (hf : f.IsStrategyProof)
    {P Q : Profile W ι} {x : MetricGraph W} (hx : f P = x)
    (h : ∀ i, P i ≠ Q i → ∀ y, (P i).AtLeast x y → (Q i).AtLeast y x → y = x) :
    f Q = x := by
  classical
  refine Function.update_induction (P := fun R => f R = x) hx ?_
  intro R _ hR i hRi hne
  exact h i (hRi ▸ hne) _
    (hR ▸ hRi ▸ hf.atLeast_update R i (Q i)) (hR ▸ hf.atLeast_update_rev R i (Q i))

/-! ### Tree geometry helpers for star-shaped sets and branch stems -/

private lemma star_interval (hT : W.graph.IsTree) (p y : MetricGraph W) :
    ∀ x ∈ interval p y, interval p x ⊆ interval p y :=
  fun _ hx => interval_subset_of_mem hT (left_mem_interval p y) hx

private lemma star_insert_branch (hT : W.graph.IsTree) (p q : MetricGraph W) :
    ∀ x ∈ insert p (branch p q), interval p x ⊆ insert p (branch p q) := by
  rintro x (rfl | hx) u hu
  · exact Or.inl (by simpa only [interval_eq_singleton_self, Set.mem_singleton_iff] using hu)
  · by_cases hup : u = p
    · exact Or.inl hup
    · exact Or.inr (mem_branch_of_mem_interval hT hx hu hup)

private lemma star_compl_branch (hT : W.graph.IsTree) (p q : MetricGraph W) :
    ∀ x ∈ (branch p q)ᶜ, interval p x ⊆ (branch p q)ᶜ :=
  fun _ hx => isConvex_compl_branch hT p q (notMem_branch_self p q) hx

/-- If every peak of a finite nonempty set of points lies in the same branch `branch y q`, then
there exists a single point `z ∈ branch y q` lying on `interval y (p i)` for every `i`. -/
private lemma exists_common_stem_of_mem_branch [Finite ι] [Nonempty ι] (hT : W.graph.IsTree)
    {y q : MetricGraph W} (p : ι → MetricGraph W) (hp : ∀ i, p i ∈ branch y q) :
    ∃ z ∈ branch y q, ∀ i, z ∈ interval y (p i) := by
  classical
  let _ := Fintype.ofFinite ι
  have hstep : ∀ s : Finset ι, s.Nonempty →
      ∃ z ∈ branch y q, ∀ i ∈ s, z ∈ interval y (p i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro h; exact absurd h Finset.not_nonempty_empty
    | @insert i₀ s hi₀ ih =>
      intro _
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨p i₀, hp i₀, fun i hi => by
          rw [Finset.mem_singleton.mp hi]; exact right_mem_interval y (p i₀)⟩
      · obtain ⟨z₀, hz₀_br, hz₀_int⟩ := ih hs
        let z := treeMedian hT y z₀ (p i₀)
        have hz_y_z0 : z ∈ interval y z₀ := treeMedian_mem_xy hT y z₀ (p i₀)
        have hz_y_p0 : z ∈ interval y (p i₀) :=
          interval_comm (p i₀) y ▸ treeMedian_mem_zx hT y z₀ (p i₀)
        have hz_ne_y : z ≠ y := by
          intro hzy
          have hy_int : y ∈ interval z₀ (p i₀) := hzy ▸ treeMedian_mem_yz hT y z₀ (p i₀)
          have hmem : p i₀ ∈ branch y z₀ := branch_eq_of_mem hT hz₀_br ▸ hp i₀
          exact hmem hy_int
        refine ⟨z, mem_branch_of_mem_interval hT hz₀_br hz_y_z0 hz_ne_y, fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hz_y_p0
        · exact interval_subset_of_mem hT (left_mem_interval y (p i)) (hz₀_int i his) hz_y_z0
  obtain ⟨z, hz_br, hz_int⟩ := hstep Finset.univ Finset.univ_nonempty
  exact ⟨z, hz_br, fun i => hz_int i (Finset.mem_univ i)⟩

/-- Every point `x ≠ z` in a finite tree metric graph lies in the branch at `z` toward some vertex
`vertex v ≠ z`. -/
private lemma exists_vertex_branch_of_ne (hT : W.graph.IsTree) {z x : MetricGraph W} (hxz : x ≠ z) :
    ∃ v : V, (vertex v : MetricGraph W) ≠ z ∧ x ∈ branch z (vertex v) := by
  induction x using MetricGraph.ind with
  | vertex v => exact ⟨v, hxz, mem_branch_self hxz⟩
  | edgePoint d t =>
    by_cases h1 : (vertex d.fst : MetricGraph W) ≠ z ∧
        edgePoint d t ∈ branch z (vertex d.fst)
    · exact ⟨d.fst, h1.1, h1.2⟩
    · refine ⟨d.snd, ?_, ?_⟩
      · intro hsnd
        have hfst_ne : (vertex d.fst : MetricGraph W) ≠ z := fun hfst =>
          d.adj.ne (vertex_injective (hfst.trans hsnd.symm))
        have hnot : edgePoint d t ∉ branch z (vertex d.fst) := fun hm => h1 ⟨hfst_ne, hm⟩
        simp only [branch, Set.mem_ofPred_eq, Classical.not_not, ← hsnd] at hnot
        have hed := edgePoint_mem_interval_vertex hT d t
        rw [mem_interval_iff] at hed hnot
        have hdx : dist (edgePoint d t) (vertex d.snd : MetricGraph W) = 0 := by
          linarith [_root_.dist_comm (vertex d.snd : MetricGraph W) (edgePoint d t),
            dist_nonneg (x := (vertex d.snd : MetricGraph W)) (y := edgePoint d t)]
        exact hxz ((dist_eq_zero.mp hdx).trans hsnd)
      · intro hmem_snd
        have hnot_fst : z ∈ interval (vertex d.fst) (edgePoint d t) := by
          by_cases hfz : (vertex d.fst : MetricGraph W) = z
          · rw [← hfz]; exact left_mem_interval _ _
          · have hnot : edgePoint d t ∉ branch z (vertex d.fst) := fun hm => h1 ⟨hfz, hm⟩
            simpa only [branch, Set.mem_ofPred_eq, Classical.not_not] using hnot
        have hed := edgePoint_mem_interval_vertex hT d t
        rw [mem_interval_iff] at hed hmem_snd hnot_fst
        have htri := dist_triangle (vertex d.fst : MetricGraph W) z (vertex d.snd)
        have hdx : dist z (edgePoint d t) = 0 := by
          linarith [_root_.dist_comm (vertex d.snd : MetricGraph W) z,
            _root_.dist_comm (vertex d.snd : MetricGraph W) (edgePoint d t),
            _root_.dist_comm z (edgePoint d t), dist_nonneg (x := z) (y := edgePoint d t)]
        exact hxz (dist_eq_zero.mp hdx).symm

/-! ### Pareto-optimality and Tree Lemma 10.1 -/

/-- On a finite tree metric graph with finitely many agents, `f` is Pareto-optimal iff at every
profile no branch at `f P` contains all agents' peaks. -/
theorem isParetoOptimal_iff_no_branch_all_peaks [Finite ι] [Nonempty ι] (hT : W.graph.IsTree) :
    f.IsParetoOptimal ↔
      ∀ (P : Profile W ι) (q : MetricGraph W), q ≠ f P →
        ¬ ∀ i, (P i).peak ∈ branch (f P) q := by
  refine ⟨fun hPO P q _ hall => ?_, fun hnob P x hpref => ?_⟩
  · obtain ⟨z, hz_br, hz_int⟩ := exists_common_stem_of_mem_branch hT (fun i => (P i).peak) hall
    have hzne : z ≠ f P := fun h => notMem_branch_self (f P) q (h ▸ hz_br)
    exact hPO P z fun i =>
      (P i).prefers_of_mem_interval (interval_comm (f P) (P i).peak ▸ hz_int i) hzne
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hxne : x ≠ f P := fun h => (P i₀).prefers_irrefl (f P) (h ▸ hpref i₀)
    refine hnob P x hxne fun i => by_contra fun hnot => ?_
    simp only [branch, Set.mem_ofPred_eq, Classical.not_not] at hnot
    exact (P i).prefers_asymm
      ((P i).prefers_of_mem_interval (interval_comm x (P i).peak ▸ hnot) hxne.symm) (hpref i)

/-- On ordinal tree-single-peaked preferences with finitely many agents, weak and strong
Pareto-optimality coincide. -/
theorem isParetoOptimal_iff_isStrongParetoOptimal [Finite ι] [Nonempty ι] (hT : W.graph.IsTree) :
    f.IsParetoOptimal ↔ f.IsStrongParetoOptimal := by
  constructor
  · intro hPO P x ⟨hatLeast, i₀, hpref⟩
    have hxne : x ≠ f P := fun h => (P i₀).prefers_irrefl (f P) (h ▸ hpref)
    refine (isParetoOptimal_iff_no_branch_all_peaks hT).mp hPO P x hxne fun i =>
      by_contra fun hnot => ?_
    simp only [branch, Set.mem_ofPred_eq, Classical.not_not] at hnot
    exact (P i).prefers_of_mem_interval (interval_comm x (P i).peak ▸ hnot) hxne.symm (hatLeast i)
  · intro hSPO P x hpref
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    exact hSPO P x ⟨fun i => (P i).atLeast_of_prefers (hpref i), i₀, hpref i₀⟩

theorem IsParetoOptimal.isUnanimous [Finite ι] [Nonempty ι] (hT : W.graph.IsTree)
    (hPO : f.IsParetoOptimal) : f.IsUnanimous := by
  intro P x hpeaks
  by_contra hne
  refine (isParetoOptimal_iff_no_branch_all_peaks hT).mp hPO P x (Ne.symm hne) fun i => ?_
  rw [hpeaks i]
  exact mem_branch_self (Ne.symm hne)

theorem IsUnanimous.surjective (hU : f.IsUnanimous) : Function.Surjective f :=
  fun x => ⟨fun _ => Preference.symmetric x, hU _ x fun _ => rfl⟩

/-- Strategy-proofness and surjectivity imply unanimity on ordinal tree-single-peaked
preferences. -/
theorem IsStrategyProof.isUnanimous_of_surjective [Finite ι]
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) : f.IsUnanimous := by
  intro Q x hpeaks
  obtain ⟨P, hP⟩ := hsurj x
  apply hf.eq_of_update_comparisons hP
  intro i _ y _ hy
  rw [← hpeaks i] at hy ⊢
  exact (Q i).eq_peak_of_atLeast_peak hy

/-- Strategy-proofness and unanimity imply Pareto-optimality on ordinal tree-single-peaked
preferences. -/
theorem IsStrategyProof.isParetoOptimal_of_isUnanimous [Finite ι] [Nonempty ι]
    (hT : W.graph.IsTree) (hf : f.IsStrategyProof) (hU : f.IsUnanimous) : f.IsParetoOptimal := by
  refine (isParetoOptimal_iff_no_branch_all_peaks hT).mpr fun P q _ hall => ?_
  obtain ⟨z, hz_br, hz_int⟩ := exists_common_stem_of_mem_branch hT (fun i => (P i).peak) hall
  have hzne : z ≠ f P := fun h => notMem_branch_self (f P) q (h ▸ hz_br)
  let Q : Profile W ι :=
    fun _ => Preference.preferStar z (interval z (f P)) (star_interval hT z (f P))
  have hfQ_eq_z : f Q = z := hU Q z fun _ => Preference.preferStar_peak _ _ _
  have hfQ_eq_fP : f Q = f P :=
    hf.eq_of_update_comparisons (P := P) (Q := Q) rfl fun i _ y hsp1 hsp2 => by
      have hy_int : y ∈ interval z (f P) :=
        Preference.preferStar_mem_of_atLeast (right_mem_interval z (f P)) hsp2
      by_contra hyne
      have hy_pi : y ∈ interval (P i).peak (f P) :=
        interval_comm (f P) (P i).peak ▸
          interval_subset_of_mem hT (left_mem_interval (f P) (P i).peak) (hz_int i)
            (interval_comm z (f P) ▸ hy_int)
      exact (P i).prefers_of_mem_interval hy_pi hyne hsp1
  exact hzne (hfQ_eq_z.symm.trans hfQ_eq_fP)

/-- Tree generalization of Lemma 10.1 ([SchummerVohra2007], §10.2, pp. 245–246): for a
strategy-proof rule on ordinal tree-single-peaked preferences, surjectivity is equivalent to
unanimity. -/
theorem IsStrategyProof.surjective_iff_isUnanimous [Finite ι] (hf : f.IsStrategyProof) :
    Function.Surjective f ↔ f.IsUnanimous :=
  ⟨hf.isUnanimous_of_surjective, IsUnanimous.surjective⟩

/-- Tree generalization of Lemma 10.1 ([SchummerVohra2007], §10.2, pp. 245–246): for a
strategy-proof rule on ordinal tree-single-peaked preferences, surjectivity is equivalent to
Pareto-optimality. -/
theorem IsStrategyProof.surjective_iff_isParetoOptimal [Finite ι] [Nonempty ι]
    (hT : W.graph.IsTree) (hf : f.IsStrategyProof) :
    Function.Surjective f ↔ f.IsParetoOptimal :=
  ⟨fun hs => hf.isParetoOptimal_of_isUnanimous hT (hf.isUnanimous_of_surjective hs),
    fun hPO => (hPO.isUnanimous hT).surjective⟩

/-- Tree generalization of Lemma 10.1 ([SchummerVohra2007], §10.2, pp. 245–246): for a
strategy-proof rule on ordinal tree-single-peaked preferences, unanimity is equivalent to
Pareto-optimality. -/
theorem IsStrategyProof.isUnanimous_iff_isParetoOptimal [Finite ι] [Nonempty ι]
    (hT : W.graph.IsTree) (hf : f.IsStrategyProof) :
    f.IsUnanimous ↔ f.IsParetoOptimal :=
  ⟨hf.isParetoOptimal_of_isUnanimous hT, IsParetoOptimal.isUnanimous hT⟩

/-! ### Closed convex option sets and the tree peaks-only theorem -/

/-- Under strategy-proofness alone (without surjectivity), every single-agent option set on a
finite tree metric graph is closed. -/
theorem IsStrategyProof.isClosed_optionSet (hT : W.graph.IsTree) (hf : f.IsStrategyProof)
    (P : Profile W ι) (i : ι) : IsClosed (f.optionSet P i) := by
  classical
  let _ := Fintype.ofFinite V
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hz_not
  let piece (v : V) : Set (MetricGraph W) :=
    f.optionSet P i ∩ if (vertex v : MetricGraph W) = z then ∅ else branch z (vertex v)
  have hcov : f.optionSet P i = ⋃ v ∈ (Finset.univ : Finset V), piece v := by
    ext x
    simp only [Set.mem_iUnion₂, Finset.mem_univ, piece, Set.mem_inter_iff]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx, _⟩ => hx⟩
    have hxz : x ≠ z := fun h => hz_not (h ▸ hx)
    obtain ⟨v, hvz, hxv⟩ := exists_vertex_branch_of_ne hT hxz
    exact ⟨v, trivial, hx, by rw [ite_eq_right hvz]; exact hxv⟩
  have hcl_biUnion : ∀ s : Finset V,
      closure (⋃ v ∈ s, piece v) = ⋃ v ∈ s, closure (piece v) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, closure_union, ih]
  rw [hcov, hcl_biUnion] at hz
  obtain ⟨v, _, hv_cl⟩ := Set.mem_iUnion₂.mp hz
  dsimp only [piece] at hv_cl
  by_cases hvz : (vertex v : MetricGraph W) = z
  · simp [hvz] at hv_cl
  rw [ite_eq_right hvz] at hv_cl
  let C : Set (MetricGraph W) := insert z (branch z (vertex v))
  let R : Preference W := Preference.preferStar z C (star_insert_branch hT z (vertex v))
  let w : MetricGraph W := f (Function.update P i R)
  have hw_opt : w ∈ f.optionSet P i := (mem_optionSet_iff_update P i w).mpr ⟨R, rfl⟩
  have hopt_upd : ∀ {y : MetricGraph W}, y ∈ f.optionSet P i → R.AtLeast w y := by
    rintro y ⟨Q, hQ, rfl⟩
    have h := hf (Function.update P i R) Q i fun j hji => by
      rw [Function.update_of_ne hji, hQ j hji]
    simpa only [Function.update_self] using h
  have hw_ne_z : w ≠ z := fun h => hz_not (h ▸ hw_opt)
  have hdw_pos : 0 < dist z w := dist_pos.mpr hw_ne_z.symm
  obtain ⟨y, ⟨hy_opt, hy_br⟩, hy_lt⟩ := Metric.mem_closure_iff.mp hv_cl (dist z w) hdw_pos
  have hy_C : y ∈ C := Or.inr hy_br
  have hw_le : dist z w ≤ dist z y :=
    Preference.preferStar_dist_le_of_atLeast hy_C (hopt_upd hy_opt)
  linarith

/-- For a strategy-proof surjective rule on ordinal tree-single-peaked preferences, every
single-agent option set is geodesically convex (`SimpleGraph.MetricGraph.IsConvex`). -/
theorem IsStrategyProof.isConvex_optionSet [Finite ι] (hT : W.graph.IsTree)
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) (P : Profile W ι) (i : ι) :
    IsConvex (f.optionSet P i) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hPO : f.IsParetoOptimal := (hf.surjective_iff_isParetoOptimal hT).mp hsurj
  intro a b ha hb z hz
  by_cases hza : z = a
  · exact hza ▸ ha
  by_cases hzb : z = b
  · exact hzb ▸ hb
  let C_L : Set (MetricGraph W) := (branch z b)ᶜ
  let C_R : Set (MetricGraph W) := insert z (branch z b)
  let R_L : Preference W := Preference.preferStar z C_L (star_compl_branch hT z b)
  let R_R : Preference W := Preference.preferStar z C_R (star_insert_branch hT z b)
  let P_L : Profile W ι := Function.update P i R_L
  let P_R : Profile W ι := Function.update P i R_R
  have hopt_upd : ∀ {R' : Preference W} {y : MetricGraph W}, y ∈ f.optionSet P i →
      R'.AtLeast (f (Function.update P i R')) y := by
    rintro R' y ⟨Q, hQ, rfl⟩
    have h := hf (Function.update P i R') Q i fun j hji => by
      rw [Function.update_of_ne hji, hQ j hji]
    simpa only [Function.update_self] using h
  have ha_CL : a ∈ C_L := fun ha_br =>
    Set.disjoint_left.mp (branch_disjoint_of_mem_interval hT hz)
      (mem_branch_self (Ne.symm hza)) ha_br
  have hb_CR : b ∈ C_R := Or.inr (mem_branch_self (Ne.symm hzb))
  have hfPL_CL : f P_L ∈ C_L := Preference.preferStar_mem_of_atLeast ha_CL (hopt_upd ha)
  have hfPR_CR : f P_R ∈ C_R := Preference.preferStar_mem_of_atLeast hb_CR (hopt_upd hb)
  by_cases hEq : f P_R = z
  · exact (mem_optionSet_iff_update P i z).mpr ⟨R_R, hEq⟩
  exfalso
  set xR := f P_R
  have hxR_br : xR ∈ branch z b := hfPR_CR.resolve_left hEq
  let R'_R : Preference W := Preference.preferStar z (interval z xR) (star_interval hT z xR)
  let Q_L : Profile W ι := fun j => if j = i ∨ (P j).peak ∈ C_L then R_L else P j
  let Q_R : Profile W ι :=
    fun j => if j = i then R_R else if (P j).peak ∈ C_L then R'_R else P j
  have hfQL_CL : f Q_L ∈ C_L := Function.update_induction (x := P_L) (y := Q_L)
    (P := fun R => f R ∈ C_L) hfPL_CL fun R _ hR j hjP hjne => by
    have hj_cond : j = i ∨ (P j).peak ∈ C_L := by_contra fun hnot => hjne <| by
      rw [hjP]
      dsimp only [P_L, Q_L]
      rw [Function.update_of_ne fun h => hnot (.inl h), ite_eq_right hnot]
    have hQLj : Q_L j = R_L := ite_eq_left hj_cond
    have hsp : R_L.AtLeast (f (Function.update R j (Q_L j))) (f R) :=
      Eq.mp (congrArg (fun S : Preference W => S.AtLeast _ _) hQLj)
        (hf.atLeast_update_rev R j (Q_L j))
    exact Preference.preferStar_mem_of_atLeast hR hsp
  have hfQL_CR : f Q_L ∈ C_R := by
    by_contra hnot
    have hw_ne : z ≠ f Q_L := fun h => hnot (Or.inl h.symm)
    refine (isParetoOptimal_iff_no_branch_all_peaks hT).mp hPO Q_L z hw_ne fun j => ?_
    have hj_CR : (Q_L j).peak ∈ C_R := by
      dsimp only [Q_L]
      split_ifs with hc
      · exact Or.inl (Preference.preferStar_peak _ _ _)
      · push Not at hc
        exact Or.inr (Classical.not_not.mp hc.2)
    intro hmem
    exact hnot (star_insert_branch hT z b (Q_L j).peak hj_CR hmem)
  have hfQL_eq_z : f Q_L = z := hfQL_CR.resolve_right hfQL_CL
  have hfQR_eq_z : f Q_R = z := hf.eq_of_update_comparisons hfQL_eq_z fun j hjne y _ h => by
    have hpeak : (Q_R j).peak = z := by
      dsimp only [Q_L, Q_R] at hjne ⊢
      by_cases hji : j = i
      · simp [hji, R_R]
      · by_cases hCL : (P j).peak ∈ C_L
        · simp [hji, hCL, R'_R]
        · exact absurd (by simp [hji, hCL]) hjne
    exact ((Q_R j).eq_peak_of_atLeast_peak (hpeak.symm ▸ h)).trans hpeak
  have hfQR_eq_xR : f Q_R = xR := hf.eq_of_update_comparisons (P := P_R) (Q := Q_R) rfl
    fun j hjne y hsp1 hsp2 => by
      have hji : j ≠ i := fun h => hjne <| by subst h; simp [P_R, Q_R]
      have hCL : (P j).peak ∈ C_L := by_contra fun hnot => hjne <| by
        dsimp only [P_R, Q_R]
        rw [Function.update_of_ne hji, ite_eq_right hji, ite_eq_right hnot]
      rw [show P_R j = P j from Function.update_of_ne hji _ _] at hsp1
      rw [show Q_R j = R'_R from by
        dsimp only [Q_R]; rw [ite_eq_right hji, ite_eq_left hCL]] at hsp2
      have hy_int : y ∈ interval z xR :=
        Preference.preferStar_mem_of_atLeast (right_mem_interval z xR) hsp2
      have hz_pj_xR : z ∈ interval (P j).peak xR := by
        have hnot_br : (P j).peak ∉ branch z xR := by
          rw [branch_eq_of_mem hT hxR_br]
          exact hCL
        simpa only [branch, Set.mem_ofPred_eq, Classical.not_not, interval_comm xR] using hnot_br
      by_contra hyne
      have hy_pj : y ∈ interval (P j).peak xR :=
        interval_subset_of_mem hT hz_pj_xR (right_mem_interval _ _) hy_int
      exact (P j).prefers_of_mem_interval hy_pj hyne hsp1
  exact hEq (hfQR_eq_xR.symm.trans hfQR_eq_z)

/-- For a strategy-proof surjective rule on ordinal tree-single-peaked preferences, the outcome at
`P` is the metric gate of agent `i`'s peak in agent `i`'s option set. -/
theorem IsStrategyProof.apply_eq_gate_optionSet [Finite ι] (hT : W.graph.IsTree)
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) (P : Profile W ι) (i : ι) :
    f P = gate (f.optionSet P i) (P i).peak := by
  have hconv := hf.isConvex_optionSet hT hsurj P i
  have hcl := hf.isClosed_optionSet hT P i
  have hfP_mem : f P ∈ f.optionSet P i := ⟨P, fun _ _ => rfl, rfl⟩
  have hg_mem : gate (f.optionSet P i) (P i).peak ∈ f.optionSet P i :=
    hconv.gate_mem hT hcl ⟨f P, hfP_mem⟩ (P i).peak
  have hg_int : gate (f.optionSet P i) (P i).peak ∈ interval (P i).peak (f P) :=
    hconv.gate_mem_interval hT hcl (P i).peak hfP_mem
  by_contra hne
  exact (P i).prefers_of_mem_interval hg_int (Ne.symm hne)
    (hf.atLeast_of_mem_optionSet P i hg_mem)

/-- **Tree peaks-only theorem**: every strategy-proof surjective rule on ordinal tree-single-peaked
preferences depends only on the profile of peaks. -/
theorem IsStrategyProof.isPeaksOnly_of_surjective [Finite ι] (hT : W.graph.IsTree)
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) : f.IsPeaksOnly := by
  classical
  intro P Q hpeaks
  symm
  refine Function.update_induction (P := fun R => f R = f P) rfl ?_
  intro R hR_eq hRec i _ _
  have hopt : f.optionSet (Function.update R i (Q i)) i = f.optionSet R i := by
    ext x
    rw [mem_optionSet_iff_update, mem_optionSet_iff_update]
    simp only [Function.update_idem]
  have hpk : (Function.update R i (Q i) i).peak = (R i).peak := by
    rw [Function.update_self]
    rcases hR_eq i with hRi | hRi
    · rw [hRi, hpeaks i]
    · rw [hRi]
  rw [hf.apply_eq_gate_optionSet hT hsurj (Function.update R i (Q i)) i, hopt, hpk,
    ← hf.apply_eq_gate_optionSet hT hsurj R i, hRec]

end Rule

/-! ### Full ordinal `TreeEMVS` and Exercise 10.5 (`ThreeLeafScheme`) characterizations -/

section Characterization

variable {V : Type*} {W : WeightedGraph V} [Finite V] [Nonempty V]

/-- Lifts a `TreeEMVS W ι` to a peaks-only rule on ordinal tree-single-peaked preferences. -/
noncomputable def ofTreeEMVS {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hT : W.graph.IsTree) (E : TreeEMVS W ι) : Rule W ι :=
  fun P => E.eval hT (fun i => (P i).peak)

@[simp] theorem ofTreeEMVS_apply {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hT : W.graph.IsTree) (E : TreeEMVS W ι) (P : Profile W ι) :
    ofTreeEMVS hT E P = E.eval hT (fun i => (P i).peak) := by rfl

/-- Lifts a `ThreeLeafScheme T` to an anonymous `3`-agent rule on ordinal tree-single-peaked
preferences ([SchummerVohra2007], Exercise 10.5, p. 265). -/
noncomputable def ofThreeLeafScheme {T : Tripod W} (hT : W.graph.IsTree) (P : ThreeLeafScheme T) :
    Rule W (Fin 3) :=
  fun prof => P.eval hT (fun i => (prof i).peak)

@[simp] theorem ofThreeLeafScheme_apply {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) (prof : Profile W (Fin 3)) :
    ofThreeLeafScheme hT P prof = P.eval hT (fun i => (prof i).peak) := by rfl

theorem ofTreeEMVS_isPeaksOnly {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hT : W.graph.IsTree) (E : TreeEMVS W ι) :
    (ofTreeEMVS hT E).IsPeaksOnly := fun _ _ hpeaks => by
  simp only [ofTreeEMVS, funext hpeaks]

theorem ofTreeEMVS_surjective {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hT : W.graph.IsTree) (E : TreeEMVS W ι) :
    Function.Surjective (ofTreeEMVS hT E) := fun y =>
  ⟨fun _ => Preference.symmetric y, by
    simp only [ofTreeEMVS, Preference.symmetric_peak, E.eval_const]⟩

/-- Every `TreeEMVS` lifts to a strongly group strategy-proof rule on the full ordinal domain of
tree-single-peaked preferences. -/
theorem ofTreeEMVS_isGroupStrategyProof {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hT : W.graph.IsTree) (E : TreeEMVS W ι) :
    (ofTreeEMVS hT E).IsGroupStrategyProof := by
  classical
  rintro P Q A hPQ ⟨hle, i₀, _, hlt⟩
  let p : ι → MetricGraph W := fun i => (P i).peak
  let q : ι → MetricGraph W := fun i => (Q i).peak
  let y : MetricGraph W := E.eval hT p
  let y' : MetricGraph W := E.eval hT q
  have hlt' : (P i₀).Prefers y' y := hlt
  have hle' : ∀ i ∈ A, (P i).AtLeast y' y := hle
  have hne : y ≠ y' := fun heq => (P i₀).prefers_irrefl _ (heq ▸ hlt')
  have hA_sub : ∀ i ∈ A, p i ∈ branch y y' := fun i hi => by
    by_contra hnot
    simp only [branch, Set.mem_ofPred_eq, Classical.not_not] at hnot
    exact (P i).prefers_of_mem_interval (interval_comm y' (p i) ▸ hnot) hne (hle' i hi)
  let S : Finset ι := Finset.univ.filter fun i => p i ∈ branch y y'
  let S' : Finset ι := Finset.univ.filter fun i => q i ∈ branch y' y
  have hnot : ¬ E.win y y' S :=
    ((E.eval_eq_iff hT p y).mp rfl) y' hne.symm S fun i => by simp [S]
  have hsub : Sᶜ ⊆ S' := fun i hi => by
    rw [Finset.mem_compl, Finset.mem_filter] at hi
    have hpi : p i ∉ branch y y' := fun hm => hi ⟨Finset.mem_univ i, hm⟩
    have hiA : i ∉ A := fun hA => hpi (hA_sub i hA)
    have hqi : q i = p i := by simp only [p, q, hPQ i hiA]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hqi ▸ branch_symm hne hpi⟩
  exact ((E.eval_eq_iff hT q y').mp rfl) y hne S' (fun i => by simp [S'])
    (E.mono hne hsub (E.duality hne hnot))

theorem ofTreeEMVS_isStrategyProof {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (hT : W.graph.IsTree) (E : TreeEMVS W ι) :
    (ofTreeEMVS hT E).IsStrategyProof :=
  (ofTreeEMVS_isGroupStrategyProof hT E).isStrategyProof

omit [Nonempty V] in
private lemma symmetricRestrict_spec {ι : Type*} [Finite ι] [DecidableEq ι]
    [MeasurableSpace (MetricGraph W)] [OpensMeasurableSpace (MetricGraph W)]
    (hT : W.graph.IsTree) {f : Rule W ι}
    (hf_sp : f.IsStrategyProof) (hf_onto : Function.Surjective f) :
    (∀ P : Profile W ι, f P = f (fun i => Preference.symmetric (P i).peak)) ∧
    (Mechanism.deterministic fun x : ι → MetricGraph W =>
      f (fun i => Preference.symmetric (x i))).IsStrategyProof ∧
    Function.Surjective (fun x : ι → MetricGraph W =>
      f (fun i => Preference.symmetric (x i))) := by
  have hg_eq : ∀ P : Profile W ι, f P = f (fun i => Preference.symmetric (P i).peak) := fun P =>
    hf_sp.isPeaksOnly_of_surjective hT hf_onto P (fun i => Preference.symmetric (P i).peak)
      fun i => (Preference.symmetric_peak (P i).peak).symm
  refine ⟨hg_eq, (Mechanism.isStrategyProof_deterministic_iff _).mpr fun x i z => ?_,
    fun y => let ⟨P, hP⟩ := hf_onto y; ⟨fun i => (P i).peak, (hg_eq P).symm.trans hP⟩⟩
  have hsp := hf_sp.atLeast_update (fun j => Preference.symmetric (x j)) i (Preference.symmetric z)
  rw [show Function.update (fun j => Preference.symmetric (x j)) i (Preference.symmetric z) =
    fun j => Preference.symmetric (Function.update x i z j) from
      funext fun j => (Function.apply_update (fun _ => Preference.symmetric) x i z j).symm] at hsp
  simpa only [Preference.symmetric_atLeast_iff, _root_.dist_comm] using hsp

/-- **Ordinal tree characterization** (lifting [SchummerVohra2002], Theorem 1, to ordinal
tree-single-peaked preferences): on any finite tree metric graph `MetricGraph W` (`W.graph.IsTree`),
a rule on ordinal single-peaked preferences is strategy-proof and surjective if and only if it is
the lift of a `TreeEMVS W ι`. -/
theorem isStrategyProof_and_surjective_iff_exists_treeEMVS {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (hT : W.graph.IsTree) (f : Rule W ι) :
    (f.IsStrategyProof ∧ Function.Surjective f) ↔
      ∃ E : TreeEMVS W ι, f = ofTreeEMVS hT E := by
  constructor
  · rintro ⟨hf_sp, hf_onto⟩
    let _ : MeasurableSpace (MetricGraph W) := borel (MetricGraph W)
    have _ : OpensMeasurableSpace (MetricGraph W) := ⟨le_rfl⟩
    obtain ⟨hg_eq, hg_sp, hg_onto⟩ := symmetricRestrict_spec hT hf_sp hf_onto
    obtain ⟨E, hE⟩ :=
      (FacilityLocation.isStrategyProof_and_surjective_iff_exists_treeEMVS hT _).mp
        ⟨hg_sp, hg_onto⟩
    exact ⟨E, funext fun P => (hg_eq P).trans (congrFun hE (fun i => (P i).peak))⟩
  · rintro ⟨E, rfl⟩
    exact ⟨ofTreeEMVS_isStrategyProof hT E, ofTreeEMVS_surjective hT E⟩

/-- Every strategy-proof, surjective rule on ordinal tree-single-peaked preferences is
automatically strongly group strategy-proof. -/
theorem isGroupStrategyProof_of_isStrategyProof_of_surjective {ι : Type*} [Finite ι] [Nonempty ι]
    (hT : W.graph.IsTree) {f : Rule W ι}
    (hf_sp : f.IsStrategyProof) (hf_onto : Function.Surjective f) :
    f.IsGroupStrategyProof := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨E, rfl⟩ :=
    (isStrategyProof_and_surjective_iff_exists_treeEMVS hT f).mp ⟨hf_sp, hf_onto⟩
  exact ofTreeEMVS_isGroupStrategyProof hT E

theorem ofThreeLeafScheme_isGroupStrategyProof {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) : (ofThreeLeafScheme hT P).IsGroupStrategyProof := by
  let _ : MeasurableSpace (MetricGraph W) := borel (MetricGraph W)
  have _ : OpensMeasurableSpace (MetricGraph W) := ⟨le_rfl⟩
  obtain ⟨E, hE⟩ :=
    (FacilityLocation.isStrategyProof_and_surjective_iff_exists_treeEMVS hT (P.eval hT)).mp
      ⟨P.eval_isStrategyProof hT, P.eval_surjective hT⟩
  have hEq : ofThreeLeafScheme hT P = ofTreeEMVS hT E :=
    funext fun prof => congrFun hE (fun i => (prof i).peak)
  exact hEq ▸ ofTreeEMVS_isGroupStrategyProof hT E

theorem ofThreeLeafScheme_isStrategyProof {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) : (ofThreeLeafScheme hT P).IsStrategyProof :=
  (ofThreeLeafScheme_isGroupStrategyProof hT P).isStrategyProof

theorem ofThreeLeafScheme_surjective {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) : Function.Surjective (ofThreeLeafScheme hT P) := fun y => by
  obtain ⟨x, hx⟩ := P.eval_surjective hT y
  exact ⟨fun i => Preference.symmetric (x i), by simpa only [ofThreeLeafScheme,
    Preference.symmetric_peak] using hx⟩

theorem ofThreeLeafScheme_isAnonymous {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) : (ofThreeLeafScheme hT P).IsAnonymous := fun σ prof =>
  P.eval_isAnonymous hT σ (fun i => (prof i).peak)

/-- **Exercise 10.5** ([SchummerVohra2007], p. 265): on a `3`-leaved tree metric graph `T`
(`W.graph.IsTree`), a `3`-agent social choice rule on the full ordinal domain of tree-single-peaked
preferences is strategy-proof, surjective (onto), and anonymous if and only if it is the lift
`ofThreeLeafScheme hT P` of a `ThreeLeafScheme T` (which by `ThreeLeafScheme.dichotomy` is either a
single-leg two-phantom rule or a three-leg-cap rule). -/
theorem isStrategyProof_surjective_anonymous_iff_threeLeafScheme {T : Tripod W}
    (hT : W.graph.IsTree) (f : Rule W (Fin 3)) :
    (f.IsStrategyProof ∧ Function.Surjective f ∧ f.IsAnonymous) ↔
      ∃ P : ThreeLeafScheme T, f = ofThreeLeafScheme hT P := by
  constructor
  · rintro ⟨hf_sp, hf_onto, hf_anon⟩
    let _ : MeasurableSpace (MetricGraph W) := borel (MetricGraph W)
    have _ : OpensMeasurableSpace (MetricGraph W) := ⟨le_rfl⟩
    obtain ⟨hg_eq, hg_sp, hg_onto⟩ := symmetricRestrict_spec hT hf_sp hf_onto
    have hg_anon : FacilityLocation.IsAnonymous
        (fun x : Fin 3 → MetricGraph W => f (fun i => Preference.symmetric (x i))) := fun σ x => by
      simpa only [Function.comp_def] using hf_anon σ (fun i => Preference.symmetric (x i))
    obtain ⟨P, hP⟩ :=
      (FacilityLocation.isStrategyProof_surjective_anonymous_iff_threeLeafScheme hT T _).mp
        ⟨hg_sp, hg_onto, hg_anon⟩
    exact ⟨P, funext fun prof => (hg_eq prof).trans (congrFun hP (fun i => (prof i).peak))⟩
  · rintro ⟨P, rfl⟩
    exact ⟨ofThreeLeafScheme_isStrategyProof hT P, ofThreeLeafScheme_surjective hT P,
      ofThreeLeafScheme_isAnonymous hT P⟩

end Characterization

end Cslib.GameTheory.SocialChoice.SinglePeaked.Tree
