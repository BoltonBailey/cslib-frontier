/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Convex
public import CslibFrontier.GameTheory.Mechanism.FacilityLocation.ThreeLeafTree
public import CslibFrontier.GameTheory.SocialChoice.SinglePeaked.Core
import Mathlib.Tactic.Linarith

/-!
# Ordinal single-peaked social choice on tree metric graphs

This module develops the full ordinal domain of single-peaked preferences over a finite tree metric
graph `MetricGraph W` (`W.graph.IsTree`), closing the ordinal tree-single-peaked characterization
posed in [SchummerVohra2007], Exercise 10.5 (p. 265), and lifting the `TreeEMVS` characterization
of [SchummerVohra2002], Theorem 1 (and `ThreeLeafTree.lean`) from symmetric path-distance utilities
to arbitrary ordinal tree-single-peaked weak orders.

Building on the shared peaked-preference axioms and update-induction lemmas in
`CslibFrontier/GameTheory/SocialChoice/SinglePeaked/Core.lean`, each agent holds a
`PeakedRanking (MetricGraph W)` such that moving strictly along the unique shortest path toward
`peak` strictly improves preference (`y ∈ interval peak x → y ≠ x → y ≻ x`, matching
[SchummerVohra2007], Exercise 10.5, p. 265, with strict decrease as in §10.2, p. 245 footnote 4).

## Main definitions

* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.IsTreeSinglePeaked`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Preference`: an ordinal single-peaked weak order
  on `MetricGraph W` with its unique `peak`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Preference.symmetric`,
  `Preference.preferStar`: symmetric path-distance and star-shaped-set-prioritizing ordinal
  single-peaked preference constructors.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Profile`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.Rule`: profiles and social choice rules
  specializing `PeakedProfile` and `PeakedRule`.
* `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.ofTreeEMVS`,
  `Cslib.GameTheory.SocialChoice.SinglePeaked.Tree.ofThreeLeafScheme`: lifts of `TreeEMVS` and
  `ThreeLeafScheme` to ordinal tree-single-peaked rules.

## Main results

* `Tree.Rule.isParetoOptimal_iff_no_branch_all_peaks`,
  `Tree.Rule.isParetoOptimal_iff_isStrongParetoOptimal`: Pareto-optimality on trees characterizes
  outcomes with no branch containing all peaks, and coincides with strong Pareto-optimality.
* `Tree.Rule.IsStrategyProof.surjective_iff_isParetoOptimal`,
  `Tree.Rule.IsStrategyProof.isUnanimous_iff_isParetoOptimal`: tree generalization of Lemma 10.1
  ([SchummerVohra2007], §10.2, pp. 245–246, together with
  `PeakedRule.IsStrategyProof.surjective_iff_isUnanimous` in
  `CslibFrontier/GameTheory/SocialChoice/SinglePeaked/Core.lean`).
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

open SimpleGraph SimpleGraph.MetricGraph Cslib.ForMathlib.SimpleGraph.MetricGraph
open Cslib.GameTheory.FacilityLocation

namespace Cslib.GameTheory.SocialChoice.SinglePeaked

namespace Tree

/-! ### Ordinal single-peaked preferences on a tree metric graph -/

/-- The tree single-peakedness condition on `MetricGraph W` ([SchummerVohra2007], Exercise 10.5,
p. 265, with strict decrease away from the peak as in §10.2, p. 245 footnote 4): every point
strictly between `peak` and `x` along the unique geodesic is strictly preferred to `x`. -/
@[expose] def IsTreeSinglePeaked {V : Type*} (W : WeightedGraph V) [Finite V]
    (R : PeakedRanking (MetricGraph W)) : Prop :=
  ∀ {x y : MetricGraph W}, y ∈ interval R.peak x → y ≠ x → R.Prefers y x

/-- An ordinal **single-peaked preference** on a tree metric graph `MetricGraph W`
([SchummerVohra2007], Exercise 10.5, p. 265). -/
abbrev Preference {V : Type*} (W : WeightedGraph V) [Finite V] :=
  PeakedPreference (IsTreeSinglePeaked W)

end Tree

namespace PeakedPreference

variable {V : Type*} {W : WeightedGraph V} [Finite V]

/-- Moving strictly toward `R.peak` along a shortest path strictly improves preference. -/
theorem prefers_of_mem_interval (R : Tree.Preference W) {x y : MetricGraph W}
    (hy : y ∈ interval R.peak x) (hne : y ≠ x) : R.Prefers y x :=
  R.admissible hy hne

/-- Weak betweenness monotonicity ([SchummerVohra2007], Exercise 10.5, p. 265): any point `y` on
the shortest path between `R.peak` and `x` is weakly preferred to `x`. -/
theorem atLeast_of_mem_interval (R : Tree.Preference W) {x y : MetricGraph W}
    (hy : y ∈ interval R.peak x) : R.AtLeast y x := by
  by_cases h : y = x
  · subst h; exact R.refl _
  · exact R.atLeast_of_prefers (R.prefers_of_mem_interval hy h)

end PeakedPreference

namespace Tree

namespace Preference

variable {V : Type*} {W : WeightedGraph V} [Finite V]

private def mkOfInterval (ranking : WeakRanking (MetricGraph W)) (peak : MetricGraph W)
    (h : ∀ {x y : MetricGraph W}, y ∈ interval peak x → y ≠ x → ranking.Prefers y x) :
    Preference W where
  ranking := ranking
  peak := peak
  prefers_peak {x} hx := h (left_mem_interval peak x) hx.symm
  admissible := h

/-! ### Standard tree-single-peaked preference constructors -/

/-- The **symmetric** (path-distance) single-peaked preference with peak `p`: `x ⪰ y` iff
`dist x p ≤ dist y p`. -/
noncomputable def symmetric (p : MetricGraph W) : Preference W :=
  mkOfInterval (WeakRanking.ofPreorder fun x : MetricGraph W => dist x p) p
    fun {x y} hy hne => (WeakRanking.ofPreorder_prefers _).mpr <| by
      rw [mem_interval_iff, _root_.dist_comm p y, _root_.dist_comm p x] at hy
      linarith [dist_pos.mpr hne]

@[simp] theorem symmetric_peak (p : MetricGraph W) : (symmetric p).peak = p := by
  unfold symmetric mkOfInterval; rfl

@[simp] theorem symmetric_atLeast_iff (p x y : MetricGraph W) :
    (symmetric p).AtLeast x y ↔ dist x p ≤ dist y p :=
  WeakRanking.ofPreorder_atLeast _

@[simp] theorem symmetric_prefers_iff (p x y : MetricGraph W) :
    (symmetric p).Prefers x y ↔ dist x p < dist y p :=
  WeakRanking.ofPreorder_prefers _

instance : HasAllPeaks (IsTreeSinglePeaked W) :=
  ⟨fun p => ⟨symmetric p, symmetric_peak p⟩⟩

/-- An asymmetric ordinal single-peaked preference with peak `p` that ranks every point in a
star-shaped set `C` (satisfying `∀ x ∈ C, interval p x ⊆ C`) strictly above every point outside
`C`, ordered by path distance from `p` within each tier. -/
noncomputable def preferStar (p : MetricGraph W) (C : Set (MetricGraph W))
    (hC : ∀ x ∈ C, interval p x ⊆ C) : Preference W :=
  mkOfInterval ((symmetric p).ranking.toTopSet C) p fun hy hne =>
    WeakRanking.toTopSet_prefers_of_prefers _ (fun hx => hC _ hx hy)
      ((symmetric p).prefers_of_mem_interval hy hne)

@[simp] theorem preferStar_peak (p : MetricGraph W) (C : Set (MetricGraph W))
    (hC : ∀ x ∈ C, interval p x ⊆ C) : (preferStar p C hC).peak = p := by
  unfold preferStar mkOfInterval; rfl

theorem preferStar_prefers_of_mem_of_notMem {p : MetricGraph W} {C : Set (MetricGraph W)}
    {hC : ∀ x ∈ C, interval p x ⊆ C} {x y : MetricGraph W} (hx : x ∈ C) (hy : y ∉ C) :
    (preferStar p C hC).Prefers x y :=
  WeakRanking.toTopSet_prefers_of_mem_of_notMem _ hx hy

theorem preferStar_mem_of_atLeast {p : MetricGraph W} {C : Set (MetricGraph W)}
    {hC : ∀ x ∈ C, interval p x ⊆ C} {x y : MetricGraph W}
    (hy : y ∈ C) (hxy : (preferStar p C hC).AtLeast x y) : x ∈ C :=
  WeakRanking.toTopSet_mem_of_atLeast _ hy hxy

theorem preferStar_dist_le_of_atLeast {p : MetricGraph W} {C : Set (MetricGraph W)}
    {hC : ∀ x ∈ C, interval p x ⊆ C} {x y : MetricGraph W}
    (hy : y ∈ C) (hxy : (preferStar p C hC).AtLeast x y) : dist p x ≤ dist p y := by
  have h := ((symmetric p).ranking.toTopSet_atLeast_iff_of_mem
    (preferStar_mem_of_atLeast hy hxy) hy).mp hxy
  rw [_root_.dist_comm p x, _root_.dist_comm p y]
  exact (symmetric_atLeast_iff p x y).mp h

end Preference

/-! ### Profiles, rules, and tree geometry helpers -/

/-- A profile of ordinal tree-single-peaked preferences over `MetricGraph W`. -/
abbrev Profile {V : Type*} (W : WeightedGraph V) [Finite V] (ι : Type*) :=
  PeakedProfile ι (IsTreeSinglePeaked W)

/-- A social choice rule on ordinal tree-single-peaked profiles over `MetricGraph W`. -/
abbrev Rule {V : Type*} (W : WeightedGraph V) [Finite V] (ι : Type*) :=
  PeakedRule ι (IsTreeSinglePeaked W)

namespace Rule

variable {V : Type*} {W : WeightedGraph V} [Finite V] {ι : Type*} {f : Rule W ι}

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
  refine ⟨fun hPO P x ⟨hatLeast, i₀, hpref⟩ => ?_, PeakedRule.IsStrongParetoOptimal.isParetoOptimal⟩
  have hxne : x ≠ f P := fun h => (P i₀).prefers_irrefl (f P) (h ▸ hpref)
  refine (isParetoOptimal_iff_no_branch_all_peaks hT).mp hPO P x hxne fun i =>
    by_contra fun hnot => ?_
  simp only [branch, Set.mem_ofPred_eq, Classical.not_not] at hnot
  exact (P i).prefers_of_mem_interval (interval_comm x (P i).peak ▸ hnot) hxne.symm (hatLeast i)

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
strategy-proof rule on ordinal tree-single-peaked preferences, unanimity is equivalent to
Pareto-optimality. -/
theorem IsStrategyProof.isUnanimous_iff_isParetoOptimal [Finite ι] [Nonempty ι]
    (hT : W.graph.IsTree) (hf : f.IsStrategyProof) :
    f.IsUnanimous ↔ f.IsParetoOptimal :=
  ⟨IsStrategyProof.isParetoOptimal_of_isUnanimous hT hf, PeakedRule.IsParetoOptimal.isUnanimous⟩

/-- Tree generalization of Lemma 10.1 ([SchummerVohra2007], §10.2, pp. 245–246): for a
strategy-proof rule on ordinal tree-single-peaked preferences, surjectivity is equivalent to
Pareto-optimality. -/
theorem IsStrategyProof.surjective_iff_isParetoOptimal [Finite ι] [Nonempty ι]
    (hT : W.graph.IsTree) (hf : f.IsStrategyProof) :
    Function.Surjective f ↔ f.IsParetoOptimal :=
  hf.surjective_iff_isUnanimous.trans (IsStrategyProof.isUnanimous_iff_isParetoOptimal hT hf)

/-! ### Closed convex option sets and the tree peaks-only theorem -/

/-- Under strategy-proofness alone (without surjectivity), every single-agent option set on a
finite tree metric graph is closed. -/
theorem IsStrategyProof.isClosed_optionSet (hT : W.graph.IsTree) (hf : f.IsStrategyProof)
    (P : Profile W ι) (i : ι) : IsClosed (f.optionSet P i) := by
  classical
  rw [← closure_subset_iff_isClosed]
  intro z hz
  by_contra hz_not
  let piece (v : V) : Set (MetricGraph W) :=
    f.optionSet P i ∩ if (vertex v : MetricGraph W) = z then ∅ else branch z (vertex v)
  have hcov : f.optionSet P i = ⋃ v ∈ (Set.univ : Set V), piece v := by
    ext x
    simp only [Set.mem_iUnion₂, Set.mem_univ, piece, Set.mem_inter_iff]
    refine ⟨fun hx => ?_, fun ⟨_, _, hx, _⟩ => hx⟩
    have hxz : x ≠ z := fun h => hz_not (h ▸ hx)
    obtain ⟨v, hvz, hxv⟩ := exists_vertex_branch_of_ne hT hxz
    exact ⟨v, trivial, hx, by rw [ite_eq_right hvz]; exact hxv⟩
  rw [hcov, (Set.finite_univ (α := V)).closure_biUnion] at hz
  obtain ⟨v, _, hv_cl⟩ := Set.mem_iUnion₂.mp hz
  dsimp only [piece] at hv_cl
  by_cases hvz : (vertex v : MetricGraph W) = z
  · simp [hvz] at hv_cl
  rw [ite_eq_right hvz] at hv_cl
  let C : Set (MetricGraph W) := insert z (branch z (vertex v))
  let R : Preference W := Preference.preferStar z C (star_insert_branch hT z (vertex v))
  let w : MetricGraph W := f (Function.update P i R)
  have hw_opt : w ∈ f.optionSet P i := (f.mem_optionSet_iff_update P i w).mpr ⟨R, rfl⟩
  have hw_ne_z : w ≠ z := fun h => hz_not (h ▸ hw_opt)
  have hdw_pos : 0 < dist z w := dist_pos.mpr hw_ne_z.symm
  obtain ⟨y, ⟨hy_opt, hy_br⟩, hy_lt⟩ := Metric.mem_closure_iff.mp hv_cl (dist z w) hdw_pos
  have hw_le : dist z w ≤ dist z y :=
    Preference.preferStar_dist_le_of_atLeast (Or.inr hy_br)
      (hf.atLeast_update_of_mem_optionSet P i R hy_opt)
  linarith

/-- For a strategy-proof surjective rule on ordinal tree-single-peaked preferences, every
single-agent option set is geodesically convex
(`Cslib.ForMathlib.SimpleGraph.MetricGraph.IsConvex`). -/
theorem IsStrategyProof.isConvex_optionSet [Finite ι] (hT : W.graph.IsTree)
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) (P : Profile W ι) (i : ι) :
    IsConvex (f.optionSet P i) := by
  classical
  have : Nonempty ι := ⟨i⟩
  have hPO : f.IsParetoOptimal :=
    (IsStrategyProof.surjective_iff_isParetoOptimal hT hf).mp hsurj
  intro a b ha hb z hz
  by_cases hza : z = a
  · exact hza ▸ ha
  by_cases hzb : z = b
  · exact hzb ▸ hb
  let C_L : Set (MetricGraph W) := (branch z b)ᶜ
  let C_R : Set (MetricGraph W) := insert z (branch z b)
  let R_L : Preference W := Preference.preferStar z C_L (star_compl_branch hT z b)
  let R_R : Preference W := Preference.preferStar z C_R (star_insert_branch hT z b)
  have ha_CL : a ∈ C_L := fun ha_br =>
    Set.disjoint_left.mp (branch_disjoint_of_mem_interval hT hz)
      (mem_branch_self (Ne.symm hza)) ha_br
  have hb_CR : b ∈ C_R := Or.inr (mem_branch_self (Ne.symm hzb))
  refine hf.mem_optionSet_of_split P i z C_L R_L R_R (Preference.preferStar_peak _ _ _)
    (fun hy hxy => Preference.preferStar_mem_of_atLeast hy hxy)
    (Preference.preferStar_mem_of_atLeast ha_CL (hf.atLeast_update_of_mem_optionSet P i R_L ha))
    (fun Q_L hQ hfQL_CL => by
      by_contra hne
      refine (isParetoOptimal_iff_no_branch_all_peaks hT).mp hPO Q_L z (Ne.symm hne)
        fun j hmem => ?_
      have hj_CR : (Q_L j).peak ∈ C_R := by
        by_cases hc : j = i ∨ (P j).peak ∈ C_L
        · exact Or.inl (by rw [(hQ j).1 hc, Preference.preferStar_peak])
        · push Not at hc
          rw [(hQ j).2 hc.1 hc.2]
          exact Or.inr (Classical.not_not.mp hc.2)
      exact (fun h => hne (h.resolve_right hfQL_CL))
        (star_insert_branch hT z b (Q_L j).peak hj_CR hmem))
    (fun hne => by
      set xR := f (Function.update P i R_R)
      have hxR_br : xR ∈ branch z b :=
        (Preference.preferStar_mem_of_atLeast hb_CR
          (hf.atLeast_update_of_mem_optionSet P i R_R hb)).resolve_left hne
      refine ⟨Preference.preferStar z (interval z xR) (star_interval hT z xR),
        Preference.preferStar_peak _ _ _, fun j _ hCL y hsp1 hsp2 => by
          have hy_int : y ∈ interval z xR :=
            Preference.preferStar_mem_of_atLeast (right_mem_interval z xR) hsp2
          have hz_pj_xR : z ∈ interval (P j).peak xR := by
            have hnot_br : (P j).peak ∉ branch z xR := by
              rw [branch_eq_of_mem hT hxR_br]
              exact hCL
            simpa only [branch, Set.mem_ofPred_eq, Classical.not_not, interval_comm xR] using
              hnot_br
          by_contra hyne
          exact (P j).prefers_of_mem_interval
            (interval_subset_of_mem hT hz_pj_xR (right_mem_interval _ _) hy_int) hyne hsp1⟩)

/-- For a strategy-proof surjective rule on ordinal tree-single-peaked preferences, the outcome at
`P` is the metric gate of agent `i`'s peak in agent `i`'s option set. -/
theorem IsStrategyProof.apply_eq_gate_optionSet [Finite ι] (hT : W.graph.IsTree)
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) (P : Profile W ι) (i : ι) :
    f P = gate (f.optionSet P i) (P i).peak := by
  have hconv := IsStrategyProof.isConvex_optionSet hT hf hsurj P i
  have hcl := IsStrategyProof.isClosed_optionSet hT hf P i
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
    (hf : f.IsStrategyProof) (hsurj : Function.Surjective f) : f.IsPeaksOnly :=
  PeakedRule.isPeaksOnly_of_update_eq fun P i R' hpk => by
    rw [IsStrategyProof.apply_eq_gate_optionSet hT hf hsurj (Function.update P i R') i,
      f.optionSet_update_self P i R', Function.update_self, hpk,
      ← IsStrategyProof.apply_eq_gate_optionSet hT hf hsurj P i]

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
  have hpo := Rule.IsStrategyProof.isPeaksOnly_of_surjective hT hf_sp hf_onto
  refine ⟨hpo.eq_comp_embed Preference.symmetric Preference.symmetric_peak,
    (Mechanism.isStrategyProof_deterministic_iff _).mpr fun x i z => by
      simpa only [Preference.symmetric_atLeast_iff, _root_.dist_comm] using
        hf_sp.atLeast_comp_embed Preference.symmetric x i z,
    hpo.surjective_comp_embed hf_onto Preference.symmetric Preference.symmetric_peak⟩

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
    (P : ThreeLeafScheme T) : (ofThreeLeafScheme hT P).IsGroupStrategyProof :=
  ofTreeEMVS_isGroupStrategyProof hT (P.toTreeEMVS hT)

theorem ofThreeLeafScheme_isStrategyProof {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) : (ofThreeLeafScheme hT P).IsStrategyProof :=
  (ofThreeLeafScheme_isGroupStrategyProof hT P).isStrategyProof

theorem ofThreeLeafScheme_surjective {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) : Function.Surjective (ofThreeLeafScheme hT P) :=
  ofTreeEMVS_surjective hT (P.toTreeEMVS hT)

theorem ofThreeLeafScheme_isAnonymous {T : Tripod W} (hT : W.graph.IsTree)
    (P : ThreeLeafScheme T) : (ofThreeLeafScheme hT P).IsAnonymous := fun σ prof =>
  P.eval_isAnonymous hT σ (fun i => (prof i).peak)

/-- Distinct `ThreeLeafScheme` parameterizations induce distinct ordinal tree-single-peaked
rules. -/
theorem ofThreeLeafScheme_injective {T : Tripod W} (hT : W.graph.IsTree) :
    Function.Injective (ofThreeLeafScheme (T := T) hT) := fun _ _ h =>
  ThreeLeafScheme.eval_injective hT (funext fun x => by
    simpa only [ofThreeLeafScheme_apply, Preference.symmetric_peak] using
      congrFun h (fun i => Preference.symmetric (x i)))

/-- **Exercise 10.5** ([SchummerVohra2007], p. 265): on a `3`-leaved tree metric graph `T`
(`W.graph.IsTree`), a `3`-agent social choice rule on the full ordinal domain of tree-single-peaked
preferences is strategy-proof, surjective (onto), and anonymous if and only if it is the lift
`ofThreeLeafScheme hT P` of a unique `ThreeLeafScheme T` (which by `ThreeLeafScheme.dichotomy` is
either a single-leg two-phantom rule or a three-leg-cap rule). -/
theorem isStrategyProof_surjective_anonymous_iff_threeLeafScheme {T : Tripod W}
    (hT : W.graph.IsTree) (f : Rule W (Fin 3)) :
    (f.IsStrategyProof ∧ Function.Surjective f ∧ f.IsAnonymous) ↔
      ∃! P : ThreeLeafScheme T, f = ofThreeLeafScheme hT P := by
  constructor
  · rintro ⟨hf_sp, hf_onto, hf_anon⟩
    let _ : MeasurableSpace (MetricGraph W) := borel (MetricGraph W)
    have _ : OpensMeasurableSpace (MetricGraph W) := ⟨le_rfl⟩
    obtain ⟨hg_eq, hg_sp, hg_onto⟩ := symmetricRestrict_spec hT hf_sp hf_onto
    have hg_anon : FacilityLocation.IsAnonymous
        (fun x : Fin 3 → MetricGraph W => f (fun i => Preference.symmetric (x i))) := fun σ x => by
      simpa only [Function.comp_def] using hf_anon σ (fun i => Preference.symmetric (x i))
    obtain ⟨P, hP, _⟩ :=
      (FacilityLocation.isStrategyProof_surjective_anonymous_iff_threeLeafScheme hT T _).mp
        ⟨hg_sp, hg_onto, hg_anon⟩
    have hf_eq : f = ofThreeLeafScheme hT P :=
      funext fun prof => (hg_eq prof).trans (congrFun hP (fun i => (prof i).peak))
    exact ⟨P, hf_eq, fun Q hQ => ofThreeLeafScheme_injective hT (hQ.symm.trans hf_eq)⟩
  · rintro ⟨P, rfl, _⟩
    exact ⟨ofThreeLeafScheme_isStrategyProof hT P, ofThreeLeafScheme_surjective hT P,
      ofThreeLeafScheme_isAnonymous hT P⟩

end Characterization

end Tree

end Cslib.GameTheory.SocialChoice.SinglePeaked
