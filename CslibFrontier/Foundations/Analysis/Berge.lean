/-
Copyright (c) 2026 Matthew Doty, Nick L. Leppelmeier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty, Nick L. Leppelmeier
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Topology/Semicontinuity/Berge.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Semicontinuity.Hemicontinuity
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Berge's maximum theorem

This module proves **Berge's maximum theorem** ([Berge1963], Chapter VI; primary PDF unverified)
for a correspondence `Γ : X → Set Y` and an objective `u : X → Y → ℝ` between general
topological spaces `X` and `Y`. It reuses Mathlib's `UpperHemicontinuousOn`,
`LowerHemicontinuousOn`, `LowerSemicontinuousOn`, and `UpperSemicontinuousOn`
(`Mathlib.Topology.Semicontinuity.Hemicontinuity` and `Mathlib.Topology.Semicontinuity.Defs`).
Unlike `[Berge1963]`'s Hausdorff convention on compact sets, the theorems here hold for arbitrary
`[TopologicalSpace X]` and `[TopologicalSpace Y]` with `u` continuous on
`{p | p.1 ∈ s ∧ p.2 ∈ Γ p.1}`.

## Main definitions

* `Cslib.Berge.maxValue`: the value function `x ↦ sSup (u x '' Γ x)` (which agrees with the
  maximum on nonempty bounded-above fibers and evaluates to `0` if empty or unbounded above).
* `Cslib.Berge.argmaxSet`: the maximizer correspondence `x ↦ {y ∈ Γ x | ∀ z ∈ Γ x, u x z ≤ u x y}`.

## Main results

* `Cslib.Berge.continuousOn_maxValue`: continuity of `maxValue Γ u` on `s`.
* `Cslib.Berge.upperHemicontinuousOn_argmaxSet`: upper hemicontinuity of `argmaxSet Γ u` on `s`.
* `Cslib.Berge.continuousOn_of_argmaxSet_singleton`: continuity of any single-valued selection
  from `argmaxSet Γ u`.
* `Cslib.Berge.convex_argmaxSet`, `Cslib.Berge.subsingleton_argmaxSet_of_strictQuasiconcaveOn`,
  `Cslib.Berge.exists_unique_continuousOn_argmaxSet`: convexity under quasiconcavity and unique
  continuous selection under strict quasiconcavity on convex constraint sets.
* `Cslib.Berge.isClosed_graph_of_upperHemicontinuousOn`,
  `Cslib.Berge.upperHemicontinuousOn_of_isClosed_graph`: closed-graph and upper-hemicontinuity
  equivalences for correspondences.
* `Cslib.Berge.isClosed_graph_argmaxSet_const`: closed graph of the maximizer correspondence over
  a fixed closed constraint set.
* `Cslib.Berge.upperHemicontinuousOn_image`, `Cslib.Berge.upperHemicontinuousOn_prod`,
  `Cslib.Berge.upperHemicontinuousOn_pi`: closure of `UpperHemicontinuousOn` under continuous
  images, compact-valued binary products, and compact-valued finite products.

## References

* [C. Berge, *Topological Spaces*][Berge1963] (primary PDF unverified)
-/

public section

namespace Cslib.Berge

open Set Filter Topology

section Definitions

variable {X Y : Type*}

/-- The optimal value `sup_{y ∈ Γ x} u x y` of `u` over `Γ x`. In `ℝ`, `sSup` agrees with the
supremum on nonempty bounded-above fibers and evaluates to `0` when empty or unbounded above. -/
@[expose] noncomputable def maxValue (Γ : X → Set Y) (u : X → Y → ℝ) (x : X) : ℝ :=
  sSup (u x '' Γ x)

/-- The set of maximizers `{y ∈ Γ x | ∀ z ∈ Γ x, u x z ≤ u x y}` of `u` over `Γ x`. -/
@[expose] def argmaxSet (Γ : X → Set Y) (u : X → Y → ℝ) (x : X) : Set Y :=
  {y ∈ Γ x | ∀ z ∈ Γ x, u x z ≤ u x y}

@[simp] theorem mem_argmaxSet {Γ : X → Set Y} {u : X → Y → ℝ} {x : X} {y : Y} :
    y ∈ argmaxSet Γ u x ↔ y ∈ Γ x ∧ ∀ z ∈ Γ x, u x z ≤ u x y :=
  Iff.rfl

theorem argmaxSet_subset {Γ : X → Set Y} {u : X → Y → ℝ} {x : X} :
    argmaxSet Γ u x ⊆ Γ x :=
  fun _ hy => hy.1

theorem maxValue_eq_of_mem_argmaxSet {Γ : X → Set Y} {u : X → Y → ℝ} {x : X} {y : Y}
    (hy : y ∈ argmaxSet Γ u x) : u x y = maxValue Γ u x :=
  (IsGreatest.csSup_eq (s := u x '' Γ x)
    ⟨⟨y, hy.1, rfl⟩, fun _ ⟨z, hz, hzx⟩ => hzx ▸ hy.2 z hz⟩).symm

end Definitions

section Fiber

variable {X Y : Type*} [TopologicalSpace Y] {Γ : X → Set Y} {u : X → Y → ℝ}

/-- Any feasible value `u x y` (`y ∈ Γ x`) is at most `maxValue Γ u x` when `Γ x` is compact and
`u x` is continuous on `Γ x`. -/
theorem le_maxValue_of_mem {x : X} (hcomp : IsCompact (Γ x))
    (hu : ContinuousOn (u x) (Γ x)) {y : Y} (hy : y ∈ Γ x) :
    u x y ≤ maxValue Γ u x :=
  le_csSup (hcomp.image_of_continuousOn hu).bddAbove ⟨y, hy, rfl⟩

/-- If `Γ x` is nonempty and compact and `u x` is continuous on `Γ x`, then `u x` attains its
maximum on `Γ x`. -/
theorem argmaxSet_nonempty {x : X} (hne : (Γ x).Nonempty) (hcomp : IsCompact (Γ x))
    (hu : ContinuousOn (u x) (Γ x)) : (argmaxSet Γ u x).Nonempty := by
  obtain ⟨y, hy, hmax⟩ := hcomp.exists_isMaxOn hne hu
  exact ⟨y, hy, fun z hz => hmax hz⟩

/-- Characterization of `argmaxSet` in terms of `maxValue` under compactness and continuity. -/
theorem mem_argmaxSet_iff {x : X} (hcomp : IsCompact (Γ x))
    (hu : ContinuousOn (u x) (Γ x)) {y : Y} (hy : y ∈ Γ x) :
    y ∈ argmaxSet Γ u x ↔ u x y = maxValue Γ u x :=
  ⟨maxValue_eq_of_mem_argmaxSet, fun heq => ⟨hy, fun _ hz =>
    heq ▸ le_maxValue_of_mem hcomp hu hz⟩⟩

/-- If `Γ x` is compact and `u x` is continuous on `Γ x`, then `argmaxSet Γ u x` is compact. -/
theorem argmaxSet_isCompact {x : X} (hcomp : IsCompact (Γ x)) (hu : ContinuousOn (u x) (Γ x)) :
    IsCompact (argmaxSet Γ u x) := by
  have : CompactSpace (Γ x) := isCompact_iff_compactSpace.mp hcomp
  convert ((isClosed_Ici (a := maxValue Γ u x)).preimage hu.domRestrict).isCompact.image
    continuous_subtypeVal
  ext y
  simp only [mem_image, mem_preimage, mem_Ici, Subtype.exists, exists_and_right, exists_eq_right]
  refine ⟨fun hy => ⟨hy.1, (maxValue_eq_of_mem_argmaxSet hy).ge⟩, fun ⟨hy, hge⟩ =>
    (mem_argmaxSet_iff hcomp hu hy).2 (le_antisymm (le_maxValue_of_mem hcomp hu hy) hge)⟩

end Fiber

section Topological

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {Γ : X → Set Y} {u : X → Y → ℝ} {s : Set X}

private theorem exists_open_nhds_lt_of_isCompact {K : Set Y} {x₀ : X} {b : ℝ}
    (hx₀ : x₀ ∈ s) (hK_sub : K ⊆ Γ x₀) (hK_comp : IsCompact K)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Γ p.1})
    (hb : ∀ y ∈ K, u x₀ y < b) :
    ∃ U V, IsOpen U ∧ IsOpen V ∧ x₀ ∈ U ∧ K ⊆ V ∧
      ∀ x ∈ U ∩ s, ∀ z ∈ V ∩ Γ x, u x z < b := by
  obtain ⟨T, hT, hTG⟩ := isOpen_induced_iff.mp ((isOpen_Iio (a := b)).preimage hu.domRestrict)
  have hsub : {x₀} ×ˢ K ⊆ T := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    rcases mem_singleton_iff.mp hx with rfl
    exact (Set.ext_iff.mp hTG ⟨(x, y), hx₀, hK_sub hy⟩).mpr (hb y hy)
  obtain ⟨U, V, hU, hV, hxU, hKV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK_comp hT hsub
  exact ⟨U, V, hU, hV, hxU rfl, hKV, fun x hx z hz =>
    (Set.ext_iff.mp hTG ⟨(x, z), hx.2, hz.2⟩).mp (hUV ⟨hx.1, hz.1⟩)⟩

/-- Lower semicontinuity of `maxValue` when `Γ` is lower hemicontinuous and `u` is continuous on
the graph of `Γ`. -/
theorem lowerSemicontinuousOn_maxValue
    (hne : ∀ x ∈ s, (Γ x).Nonempty) (hcomp : ∀ x ∈ s, IsCompact (Γ x))
    (hLHC : LowerHemicontinuousOn Γ s)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Γ p.1}) :
    LowerSemicontinuousOn (maxValue Γ u) s := by
  intro x₀ hx₀ a ha
  obtain ⟨y₀, hy₀⟩ := argmaxSet_nonempty (hne x₀ hx₀) (hcomp x₀ hx₀)
    (hu.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx₀, hy⟩)
  obtain ⟨T, hT, hp₀, hTW⟩ := mem_nhdsWithin.mp
    (hu (x₀, y₀) ⟨hx₀, hy₀.1⟩ (isOpen_Ioi.mem_nhds (maxValue_eq_of_mem_argmaxSet hy₀ ▸ ha)))
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := isOpen_prod_iff.mp hT x₀ y₀ hp₀
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU),
    lowerHemicontinuousWithinAt_iff.mp (hLHC x₀ hx₀) V hV ⟨y₀, hy₀.1, hyV⟩,
    self_mem_nhdsWithin] with x hxU' ⟨y, hyΓ, hyV'⟩ hxs
  exact (show a < u x y from hTW (a := (x, y)) ⟨hUV ⟨hxU', hyV'⟩, hxs, hyΓ⟩).trans_le
    (le_maxValue_of_mem (hcomp x hxs)
      (hu.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy' => ⟨hxs, hy'⟩) hyΓ)

/-- Upper semicontinuity of `maxValue` when `Γ` is compact-valued and upper hemicontinuous and `u`
is continuous on the graph of `Γ`. -/
theorem upperSemicontinuousOn_maxValue
    (hne : ∀ x ∈ s, (Γ x).Nonempty) (hcomp : ∀ x ∈ s, IsCompact (Γ x))
    (hUHC : UpperHemicontinuousOn Γ s)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Γ p.1}) :
    UpperSemicontinuousOn (maxValue Γ u) s := by
  intro x₀ hx₀ b hb
  have hu₀ : ContinuousOn (u x₀) (Γ x₀) :=
    hu.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx₀, hy⟩
  obtain ⟨U, V, hU, hV, hxU, hΓV, hUV⟩ := exists_open_nhds_lt_of_isCompact hx₀ Subset.rfl
    (hcomp x₀ hx₀) hu fun y hy => (le_maxValue_of_mem (hcomp x₀ hx₀) hu₀ hy).trans_lt hb
  filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU), hUHC.forall_isOpen x₀ hx₀ V hV hΓV,
    self_mem_nhdsWithin] with x hxU' hΓx hxs
  obtain ⟨z, hz⟩ := argmaxSet_nonempty (hne x hxs) (hcomp x hxs)
    (hu.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hxs, hy⟩)
  exact maxValue_eq_of_mem_argmaxSet hz ▸ hUV x ⟨hxU', hxs⟩ z ⟨hΓx hz.1, hz.1⟩

/-- **Berge's maximum theorem (value continuity)** ([Berge1963], Chapter VI; primary PDF
unverified): under nonempty compact values, upper and lower hemicontinuity of `Γ`, and joint
continuity of `u` on the graph of `Γ`, the value function `maxValue Γ u` is continuous on `s`. -/
theorem continuousOn_maxValue
    (hne : ∀ x ∈ s, (Γ x).Nonempty) (hcomp : ∀ x ∈ s, IsCompact (Γ x))
    (hUHC : UpperHemicontinuousOn Γ s) (hLHC : LowerHemicontinuousOn Γ s)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Γ p.1}) :
    ContinuousOn (maxValue Γ u) s :=
  continuousOn_iff_lower_upperSemicontinuousOn.mpr
    ⟨lowerSemicontinuousOn_maxValue hne hcomp hLHC hu,
      upperSemicontinuousOn_maxValue hne hcomp hUHC hu⟩

/-- **Berge's maximum theorem (correspondence upper hemicontinuity)** ([Berge1963], Chapter VI,
Section 3; primary PDF unverified): under the same hypotheses, the maximizer correspondence
`argmaxSet Γ u` is upper hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_argmaxSet
    (hne : ∀ x ∈ s, (Γ x).Nonempty) (hcomp : ∀ x ∈ s, IsCompact (Γ x))
    (hUHC : UpperHemicontinuousOn Γ s) (hLHC : LowerHemicontinuousOn Γ s)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Γ p.1}) :
    UpperHemicontinuousOn (argmaxSet Γ u) s := by
  refine .of_forall_isOpen fun x₀ hx₀ O hO hsub => ?_
  rcases (Γ x₀ \ O).eq_empty_or_nonempty with hK_empty | hK_ne
  · filter_upwards [hUHC.forall_isOpen x₀ hx₀ O hO (sdiff_eq_empty.mp hK_empty)] with x hx z hz
    exact hx hz.1
  · have hK_comp : IsCompact (Γ x₀ \ O) := (hcomp x₀ hx₀).inter_right hO.isClosed_compl
    have hu₀ : ContinuousOn (u x₀) (Γ x₀) :=
      hu.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx₀, hy⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hK_comp.exists_isMaxOn hK_ne (hu₀.mono sdiff_subset)
    have hy₀_lt : u x₀ y₀ < maxValue Γ u x₀ :=
      lt_of_le_of_ne (le_maxValue_of_mem (hcomp x₀ hx₀) hu₀ hy₀.1) fun heq =>
        hy₀.2 (hsub ((mem_argmaxSet_iff (hcomp x₀ hx₀) hu₀ hy₀.1).mpr heq))
    obtain ⟨U, W, hU, hW, hxU, hKW, hUW⟩ := exists_open_nhds_lt_of_isCompact
      (b := (u x₀ y₀ + maxValue Γ u x₀) / 2) hx₀ sdiff_subset hK_comp hu fun y hy =>
        (hmax hy).trans_lt (by linarith)
    have hΓ_sub : Γ x₀ ⊆ O ∪ W := fun y hy =>
      or_iff_not_imp_left.mpr fun hyO => hKW ⟨hy, hyO⟩
    filter_upwards [nhdsWithin_le_nhds (hU.mem_nhds hxU),
      lowerSemicontinuousOn_maxValue hne hcomp hLHC hu x₀ hx₀ ((u x₀ y₀ + maxValue Γ u x₀) / 2)
        (by linarith),
      hUHC.forall_isOpen x₀ hx₀ (O ∪ W) (hO.union hW) hΓ_sub,
      self_mem_nhdsWithin] with x hxU' hm hΓOW hxs z hz
    refine (hΓOW hz.1).resolve_right fun hzW => ?_
    linarith [hUW x ⟨hxU', hxs⟩ z ⟨hzW, hz.1⟩, maxValue_eq_of_mem_argmaxSet hz]

/-- If `argmaxSet Γ u x` is the singleton `{sel x}` on `s`, then `sel` is continuous on `s`. -/
theorem continuousOn_of_argmaxSet_singleton
    (hne : ∀ x ∈ s, (Γ x).Nonempty) (hcomp : ∀ x ∈ s, IsCompact (Γ x))
    (hUHC : UpperHemicontinuousOn Γ s) (hLHC : LowerHemicontinuousOn Γ s)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Γ p.1})
    {sel : X → Y} (hsing : ∀ x ∈ s, argmaxSet Γ u x = {sel x}) :
    ContinuousOn sel s := by
  refine upperHemicontinuousOn_singleton_iff.mp <| .of_forall_isOpen fun x₀ hx₀ O hO hsub => ?_
  filter_upwards [(upperHemicontinuousOn_argmaxSet hne hcomp hUHC hLHC hu).forall_isOpen x₀ hx₀ O hO
      (hsing x₀ hx₀ ▸ hsub), self_mem_nhdsWithin] with x hx hxs
  rwa [← hsing x hxs]

end Topological

section ClosedGraph

open Set Filter Topology

/-- If `s` is closed, every value `F x` (`x ∈ s`) is closed, and `F` is upper hemicontinuous on
`s` into a regular space `Y`, then the restricted graph `{(x, y) | x ∈ s ∧ y ∈ F x}` is closed. -/
theorem isClosed_graph_of_upperHemicontinuousOn
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [RegularSpace Y]
    {s : Set X} {F : X → Set Y}
    (hs : IsClosed s) (hF_closed : ∀ x ∈ s, IsClosed (F x))
    (hF_uhc : UpperHemicontinuousOn F s) :
    IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ F p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x₀, y₀⟩ hnot
  by_cases hx₀ : x₀ ∈ s
  · obtain ⟨V, hV, W, hW, hdisj⟩ :=
      Filter.disjoint_iff.mp (RegularSpace.regular (hF_closed x₀ hx₀) fun hy => hnot ⟨hx₀, hy⟩)
    obtain ⟨U, hU, hxU, hUV⟩ := mem_nhdsWithin.mp (hF_uhc x₀ hx₀ V hV)
    refine Filter.mem_of_superset (prod_mem_nhds (hU.mem_nhds hxU) hW) ?_
    rintro ⟨x, y⟩ ⟨hx, hy⟩ ⟨hxs, hyF⟩
    exact hdisj.notMem_of_mem_left (subset_of_mem_nhdsSet (hUV ⟨hx, hxs⟩) hyF) hy
  · refine Filter.mem_of_superset (prod_mem_nhds (hs.isOpen_compl.mem_nhds hx₀) univ_mem) ?_
    rintro ⟨x, _⟩ ⟨hx, _⟩ ⟨hxs, _⟩
    exact hx hxs

/-- A correspondence with closed graph over `s` taking values in a sequentially compact set `K`
is upper hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_of_isClosed_graph
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology X]
    {s : Set X} {K : Set Y} {F : X → Set Y}
    (hK : IsSeqCompact K) (hsub : ∀ x ∈ s, F x ⊆ K)
    (hgraph : IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ F p.1}) :
    UpperHemicontinuousOn F s :=
  upperHemicontinuousOn_iff_restrict.mp fun ⟨_, _⟩ =>
    UpperHemicontinuousAt.of_sequences (K := K) hK
      (Eventually.of_forall fun x => hsub x.val x.property) fun x hx _ hy _ hy₀ =>
        (hgraph.mem_of_tendsto ((continuousAt_subtypeVal.tendsto.comp hx).prodMk_nhds hy₀)
          (Eventually.of_forall fun n => ⟨(x n).property, hy n⟩)).2

/-- For a fixed closed constraint set `C` and an objective `u` continuous on `s ×ˢ C`, the
maximizer correspondence `argmaxSet (fun _ => C) u` has a closed graph over a closed set `s`. -/
theorem isClosed_graph_argmaxSet_const {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {C : Set Y} {u : X → Y → ℝ} (hs : IsClosed s) (hC : IsClosed C)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) (s ×ˢ C)) :
    IsClosed {p : X × Y | p.1 ∈ s ∧ p.2 ∈ argmaxSet (fun _ => C) u p.1} := by
  have hsC := hs.prod hC
  convert hsC.inter <| isClosed_biInter fun z hz =>
    ((hu.comp (continuous_fst.prodMk continuous_const).continuousOn
      fun _ (hp : _ ∈ s ×ˢ C) => ⟨hp.1, hz⟩).prodMk hu).preimage_isClosed_of_isClosed hsC
        (isClosed_le continuous_fst continuous_snd) using 1
  ext p
  simp only [mem_argmaxSet, mem_ofPred_eq, mem_inter_iff, mem_prod, mem_iInter₂, mem_preimage]
  grind

end ClosedGraph

section UHCClosure

/-- The continuous image `x ↦ g '' F x` of an upper hemicontinuous correspondence `F` on `s` is
upper hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_image {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {s : Set X} {F : X → Set Y}
    (hF : UpperHemicontinuousOn F s) {g : Y → Z} (hg : Continuous g) :
    UpperHemicontinuousOn (fun x => g '' F x) s := .of_forall_isOpen fun x hx U hU hsub => by
  filter_upwards [hF.forall_isOpen x hx (g ⁻¹' U) (hU.preimage hg) (image_subset_iff.mp hsub)]
    with _ hx'
  exact image_subset_iff.mpr hx'

/-- The binary product `x ↦ F x ×ˢ G x` of compact-valued upper hemicontinuous correspondences
`F` and `G` on `s` is upper hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_prod {X Y Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Z] {s : Set X} {F : X → Set Y} {G : X → Set Z}
    (hF_comp : ∀ x ∈ s, IsCompact (F x)) (hG_comp : ∀ x ∈ s, IsCompact (G x))
    (hF_uhc : UpperHemicontinuousOn F s) (hG_uhc : UpperHemicontinuousOn G s) :
    UpperHemicontinuousOn (fun x => F x ×ˢ G x) s := .of_forall_isOpen fun x hx W hW hsub => by
  obtain ⟨U, V, hU, hV, hFU, hGV, hUV⟩ :=
    generalized_tube_lemma (hF_comp x hx) (hG_comp x hx) hW hsub
  filter_upwards [hF_uhc.forall_isOpen x hx U hU hFU, hG_uhc.forall_isOpen x hx V hV hGV]
    with _ hxF hxG
  exact (prod_mono hxF hxG).trans hUV

/-- The finite product `x ↦ Set.univ.pi fun i => F i x` of compact-valued upper hemicontinuous
correspondences on `s` is upper hemicontinuous on `s`. -/
theorem upperHemicontinuousOn_pi {ι X : Type*} {Y : ι → Type*} [Finite ι]
    [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)]
    {s : Set X} {F : ∀ i, X → Set (Y i)}
    (hF_comp : ∀ i, ∀ x ∈ s, IsCompact (F i x))
    (hF_uhc : ∀ i, UpperHemicontinuousOn (F i) s) :
    UpperHemicontinuousOn (fun x => Set.univ.pi fun i => F i x) s := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    let φ := Equiv.piCongrLeft Y e
    have hφ : Continuous φ := continuous_pi fun i => by
      obtain ⟨j, rfl⟩ := e.surjective i
      simpa only [φ, Equiv.piCongrLeft_apply_apply] using continuous_apply j
    convert upperHemicontinuousOn_image
      (ih (fun j => hF_comp (e j)) (fun j => hF_uhc (e j))) hφ using 1
    ext x f
    rw [Equiv.image_eq_preimage_symm]
    simpa only [mem_preimage, mem_univ_pi, φ, Equiv.piCongrLeft_symm_apply,
      Equiv.symm_symm] using e.symm.forall_congr_left (p := fun i => f i ∈ F i x)
  | h_empty =>
    have hconst : (fun x => Set.univ.pi fun i : PEmpty => F i x) = fun _ => Set.univ := by
      ext x f
      simp
    rw [hconst]
    exact UpperHemicontinuousOn.const
  | h_option ih =>
    let g : Y none × (∀ j, Y (some j)) → ∀ i, Y i := fun p => Option.rec p.1 p.2
    have hg : Continuous g := continuous_pi fun
      | none => continuous_fst
      | some j => (continuous_apply j).comp continuous_snd
    convert upperHemicontinuousOn_image (upperHemicontinuousOn_prod (hF_comp none)
      (fun x hx => isCompact_univ_pi fun j => hF_comp (some j) x hx) (hF_uhc none)
      (ih (fun j => hF_comp (some j)) (fun j => hF_uhc (some j)))) hg using 1
    ext x f
    refine ⟨fun hf => ⟨(f none, fun j => f (some j)), ⟨hf none trivial, fun j _ => hf _ trivial⟩,
      funext fun | none => rfl | some _ => rfl⟩, ?_⟩
    rintro ⟨⟨y₀, yt⟩, ⟨hy₀, hyt⟩, rfl⟩ (none | j) _
    · exact hy₀
    · exact hyt j trivial

end UHCClosure

section Convex

/-- If `Γ x` is convex and `u x` is quasiconcave on `Γ x`, then `argmaxSet Γ u x` is convex. -/
theorem convex_argmaxSet {X Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {Γ : X → Set Y} {u : X → Y → ℝ} {x : X}
    (hconv : Convex ℝ (Γ x)) (hqc : QuasiconcaveOn ℝ (Γ x) (u x)) :
    Convex ℝ (argmaxSet Γ u x) :=
  fun _ hy₁ _ hy₂ _ _ ha hb hab => ⟨hconv hy₁.1 hy₂.1 ha hb hab, fun z hz =>
    (hqc (u x z) ⟨hy₁.1, hy₁.2 z hz⟩ ⟨hy₂.1, hy₂.2 z hz⟩ ha hb hab).2⟩

/-- If `Γ x` is convex and `u x` is strictly quasiconcave on `Γ x`, then `argmaxSet Γ u x`
contains at most one point. -/
theorem subsingleton_argmaxSet_of_strictQuasiconcaveOn
    {X Y : Type*} [AddCommMonoid Y] [Module ℝ Y]
    {Γ : X → Set Y} {u : X → Y → ℝ} {x : X}
    (hconv : Convex ℝ (Γ x))
    (hsqc : ∀ ⦃y₁ y₂ : Y⦄, y₁ ∈ Γ x → y₂ ∈ Γ x → y₁ ≠ y₂ →
      ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
        min (u x y₁) (u x y₂) < u x (a • y₁ + b • y₂)) :
    (argmaxSet Γ u x).Subsingleton := fun y₁ hy₁ y₂ hy₂ => by_contra fun hne => by
  have hmid := hconv hy₁.1 hy₂.1 (a := (1 / 2 : ℝ)) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  have hlt := hsqc hy₁.1 hy₂.1 hne (a := (1 / 2 : ℝ)) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
  linarith [lt_min (hlt.trans_le (hy₁.2 _ hmid)) (hlt.trans_le (hy₂.2 _ hmid))]

/-- Under Berge's hypotheses plus convex constraint sets and strict quasiconcavity of `u x` on
`Γ x`, `argmaxSet Γ u` admits a continuous unique maximizer selection on `s`. -/
theorem exists_unique_continuousOn_argmaxSet
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [AddCommMonoid Y] [Module ℝ Y]
    {Γ : X → Set Y} {u : X → Y → ℝ} {s : Set X}
    (hne : ∀ x ∈ s, (Γ x).Nonempty) (hcomp : ∀ x ∈ s, IsCompact (Γ x))
    (hconv : ∀ x ∈ s, Convex ℝ (Γ x))
    (hUHC : UpperHemicontinuousOn Γ s) (hLHC : LowerHemicontinuousOn Γ s)
    (hu : ContinuousOn (fun p : X × Y => u p.1 p.2) {p | p.1 ∈ s ∧ p.2 ∈ Γ p.1})
    (hsqc : ∀ x ∈ s, ∀ ⦃y₁ y₂ : Y⦄, y₁ ∈ Γ x → y₂ ∈ Γ x → y₁ ≠ y₂ →
      ∀ ⦃a b : ℝ⦄, 0 < a → 0 < b → a + b = 1 →
        min (u x y₁) (u x y₂) < u x (a • y₁ + b • y₂)) :
    ∃ sel : X → Y, ContinuousOn sel s ∧ ∀ x ∈ s, argmaxSet Γ u x = {sel x} := by
  classical
  let hne' : ∀ x ∈ s, (argmaxSet Γ u x).Nonempty := fun x hx =>
    argmaxSet_nonempty (hne x hx) (hcomp x hx)
      (hu.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hy => ⟨hx, hy⟩)
  let sel : X → Y := fun x => if hx : x ∈ s then (hne' x hx).some else 0
  have hsing : ∀ x ∈ s, argmaxSet Γ u x = {sel x} := fun x hx =>
    (subsingleton_argmaxSet_of_strictQuasiconcaveOn (hconv x hx) (hsqc x hx)).eq_singleton_of_mem
      (by simpa only [sel, hx, ↓reduceDIte] using (hne' x hx).some_mem)
  exact ⟨sel, continuousOn_of_argmaxSet_singleton hne hcomp hUHC hLHC hu hsing, hsing⟩

end Convex

end Cslib.Berge
