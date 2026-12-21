/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/MetricGraph/CycleDarts.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Cycle

/-!
# Darts along a cycle parameterization

This module describes how the arc-length parameterization `circleMap` of a cycle traverses the
darts of the graph, and how a shortest cycle sits inside `MetricGraph W`.

`circleMap_local_dichotomy` says that near every parameter `circleMap` either runs along a cycle
dart or passes a cycle vertex. The results here extend this local picture to whole darts: once
`circleMap` agrees with a dart near one interior parameter, it traverses the whole closed dart.
For a shortest cycle, two cycle vertices are joined along the cycle by a walk realizing their
distance, and leaving the cycle along a non-cycle edge moves away from every nearby cycle point.

## Main results

* `Cslib.ForMathlib.SimpleGraph.Walk.IsCycle.edge_eq_or_eq_of_fst_eq`: a vertex of a cycle meets
  at most two of its edges.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.circleMap_eq_edgePoint_of_eventually`: if `circleMap`
  runs along a dart near one interior parameter, it runs along the whole dart.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.circleMap_eq_edgePoint_of_local`,
  `Cslib.ForMathlib.SimpleGraph.MetricGraph.circleMap_eq_edgePoint_of_vertex`: the two cases of
  `circleMap_local_dichotomy` extended to whole darts.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.IsShortestCycle.exists_walk_dist_eq`: two vertices of a
  shortest cycle are joined by a walk along the cycle whose length is their distance.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.IsShortestCycle.dist_circleMap_lt_dist_edgePoint`: a
  point a short way along a non-cycle dart at a cycle vertex `v` is farther than `v` from every
  cycle point near `v`.
-/

public section

open scoped unitInterval Topology
open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

universe u

/-- A vertex of a cycle meets at most two of its edges: when two darts out of `v` carry distinct
cycle edges, every cycle edge at `v` is one of them. -/
theorem Walk.IsCycle.edge_eq_or_eq_of_fst_eq {V : Type u} {G : SimpleGraph V} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) {v : V} {d₁ d₂ d : G.Dart} (h₁ : d₁.fst = v)
    (h₂ : d₂.fst = v) (h : d.fst = v) (h₁₂ : d₁.edge ≠ d₂.edge) (hd₁ : d₁.edge ∈ c.edges)
    (hd₂ : d₂.edge ∈ c.edges) (hd : d.edge ∈ c.edges) : d.edge = d₁.edge ∨ d.edge = d₂.edge := by
  by_contra hne
  push Not at hne
  have hmem {e : G.Dart} (he : e.fst = v) (hec : e.edge ∈ c.edges) :
      e.snd ∈ c.toSubgraph.neighborSet v := by
    rwa [Subgraph.mem_neighborSet, Walk.adj_toSubgraph_iff_mem_edges, ← he]
  have hsnd {e e' : G.Dart} (he : e.fst = v) (he' : e'.fst = v) (hee' : e.edge ≠ e'.edge) :
      e.snd ≠ e'.snd := fun hs =>
    hee' (congrArg Dart.edge (Dart.toProd_injective (Prod.ext (he.trans he'.symm) hs)))
  exact lt_irrefl _ <| hc.ncard_neighborSet_toSubgraph_eq_two
    (h ▸ Walk.fst_mem_support_of_mem_edges c hd) ▸
    (Set.two_lt_ncard_iff c.finite_neighborSet_toSubgraph).mpr
      ⟨d₁.snd, d₂.snd, d.snd, hmem h₁ hd₁, hmem h₂ hd₂, hmem h hd,
        hsnd h₁ h₂ h₁₂, hsnd h₁ h hne.1.symm, hsnd h₂ h hne.2.symm⟩

end Cslib.ForMathlib.SimpleGraph

open SimpleGraph.MetricGraph

namespace Cslib.ForMathlib.SimpleGraph.MetricGraph

universe u

variable {V : Type u} {W : WeightedGraph V}

/-! ### Extending local agreement to whole darts -/

section DartExtension

private lemma edgePoint_eq_projIcc {d : W.graph.Dart} {u : unitInterval} {x : ℝ}
    (hux : (u : ℝ) = x) :
    edgePoint d u = edgePoint d (Set.projIcc 0 1 zero_le_one x) := by
  rw [Set.projIcc_of_mem _ (hux ▸ u.property)]
  exact congrArg (edgePoint d) (Subtype.ext hux)

private lemma eventually_sub_mul_mem_Ioo {u w δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in 𝓝 u, (x - u) * w ∈ Set.Ioo (-δ) δ :=
  ((continuous_id.sub continuous_const).mul continuous_const).continuousAt.eventually_mem
    (Ioo_mem_nhds (by simp [hδ]) (by simp [hδ]))

variable [Finite V] {v₀ : V} {c : W.graph.Walk v₀ v₀}

/-- If `circleMap hc` runs along the dart `d` at unit speed near one interior parameter `t₀`,
starting from the base parameter `a`, it runs along the whole closed dart:
`circleMap hc (a + t * W.weight d.edge) = edgePoint d t` for every `t : unitInterval`. -/
theorem circleMap_eq_edgePoint_of_eventually (hc : c.IsCycle) {d : W.graph.Dart} {a t₀ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1)
    (h : ∀ᶠ t in 𝓝 t₀, circleMap hc (a + t * W.weight d.edge) =
      edgePoint d (Set.projIcc 0 1 zero_le_one t)) (t : unitInterval) :
    circleMap hc (a + t * W.weight d.edge) = edgePoint d t := by
  have hw : 0 < W.weight d.edge := W.dart_weight_pos d
  let F : ℝ → MetricGraph W := fun u => circleMap hc (a + u * W.weight d.edge)
  let G : ℝ → MetricGraph W := fun u => edgePoint d (Set.projIcc 0 1 zero_le_one u)
  have hF : Continuous F :=
    (circleMap_continuous hc).comp (continuous_const.add (continuous_id.mul continuous_const))
  have hG : Continuous G := (continuous_edgePoint d).comp continuous_projIcc
  let E : Set ℝ := Set.Ioo 0 1 ∩ {u | ∀ᶠ x in 𝓝 u, F x = G x}
  have hEcl : closure E ∩ Set.Ioo 0 1 ⊆ E := by
    rintro u ⟨hucl, hu⟩
    by_contra huE
    have hFG : F u = edgePoint d ⟨u, Set.Ioo_subset_Icc_self hu⟩ :=
      (closure_minimal (fun _ (hx : _ ∈ E) => hx.2.self_of_nhds) (isClosed_eq hF hG) hucl).trans
        (congrArg (edgePoint d) (Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hu)))
    rcases circleMap_local_dichotomy hc (a + u * W.weight d.edge) with
      ⟨d', t', δ', _, ht'0, ht'1, hδ', hmap'⟩ | ⟨v, _, _, _, _, _, _, _, _, _, hv, _, _⟩
    · have hnear := eventually_sub_mul_mem_Ioo (u := u) (w := W.weight d.edge) hδ'
      obtain ⟨_, _, _, _, hcm0⟩ := hmap' 0 ⟨by linarith, hδ'.le⟩
      simp only [add_zero, zero_div] at hcm0
      rcases edgePoint_eq_edgePoint_iff.mp (hcm0.symm.trans hFG) with
        ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, _, _, _, ⟨rfl, hte⟩ | ⟨rfl, hte⟩⟩
      · exact absurd (congrArg Subtype.val h) ht'0.ne'
      · exact absurd (congrArg Subtype.val h) ht'1.ne
      · refine huE ⟨hu, hnear.mono fun x hx => ?_⟩
        obtain ⟨_, _, _, _, hcm⟩ := hmap' _ (Set.Ioo_subset_Icc_self hx)
        have ht' : t' = u := congrArg Subtype.val hte
        exact ((congrArg (circleMap hc) (by ring)).trans hcm).trans
          (edgePoint_eq_projIcc (by simp only [mul_div_cancel_right₀ _ hw.ne', ht']; ring))
      · obtain ⟨x, hx, hxE⟩ := mem_closure_iff_nhds.mp hucl _ (hnear.and (Ioo_mem_nhds hu.1 hu.2))
        obtain ⟨_, _, _, _, hcm⟩ := hmap' _ (Set.Ioo_subset_Icc_self hx.1)
        have hFx := hcm.symm.trans <| (congrArg (circleMap hc)
          (by ring : a + u * W.weight d.edge + (x - u) * W.weight d.edge = _)).trans <|
          hxE.2.self_of_nhds.trans
            (congrArg (edgePoint d) (Set.projIcc_of_mem _ (Set.Ioo_subset_Icc_self hxE.1)))
        have hval := congrArg Subtype.val (edgePoint_injective d ((edgePoint_symm' d _).trans hFx))
        simp only [unitInterval.coe_symm_eq, Dart.edge_symm, mul_div_cancel_right₀ _ hw.ne',
          show t' = 1 - u by simpa only [unitInterval.coe_symm_eq] using congrArg Subtype.val hte]
          at hval
        exact huE ((by linarith : x = u) ▸ hxE)
    · rcases edgePoint_eq_vertex_iff.mp (hFG.symm.trans hv) with ⟨h, _⟩ | ⟨h, _⟩ <;>
        exact absurd (congrArg Subtype.val h) (by first | exact hu.1.ne' | exact hu.2.ne)
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ E :=
    isPreconnected_Ioo.subset_left_of_subset_union
      (isOpen_Ioo.inter isOpen_setOfPred_eventually_nhds)
      (isOpen_Ioo.sdiff isClosed_closure)
      (Set.disjoint_left.mpr fun _ hx hx' => hx'.2 (subset_closure hx))
      (fun _ hx => (em (_ ∈ closure E)).imp (fun h => hEcl ⟨h, hx⟩) fun h => ⟨hx, h⟩)
      ⟨t₀, ht₀, ht₀, h⟩
  exact (Set.EqOn.closure (fun _ hx => (hsub hx).2.self_of_nhds) hF hG
    (by simpa only [closure_Ioo zero_ne_one] using t.property)).trans
      (by simp only [G, Set.projIcc_val])

/-- The dart case of `circleMap_local_dichotomy` extends to the whole dart: if `circleMap hc` runs
along `d` near the interior parameter `t₀` at `s`, then
`circleMap hc (s + (t - t₀) * W.weight d.edge) = edgePoint d t` for every `t : unitInterval`. -/
theorem circleMap_eq_edgePoint_of_local (hc : c.IsCycle) {d : W.graph.Dart} {s t₀ δ : ℝ}
    (ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    (hloc : ∀ r ∈ Set.Icc (-δ) δ,
      ∃ (h0 : 0 ≤ t₀ + r / W.weight d.edge) (h1 : t₀ + r / W.weight d.edge ≤ 1),
        circleMap hc (s + r) = edgePoint d ⟨t₀ + r / W.weight d.edge, h0, h1⟩)
    (t : unitInterval) :
    circleMap hc (s + (t - t₀) * W.weight d.edge) = edgePoint d t := by
  have hw : 0 < W.weight d.edge := W.dart_weight_pos d
  rw [← circleMap_eq_edgePoint_of_eventually hc (a := s - t₀ * W.weight d.edge) ht₀ ?_ t]
  · exact congrArg (circleMap hc) (by ring)
  filter_upwards [eventually_sub_mul_mem_Ioo (u := t₀) (w := W.weight d.edge) hδ] with x hx
  obtain ⟨_, _, hcm⟩ := hloc _ (Set.Ioo_subset_Icc_self hx)
  exact ((congrArg (circleMap hc) (by ring)).trans hcm).trans
    (edgePoint_eq_projIcc (by simp only [mul_div_cancel_right₀ _ hw.ne']; ring))

/-- The vertex case of `circleMap_local_dichotomy` extends to whole darts: if `circleMap hc`
arrives at `s` along `d₁` (traversed backwards) and leaves along `d₂`, it does so along both
whole darts. -/
theorem circleMap_eq_edgePoint_of_vertex (hc : c.IsCycle) {s δ : ℝ} {d₁ d₂ : W.graph.Dart}
    (hδ : 0 < δ)
    (hmap : ∀ r ∈ Set.Ioc 0 δ, r < W.weight d₁.edge ∧ r < W.weight d₂.edge ∧
      ∃ (h10 : 0 ≤ r / W.weight d₁.edge) (h11 : r / W.weight d₁.edge ≤ 1)
        (h20 : 0 ≤ r / W.weight d₂.edge) (h21 : r / W.weight d₂.edge ≤ 1),
        circleMap hc (s - r) = edgePoint d₁ ⟨r / W.weight d₁.edge, h10, h11⟩ ∧
        circleMap hc (s + r) = edgePoint d₂ ⟨r / W.weight d₂.edge, h20, h21⟩) :
    (∀ t : unitInterval, circleMap hc (s - t * W.weight d₁.edge) = edgePoint d₁ t) ∧
    (∀ t : unitInterval, circleMap hc (s + t * W.weight d₂.edge) = edgePoint d₂ t) := by
  have hw₁ : 0 < W.weight d₁.edge := W.dart_weight_pos d₁
  have hw₂ : 0 < W.weight d₂.edge := W.dart_weight_pos d₂
  obtain ⟨hr₁, hr₂, -⟩ := hmap (δ / 2) ⟨by positivity, by linarith⟩
  have hnear {g : ℝ → ℝ} {t₀ : ℝ} (hg : Continuous g) (hgt : g t₀ = δ / 2) :
      ∀ᶠ x in 𝓝 t₀, g x ∈ Set.Ioo 0 δ :=
    hg.continuousAt.eventually_mem (Ioo_mem_nhds (by linarith) (by linarith))
  constructor
  · intro t
    have key := circleMap_eq_edgePoint_of_eventually hc (d := d₁.symm) (a := s - W.weight d₁.edge)
      (t₀ := 1 - δ / 2 / W.weight d₁.edge)
      ⟨sub_pos.mpr ((div_lt_one hw₁).mpr hr₁), sub_lt_self 1 (by positivity)⟩ ?_
      (unitInterval.symm t)
    · rw [← edgePoint_symm d₁ t, ← key, Dart.edge_symm, unitInterval.coe_symm_eq]
      exact congrArg (circleMap hc) (by ring)
    filter_upwards [hnear (g := fun x => (1 - x) * W.weight d₁.edge)
      ((continuous_const.sub continuous_id).mul continuous_const)
      (by field_simp; ring)] with x hx
    obtain ⟨-, -, _, _, -, -, hcm, -⟩ := hmap _ (Set.Ioo_subset_Ioc_self hx)
    exact ((congrArg (circleMap hc) (by simp only [Dart.edge_symm]; ring)).trans
      (hcm.trans (edgePoint_symm d₁ _).symm)).trans
      (edgePoint_eq_projIcc (by
        simp only [unitInterval.coe_symm_eq, mul_div_cancel_right₀ _ hw₁.ne']; ring))
  · refine circleMap_eq_edgePoint_of_eventually hc (a := s) (t₀ := δ / 2 / W.weight d₂.edge)
      ⟨by positivity, (div_lt_one hw₂).mpr hr₂⟩ ?_
    filter_upwards [hnear (g := fun x => x * W.weight d₂.edge)
      (continuous_id.mul continuous_const) (by field_simp)] with x hx
    obtain ⟨-, -, -, -, _, _, -, hcm⟩ := hmap _ (Set.Ioo_subset_Ioc_self hx)
    exact hcm.trans (edgePoint_eq_projIcc (mul_div_cancel_right₀ _ hw₂.ne'))

end DartExtension

/-! ### Shortest cycles in the metric graph -/

section ShortestCycle

/-- Two vertices `v`, `x` of a shortest cycle `c` are joined by a walk using only edges of `c`
whose length is their distance in `MetricGraph W`. -/
theorem IsShortestCycle.exists_walk_dist_eq [Finite V] {v₀ : V} {c : W.graph.Walk v₀ v₀}
    (hs : IsShortestCycle W c) {v x : V} (hv : v ∈ c.support) (hx : x ∈ c.support) :
    ∃ p : W.graph.Walk v x,
      p.edges ⊆ c.edges ∧
        walkLength W.weight p = Dist.dist (vertex v : MetricGraph W) (vertex x) := by
  classical
  let cv := c.rotate v hv
  have hcv : cv.IsCycle := (c.isCycle_rotate hv).mpr hs.1
  have hperm : cv.edges.Perm c.edges := (c.rotate_edges v hv).perm
  have hscv : IsShortestCycle W cv :=
    ⟨hcv, fun {_} c' hc' => (hperm.map W.weight).sum_eq.trans_le (hs.2 c' hc')⟩
  have hxcv : x ∈ cv.support := (c.mem_support_rotate_iff v hv).mpr hx
  let q₁ := cv.takeUntil x hxcv
  let q₂ := cv.dropUntil x hxcv
  have h1 := walkLength_nonneg W.weight W.weight_nonneg q₁
  have h2 := walkLength_nonneg W.weight W.weight_nonneg q₂
  have hsum : walkLength W.weight q₁ + walkLength W.weight q₂ = walkLength W.weight cv :=
    (walkLength_append _ _ _).symm.trans (congrArg _ (cv.take_spec hxcv))
  have hwp : circleMap hcv (walkLength W.weight q₁) = vertex x := by
    rw [circleMap_eq_walkPoint hcv h1 (by linarith), ← cv.take_spec hxcv,
      walkPoint_append_of_le q₁ q₂ le_rfl, walkPoint_ge q₁ le_rfl]
  by_cases hhalf : walkLength W.weight q₁ ≤ walkLength W.weight cv / 2
  · refine ⟨q₁, fun _ h => hperm.mem_iff.mp (Walk.edges_takeUntil_subset_edges cv hxcv h), ?_⟩
    rw [← circleMap_zero hcv, ← hwp, circleMap_dist_eq_of_le hscv] <;>
      simp [abs_of_nonneg h1, hhalf]
  · refine ⟨q₂.reverse, fun _ h => hperm.mem_iff.mp (Walk.edges_dropUntil_subset_edges cv hxcv
      (List.mem_reverse.mp (Walk.edges_reverse q₂ ▸ h))), ?_⟩
    have hper : circleMap hcv (-walkLength W.weight q₂) = vertex x :=
      (circleMap_add_int_mul hcv _ 1).symm.trans
        ((congrArg (circleMap hcv) (by push_cast; linarith)).trans hwp)
    rw [walkLength_reverse, ← circleMap_zero hcv, ← hper, circleMap_dist_eq_of_le hscv] <;>
      simp only [sub_neg_eq_add, zero_add, abs_of_nonneg h2]
    linarith

/-- A detour that leaves a shortest cycle at `v` along a non-cycle dart `d`, follows a path to `x`
avoiding `v`, and returns to `v` along cycle edges is at least as long as the cycle. -/
private theorem walkLength_le_of_detour {v₀ v x : V} {c : W.graph.Walk v₀ v₀}
    (hs : IsShortestCycle W c) {d : W.graph.Dart} (hd_fst : d.fst = v) (hd_not : d.edge ∉ c.edges)
    (p_d : W.graph.Path d.snd x) (hv_not : v ∉ (p_d : W.graph.Walk d.snd x).support)
    (p_c : W.graph.Walk x v) (hpc_sub : p_c.edges ⊆ c.edges) :
    walkLength W.weight c ≤
      W.weight d.edge + walkLength W.weight (p_d : W.graph.Walk d.snd x) +
        walkLength W.weight p_c := by
  classical
  let q : W.graph.Path d.snd v := ((p_d : W.graph.Walk d.snd x).append p_c).toPath
  have hadj : W.graph.Adj v d.snd := hd_fst ▸ d.adj
  have hedge : s(v, d.snd) = d.edge := hd_fst ▸ rfl
  have hnot_mem : s(v, d.snd) ∉ (q : W.graph.Walk d.snd v).edges := fun hm =>
    (List.mem_append.mp (Walk.edges_append _ _ ▸
      Walk.edges_toPath_subset_edges _ (hd_fst.symm ▸ hm))).elim
      (fun h1 => hv_not (hd_fst ▸ Walk.fst_mem_support_of_mem_edges _ h1))
      fun h2 => hd_not (hpc_sub h2)
  have hle_c := hs.2 (Walk.cons hadj (q : W.graph.Walk d.snd v)) (Path.cons_isCycle q hadj hnot_mem)
  rw [walkLength_cons, hedge] at hle_c
  have hq_le : walkLength W.weight (q : W.graph.Walk d.snd v) ≤
      walkLength W.weight (p_d : W.graph.Walk d.snd x) + walkLength W.weight p_c :=
    (walkLength_bypass_le W.weight W.weight_nonneg _).trans_eq (walkLength_append _ _ _)
  linarith

/-- Leaving a shortest cycle `c` at a vertex `v` along a non-cycle dart `d` moves away from every
cycle point `b = circleMap hs.1 s` that is close to `v`: if `y` lies at offset
`t * W.weight d.edge > 0` strictly inside `d` and `2 * dist v b + t * W.weight d.edge` is less than
the length of `c`, then `dist v b < Dist.dist b y`. -/
theorem IsShortestCycle.dist_circleMap_lt_dist_edgePoint [Finite V] {v₀ : V}
    {c : W.graph.Walk v₀ v₀} (hs : IsShortestCycle W c) {v : V} (hv : v ∈ c.support)
    {d : W.graph.Dart} (hd_fst : d.fst = v) (hd_not : d.edge ∉ c.edges) {s : ℝ}
    (t : unitInterval) (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) * W.weight d.edge < W.weight d.edge)
    (hsum : 2 * Dist.dist (vertex v : MetricGraph W) (circleMap hs.1 s) +
      (t : ℝ) * W.weight d.edge < walkLength W.weight c) :
    Dist.dist (vertex v : MetricGraph W) (circleMap hs.1 s) <
      Dist.dist (circleMap hs.1 s) (edgePoint d t) := by
  classical
  set b := circleMap hs.1 s
  set r := Dist.dist (vertex v : MetricGraph W) b
  set w := W.weight d.edge
  set r_y := (t : ℝ) * w
  by_contra hle
  push Not at hle
  have check_end {x : V} (hx : x ∈ c.support) (off : ℝ) (hbx : Dist.dist b (vertex x) ≤ off)
      (hbound : off + (vertexDist W.graph W.weight x d.snd).toReal + (w - r_y) ≤ r) : False := by
    obtain ⟨p_d, hp_d_path, hp_d_len⟩ :=
      exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected d.snd x)
    have hp_d_len' : walkLength W.weight p_d = (vertexDist W.graph W.weight x d.snd).toReal := by
      rw [vertexDist_comm, ← hp_d_len,
        ENNReal.toReal_ofReal (walkLength_nonneg W.weight W.weight_nonneg p_d)]
    by_cases hv_mem : v ∈ p_d.support
    · have hpb : Dist.dist (vertex v : MetricGraph W) (vertex x) ≤
          walkLength W.weight (p_d.dropUntil v hv_mem) :=
        dist_vertex (W := W) v x ▸ ENNReal.toReal_le_of_le_ofReal
          (walkLength_nonneg _ W.weight_nonneg _) (vertexDist_le _)
      linarith [walkLength_nonneg W.weight W.weight_nonneg (p_d.takeUntil v hv_mem),
        (walkLength_append W.weight _ _).symm.trans
          (congrArg (walkLength W.weight) (p_d.take_spec hv_mem)),
        dist_triangle (vertex v : MetricGraph W) (vertex x) b, _root_.dist_comm (vertex x) b]
    · obtain ⟨p_c, hpc_sub, hpc_len⟩ := IsShortestCycle.exists_walk_dist_eq hs hv hx
      have hcyc_le := walkLength_le_of_detour hs hd_fst hd_not ⟨p_d, hp_d_path⟩ hv_mem p_c.reverse
        (fun _ h => hpc_sub (List.mem_reverse.mp (Walk.edges_reverse p_c ▸ h)))
      rw [walkLength_reverse, hpc_len, hp_d_len'] at hcyc_le
      linarith [dist_triangle (vertex v : MetricGraph W) b (vertex x)]
  obtain ⟨d_b, t_b, hd_b_edges, hcb⟩ : ∃ (d_b : W.graph.Dart) (t_b : unitInterval),
      d_b.edge ∈ c.edges ∧ b = edgePoint d_b t_b := by
    rcases circleMap_local_dichotomy hs.1 s with
      ⟨d_b, _, δ_b, hd_b_mem, _, _, hδ_b, hmap_b⟩ |
      ⟨_, d_b1, _, _, _, hd_b1_fst, _, _, hd_b1_mem, _, hsb_u, _, _⟩
    · obtain ⟨_, _, h1, h2, hcm_b⟩ := hmap_b 0 ⟨by linarith, hδ_b.le⟩
      exact ⟨d_b, ⟨_, h1, h2⟩, List.mem_map.mpr ⟨d_b, hd_b_mem, rfl⟩,
        by simpa only [add_zero] using hcm_b⟩
    · exact ⟨d_b1, 0, hd_b1_mem, by rw [edgePoint_zero, hd_b1_fst]; exact hsb_u⟩
  rw [hcb, dist_edgePoint_eq_min_of_edge_ne (fun he => hd_not (he ▸ hd_b_edges)) t_b t,
    ← hcb, hd_fst, _root_.dist_comm b (vertex v), min_le_iff] at hle
  have hsnd_le : Dist.dist b (vertex d.snd) + (w - r_y) ≤ r :=
    hle.elim (fun h => by linarith [mul_pos ht0 (W.dart_weight_pos d)])
      fun h => by linarith [show (1 - (t : ℝ)) * w = w - r_y by ring]
  rw [hcb, dist_edgePoint_vertex, min_add] at hsnd_le
  rcases min_le_iff.mp hsnd_le with h | h
  · exact check_end (Walk.fst_mem_support_of_mem_edges c hd_b_edges) _ (by
      simpa [hcb, ← edgePoint_zero, abs_of_nonneg t_b.property.1, mul_comm] using
        dist_edgePoint_self_le d_b t_b 0) h
  · exact check_end (Walk.snd_mem_support_of_mem_edges c hd_b_edges) _ (by
      simpa [hcb, ← edgePoint_one, abs_of_nonpos (sub_nonpos.mpr t_b.property.2),
        mul_comm] using dist_edgePoint_self_le d_b t_b 1) h

end ShortestCycle

end Cslib.ForMathlib.SimpleGraph.MetricGraph
