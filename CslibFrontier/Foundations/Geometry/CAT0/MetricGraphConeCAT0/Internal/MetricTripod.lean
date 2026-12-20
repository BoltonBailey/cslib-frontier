/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Geodesic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.NearVertex
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Metric Tripod Inequality on Uniform-Weight High-Girth Metric Graphs (Internal)

Given a finite connected uniform-weight metric graph `W` (every edge of length `ℓ > 0`) in which
every simple cycle has combinatorial length `k` satisfying `2 * π ≤ k * ℓ`, any geodesic triangle
of perimeter `< 2 * π` collapses onto a metric tripod: the third vertex `w` meets the geodesic `γ`
between `x₀` and `y₀` at parameter `Lx = (dist x₀ y₀ + dist x₀ w - dist y₀ w) / 2` with distance
`Lw = (dist x₀ w + dist y₀ w - dist x₀ y₀) / 2`.

The proof builds a `1`-Lipschitz slit coordinate into `AddCircle (cutCap ℓ + ℓ)` around any
potential divergence point and lifts local Lipschitz estimates along intervals avoiding the cut
via `sSup`.

Imported privately by
`CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0.Internal.SectorMidpoint`.

## Main results

* `Cslib.CAT0.MetricGraphConeCAT0.Internal.dist_geodesic_tripod_eq`: exact tripod distance
  identity for perimeter-`< 2 * π` triangles in high-girth uniform-weight metric graphs.
-/

open scoped unitInterval

namespace Cslib.CAT0.MetricGraphConeCAT0.Internal

open SimpleGraph.MetricGraph
open Cslib.ForMathlib.SimpleGraph.MetricGraph (eq_vertex_or_edgePoint_of_dist_vertex_lt)
open Cslib.ForMathlib.SimpleGraph.MetricGraph.IsGeodesic (dist_left dist_right)

universe u

/-! ### 1. `AddCircle` metric bridge -/

section AddCircleHelpers

private lemma addCircle_dist_le_abs (C a b : ℝ) :
    dist (a : AddCircle C) (b : AddCircle C) ≤ |a - b| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, ← Real.norm_eq_abs]
  exact QuotientAddGroup.le_norm_iff.mp le_rfl (a - b) rfl

private lemma addCircle_dist_eq_min {C a b : ℝ} (hC : 0 < C)
    (ha0 : 0 ≤ a) (haC : a ≤ C) (hb0 : 0 ≤ b) (hbC : b ≤ C) :
    dist (a : AddCircle C) (b : AddCircle C) = min |a - b| (C - |a - b|) := by
  wlog hba : b ≤ a generalizing a b
  · rw [dist_comm, abs_sub_comm]
    exact this hb0 hbC ha0 haC (le_of_not_ge hba)
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  rcases le_or_gt |a - b| (C / 2) with hhalf | hhalf
  · rw [(AddCircle.norm_coe_eq_abs_iff C hC.ne').mpr (by rwa [abs_of_pos hC]),
      min_eq_left (by linarith)]
  · have habs : |a - b| = a - b := abs_of_nonneg (sub_nonneg.mpr hba)
    rw [min_eq_right (by linarith),
      show ((a - b : ℝ) : AddCircle C) = (((a - b) - C : ℝ) : AddCircle C) by
        simp [AddCircle.coe_period],
      (AddCircle.norm_coe_eq_abs_iff C hC.ne').mpr (by
        rw [abs_of_pos hC, abs_of_nonpos (by linarith)]
        linarith),
      abs_of_nonpos (by linarith), habs]
    ring

private lemma abs_sub_le_of_addCircle_lip {C : ℝ} (hC : 0 < C) (F : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b)
    (hF_mem : ∀ u ∈ Set.Icc a b, 0 < F u ∧ F u < C)
    (htor : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b,
      dist (F u : AddCircle C) (F v : AddCircle C) ≤ |u - v|) :
    |F b - F a| ≤ b - a := by
  have hlocal {u v : ℝ} (hu : u ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b)
      (huv : |u - v| < min (F u) (C - F u)) : |F u - F v| ≤ |u - v| :=
    (min_le_iff.mp <| (addCircle_dist_eq_min hC (hF_mem u hu).1.le (hF_mem u hu).2.le
      (hF_mem v hv).1.le (hF_mem v hv).2.le) ▸ htor u hu v hv).resolve_right fun hwrap => by
        have hlt := lt_min_iff.mp (hwrap.trans_lt huv)
        rcases abs_cases (F u - F v) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith [hF_mem v hv]
  let S : Set ℝ := { t ∈ Set.Icc a b | |F t - F a| ≤ t - a }
  have haS : a ∈ S := ⟨⟨le_rfl, hab⟩, by simp⟩
  have hSbdd : BddAbove S := ⟨b, fun _ ht => ht.1.2⟩
  let s := sSup S
  have hs_Icc : s ∈ Set.Icc a b := ⟨le_csSup hSbdd haS, csSup_le ⟨a, haS⟩ fun _ ht => ht.1.2⟩
  let δ := min (F s) (C - F s)
  have hδ : 0 < δ := lt_min (hF_mem s hs_Icc).1 (sub_pos.mpr (hF_mem s hs_Icc).2)
  have hsS : s ∈ S := by
    obtain ⟨t, htS, hts⟩ := exists_lt_of_lt_csSup ⟨a, haS⟩ (sub_lt_self s hδ)
    have hst : |s - t| = s - t := abs_of_nonneg (sub_nonneg.mpr (le_csSup hSbdd htS))
    exact ⟨hs_Icc, (abs_sub_le (F s) (F t) (F a)).trans
      (by linarith [htS.2, (hlocal hs_Icc htS.1 (by linarith)).trans_eq hst])⟩
  have hsb : s = b := le_antisymm hs_Icc.2 <| not_lt.mp fun hlt => by
    let t' := min b (s + δ / 2)
    have hs_lt : s < t' := lt_min hlt (by linarith)
    have ht'_Icc : t' ∈ Set.Icc a b := ⟨hs_Icc.1.trans hs_lt.le, min_le_left _ _⟩
    have hFst' : |F t' - F s| ≤ t' - s := abs_sub_comm (F s) (F t') ▸
      (hlocal hs_Icc ht'_Icc (by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_lt.le)]
        linarith [min_le_right b (s + δ / 2)])).trans_eq
      (abs_sub_comm s t' ▸ abs_of_nonneg (sub_nonneg.mpr hs_lt.le))
    exact absurd (le_csSup hSbdd ⟨ht'_Icc, (abs_sub_le (F t') (F s) (F a)).trans
      (by linarith [hsS.2])⟩) (not_le.mpr hs_lt)
  exact hsb ▸ hsS.2

end AddCircleHelpers

/-! ### 2. Cut vertex distances and slit coordinates on uniform-weight graphs -/

section SlitCoord

variable {U : Type u} {W : SimpleGraph.WeightedGraph U}

private lemma ell_le_walkLength_of_ne {G' : SimpleGraph U} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    {u v : U} (hne : u ≠ v) : ∀ q : G'.Walk u v,
    ENNReal.ofReal ℓ ≤ ENNReal.ofReal (SimpleGraph.walkLength (fun _ => ℓ) q)
  | .nil => absurd rfl hne
  | .cons _ q' => ENNReal.ofReal_le_ofReal <| SimpleGraph.walkLength_cons (fun _ => ℓ) _ q' ▸
      le_add_of_nonneg_right (SimpleGraph.walkLength_nonneg _ (fun _ _ _ => hℓ) q')

private lemma ell_le_uniform_vertexDist_of_ne [Finite U] {ℓ : ℝ} (hw : W.weight = fun _ => ℓ)
    {u v : U} (hne : u ≠ v) : ENNReal.ofReal ℓ ≤ SimpleGraph.vertexDist W.graph W.weight u v := by
  obtain ⟨p, -, hp⟩ :=
    SimpleGraph.exists_isPath_walkLength_eq_vertexDist W.weight_nonneg (W.connected u v)
  rw [← hp, hw]
  cases p with
  | nil => exact absurd rfl hne
  | cons hadj q =>
    have hℓ0 : 0 ≤ ℓ := by simpa only [hw] using W.weight_nonneg hadj
    exact ell_le_walkLength_of_ne hℓ0 hne (.cons hadj q)

private lemma uniform_dist_edgePoint_same [Finite U] {ℓ : ℝ} (hw : W.weight = fun _ => ℓ)
    (d : W.graph.Dart) (s t : unitInterval) :
    dist (edgePoint d s : SimpleGraph.MetricGraph W) (edgePoint d t) = ℓ * |(s : ℝ) - t| := by
  rw [dist_edgePoint_eq_direct_of_vertexDist_eq (le_antisymm (SimpleGraph.vertexDist_adj_le d.adj)
    (by simpa only [hw] using ell_le_uniform_vertexDist_of_ne hw d.adj.ne)), hw]

private noncomputable def cutCap (ℓ : ℝ) : ℝ :=
  max (2 * Real.pi - ℓ) (2 * ℓ)

private noncomputable def cutVertDistENN (ℓ : ℝ) (d : W.graph.Dart) (v : U) : ENNReal :=
  min (ENNReal.ofReal (cutCap ℓ))
    (SimpleGraph.vertexDist (W.graph.deleteEdges {d.edge}) (fun _ => ℓ) d.fst v)

private lemma cutVertDistENN_ne_top (ℓ : ℝ) (d : W.graph.Dart) (v : U) :
    cutVertDistENN ℓ d v ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)

private noncomputable def cutVertDist (ℓ : ℝ) (d : W.graph.Dart) (v : U) : ℝ :=
  (cutVertDistENN ℓ d v).toReal

private lemma cutVertDist_nonneg (ℓ : ℝ) (d : W.graph.Dart) (v : U) :
    0 ≤ cutVertDist ℓ d v :=
  ENNReal.toReal_nonneg

private lemma cutVertDist_le_cap {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) (v : U) :
    cutVertDist ℓ d v ≤ cutCap ℓ :=
  ENNReal.toReal_le_of_le_ofReal ((by positivity : 0 ≤ 2 * ℓ).trans (le_max_right _ _))
    (min_le_left _ _)

private lemma cutVertDist_fst (ℓ : ℝ) (d : W.graph.Dart) : cutVertDist ℓ d d.fst = 0 := by
  simp [cutVertDist, cutVertDistENN]

private lemma cutVertDist_snd [Finite U] {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (d : W.graph.Dart) : cutVertDist ℓ d d.snd = cutCap ℓ := by
  have hM : 0 ≤ cutCap ℓ := (by positivity : 0 ≤ 2 * ℓ).trans (le_max_right _ _)
  unfold cutVertDist cutVertDistENN
  by_cases hr : (W.graph.deleteEdges {d.edge}).Reachable d.fst d.snd
  · obtain ⟨q, hqp, hqlen⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      (G := W.graph.deleteEdges {d.edge}) (w := fun _ => ℓ) (fun _ _ _ => hℓ.le) hr
    rw [← hqlen, show SimpleGraph.walkLength (fun _ => ℓ) q = (q.length : ℝ) * ℓ by
      simp [SimpleGraph.walkLength]]
    have hcyc : (SimpleGraph.Walk.cons d.adj
        (q.mapLe (W.graph.deleteEdges_le {d.edge})).reverse).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨(hqp.mapLe _).reverse, fun hm => ?_⟩
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse,
        SimpleGraph.Walk.edges_mapLe_eq_edges] at hm
      exact ((SimpleGraph.edgeSet_deleteEdges ..) ▸ q.edges_subset_edgeSet hm).2 rfl
    have h3 : 3 ≤ q.length + 1 := by simpa using hcyc.three_le_length
    have h2pi : 2 * Real.pi ≤ ((q.length : ℝ) + 1) * ℓ := by
      simpa [Nat.cast_add] using hgirth d.fst _ hcyc
    have hcap : cutCap ℓ ≤ (q.length : ℝ) * ℓ := max_le (by linarith)
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ q.length by omega)) hℓ.le)
    rw [min_eq_left (ENNReal.ofReal_le_ofReal hcap), ENNReal.toReal_ofReal hM]
  · rw [(SimpleGraph.vertexDist_eq_top_iff d.fst d.snd).mpr hr, min_eq_left le_top,
      ENNReal.toReal_ofReal hM]

private lemma ell_le_cutVertDist_of_ne {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) {v : U}
    (hv : v ≠ d.fst) : ℓ ≤ cutVertDist ℓ d v :=
  (ENNReal.ofReal_le_iff_le_toReal (cutVertDistENN_ne_top ℓ d v)).mp
    (le_min (ENNReal.ofReal_le_ofReal (by linarith [show 2 * ℓ ≤ cutCap ℓ from le_max_right _ _]))
      (SimpleGraph.le_vertexDist_iff.2 fun q => ell_le_walkLength_of_ne hℓ.le hv.symm q))

private lemma cutVertDist_adj_fst {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) {v : U}
    (hadj : W.graph.Adj d.fst v) (hne : s(d.fst, v) ≠ d.edge) : cutVertDist ℓ d v = ℓ := by
  refine le_antisymm ?_ (ell_le_cutVertDist_of_ne hℓ d hadj.ne.symm)
  have hadj' : (W.graph.deleteEdges {d.edge}).Adj d.fst v :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj, Set.notMem_singleton_iff.mpr hne⟩
  exact ENNReal.toReal_le_of_le_ofReal hℓ.le
    ((min_le_right _ _).trans (SimpleGraph.vertexDist_adj_le hadj'))

private lemma abs_cutVertDist_sub_le {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart) {u v : U}
    (hadj : W.graph.Adj u v) (hne : s(u, v) ≠ d.edge) :
    |cutVertDist ℓ d u - cutVertDist ℓ d v| ≤ ℓ := by
  have hadj' : (W.graph.deleteEdges {d.edge}).Adj u v :=
    SimpleGraph.deleteEdges_adj.mpr ⟨hadj, Set.notMem_singleton_iff.mpr hne⟩
  have hstep {a b : U} (hab : (W.graph.deleteEdges {d.edge}).Adj a b) :
      cutVertDist ℓ d a ≤ cutVertDist ℓ d b + ℓ := by
    refine ENNReal.toReal_le_of_le_ofReal (by linarith [cutVertDist_nonneg ℓ d b]) ?_
    rw [ENNReal.ofReal_add (cutVertDist_nonneg ℓ d b) hℓ.le, cutVertDist,
      ENNReal.ofReal_toReal (cutVertDistENN_ne_top ℓ d b), cutVertDistENN, cutVertDistENN, min_add]
    exact le_min ((min_le_left _ _).trans le_self_add) ((min_le_right _ _).trans
      (SimpleGraph.vertexDist_triangle.trans
        (add_le_add le_rfl (SimpleGraph.vertexDist_adj_le hab.symm))))
  exact abs_sub_le_iff.mpr ⟨by linarith [hstep hadj'], by linarith [hstep hadj'.symm]⟩

private noncomputable def slitBranch (ℓ : ℝ) (t : unitInterval) (u : ℝ) : ℝ :=
  @ite ℝ (u ≤ t) (Classical.propDecidable _) (((t : ℝ) - u) * ℓ)
    ((cutCap ℓ + ℓ) - (u - t) * ℓ)

private lemma slitBranch_of_le (ℓ : ℝ) (t : unitInterval) {u : ℝ} (h : u ≤ t) :
    slitBranch ℓ t u = ((t : ℝ) - u) * ℓ := ite_eq_left h

private lemma slitBranch_of_gt (ℓ : ℝ) (t : unitInterval) {u : ℝ} (h : (t : ℝ) < u) :
    slitBranch ℓ t u = (cutCap ℓ + ℓ) - (u - t) * ℓ := ite_eq_right (not_le.mpr h)

private noncomputable def slitCoordVert (ℓ : ℝ) (d : W.graph.Dart) (t : unitInterval) (v : U) : ℝ :=
  (t : ℝ) * ℓ + cutVertDist ℓ d v

private noncomputable def slitCoordEdge (ℓ : ℝ) (d : W.graph.Dart) (t : unitInterval)
    (d' : W.graph.Dart) (s : unitInterval) : ℝ :=
  @ite ℝ (d' = d) (Classical.propDecidable _) (slitBranch ℓ t s)
    (@ite ℝ (d' = d.symm) (Classical.propDecidable _) (slitBranch ℓ t (1 - (s : ℝ)))
      ((1 - (s : ℝ)) * slitCoordVert ℓ d t d'.fst + (s : ℝ) * slitCoordVert ℓ d t d'.snd))

private lemma slitCoordEdge_symm (ℓ : ℝ) (d : W.graph.Dart) (t : unitInterval)
    (d' : W.graph.Dart) (s : unitInterval) :
    slitCoordEdge ℓ d t d'.symm (unitInterval.symm s) = slitCoordEdge ℓ d t d' s := by
  rcases eq_or_ne d' d with rfl | h1
  · simp [slitCoordEdge, SimpleGraph.Dart.symm_ne]
  rcases eq_or_ne d' d.symm with rfl | h2
  · simp [slitCoordEdge, SimpleGraph.Dart.symm_ne]
  have h3 : d'.symm ≠ d := fun h => h2 (by rw [← h, SimpleGraph.Dart.symm_symm])
  have h4 : d'.symm ≠ d.symm := fun h => h1 (SimpleGraph.Dart.symm_involutive.injective h)
  simp only [slitCoordEdge, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4,
    unitInterval.coe_symm_eq, SimpleGraph.Dart.fst_symm, show d'.symm.snd = d'.fst from rfl]
  ring

private lemma slitBranch_bounds_and_zero {ℓ : ℝ} (hℓ : 0 < ℓ) (d : W.graph.Dart)
    (t u : unitInterval) :
    0 ≤ slitBranch ℓ t u ∧ slitBranch ℓ t u < cutCap ℓ + ℓ ∧
      (slitBranch ℓ t u = 0 ↔ edgePoint d u = (edgePoint d t : SimpleGraph.MetricGraph W)) := by
  have hM : 2 * ℓ ≤ cutCap ℓ := le_max_right _ _
  rcases le_or_gt (u : ℝ) t with hut | hut
  · rw [slitBranch_of_le ℓ t hut]
    refine ⟨by nlinarith [t.property.1, u.property.1], by nlinarith [t.property.2, u.property.1],
      fun h0 => congrArg _ (Subtype.ext (by nlinarith)),
      fun heq => by rw [edgePoint_injective d heq, sub_self, zero_mul]⟩
  · rw [slitBranch_of_gt ℓ t hut]
    refine ⟨by nlinarith [t.property.1, u.property.2], by nlinarith,
      fun h0 => absurd h0 (by nlinarith [t.property.1, u.property.2]),
      fun heq => absurd (edgePoint_injective d heq ▸ le_rfl) (not_le.mpr hut)⟩

private lemma slitBranch_addCircle_lip {ℓ : ℝ} (hℓ : 0 < ℓ) (t s₁ s₂ : unitInterval) :
    dist (slitBranch ℓ t s₁ : AddCircle (cutCap ℓ + ℓ))
      (slitBranch ℓ t s₂ : AddCircle (cutCap ℓ + ℓ)) ≤ |(s₁ : ℝ) - s₂| * ℓ := by
  wlog hle : (s₁ : ℝ) ≤ s₂ generalizing s₁ s₂
  · rw [dist_comm, abs_sub_comm (s₁ : ℝ)]
    exact this s₂ s₁ (le_of_not_ge hle)
  have hcoe : ((slitBranch ℓ t s₁ - slitBranch ℓ t s₂ : ℝ) : AddCircle (cutCap ℓ + ℓ)) =
      ((((s₂ : ℝ) - s₁) * ℓ : ℝ) : AddCircle (cutCap ℓ + ℓ)) := by
    rcases le_or_gt (s₁ : ℝ) t with h1 | h1 <;> rcases le_or_gt (s₂ : ℝ) t with h2 | h2
    · rw [slitBranch_of_le ℓ t h1, slitBranch_of_le ℓ t h2]
      exact congrArg _ (by ring)
    · rw [slitBranch_of_le ℓ t h1, slitBranch_of_gt ℓ t h2,
        show ((t : ℝ) - s₁) * ℓ - (cutCap ℓ + ℓ - ((s₂ : ℝ) - t) * ℓ) =
          ((s₂ : ℝ) - s₁) * ℓ - (cutCap ℓ + ℓ) by ring,
        AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    · linarith
    · rw [slitBranch_of_gt ℓ t h1, slitBranch_of_gt ℓ t h2]
      exact congrArg _ (by ring)
  rw [dist_eq_norm, ← AddCircle.coe_sub, hcoe]
  refine (QuotientAddGroup.le_norm_iff.mp le_rfl _ rfl).trans_eq ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hle) hℓ.le),
    abs_sub_comm (s₁ : ℝ), abs_of_nonneg (sub_nonneg.mpr hle)]

section WithGirth

variable [Finite U] {ℓ : ℝ} (hℓ : 0 < ℓ)
  (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
  (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1)

include hℓ hgirth ht1

private lemma slitCoordEdge_zero (d' : W.graph.Dart) :
    slitCoordEdge ℓ d t d' 0 = slitCoordVert ℓ d t d'.fst := by
  unfold slitCoordEdge slitCoordVert
  split_ifs with h1 h2
  · subst h1
    rw [Set.Icc.coe_zero, slitBranch_of_le ℓ t t.property.1, sub_zero, cutVertDist_fst, add_zero]
  · subst h2
    rw [Set.Icc.coe_zero, sub_zero, SimpleGraph.Dart.fst_symm, cutVertDist_snd hℓ hgirth,
      slitBranch_of_gt ℓ t ht1]
    ring
  · rw [Set.Icc.coe_zero]
    ring

private lemma slitCoordEdge_one (d' : W.graph.Dart) :
    slitCoordEdge ℓ d t d' 1 = slitCoordVert ℓ d t d'.snd := by
  rw [← slitCoordEdge_symm ℓ d t d' 1, unitInterval.symm_one]
  exact slitCoordEdge_zero hℓ hgirth d t ht1 d'.symm

private noncomputable def slitCoord : SimpleGraph.MetricGraph W → ℝ :=
  lift (slitCoordVert ℓ d t) (slitCoordEdge ℓ d t)
    (slitCoordEdge_zero hℓ hgirth d t ht1) (slitCoordEdge_one hℓ hgirth d t ht1)
    (slitCoordEdge_symm ℓ d t)

private lemma slitCoord_vertex (v : U) :
    slitCoord hℓ hgirth d t ht1 (vertex v) = (t : ℝ) * ℓ + cutVertDist ℓ d v :=
  lift_vertex _ _ _ _ _ v

private lemma slitCoord_edgePoint_self (s : unitInterval) :
    slitCoord hℓ hgirth d t ht1 (edgePoint d s) = slitBranch ℓ t s :=
  (lift_edgePoint _ _ _ _ _ d s).trans (ite_eq_left rfl)

private lemma slitCoord_edgePoint_of_edge_ne {d' : W.graph.Dart} (hne : d'.edge ≠ d.edge)
    (s : unitInterval) :
    slitCoord hℓ hgirth d t ht1 (edgePoint d' s) =
      (1 - (s : ℝ)) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.fst) +
        (s : ℝ) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.snd) := by
  have h1 : d' ≠ d := fun h => hne (h ▸ rfl)
  have h2 : d' ≠ d.symm := fun h => hne (by rw [h, SimpleGraph.Dart.edge_symm])
  exact (lift_edgePoint _ _ _ _ _ d' s).trans <| by
    rw [slitCoordEdge, ite_eq_right h1, ite_eq_right h2]
    rfl

private lemma slitCoord_bounds_and_zero (z : SimpleGraph.MetricGraph W) :
    0 ≤ slitCoord hℓ hgirth d t ht1 z ∧
      slitCoord hℓ hgirth d t ht1 z < cutCap ℓ + ℓ ∧
      (slitCoord hℓ hgirth d t ht1 z = 0 ↔ z = edgePoint d t) := by
  induction z using SimpleGraph.MetricGraph.ind with
  | vertex v =>
    rw [slitCoord_vertex]
    refine ⟨by linarith [mul_nonneg t.property.1 hℓ.le, cutVertDist_nonneg ℓ d v],
      by nlinarith [cutVertDist_le_cap hℓ d v], fun hz0 => ?_, fun hzv => ?_⟩
    · have hv_eq : v = d.fst := by_contra fun hne =>
        by linarith [mul_nonneg t.property.1 hℓ.le, ell_le_cutVertDist_of_ne hℓ d hne]
      have ht0 : t = 0 := Subtype.ext <| by
        rw [Set.Icc.coe_zero]
        nlinarith [t.property.1, cutVertDist_nonneg ℓ d v]
      rw [ht0, hv_eq, edgePoint_zero]
    · rcases edgePoint_eq_vertex_iff.mp hzv.symm with ⟨rfl, rfl⟩ | ⟨rfl, _⟩
      · simp [cutVertDist_fst]
      · exact absurd ht1 (lt_irrefl 1)
  | edgePoint d' s hs0 hs1 =>
    by_cases he : d'.edge = d.edge
    · rcases (SimpleGraph.dart_edge_eq_iff d' d).mp he with rfl | rfl
      · exact (slitCoord_edgePoint_self hℓ hgirth d' t ht1 s).symm ▸
          slitBranch_bounds_and_zero hℓ d' t s
      · rw [← edgePoint_symm' d s, slitCoord_edgePoint_self]
        exact slitBranch_bounds_and_zero hℓ d t (unitInterval.symm s)
    · rw [slitCoord_edgePoint_of_edge_ne hℓ hgirth d t ht1 he s]
      have hpos : 0 < (1 - (s : ℝ)) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.fst) +
          (s : ℝ) * ((t : ℝ) * ℓ + cutVertDist ℓ d d'.snd) := by
        by_cases hf : d'.fst = d.fst
        · nlinarith [t.property.1, cutVertDist_nonneg ℓ d d'.fst,
            ell_le_cutVertDist_of_ne hℓ d fun hsnd => d'.fst_ne_snd (hf.trans hsnd.symm),
            mul_pos hs0 hℓ]
        · nlinarith [t.property.1, cutVertDist_nonneg ℓ d d'.snd,
            ell_le_cutVertDist_of_ne hℓ d hf, mul_pos (sub_pos.mpr hs1) hℓ]
      refine ⟨hpos.le, by nlinarith [t.property.1, cutVertDist_le_cap hℓ d d'.fst,
        cutVertDist_le_cap hℓ d d'.snd], fun h0 => absurd h0 hpos.ne', fun heq => ?_⟩
      rcases edgePoint_eq_edgePoint_iff.mp heq with
        ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨_, _, _, _, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ <;> simp_all

private lemma slitCoord_addCircle_lip (hw : W.weight = fun _ => ℓ)
    (x y : SimpleGraph.MetricGraph W) :
    dist (slitCoord hℓ hgirth d t ht1 x : AddCircle (cutCap ℓ + ℓ))
      (slitCoord hℓ hgirth d t ht1 y : AddCircle (cutCap ℓ + ℓ)) ≤ dist x y := by
  refine dist_map_le_of_edgePoint_dist_le
    (fun z => (slitCoord hℓ hgirth d t ht1 z : AddCircle (cutCap ℓ + ℓ)))
    (fun d' s₁ s₂ => ?_) x y
  rw [hw]
  by_cases he : d'.edge = d.edge
  · rcases (SimpleGraph.dart_edge_eq_iff d' d).mp he with rfl | rfl
    · rw [slitCoord_edgePoint_self, slitCoord_edgePoint_self]
      exact slitBranch_addCircle_lip hℓ t s₁ s₂
    · rw [← edgePoint_symm' d s₁, ← edgePoint_symm' d s₂,
        slitCoord_edgePoint_self, slitCoord_edgePoint_self]
      exact (slitBranch_addCircle_lip hℓ t _ _).trans_eq <| by
        rw [unitInterval.coe_symm_eq, unitInterval.coe_symm_eq,
          show (1 - (s₁ : ℝ)) - (1 - s₂) = -((s₁ : ℝ) - s₂) by ring, abs_neg]
  · rw [slitCoord_edgePoint_of_edge_ne hℓ hgirth d t ht1 he s₁,
      slitCoord_edgePoint_of_edge_ne hℓ hgirth d t ht1 he s₂]
    refine (addCircle_dist_le_abs _ _ _).trans ?_
    rw [show _ - _ = ((s₁ : ℝ) - s₂) * (cutVertDist ℓ d d'.snd - cutVertDist ℓ d d'.fst) by ring,
      abs_mul, abs_sub_comm (cutVertDist ℓ d d'.snd)]
    exact mul_le_mul_of_nonneg_left (abs_cutVertDist_sub_le hℓ d d'.adj he) (abs_nonneg _)

private lemma abs_slitCoord_sub_le_of_avoid (hw : W.weight = fun _ => ℓ) {a b : ℝ} (hab : a ≤ b)
    {α : ℝ → SimpleGraph.MetricGraph W}
    (hlip : ∀ u ∈ Set.Icc a b, ∀ v ∈ Set.Icc a b, dist (α u) (α v) ≤ |u - v|)
    (havoid : ∀ u ∈ Set.Icc a b, α u ≠ edgePoint d t) :
    |slitCoord hℓ hgirth d t ht1 (α b) - slitCoord hℓ hgirth d t ht1 (α a)| ≤ b - a :=
  abs_sub_le_of_addCircle_lip (by linarith [show 2 * ℓ ≤ cutCap ℓ from le_max_right _ _])
    (fun u => slitCoord hℓ hgirth d t ht1 (α u)) hab
    (fun u hu => let ⟨h0, hM, hz⟩ := slitCoord_bounds_and_zero hℓ hgirth d t ht1 (α u)
      ⟨lt_of_le_of_ne h0 (Ne.symm (hz.not.mpr (havoid u hu))), hM⟩)
    (fun u hu v hv => (slitCoord_addCircle_lip hℓ hgirth d t ht1 hw (α u) (α v)).trans
      (hlip u hu v hv))

end WithGirth

end SlitCoord

/-! ### 3. Diverging geodesics and the metric tripod identity -/

section TripodProof

private lemma exists_small_step {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ min a b ∧ ε ≤ a ∧ ε ≤ b ∧ 2 * ε ≤ c :=
  let ε := min (min a b) c / 2
  have hε0 : 0 < ε := half_pos (lt_min (lt_min ha hb) hc)
  have h2ε : 2 * ε = min (min a b) c := mul_div_cancel₀ _ two_ne_zero
  have hmin : ε ≤ min a b := by linarith [min_le_left (min a b) c]
  ⟨ε, hε0, hmin, hmin.trans (min_le_left _ _), hmin.trans (min_le_right _ _),
    h2ε.trans_le (min_le_right _ _)⟩

variable {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U} {ℓ : ℝ}

private noncomputable def unitIntervalSub (hℓ : 0 < ℓ) {ε : ℝ} (hε0 : 0 < ε) (t : unitInterval)
    (hε_lo : ε < (t : ℝ) * ℓ) : unitInterval :=
  ⟨(t : ℝ) - ε / ℓ, by linarith [(div_lt_iff₀ hℓ).mpr hε_lo],
    by linarith [div_pos hε0 hℓ, t.property.2]⟩

private noncomputable def unitIntervalAdd (hℓ : 0 < ℓ) {ε : ℝ} (hε0 : 0 < ε) (t : unitInterval)
    (hε_hi : ε < (1 - (t : ℝ)) * ℓ) : unitInterval :=
  ⟨(t : ℝ) + ε / ℓ, by linarith [div_pos hε0 hℓ, t.property.1],
    by linarith [(div_lt_iff₀ hℓ).mpr hε_hi]⟩

private lemma eq_edgePoint_sub_or_add_of_dist_eq (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (d : W.graph.Dart) {t : unitInterval} {ε : ℝ}
    (hε0 : 0 < ε) (hε_lo : ε < (t : ℝ) * ℓ) (hε_hi : ε < (1 - (t : ℝ)) * ℓ)
    {q : SimpleGraph.MetricGraph W} (hdq : dist (edgePoint d t) q = ε) :
    q = edgePoint d (unitIntervalSub hℓ hε0 t hε_lo) ∨
      q = edgePoint d (unitIntervalAdd hℓ hε0 t hε_hi) := by
  have hsame {u : unitInterval}
      (hdu : dist (edgePoint d t : SimpleGraph.MetricGraph W) (edgePoint d u) = ε) :
      (edgePoint d u : SimpleGraph.MetricGraph W) = edgePoint d (unitIntervalSub hℓ hε0 t hε_lo) ∨
        (edgePoint d u : SimpleGraph.MetricGraph W) =
          edgePoint d (unitIntervalAdd hℓ hε0 t hε_hi) := by
    rw [uniform_dist_edgePoint_same hw d t u] at hdu
    have habs : |(t : ℝ) - u| = ε / ℓ := (eq_div_iff hℓ.ne').mpr (by linarith)
    rcases eq_or_eq_neg_of_abs_eq habs with h1 | h2
    · exact Or.inl (congrArg _ (Subtype.ext <| by
        change (u : ℝ) = (t : ℝ) - ε / ℓ
        linarith))
    · exact Or.inr (congrArg _ (Subtype.ext <| by
        change (u : ℝ) = (t : ℝ) + ε / ℓ
        linarith))
  have hvert_gt (u : U) : ε < dist (edgePoint d t : SimpleGraph.MetricGraph W) (vertex u) := by
    rw [dist_edgePoint_vertex, hw]
    exact lt_min (lt_add_of_lt_of_nonneg hε_lo ENNReal.toReal_nonneg)
      (lt_add_of_lt_of_nonneg hε_hi ENNReal.toReal_nonneg)
  induction q using SimpleGraph.MetricGraph.ind with
  | vertex u => exact absurd hdq (ne_of_gt (hvert_gt u))
  | edgePoint d' s hs0 hs1 =>
    by_cases he : d'.edge = d.edge
    · rcases (SimpleGraph.dart_edge_eq_iff d' d).mp he with rfl | rfl
      · exact hsame hdq
      · rw [← edgePoint_symm' d s] at hdq ⊢
        exact hsame hdq
    · rw [dist_edgePoint_eq_min_of_edge_ne (Ne.symm he), hw] at hdq
      exact absurd hdq (ne_of_gt (lt_min
        (lt_add_of_lt_of_nonneg (hvert_gt d'.fst) (mul_nonneg hs0.le hℓ.le))
        (lt_add_of_lt_of_nonneg (hvert_gt d'.snd) (mul_nonneg (sub_nonneg.mpr hs1.le) hℓ.le))))

private lemma exists_dart_of_geodesic_vertex (hw : W.weight = fun _ => ℓ)
    {v₀ : U} {y : SimpleGraph.MetricGraph W}
    {γ : ℝ → SimpleGraph.MetricGraph W} (hγ : IsGeodesic (vertex v₀) y γ)
    {ε : ℝ} (hε0 : 0 < ε) (hε_lt : ε < ℓ) (hεy : ε ≤ dist (vertex v₀) y) :
    ∃ (d : W.graph.Dart) (t : unitInterval),
      d.fst = v₀ ∧ 0 < (t : ℝ) ∧ γ ε = edgePoint d t ∧ (t : ℝ) * ℓ = ε := by
  have hdγ := dist_left hγ ⟨hε0.le, hεy⟩
  rcases eq_vertex_or_edgePoint_of_dist_vertex_lt (v := v₀) (p := γ ε) (fun u hu => by
      rw [hdγ, dist_vertex]
      exact hε_lt.trans_le ((ENNReal.ofReal_le_iff_le_toReal (W.vertexDist_ne_top _ _)).mp
        (ell_le_uniform_vertexDist_of_ne hw hu.symm))) with
    heq | ⟨d, t, hf, ht0, _, hγ_eq, hd⟩
  · rw [heq, dist_self] at hdγ
    linarith
  · rw [hdγ, hw] at hd
    exact ⟨d, t, hf, ht0, hγ_eq, hd.symm⟩

section Diverging

variable (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
  (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)

include hℓ hw hgirth

private lemma contrad_of_slit_rays (d : W.graph.Dart) (t : unitInterval) (ht1 : (t : ℝ) < 1)
    {y₀ w : SimpleGraph.MetricGraph W} {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : IsGeodesic (edgePoint d t) y₀ γ₁) (hγ₂ : IsGeodesic (edgePoint d t) w γ₂)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ dist (edgePoint d t) y₀) (hε2 : ε ≤ dist (edgePoint d t) w)
    (hval1 : slitCoord hℓ hgirth d t ht1 (γ₁ ε) = ε)
    (hval2 : slitCoord hℓ hgirth d t ht1 (γ₂ ε) = (cutCap ℓ + ℓ) - ε)
    (hnot_int : edgePoint d t ∉ interval y₀ w)
    (hperim : dist (edgePoint d t) y₀ + dist (edgePoint d t) w + dist y₀ w < 2 * Real.pi) :
    False := by
  obtain ⟨η, hη⟩ := exists_isGeodesic y₀ w
  have hgeod {z : SimpleGraph.MetricGraph W} {γ : ℝ → SimpleGraph.MetricGraph W}
      (hγ : IsGeodesic (edgePoint d t) z γ) (hεz : ε ≤ dist (edgePoint d t) z) :
      |slitCoord hℓ hgirth d t ht1 z - slitCoord hℓ hgirth d t ht1 (γ ε)| ≤
        dist (edgePoint d t) z - ε := by
    have h := abs_slitCoord_sub_le_of_avoid hℓ hgirth d t ht1 hw hεz
      (fun u hu v hv => (hγ.dist_eq ⟨hε0.le.trans hu.1, hu.2⟩ ⟨hε0.le.trans hv.1, hv.2⟩).le)
      fun u hu heq => by
        have hdu := dist_left hγ ⟨hε0.le.trans hu.1, hu.2⟩
        rw [heq, dist_self] at hdu
        linarith [hu.1]
    rwa [hγ.map_dist] at h
  have hbnd1 := hval1 ▸ hgeod hγ₁ hε1
  have hbnd2 := hval2 ▸ hgeod hγ₂ hε2
  have hbnd3 := abs_slitCoord_sub_le_of_avoid hℓ hgirth d t ht1 hw
    (dist_nonneg (x := y₀) (y := w)) (fun u hu v hv => (hη.dist_eq hu hv).le)
    fun u hu heq => hnot_int (heq ▸ hη.mem_interval hu)
  rw [hη.map_zero, hη.map_dist, sub_zero] at hbnd3
  linarith [(abs_le.mp hbnd1).2, (abs_le.mp hbnd2).1, (abs_le.mp hbnd3).2,
    show 2 * Real.pi - ℓ ≤ cutCap ℓ from le_max_left _ _]

private lemma mem_interval_of_diverging_vertex {v₀ : U} {y₀ w : SimpleGraph.MetricGraph W}
    (hb1 : 0 < dist (vertex v₀) y₀) (hb2 : 0 < dist (vertex v₀) w)
    {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : IsGeodesic (vertex v₀) y₀ γ₁) (hγ₂ : IsGeodesic (vertex v₀) w γ₂)
    (hdiv : ∀ ε, 0 < ε → ε ≤ min (dist (vertex v₀) y₀) (dist (vertex v₀) w) → γ₁ ε ≠ γ₂ ε)
    (hnot_int : vertex v₀ ∉ interval y₀ w)
    (hperim : dist (vertex v₀) y₀ + dist (vertex v₀) w + dist y₀ w < 2 * Real.pi) : False := by
  obtain ⟨ε, hε0, hε_min, hε1, hε2, h2ε⟩ := exists_small_step hb1 hb2 hℓ
  obtain ⟨d₁, t₁, hf1, _, hγ1_eq, hd1⟩ :=
    exists_dart_of_geodesic_vertex hw hγ₁ hε0 (by linarith) hε1
  obtain ⟨d₂, t₂, hf2, ht2_0, hγ2_eq, hd2⟩ :=
    exists_dart_of_geodesic_vertex hw hγ₂ hε0 (by linarith) hε2
  have ht_eq : t₁ = t₂ :=
    Subtype.ext (((eq_div_iff hℓ.ne').mpr hd1).trans ((eq_div_iff hℓ.ne').mpr hd2).symm)
  have hne_edge : d₁.edge ≠ d₂.edge := fun he => by
    rcases (SimpleGraph.dart_edge_eq_iff d₁ d₂).mp he with rfl | rfl
    · exact hdiv ε hε0 hε_min (hγ1_eq.trans (ht_eq ▸ hγ2_eq.symm))
    · exact d₂.snd_ne_fst (hf1.trans hf2.symm)
  have hp_eq : (vertex v₀ : SimpleGraph.MetricGraph W) = edgePoint d₂ 0 :=
    ((edgePoint_zero d₂).trans (congrArg vertex hf2)).symm
  have hval1 : slitCoord hℓ hgirth d₂ 0 zero_lt_one (γ₁ ε) = ε := by
    rw [hγ1_eq, slitCoord_edgePoint_of_edge_ne hℓ hgirth d₂ 0 zero_lt_one hne_edge t₁,
      Set.Icc.coe_zero, zero_mul, zero_add, hf1, ← hf2, cutVertDist_fst, mul_zero, zero_add,
      cutVertDist_adj_fst hℓ d₂ (hf2.trans hf1.symm ▸ d₁.adj) (by rwa [hf2, ← hf1]), zero_add, hd1]
  have hval2 : slitCoord hℓ hgirth d₂ 0 zero_lt_one (γ₂ ε) = (cutCap ℓ + ℓ) - ε := by
    rw [hγ2_eq, slitCoord_edgePoint_self, slitBranch_of_gt ℓ 0 (by simpa using ht2_0),
      Set.Icc.coe_zero, sub_zero, hd2]
  exact contrad_of_slit_rays hℓ hw hgirth d₂ 0 zero_lt_one (hp_eq ▸ hγ₁) (hp_eq ▸ hγ₂) hε0
    (hp_eq ▸ hε1) (hp_eq ▸ hε2) hval1 hval2 (hp_eq ▸ hnot_int) (hp_eq ▸ hperim)

private lemma mem_interval_of_diverging_edgePoint (d : W.graph.Dart) (t : unitInterval)
    (ht0 : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) {y₀ w : SimpleGraph.MetricGraph W}
    (hb1 : 0 < dist (edgePoint d t) y₀) (hb2 : 0 < dist (edgePoint d t) w)
    {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : IsGeodesic (edgePoint d t) y₀ γ₁) (hγ₂ : IsGeodesic (edgePoint d t) w γ₂)
    (hdiv : ∀ ε, 0 < ε → ε ≤ min (dist (edgePoint d t) y₀) (dist (edgePoint d t) w) → γ₁ ε ≠ γ₂ ε)
    (hnot_int : edgePoint d t ∉ interval y₀ w)
    (hperim : dist (edgePoint d t) y₀ + dist (edgePoint d t) w + dist y₀ w < 2 * Real.pi) :
    False := by
  obtain ⟨ε, hε0, hε_min, hε1, hε2, h2ε_R⟩ :=
    exists_small_step hb1 hb2 (lt_min (mul_pos ht0 hℓ) (mul_pos (sub_pos.mpr ht1) hℓ))
  have hε_lo : ε < (t : ℝ) * ℓ := by linarith [h2ε_R.trans (min_le_left _ _)]
  have hε_hi : ε < (1 - (t : ℝ)) * ℓ := by linarith [h2ε_R.trans (min_le_right _ _)]
  have hslit_minus : slitCoord hℓ hgirth d t ht1
      (edgePoint d (unitIntervalSub hℓ hε0 t hε_lo)) = ε := by
    rw [slitCoord_edgePoint_self, show (unitIntervalSub hℓ hε0 t hε_lo : ℝ) = (t : ℝ) - ε / ℓ
      from rfl, slitBranch_of_le ℓ t (by linarith [div_pos hε0 hℓ]), sub_sub_cancel,
      div_mul_cancel₀ _ hℓ.ne']
  have hslit_plus : slitCoord hℓ hgirth d t ht1
      (edgePoint d (unitIntervalAdd hℓ hε0 t hε_hi)) = (cutCap ℓ + ℓ) - ε := by
    rw [slitCoord_edgePoint_self, show (unitIntervalAdd hℓ hε0 t hε_hi : ℝ) = (t : ℝ) + ε / ℓ
      from rfl, slitBranch_of_gt ℓ t (by linarith [div_pos hε0 hℓ]), add_sub_cancel_left,
      div_mul_cancel₀ _ hℓ.ne']
  rcases eq_edgePoint_sub_or_add_of_dist_eq hℓ hw d hε0 hε_lo hε_hi
      (dist_left hγ₁ ⟨hε0.le, hε1⟩) with h1 | h1 <;>
    rcases eq_edgePoint_sub_or_add_of_dist_eq hℓ hw d hε0 hε_lo hε_hi
      (dist_left hγ₂ ⟨hε0.le, hε2⟩) with h2 | h2
  · exact hdiv ε hε0 hε_min (h1.trans h2.symm)
  · exact contrad_of_slit_rays hℓ hw hgirth d t ht1 hγ₁ hγ₂ hε0 hε1 hε2
      (h1.symm ▸ hslit_minus) (h2.symm ▸ hslit_plus) hnot_int hperim
  · exact contrad_of_slit_rays hℓ hw hgirth d t ht1 hγ₂ hγ₁ hε0 hε2 hε1
      (h2.symm ▸ hslit_minus) (h1.symm ▸ hslit_plus) (interval_comm y₀ w ▸ hnot_int)
      (by linarith [dist_comm w y₀])
  · exact hdiv ε hε0 hε_min (h1.trans h2.symm)

private lemma mem_interval_of_diverging_geodesics {pStar y₀ w : SimpleGraph.MetricGraph W}
    (hpy : pStar ≠ y₀) (hpw : pStar ≠ w) {γ₁ γ₂ : ℝ → SimpleGraph.MetricGraph W}
    (hγ₁ : IsGeodesic pStar y₀ γ₁) (hγ₂ : IsGeodesic pStar w γ₂)
    (hdiv : ∀ ε, 0 < ε → ε ≤ min (dist pStar y₀) (dist pStar w) → γ₁ ε ≠ γ₂ ε)
    (hperim : dist pStar y₀ + dist pStar w + dist y₀ w < 2 * Real.pi) :
    pStar ∈ interval y₀ w := by
  by_contra hnot_int
  induction pStar using SimpleGraph.MetricGraph.ind with
  | vertex v₀ =>
    exact mem_interval_of_diverging_vertex hℓ hw hgirth (dist_pos.mpr hpy)
      (dist_pos.mpr hpw) hγ₁ hγ₂ hdiv hnot_int hperim
  | edgePoint d t ht0 ht1 =>
    exact mem_interval_of_diverging_edgePoint hℓ hw hgirth d t ht0 ht1
      (dist_pos.mpr hpy) (dist_pos.mpr hpw) hγ₁ hγ₂ hdiv hnot_int hperim

private lemma mem_interval_of_max_tripodSet {x₀ y₀ w : SimpleGraph.MetricGraph W}
    {γ : ℝ → SimpleGraph.MetricGraph W} (hγ : IsGeodesic x₀ y₀ γ)
    (hperim : dist x₀ y₀ + dist x₀ w + dist y₀ w < 2 * Real.pi)
    {sStar : ℝ} (hs_Icc : sStar ∈ Set.Icc 0 (dist x₀ y₀))
    (hs_eq : sStar + dist (γ sStar) w = dist x₀ w)
    (hs_max : IsMaxOn id { s ∈ Set.Icc 0 (dist x₀ y₀) | s + dist (γ s) w = dist x₀ w } sStar) :
    γ sStar ∈ interval y₀ w := by
  by_cases hpy : γ sStar = y₀
  · exact hpy ▸ left_mem_interval y₀ w
  by_cases hpw : γ sStar = w
  · exact hpw ▸ right_mem_interval y₀ w
  obtain ⟨γw, hγw⟩ := exists_isGeodesic (γ sStar) w
  have hdp_y : dist (γ sStar) y₀ = dist x₀ y₀ - sStar := dist_right hγ hs_Icc
  refine mem_interval_of_diverging_geodesics hℓ hw hgirth hpy hpw
    (hγ.map_dist ▸ hγ.subsegment hs_Icc.1 hs_Icc.2 le_rfl) hγw (fun ε hε0 hε_min heq => ?_)
    (by linarith [hs_Icc.1])
  have hle : sStar + ε ≤ sStar := hs_max ⟨⟨by linarith [hs_Icc.1],
    by linarith [hε_min.trans (min_le_left _ _)]⟩, by
      rw [heq, dist_right hγw ⟨hε0.le, hε_min.trans (min_le_right _ _)⟩]
      linarith⟩
  linarith

end Diverging

end TripodProof

public section MainTripod

/-- In a finite uniform-weight metric graph whose simple cycles have length at least `2 * π`,
every geodesic triangle of perimeter `< 2 * π` satisfies the exact metric tripod identity along
any geodesic side `γ`. -/
theorem dist_geodesic_tripod_eq {U : Type u} [Finite U] {W : SimpleGraph.WeightedGraph U}
    {ℓ : ℝ} (hℓ : 0 < ℓ) (hw : W.weight = fun _ => ℓ)
    (hgirth : ∀ (u : U) (p : W.graph.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    {x₀ y₀ w : SimpleGraph.MetricGraph W} {γ : ℝ → SimpleGraph.MetricGraph W}
    (hγ : IsGeodesic x₀ y₀ γ)
    (hperim : dist x₀ y₀ + dist x₀ w + dist y₀ w < 2 * Real.pi) :
    let Lx := (dist x₀ y₀ + dist x₀ w - dist y₀ w) / 2
    let Lw := (dist x₀ w + dist y₀ w - dist x₀ y₀) / 2
    dist w (γ Lx) = Lw := by
  intro Lx Lw
  let S : Set ℝ := { s ∈ Set.Icc 0 (dist x₀ y₀) | s + dist (γ s) w = dist x₀ w }
  have hS_comp : IsCompact S := IsCompact.of_isClosed_subset isCompact_Icc
    ((continuousOn_id.add (continuous_dist.comp_continuousOn
      (hγ.continuousOn.prodMk continuousOn_const))).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton) fun _ hs => hs.1
  obtain ⟨sStar, ⟨hs_Icc, hs_eq⟩, hs_max⟩ := hS_comp.exists_isMaxOn
    ⟨0, ⟨le_rfl, dist_nonneg⟩, by rw [hγ.map_zero, zero_add]⟩ continuousOn_id
  have hyz_eq : dist y₀ (γ sStar) + dist (γ sStar) w = dist y₀ w :=
    mem_interval_iff.mp (mem_interval_of_max_tripodSet hℓ hw hgirth hγ hperim hs_Icc hs_eq hs_max)
  have hdp_y : dist y₀ (γ sStar) = dist x₀ y₀ - sStar :=
    dist_comm (γ sStar) y₀ ▸ dist_right hγ hs_Icc
  have hLx : Lx = sStar := by
    dsimp only [Lx]
    linarith
  rw [hLx, dist_comm w (γ sStar)]
  dsimp only [Lw]
  linarith

end MainTripod

end Cslib.CAT0.MetricGraphConeCAT0.Internal
