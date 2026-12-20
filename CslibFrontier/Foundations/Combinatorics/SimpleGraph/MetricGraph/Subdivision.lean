/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/MetricGraph/Subdivision.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Geodesic
import Mathlib.Tactic.Linarith

/-!
# Subdivisions of metric graphs and piecewise-affine distance

This module constructs arbitrary finite vertex subdivisions of a `WeightedGraph`, establishes the
isometric equivalence `MetricGraph (subdivide W B hV) ≃ᵢ MetricGraph W`, and proves that the
distance from any fixed point `p : MetricGraph W` is affine along every subdivided edge once the
subdivision includes the distance breakpoints (at most three per edge). The STOC 2027
submission 1056 reference (Definition 5.1 / Lemma 5.2) comes from Issue #4324 context and was
not verified against the primary manuscript.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.MetricGraph.subdivide`: subdivide a weighted graph `W` at a finite
  set of points `B : Finset (MetricGraph W)` containing all original vertices.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.subdivideEquiv`: the isometric equivalence
  `MetricGraph (subdivide W B hV) ≃ᵢ MetricGraph W`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.pointBreakpoints`: a finite set containing all vertices
  and at most three interior breakpoints per edge where `t ↦ dist p (edgePoint d t)` changes slope.

## Main results

* `Cslib.ForMathlib.SimpleGraph.MetricGraph.vertexDist_subdivide`: vertex distances in
  `subdivide W B hV` agree with geodesic distances in `MetricGraph W`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.subdivideEquiv_vertex`,
  `Cslib.ForMathlib.SimpleGraph.MetricGraph.subdivideEquiv_edgePoint`: explicit evaluation of
  `subdivideEquiv`.
* `Cslib.ForMathlib.SimpleGraph.MetricGraph.dist_subdivide_edgePoint_affine`: for any subdivision
  containing `pointBreakpoints W p`, the distance from `p` is affine along every subdivided edge.
-/

public section

open scoped unitInterval
open SimpleGraph SimpleGraph.MetricGraph

namespace Cslib.ForMathlib.SimpleGraph.MetricGraph

universe u

variable {V : Type u} {W : WeightedGraph V}

/-! ### Subdivision graph and weights -/

/-- Two distinct points `x, y ∈ B` are adjacent in the `B`-subdivision if they lie at `s < t`
along some dart `d` of `W` with no point of `B` strictly between them on `d`. -/
@[expose] def SubAdj (W : WeightedGraph V) (B : Finset (MetricGraph W))
    (x y : { z : MetricGraph W // z ∈ B }) : Prop :=
  x ≠ y ∧ ∃ (d : W.graph.Dart) (s t : unitInterval),
    (s : ℝ) < t ∧ edgePoint d s = x.val ∧ edgePoint d t = y.val ∧
      ∀ r : unitInterval, (s : ℝ) < r → (r : ℝ) < t → edgePoint d r ∉ B

theorem subAdj_symm {B : Finset (MetricGraph W)}
    {x y : { z : MetricGraph W // z ∈ B }} (h : SubAdj W B x y) :
    SubAdj W B y x := by
  rcases h with ⟨hne, d, s, t, hst, hs, ht, hmid⟩
  refine ⟨hne.symm, d.symm, unitInterval.symm t, unitInterval.symm s,
    by linarith [unitInterval.coe_symm_eq s, unitInterval.coe_symm_eq t],
    (edgePoint_symm d t).trans ht, (edgePoint_symm d s).trans hs, fun r hr1 hr2 hrB =>
      hmid (unitInterval.symm r)
        (by linarith [unitInterval.coe_symm_eq s, unitInterval.coe_symm_eq r])
        (by linarith [unitInterval.coe_symm_eq t, unitInterval.coe_symm_eq r])
        (edgePoint_symm' d r ▸ hrB)⟩

/-- Two strictly ordered endpoint witnesses along darts of `W` that represent the same ordered
pair of points must agree on the dart and both parameters. -/
theorem subAdj_witness_eq {d₁ d₂ : W.graph.Dart} {s₁ t₁ s₂ t₂ : unitInterval}
    (hs₁ : (s₁ : ℝ) < t₁) (hs₂ : (s₂ : ℝ) < t₂)
    (heq₁ : edgePoint d₁ s₁ = (edgePoint d₂ s₂ : MetricGraph W))
    (heq₂ : edgePoint d₁ t₁ = (edgePoint d₂ t₂ : MetricGraph W)) :
    d₁ = d₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have interior_edge {r₁ r₂ : unitInterval} (hr0 : 0 < (r₁ : ℝ)) (hr1 : (r₁ : ℝ) < 1)
      (heq : edgePoint d₁ r₁ = (edgePoint d₂ r₂ : MetricGraph W)) : d₁.edge = d₂.edge := by
    rcases edgePoint_eq_edgePoint_iff.mp heq with
      ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨_, _, _, _, ⟨heq', _⟩ | ⟨hsym, _⟩⟩
    · exact absurd (congrArg Subtype.val h1) hr0.ne'
    · exact absurd (congrArg Subtype.val h2) hr1.ne
    · exact congrArg Dart.edge heq'
    · exact hsym ▸ d₂.edge_symm
  have he : d₁.edge = d₂.edge := by
    by_cases ht1 : (t₁ : ℝ) < 1
    · exact interior_edge (s₁.property.1.trans_lt hs₁) ht1 heq₂
    · by_cases hs10 : 0 < (s₁ : ℝ)
      · exact interior_edge hs10 (hs₁.trans_le t₁.property.2) heq₁
      · have hs1eq : s₁ = 0 := Subtype.ext (le_antisymm (not_lt.mp hs10) s₁.property.1)
        have ht1eq : t₁ = 1 := Subtype.ext (le_antisymm t₁.property.2 (not_lt.mp ht1))
        subst hs1eq ht1eq
        rcases edgePoint_eq_vertex_iff.mp (heq₁.symm.trans (edgePoint_zero d₁)) with
          ⟨rfl, hf1⟩ | ⟨rfl, _⟩ <;>
          rcases edgePoint_eq_vertex_iff.mp (heq₂.symm.trans (edgePoint_one d₁)) with
            ⟨rfl, _⟩ | ⟨rfl, hs2⟩
        · exact absurd hs₂ (lt_irrefl _)
        · rw [← Dart.sym2Mk_fst_snd d₁, ← Dart.sym2Mk_fst_snd d₂, hf1, hs2]
        · exact absurd hs₂ (by norm_num)
        · exact absurd hs₂ (lt_irrefl _)
  rcases (dart_edge_eq_iff d₁ d₂).mp he with rfl | rfl
  · exact ⟨rfl, edgePoint_injective d₁ heq₁, edgePoint_injective d₁ heq₂⟩
  · have hs' := edgePoint_injective d₂.symm (heq₁.trans (edgePoint_symm d₂ s₂).symm)
    have ht' := edgePoint_injective d₂.symm (heq₂.trans (edgePoint_symm d₂ t₂).symm)
    have hlt : 1 - (s₂ : ℝ) < 1 - (t₂ : ℝ) := by
      simpa only [← unitInterval.coe_symm_eq, ← hs', ← ht'] using hs₁
    linarith

private theorem subAdj_witness_sym2_len {x y : MetricGraph W} (_hne : x ≠ y)
    {d₁ d₂ : W.graph.Dart} {s₁ t₁ s₂ t₂ : unitInterval}
    (hs₁ : (s₁ : ℝ) < t₁) (hs₂ : (s₂ : ℝ) < t₂)
    (heq₁ : s(edgePoint d₁ s₁, edgePoint d₁ t₁) = s(x, y))
    (heq₂ : s(edgePoint d₂ s₂, edgePoint d₂ t₂) = s(x, y)) :
    ((t₁ : ℝ) - s₁) * W.weight d₁.edge = ((t₂ : ℝ) - s₂) * W.weight d₂.edge := by
  have heq : s(edgePoint d₁ s₁, edgePoint d₁ t₁) = s(edgePoint d₂ s₂, edgePoint d₂ t₂) :=
    heq₁.trans heq₂.symm
  rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · obtain ⟨rfl, rfl, rfl⟩ := subAdj_witness_eq hs₁ hs₂ ha hb
    rfl
  · rw [← edgePoint_symm d₂ s₂] at hb
    rw [← edgePoint_symm d₂ t₂] at ha
    have hs₂' : (unitInterval.symm t₂ : ℝ) < unitInterval.symm s₂ := by
      change 1 - (t₂ : ℝ) < 1 - s₂; linarith
    obtain ⟨rfl, rfl, rfl⟩ := subAdj_witness_eq hs₁ hs₂' ha hb
    simp only [unitInterval.coe_symm_eq, Dart.edge_symm]
    ring

open Classical in
/-- Weight of a subdivided edge in `subdivide`: `(t - s) * W.weight d.edge`. -/
noncomputable def subWeight (W : WeightedGraph V) (B : Finset (MetricGraph W))
    (e : Sym2 { z : MetricGraph W // z ∈ B }) : ℝ :=
  if h : ∃ (d : W.graph.Dart) (s t : unitInterval),
      (s : ℝ) < t ∧ s(edgePoint d s, edgePoint d t) = Sym2.map Subtype.val e
  then
    let d := Classical.choose h
    let s := Classical.choose (Classical.choose_spec h)
    let t := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
    ((t : ℝ) - s) * W.weight d.edge
  else 1

theorem subWeight_eq_of_witness {B : Finset (MetricGraph W)}
    {x y : { z : MetricGraph W // z ∈ B }} (hne : x.val ≠ y.val)
    {d : W.graph.Dart} {s t : unitInterval} (hst : (s : ℝ) < t)
    (hs : edgePoint d s = x.val) (ht : edgePoint d t = y.val) :
    subWeight W B s(x, y) = ((t : ℝ) - s) * W.weight d.edge := by
  classical
  have hex : ∃ (d₀ : W.graph.Dart) (s₀ t₀ : unitInterval),
      (s₀ : ℝ) < t₀ ∧ s(edgePoint d₀ s₀, edgePoint d₀ t₀) = Sym2.map Subtype.val s(x, y) :=
    ⟨d, s, t, hst, by change s(edgePoint d s, edgePoint d t) = s(x.val, y.val); rw [hs, ht]⟩
  simp only [subWeight, hex, ↓reduceDIte]
  have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hex))
  have hsym2 : s(edgePoint (Classical.choose hex) (Classical.choose (Classical.choose_spec hex)),
      edgePoint (Classical.choose hex)
        (Classical.choose (Classical.choose_spec (Classical.choose_spec hex)))) =
      s(x.val, y.val) := by
    change _ = Sym2.map Subtype.val s(x, y)
    exact hspec.2
  exact subAdj_witness_sym2_len hne hspec.1 hst hsym2 (by rw [hs, ht])

private def subdivideGraph (W : WeightedGraph V) (B : Finset (MetricGraph W)) :
    SimpleGraph { z : MetricGraph W // z ∈ B } where
  Adj := SubAdj W B
  symm := ⟨fun _ _ h => subAdj_symm h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Along dart `d`, any two points `s ≤ t` of `B` on `d` are reachable in the `B`-subdivision. -/
private theorem reachable_along_dart {B : Finset (MetricGraph W)}
    (d : W.graph.Dart) (s t : unitInterval)
    (hs : edgePoint d s ∈ B) (ht : edgePoint d t ∈ B) (hle : (s : ℝ) ≤ t) :
    (subdivideGraph W B).Reachable ⟨edgePoint d s, hs⟩ ⟨edgePoint d t, ht⟩ := by
  classical
  let P (u : unitInterval) : Finset unitInterval :=
    (B.preimage (edgePoint d) (edgePoint_injective d).injOn).filter
      (fun r => (u : ℝ) < r ∧ (r : ℝ) ≤ t)
  induction hcard : (P s).card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rcases eq_or_lt_of_le hle with hst | hst
    · obtain rfl : s = t := Subtype.ext hst
      exact Reachable.refl _
    · have htP : t ∈ P s := Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr ht, hst, le_rfl⟩
      let rmin := (P s).min' ⟨t, htP⟩
      have hrP := Finset.mem_filter.mp ((P s).min'_mem ⟨t, htP⟩)
      have hrB : edgePoint d rmin ∈ B := Finset.mem_preimage.mp hrP.1
      have hsr : (s : ℝ) < rmin := hrP.2.1
      have hrt : (rmin : ℝ) ≤ t := hrP.2.2
      have hno : ∀ r : unitInterval, (s : ℝ) < r → (r : ℝ) < rmin → edgePoint d r ∉ B :=
        fun r h1 h2 hr => not_le.mpr h2 <| (P s).min'_le r
          (Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr hr, h1, h2.le.trans hrt⟩)
      have hlt_card : (P rmin).card < n := by
        rw [← hcard]
        refine Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr ⟨fun r hr => ?_, fun heq => ?_⟩)
        · rcases Finset.mem_filter.mp hr with ⟨hr1, h1, h2⟩
          exact Finset.mem_filter.mpr ⟨hr1, hsr.trans h1, h2⟩
        · have hm : rmin ∈ P s := (P s).min'_mem ⟨t, htP⟩
          rw [← heq] at hm
          exact (Finset.mem_filter.mp hm).2.1.false
      have hadj : (subdivideGraph W B).Adj ⟨edgePoint d s, hs⟩ ⟨edgePoint d rmin, hrB⟩ :=
        ⟨fun h => hsr.ne (congrArg Subtype.val (edgePoint_injective d (congrArg Subtype.val h))),
          d, s, rmin, hsr, rfl, rfl, hno⟩
      exact hadj.reachable.trans (ih (P rmin).card hlt_card rmin hrB hrt rfl)

/-- Subdivide a connected weighted graph `W` at a finite set of points `B` containing
all original vertices. -/
noncomputable def subdivide (W : WeightedGraph V)
    (B : Finset (MetricGraph W)) (hV : ∀ v : V, vertex v ∈ B) :
    WeightedGraph { z : MetricGraph W // z ∈ B } where
  graph := subdivideGraph W B
  weight := subWeight W B
  weight_pos {x y} h := by
    rcases h with ⟨hne, d, s, t, hst, hs, ht, _⟩
    rw [subWeight_eq_of_witness (fun h1 => hne (Subtype.ext h1)) hst hs ht]
    exact mul_pos (sub_pos.mpr hst) (W.dart_weight_pos d)
  connected := by
    classical
    rw [connected_iff_exists_forall_reachable]
    obtain ⟨v₀⟩ := W.connected.nonempty
    refine ⟨⟨vertex v₀, hV v₀⟩, fun ⟨x, hx⟩ => ?_⟩
    have hVreach (u : V) :
        (subdivideGraph W B).Reachable ⟨vertex v₀, hV v₀⟩ ⟨vertex u, hV u⟩ := by
      obtain ⟨p⟩ := W.connected v₀ u
      induction p with
      | nil => exact Reachable.refl _
      | cons h _ ih =>
        let d : W.graph.Dart := ⟨(_, _), h⟩
        have hreach := reachable_along_dart d 0 1 (edgePoint_zero d ▸ hV d.fst)
          (edgePoint_one d ▸ hV d.snd) zero_le_one
        simp only [edgePoint_zero, edgePoint_one] at hreach
        exact hreach.trans ih
    induction x using ind_simple with
    | vertex u => exact hVreach u
    | edgePoint d s =>
      have hreach := reachable_along_dart d 0 s (edgePoint_zero d ▸ hV d.fst) hx s.property.1
      simp only [edgePoint_zero] at hreach
      exact (hVreach d.fst).trans hreach

@[simp]
theorem subdivide_adj_iff {B : Finset (MetricGraph W)} {hV : ∀ v, vertex v ∈ B}
    {x y : { z : MetricGraph W // z ∈ B }} :
    (subdivide W B hV).graph.Adj x y ↔ SubAdj W B x y := Iff.rfl

/-! ### Isometric equivalence between a subdivision and the original metric graph -/

private noncomputable def interpUnit (s t r : unitInterval) (hst : (s : ℝ) ≤ t) : unitInterval :=
  ⟨(1 - (r : ℝ)) * s + r * t,
    add_nonneg (mul_nonneg (unitInterval.one_sub_nonneg r) s.property.1)
      (mul_nonneg r.property.1 t.property.1),
    by nlinarith [r.property.1, r.property.2, s.property.2, t.property.2]⟩

private theorem interpUnit_zero (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
    interpUnit s t 0 hst = s :=
  Subtype.ext (by simp [interpUnit])

private theorem interpUnit_one (s t : unitInterval) (hst : (s : ℝ) ≤ t) :
    interpUnit s t 1 hst = t :=
  Subtype.ext (by simp [interpUnit])

private theorem interpUnit_symm (s t r : unitInterval) (hst : (s : ℝ) ≤ t)
    (hst' : (unitInterval.symm t : ℝ) ≤ unitInterval.symm s) :
    interpUnit (unitInterval.symm t) (unitInterval.symm s) (unitInterval.symm r) hst' =
      unitInterval.symm (interpUnit s t r hst) := by
  ext
  change (1 - (1 - (r : ℝ))) * (1 - t) + (1 - r) * (1 - s) = 1 - ((1 - r) * s + r * t)
  ring

private theorem interpUnit_mem_Ioo (s t r : unitInterval) (hst : (s : ℝ) < t)
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) :
    (s : ℝ) < interpUnit s t r hst.le ∧ (interpUnit s t r hst.le : ℝ) < t := by
  constructor <;> dsimp only [interpUnit] <;> nlinarith

private theorem abs_interpUnit_sub (s t r₁ r₂ : unitInterval) (hst : (s : ℝ) ≤ t) :
    |(interpUnit s t r₁ hst : ℝ) - interpUnit s t r₂ hst| = |(r₁ : ℝ) - r₂| * (t - s) := by
  dsimp only [interpUnit]
  have hsub : ((1 - (r₁ : ℝ)) * s + r₁ * t) - ((1 - (r₂ : ℝ)) * s + r₂ * t) =
      ((r₁ : ℝ) - r₂) * (t - s) := by ring
  rw [hsub, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]

private noncomputable def subDartOrigin {B : Finset (MetricGraph W)}
    {hV : ∀ v, vertex v ∈ B} (d' : (subdivide W B hV).graph.Dart) : W.graph.Dart :=
  Classical.choose d'.adj.2

private noncomputable def subDartStart {B : Finset (MetricGraph W)}
    {hV : ∀ v, vertex v ∈ B} (d' : (subdivide W B hV).graph.Dart) : unitInterval :=
  Classical.choose (Classical.choose_spec d'.adj.2)

private noncomputable def subDartEnd {B : Finset (MetricGraph W)}
    {hV : ∀ v, vertex v ∈ B} (d' : (subdivide W B hV).graph.Dart) : unitInterval :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec d'.adj.2))

private theorem subDart_spec {B : Finset (MetricGraph W)} {hV : ∀ v, vertex v ∈ B}
    (d' : (subdivide W B hV).graph.Dart) :
    (subDartStart d' : ℝ) < subDartEnd d' ∧
    edgePoint (subDartOrigin d') (subDartStart d') = d'.fst.val ∧
    edgePoint (subDartOrigin d') (subDartEnd d') = d'.snd.val ∧
    ∀ r : unitInterval, (subDartStart d' : ℝ) < r → (r : ℝ) < subDartEnd d' →
      edgePoint (subDartOrigin d') r ∉ B :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec d'.adj.2))

private theorem subDart_weight {B : Finset (MetricGraph W)} {hV : ∀ v, vertex v ∈ B}
    (d' : (subdivide W B hV).graph.Dart) :
    (subdivide W B hV).weight d'.edge =
      ((subDartEnd d' : ℝ) - subDartStart d') * W.weight (subDartOrigin d').edge := by
  have hsp := subDart_spec d'
  exact subWeight_eq_of_witness (fun h => d'.fst_ne_snd (Subtype.ext h)) hsp.1 hsp.2.1 hsp.2.2.1

private theorem subDartStart_lt_end {B : Finset (MetricGraph W)} {hV : ∀ v, vertex v ∈ B}
    (d' : (subdivide W B hV).graph.Dart) : (subDartStart d' : ℝ) < subDartEnd d' :=
  (subDart_spec d').1

private theorem subDart_symm {B : Finset (MetricGraph W)} {hV : ∀ v, vertex v ∈ B}
    (d' : (subdivide W B hV).graph.Dart) :
    subDartOrigin d'.symm = (subDartOrigin d').symm ∧
    subDartStart d'.symm = unitInterval.symm (subDartEnd d') ∧
    subDartEnd d'.symm = unitInterval.symm (subDartStart d') := by
  have h1 := subDart_spec d'
  have h2 := subDart_spec d'.symm
  exact subAdj_witness_eq h2.1
    (by linarith [h1.1, unitInterval.coe_symm_eq (subDartStart d'),
      unitInterval.coe_symm_eq (subDartEnd d')])
    (h2.2.1.trans (h1.2.2.1.symm.trans (edgePoint_symm _ _).symm))
    (h2.2.2.1.trans (h1.2.1.symm.trans (edgePoint_symm _ _).symm))

private noncomputable def subdivideToMetric {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) :
    MetricGraph (subdivide W B hV) → MetricGraph W :=
  lift (fun x => x.val)
    (fun d' r => edgePoint (subDartOrigin d')
      (interpUnit (subDartStart d') (subDartEnd d') r (subDartStart_lt_end d').le))
    (fun d' => by simp only [interpUnit_zero]; exact (subDart_spec d').2.1)
    (fun d' => by simp only [interpUnit_one]; exact (subDart_spec d').2.2.1)
    (fun d' r => by
      obtain ⟨hO, hS, hE⟩ := subDart_symm d'
      have hst := (subDartStart_lt_end d').le
      have hst' := (subDartStart_lt_end d'.symm).le
      have hcongr :
          interpUnit (subDartStart d'.symm) (subDartEnd d'.symm) (unitInterval.symm r) hst' =
          unitInterval.symm (interpUnit (subDartStart d') (subDartEnd d') r hst) := by
        simp only [hS, hE]
        exact interpUnit_symm _ _ r hst _
      rw [hcongr, hO, edgePoint_symm])

private theorem subdivideToMetric_dist_le [Finite V] {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) (p q : MetricGraph (subdivide W B hV)) :
    dist (subdivideToMetric hV p) (subdivideToMetric hV q) ≤ dist p q := by
  refine dist_map_le_of_edgePoint_dist_le (subdivideToMetric hV) (fun d' r₁ r₂ => ?_) p q
  simp only [subdivideToMetric, lift_edgePoint]
  refine (dist_edgePoint_self_le _ _ _).trans_eq ?_
  rw [subDart_weight d', abs_interpUnit_sub]
  ring

private theorem subInterval_outside_of_mem {B : Finset (MetricGraph W)}
    {hV : ∀ v : V, vertex v ∈ B} (d' : (subdivide W B hV).graph.Dart)
    {r : unitInterval} (hrB : edgePoint (subDartOrigin d') r ∈ B) :
    (r : ℝ) ≤ subDartStart d' ∨ (subDartEnd d' : ℝ) ≤ r := by
  by_contra hnot
  push Not at hnot
  exact (subDart_spec d').2.2.2 r hnot.1 hnot.2 hrB

private theorem subInterval_disjoint_of_edge_ne {B : Finset (MetricGraph W)}
    {hV : ∀ v : V, vertex v ∈ B} {d₁' d₂' : (subdivide W B hV).graph.Dart}
    (hne : d₁'.edge ≠ d₂'.edge) (heq : subDartOrigin d₁' = subDartOrigin d₂') :
    (subDartEnd d₁' : ℝ) ≤ subDartStart d₂' ∨ (subDartEnd d₂' : ℝ) ≤ subDartStart d₁' := by
  by_contra hnot
  rcases not_or.mp hnot with ⟨h1, h2⟩
  push Not at h1 h2
  have hsp1 := subDart_spec d₁'
  have hsp2 := subDart_spec d₂'
  have hs1 := (subInterval_outside_of_mem d₂' (heq ▸ hsp1.2.1 ▸ d₁'.fst.property)).resolve_right
    h2.not_ge
  have hs2 :=
    (subInterval_outside_of_mem d₁' (heq.symm ▸ hsp2.2.1 ▸ d₂'.fst.property)).resolve_right
      h1.not_ge
  have ht1 :=
    (subInterval_outside_of_mem d₁' (heq.symm ▸ hsp2.2.2.1 ▸ d₂'.snd.property)).resolve_left
      h2.not_ge
  have ht2 := (subInterval_outside_of_mem d₂' (heq ▸ hsp1.2.2.1 ▸ d₁'.snd.property)).resolve_left
    h1.not_ge
  have hfst : d₁'.fst = d₂'.fst :=
    Subtype.ext (by rw [← hsp1.2.1, ← hsp2.2.1, heq, Subtype.ext (le_antisymm hs1 hs2)])
  have hsnd : d₁'.snd = d₂'.snd :=
    Subtype.ext (by rw [← hsp1.2.2.1, ← hsp2.2.2.1, heq, Subtype.ext (le_antisymm ht1 ht2)])
  exact hne (by rw [← Dart.sym2Mk_fst_snd d₁', ← Dart.sym2Mk_fst_snd d₂', hfst, hsnd])

/-- Every `B`-free sub-interval `[u₁, u₂]` along `d` (either nontrivial or outside `B`) is bracketed
by a unique subdivided dart `d'` whose affine image covers `[u₁, u₂]`. -/
private theorem exists_bracket_subDart {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) (d : W.graph.Dart) {u₁ u₂ : unitInterval} (hle : (u₁ : ℝ) ≤ u₂)
    (hno : ∀ r : unitInterval, (u₁ : ℝ) < r → (r : ℝ) < u₂ → edgePoint d r ∉ B)
    (hsep : (u₁ : ℝ) < u₂ ∨ edgePoint d u₁ ∉ B) :
    ∃ d' : (subdivide W B hV).graph.Dart,
      subDartOrigin d' = d ∧ (subDartStart d' : ℝ) ≤ u₁ ∧ (u₂ : ℝ) ≤ subDartEnd d' ∧
      ∀ u : unitInterval, (subDartStart d' : ℝ) ≤ u → (u : ℝ) ≤ subDartEnd d' →
        ∃ τ : unitInterval,
          (τ : ℝ) = ((u : ℝ) - subDartStart d') / ((subDartEnd d' : ℝ) - subDartStart d') ∧
          subdivideToMetric hV (edgePoint d' τ) = edgePoint d u := by
  classical
  let P : Finset unitInterval := B.preimage (edgePoint d) (edgePoint_injective d).injOn
  let P_le := P.filter (fun q : unitInterval => (q : ℝ) ≤ u₁)
  let P_ge := P.filter (fun q : unitInterval => (u₂ : ℝ) ≤ q)
  have hle_ne : P_le.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_preimage.mpr (by rw [edgePoint_zero]; exact hV d.fst), u₁.property.1⟩⟩
  have hge_ne : P_ge.Nonempty := ⟨1, Finset.mem_filter.mpr
    ⟨Finset.mem_preimage.mpr (by rw [edgePoint_one]; exact hV d.snd), u₂.property.2⟩⟩
  let s : unitInterval := P_le.max' hle_ne
  let t : unitInterval := P_ge.min' hge_ne
  have hsF := Finset.mem_filter.mp (P_le.max'_mem hle_ne)
  have htF := Finset.mem_filter.mp (P_ge.min'_mem hge_ne)
  have hsB : edgePoint d s ∈ B := Finset.mem_preimage.mp hsF.1
  have htB : edgePoint d t ∈ B := Finset.mem_preimage.mp htF.1
  have hst : (s : ℝ) < t := by
    refine lt_of_le_of_ne (hsF.2.trans (hle.trans htF.2)) fun h => ?_
    rcases hsep with hlt | hu₁
    · linarith [hsF.2, htF.2]
    · exact hu₁ (Subtype.ext (le_antisymm (h ▸ htF.2 |>.trans' hle) hsF.2) ▸ hsB)
  have hno' : ∀ r : unitInterval, (s : ℝ) < r → (r : ℝ) < t → edgePoint d r ∉ B := by
    intro r hsr hrt hrB
    have hrP : r ∈ P := Finset.mem_preimage.mpr hrB
    have h1 : (u₁ : ℝ) < r := not_le.mp fun h =>
      not_le_of_gt hsr (Finset.le_max' P_le r (Finset.mem_filter.mpr ⟨hrP, h⟩))
    have h2 : (r : ℝ) < u₂ := not_le.mp fun h =>
      not_le_of_gt hrt (Finset.min'_le P_ge r (Finset.mem_filter.mpr ⟨hrP, h⟩))
    exact hno r h1 h2 hrB
  let d' : (subdivide W B hV).graph.Dart :=
    ⟨(⟨edgePoint d s, hsB⟩, ⟨edgePoint d t, htB⟩),
      ⟨fun h => hst.ne (congrArg Subtype.val (edgePoint_injective d (congrArg Subtype.val h))),
        d, s, t, hst, rfl, rfl, hno'⟩⟩
  obtain ⟨hO, hS, hE⟩ :=
    subAdj_witness_eq (subDart_spec d').1 hst (subDart_spec d').2.1 (subDart_spec d').2.2.1
  refine ⟨d', hO, hS.symm ▸ hsF.2, hE.symm ▸ htF.2, fun u hus hut => ?_⟩
  have hst' := subDartStart_lt_end d'
  let τ : unitInterval := ⟨((u : ℝ) - subDartStart d') / ((subDartEnd d' : ℝ) - subDartStart d'),
    div_nonneg (sub_nonneg.mpr hus) (sub_nonneg.mpr hst'.le),
    div_le_one_of_le₀ (by linarith) (sub_nonneg.mpr hst'.le)⟩
  refine ⟨τ, rfl, ?_⟩
  simp only [subdivideToMetric, lift_edgePoint, hO]
  congr 1
  ext
  change (1 - (((u : ℝ) - subDartStart d') / ((subDartEnd d' : ℝ) - subDartStart d'))) *
      subDartStart d' +
    (((u : ℝ) - subDartStart d') / ((subDartEnd d' : ℝ) - subDartStart d')) * subDartEnd d' = u
  field_simp [sub_ne_zero.mpr hst'.ne']
  ring

private theorem subdivideToMetric_bijective {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) : Function.Bijective (subdivideToMetric hV) := by
  have hint_not_mem (d' : (subdivide W B hV).graph.Dart) {τ : unitInterval}
      (h0 : 0 < (τ : ℝ)) (h1 : (τ : ℝ) < 1) : subdivideToMetric hV (edgePoint d' τ) ∉ B := by
    obtain ⟨hs, ht⟩ := interpUnit_mem_Ioo _ _ τ (subDartStart_lt_end d') h0 h1
    simp only [subdivideToMetric, lift_edgePoint]
    exact (subDart_spec d').2.2.2 _ hs ht
  have hmv (x : { z : MetricGraph W // z ∈ B }) : subdivideToMetric hV (vertex x) = x.val :=
    lift_vertex _ _ _ _ _ x
  refine ⟨fun p q hpq => ?_, fun y => ?_⟩
  · induction p using ind with
    | vertex x =>
      rw [hmv] at hpq
      induction q using ind with
      | vertex y => exact congrArg vertex (Subtype.ext (hmv y ▸ hpq))
      | edgePoint d' τ h0 h1 => exact absurd (hpq ▸ x.property) (hint_not_mem d' h0 h1)
    | edgePoint d₁' τ₁ h10 h11 =>
      induction q using ind with
      | vertex y => exact absurd ((hmv y ▸ hpq).symm ▸ y.property) (hint_not_mem d₁' h10 h11)
      | edgePoint d₂' τ₂ h20 h21 =>
        obtain ⟨hs1, ht1⟩ := interpUnit_mem_Ioo _ _ τ₁ (subDartStart_lt_end d₁') h10 h11
        wlog hO : subDartOrigin d₁' = subDartOrigin d₂' generalizing d₂' τ₂
        · rw [← edgePoint_symm d₂' τ₂] at hpq ⊢
          refine this d₂'.symm (unitInterval.symm τ₂)
            (by rw [unitInterval.coe_symm_eq]; linarith)
            (by rw [unitInterval.coe_symm_eq]; linarith) hpq ?_
          simp only [subdivideToMetric, lift_edgePoint] at hpq
          rcases edgePoint_eq_edgePoint_iff.mp hpq with
            ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨_, _, _, _, ⟨h, _⟩ | ⟨h, _⟩⟩
          · exact absurd (congrArg Subtype.val h0) ((subDartStart d₁').property.1.trans_lt hs1).ne'
          · exact absurd (congrArg Subtype.val h1) (ht1.trans_le (subDartEnd d₁').property.2).ne
          · exact h
          · exact absurd (h.trans (by rw [(subDart_symm d₂').1, Dart.symm_symm])) hO
        simp only [subdivideToMetric, lift_edgePoint, ← hO] at hpq
        have hu := edgePoint_injective (subDartOrigin d₁') hpq
        obtain ⟨hs2, ht2⟩ := interpUnit_mem_Ioo _ _ τ₂ (subDartStart_lt_end d₂') h20 h21
        have hde : d₁'.edge = d₂'.edge := by_contra fun hne => by
          rcases subInterval_disjoint_of_edge_ne hne hO with h | h <;>
            linarith [congrArg Subtype.val hu]
        rcases (dart_edge_eq_iff d₁' d₂').mp hde with rfl | hsym
        · exact congrArg (edgePoint d₁') (Subtype.ext <| by
            have hval := congrArg Subtype.val hu
            dsimp only [interpUnit] at hval
            nlinarith [subDartStart_lt_end d₁'])
        · exact ((subDartOrigin d₂').symm_ne
            (((subDart_symm d₂').1.symm.trans (congrArg subDartOrigin hsym).symm).trans hO)).elim
  · induction y using ind_simple with
    | vertex v => exact ⟨vertex ⟨vertex v, hV v⟩, hmv _⟩
    | edgePoint d u =>
      by_cases hu : edgePoint d u ∈ B
      · exact ⟨vertex ⟨edgePoint d u, hu⟩, hmv _⟩
      · obtain ⟨d', -, hs, ht, hhit⟩ := exists_bracket_subDart hV d le_rfl
          (fun _ h1 h2 => (h1.trans h2).false.elim) (Or.inr hu)
        obtain ⟨τ, -, hτ⟩ := hhit u hs ht
        exact ⟨edgePoint d' τ, hτ⟩

private theorem subdivideToMetric_symm_dist_le [Finite V] {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) (x y : MetricGraph W) :
    dist ((Equiv.ofBijective (subdivideToMetric hV) (subdivideToMetric_bijective hV)).symm x)
      ((Equiv.ofBijective (subdivideToMetric hV) (subdivideToMetric_bijective hV)).symm y) ≤
      dist x y := by
  classical
  let e := Equiv.ofBijective (subdivideToMetric hV) (subdivideToMetric_bijective hV)
  refine dist_map_le_of_edgePoint_dist_le e.symm (fun d u₁ u₂ => ?_) x y
  wlog hle : (u₁ : ℝ) ≤ u₂ generalizing u₁ u₂
  · rw [dist_comm, abs_sub_comm]
    exact this u₂ u₁ (le_of_not_ge hle)
  let P : Finset unitInterval := B.preimage (edgePoint d) (edgePoint_injective d).injOn
  let mid (a b : unitInterval) : Finset unitInterval :=
    P.filter (fun r => (a : ℝ) < r ∧ (r : ℝ) < b)
  induction hcard : (mid u₁ u₂).card using Nat.strong_induction_on generalizing u₁ u₂ with
  | ind n ih =>
    rcases eq_or_lt_of_le hle with hu | hlt
    · simp [Subtype.ext hu]
    · by_cases hne : (mid u₁ u₂).Nonempty
      · obtain ⟨r, hr⟩ := hne
        have hrF := Finset.mem_filter.mp hr
        have hlt1 : (mid u₁ r).card < n := hcard ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hqP, h1, h2⟩
              exact Finset.mem_filter.mpr ⟨hqP, h1, h2.trans hrF.2.2⟩,
             fun heq => (Finset.mem_filter.mp (heq ▸ hr)).2.2.false⟩)
        have hlt2 : (mid r u₂).card < n := hcard ▸ Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨fun q hq => by
              rcases Finset.mem_filter.mp hq with ⟨hqP, h1, h2⟩
              exact Finset.mem_filter.mpr ⟨hqP, hrF.2.1.trans h1, h2⟩,
             fun heq => (Finset.mem_filter.mp (heq ▸ hr)).2.1.false⟩)
        have h1 := ih (mid u₁ r).card hlt1 u₁ r hrF.2.1.le rfl
        have h2 := ih (mid r u₂).card hlt2 r u₂ hrF.2.2.le rfl
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]
        rw [abs_of_nonpos (sub_nonpos.mpr hrF.2.1.le)] at h1
        rw [abs_of_nonpos (sub_nonpos.mpr hrF.2.2.le)] at h2
        linarith [dist_triangle (e.symm (edgePoint d u₁)) (e.symm (edgePoint d r))
          (e.symm (edgePoint d u₂))]
      · have hno : ∀ r : unitInterval, (u₁ : ℝ) < r → (r : ℝ) < u₂ → edgePoint d r ∉ B :=
          fun r h1 h2 hrB => hne ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_preimage.mpr hrB, h1, h2⟩⟩
        obtain ⟨d', hO, hs, ht, hhit⟩ := exists_bracket_subDart hV d hlt.le hno (Or.inl hlt)
        obtain ⟨τ₁, hτ₁, heq₁⟩ := hhit u₁ hs (hlt.le.trans ht)
        obtain ⟨τ₂, hτ₂, heq₂⟩ := hhit u₂ (hs.trans hlt.le) ht
        have he1 : e.symm (edgePoint d u₁) = edgePoint d' τ₁ :=
          e.symm_apply_eq.mpr heq₁.symm
        have he2 : e.symm (edgePoint d u₂) = edgePoint d' τ₂ :=
          e.symm_apply_eq.mpr heq₂.symm
        rw [he1, he2]
        refine (dist_edgePoint_self_le d' τ₁ τ₂).trans_eq ?_
        have hpos : (0 : ℝ) < (subDartEnd d' : ℝ) - subDartStart d' :=
          sub_pos.mpr (subDartStart_lt_end d')
        rw [subDart_weight d', hO, hτ₁, hτ₂, ← sub_div, sub_sub_sub_cancel_right, abs_div,
          abs_of_pos hpos]
        field_simp [hpos.ne']

/-- The isometric equivalence `MetricGraph (subdivide W B hV) ≃ᵢ MetricGraph W`. -/
noncomputable def subdivideEquiv [Finite V] {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) :
    MetricGraph (subdivide W B hV) ≃ᵢ MetricGraph W where
  toEquiv := Equiv.ofBijective (subdivideToMetric hV) (subdivideToMetric_bijective hV)
  isometry_toFun := Isometry.of_dist_eq fun p q => by
    let e := Equiv.ofBijective (subdivideToMetric hV) (subdivideToMetric_bijective hV)
    refine le_antisymm (subdivideToMetric_dist_le hV p q) ?_
    have h := subdivideToMetric_symm_dist_le hV (e p) (e q)
    simpa only [e, Equiv.toFun_as_coe, Equiv.symm_apply_apply] using h

@[simp]
theorem subdivideEquiv_vertex [Finite V] {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) (x : { z : MetricGraph W // z ∈ B }) :
    subdivideEquiv hV (vertex x) = x.val := by
  change subdivideToMetric hV (vertex x) = x.val
  simp only [subdivideToMetric, lift_vertex]

/-- Vertex shortest-path distance in `subdivide W B hV` equals extended geodesic distance in
`MetricGraph W`. -/
theorem vertexDist_subdivide [Finite V] {B : Finset (MetricGraph W)}
    {hV : ∀ v : V, vertex v ∈ B} (x y : { z : MetricGraph W // z ∈ B }) :
    vertexDist (subdivide W B hV).graph (subdivide W B hV).weight x y = edist x.val y.val := by
  rw [← edist_vertex (W := subdivide W B hV), ← (subdivideEquiv hV).edist_eq,
    subdivideEquiv_vertex, subdivideEquiv_vertex]

theorem subdivideEquiv_edgePoint [Finite V] {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) (d' : (subdivide W B hV).graph.Dart) (τ : unitInterval) :
    ∃ (d : W.graph.Dart) (s t : unitInterval) (_hst : (s : ℝ) < t),
      edgePoint d s = (d'.fst : MetricGraph W) ∧ edgePoint d t = (d'.snd : MetricGraph W) ∧
      (∀ r : unitInterval, (s : ℝ) < r → (r : ℝ) < t → edgePoint d r ∉ B) ∧
      (subdivide W B hV).weight d'.edge = ((t : ℝ) - s) * W.weight d.edge ∧
      subdivideEquiv hV (edgePoint d' τ) =
        edgePoint d ⟨(1 - (τ : ℝ)) * s + τ * t,
          add_nonneg
            (mul_nonneg (unitInterval.one_sub_nonneg τ) (unitInterval.nonneg s))
            (mul_nonneg (unitInterval.nonneg τ) (unitInterval.nonneg t)),
          (add_le_add
            (mul_le_of_le_one_right (unitInterval.one_sub_nonneg τ) (unitInterval.le_one s))
            (mul_le_of_le_one_right (unitInterval.nonneg τ) (unitInterval.le_one t))).trans_eq
            (sub_add_cancel 1 (τ : ℝ))⟩ := by
  have hsp := subDart_spec d'
  refine ⟨subDartOrigin d', subDartStart d', subDartEnd d', hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2,
    subDart_weight d', ?_⟩
  change subdivideToMetric hV (edgePoint d' τ) = _
  simp only [subdivideToMetric, lift_edgePoint, interpUnit]

/-! ### Per-subdivided-edge affine distance from a point -/


/-- Choose a canonical dart orienting an undirected edge `e : G.edgeSet`. -/
noncomputable def edgeDartOfSym2 {G : SimpleGraph V} (e : G.edgeSet) : G.Dart :=
  ⟨Quot.out e.val, by
    have hmem : Quot.mk (Sym2.Rel V) (Quot.out e.val) ∈ G.edgeSet := by
      rw [Quot.out_eq]
      exact e.property
    exact G.mem_edgeSet.mp hmem⟩

/-- The chosen canonical dart `edgeDartOfSym2 e` lies on edge `e`. -/
@[simp]
theorem edgeDartOfSym2_edge {G : SimpleGraph V} (e : G.edgeSet) :
    (edgeDartOfSym2 e).edge = e.val :=
  Quot.out_eq e.val

/-- If `c` is strictly interior to `[0, 1]` and `edgePoint (edgeDartOfSym2 e) u` agrees with
`edgePoint (edgeDartOfSym2 e') c`, then `e = e'` and `u = c`. -/
theorem edgePoint_edgeDartOfSym2_eq_iff_of_mem_Ioo {e e' : W.graph.edgeSet}
    {u c : unitInterval} (hc0 : (0 : ℝ) < c) (hc1 : (c : ℝ) < 1) :
    edgePoint (edgeDartOfSym2 e) u = (edgePoint (edgeDartOfSym2 e') c : MetricGraph W) ↔
      e = e' ∧ u = c := by
  constructor
  · intro heq
    rcases edgePoint_eq_edgePoint_iff.mp heq with
      ⟨_, ⟨hc0', _⟩ | ⟨hc1', _⟩⟩ | ⟨_, ⟨hc0', _⟩ | ⟨hc1', _⟩⟩ |
      ⟨_, _, _, _, ⟨hd, hu⟩ | ⟨hsym, _⟩⟩
    · exact absurd (congrArg Subtype.val hc0') hc0.ne'
    · exact absurd (congrArg Subtype.val hc1') hc1.ne
    · exact absurd (congrArg Subtype.val hc0') hc0.ne'
    · exact absurd (congrArg Subtype.val hc1') hc1.ne
    · have h' := congrArg Dart.edge hd
      rw [edgeDartOfSym2_edge, edgeDartOfSym2_edge] at h'
      exact ⟨Subtype.ext h', hu⟩
    · have h' := congrArg Dart.edge hsym
      rw [edgeDartOfSym2_edge, Dart.edge_symm, edgeDartOfSym2_edge] at h'
      have he : e = e' := Subtype.ext h'
      subst he
      exact absurd hsym.symm (edgeDartOfSym2 e).symm_ne
  · rintro ⟨rfl, rfl⟩
    rfl

open Classical in
/-- At most three breakpoints along dart `d` where `t ↦ dist p (edgePoint d t)` changes slope. -/
noncomputable def dartBreakpoints [Finite V] (W : WeightedGraph V) (p : MetricGraph W)
    (d : W.graph.Dart) : Finset (MetricGraph W) :=
  let a := dist p (vertex d.fst)
  let b := dist p (vertex d.snd)
  let w := W.weight d.edge
  Function.extend (edgePoint d)
    (fun s₀ =>
      let c₁ := min ((s₀ : ℝ) * w) (b + w)
      let c₂ := min (-(s₀ : ℝ) * w) a
      let t₂ := Set.projIcc 0 1 zero_le_one ((c₁ - a) / (2 * w))
      let t₃ := Set.projIcc 0 1 zero_le_one ((b + w - c₂) / (2 * w))
      {edgePoint d s₀, edgePoint d t₂, edgePoint d t₃})
    (fun _ => {edgePoint d (Set.projIcc 0 1 zero_le_one ((b + w - a) / (2 * w)))})
    p

theorem dartBreakpoints_card_le [Finite V] (W : WeightedGraph V) (p : MetricGraph W)
    (d : W.graph.Dart) : (dartBreakpoints W p d).card ≤ 3 := by
  classical
  rw [dartBreakpoints, Function.extend_def]
  split_ifs
  · exact (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
  · simp

theorem dartBreakpoints_symm [Finite V] (W : WeightedGraph V) (p : MetricGraph W)
    (d : W.graph.Dart) : dartBreakpoints W p d.symm = dartBreakpoints W p d := by
  classical
  have hw0 : W.weight d.edge ≠ 0 := (W.dart_weight_pos d).ne'
  have hsnd : d.symm.snd = d.fst := rfl
  have proj_symm {x y : ℝ} (h : x = 1 - y) :
      edgePoint d.symm (Set.projIcc 0 1 zero_le_one x) =
        (edgePoint d (Set.projIcc 0 1 zero_le_one y) : MetricGraph W) := by
    rw [h, ← unitInterval.symm_projIcc, edgePoint_symm]
  have hboth : (∃ s₀ : unitInterval, edgePoint d.symm s₀ = p) ↔
      (∃ s₀ : unitInterval, edgePoint d s₀ = p) :=
    ⟨fun ⟨s₀, hs⟩ => ⟨unitInterval.symm s₀, by simpa only [edgePoint_symm'] using hs⟩,
     fun ⟨s₀, hs⟩ => ⟨unitInterval.symm s₀, (edgePoint_symm d s₀).trans hs⟩⟩
  by_cases h : ∃ s₀ : unitInterval, edgePoint d s₀ = p
  · obtain ⟨s, rfl⟩ := h
    let s' := unitInterval.symm s
    have hs_eq : edgePoint d s = edgePoint d.symm s' := (edgePoint_symm d s).symm
    conv_lhs => rw [hs_eq]
    simp only [dartBreakpoints, (edgePoint_injective d.symm).extend_apply,
      (edgePoint_injective d).extend_apply, Dart.fst_symm, hsnd, Dart.edge_symm]
    rw [← hs_eq, proj_symm (y := (dist (edgePoint d s) (vertex d.snd) + W.weight d.edge -
        min (-(s : ℝ) * W.weight d.edge) (dist (edgePoint d s) (vertex d.fst))) /
        (2 * W.weight d.edge)),
      proj_symm (y := (min ((s : ℝ) * W.weight d.edge)
        (dist (edgePoint d s) (vertex d.snd) + W.weight d.edge) -
        dist (edgePoint d s) (vertex d.fst)) / (2 * W.weight d.edge))]
    · ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    · simp only [s', unitInterval.coe_symm_eq]
      have hmin : min (-(1 - (s : ℝ)) * W.weight d.edge) (dist (edgePoint d s) (vertex d.snd)) =
          min ((s : ℝ) * W.weight d.edge)
            (dist (edgePoint d s) (vertex d.snd) + W.weight d.edge) - W.weight d.edge := by
        rw [← min_sub_sub_right]
        congr 1 <;> ring
      rw [hmin]
      field_simp [hw0]
      ring
    · simp only [s', unitInterval.coe_symm_eq]
      have hmin : min ((1 - (s : ℝ)) * W.weight d.edge)
            (dist (edgePoint d s) (vertex d.fst) + W.weight d.edge) =
          W.weight d.edge + min (-(s : ℝ) * W.weight d.edge)
            (dist (edgePoint d s) (vertex d.fst)) := by
        rw [← min_add_add_left]
        congr 1 <;> ring
      rw [hmin]
      field_simp [hw0]
      ring
  · have hns : ¬ ∃ s₀ : unitInterval, edgePoint d.symm s₀ = p := by rwa [hboth]
    simp only [dartBreakpoints, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ hns,
      Dart.fst_symm, hsnd, Dart.edge_symm]
    congr 1
    exact proj_symm (by field_simp [hw0]; ring)

open Classical in
/-- Finite set of all original vertices together with at most three breakpoints per edge for
`p : MetricGraph W`. -/
noncomputable def pointBreakpoints [Finite V] (W : WeightedGraph V)
    (p : MetricGraph W) : Finset (MetricGraph W) :=
  let : Fintype V := Fintype.ofFinite V
  let : Fintype W.graph.edgeSet := Fintype.ofFinite _
  (Finset.univ.image vertex) ∪
    (Finset.univ.biUnion fun e : W.graph.edgeSet => dartBreakpoints W p (edgeDartOfSym2 e))

theorem vertex_mem_pointBreakpoints [Finite V] (W : WeightedGraph V) (p : MetricGraph W)
    (v : V) : vertex v ∈ pointBreakpoints W p := by
  classical
  simp only [pointBreakpoints, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inl ⟨v, rfl⟩

theorem dartBreakpoints_subset_pointBreakpoints [Finite V] (W : WeightedGraph V)
    (p : MetricGraph W) (d : W.graph.Dart) :
    dartBreakpoints W p d ⊆ pointBreakpoints W p := by
  classical
  intro q hq
  simp only [pointBreakpoints, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine Or.inr ⟨⟨d.edge, d.edge_mem⟩, ?_⟩
  rcases (dart_edge_eq_iff (edgeDartOfSym2 ⟨d.edge, d.edge_mem⟩) d).mp
      (edgeDartOfSym2_edge _) with he | he
  · rwa [he]
  · rwa [he, dartBreakpoints_symm]

open Classical in
theorem pointBreakpoints_sdiff_card_le [Finite V] (W : WeightedGraph V) (p : MetricGraph W) :
    let : Fintype V := Fintype.ofFinite V
    (pointBreakpoints W p \ Finset.univ.image vertex).card ≤
      3 * Nat.card W.graph.edgeSet := by
  intro _
  let : Fintype W.graph.edgeSet := Fintype.ofFinite _
  refine (Finset.card_le_card (t := Finset.univ.biUnion
      fun e : W.graph.edgeSet => dartBreakpoints W p (edgeDartOfSym2 e)) ?_).trans ?_
  · intro q hq
    simp only [Finset.mem_sdiff, pointBreakpoints, Finset.mem_union] at hq
    exact hq.1.resolve_left hq.2
  · refine Finset.card_biUnion_le.trans ?_
    calc ∑ e : W.graph.edgeSet, (dartBreakpoints W p (edgeDartOfSym2 e)).card
        ≤ ∑ _ : W.graph.edgeSet, 3 :=
          Finset.sum_le_sum fun e _ => dartBreakpoints_card_le W p _
      _ = 3 * Nat.card W.graph.edgeSet := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Fintype.card_eq_nat_card]

private theorem dist_point_edgePoint_piecewise_affine [Finite V] (W : WeightedGraph V)
    (p : MetricGraph W) (d : W.graph.Dart) {s t : unitInterval} (hst : (s : ℝ) < t)
    (hno : ∀ q ∈ dartBreakpoints W p d, ∀ r : unitInterval,
      (s : ℝ) < r → (r : ℝ) < t → edgePoint d r ≠ q) :
    ∃ α β : ℝ, ∀ r : unitInterval, (s : ℝ) ≤ r → (r : ℝ) ≤ t →
      dist p (edgePoint d r) = α + β * r := by
  classical
  have hw := W.dart_weight_pos d
  let a := dist p (vertex d.fst)
  let b := dist p (vertex d.snd)
  let w := W.weight d.edge
  have avoids {u : unitInterval} (hu : edgePoint d u ∈ dartBreakpoints W p d) :
      (u : ℝ) ≤ s ∨ (t : ℝ) ≤ u := by
    by_contra hnot
    push Not at hnot
    exact hno (edgePoint d u) hu u hnot.1 hnot.2 rfl
  -- The minimum of a decreasing and an increasing affine function is affine on `[s, t]` when
  -- their (clamped) crossing point is a breakpoint, hence outside `(s, t)`.
  have affine_min {u v : ℝ}
      (hs' : ∀ r : unitInterval, (s : ℝ) ≤ r → (r : ℝ) ≤ t →
        dist p (edgePoint d r) = min (u - (r : ℝ) * w) (v + (r : ℝ) * w))
      (hmem : edgePoint d (Set.projIcc 0 1 zero_le_one ((u - v) / (2 * w))) ∈
        dartBreakpoints W p d) :
      ∃ α β : ℝ, ∀ r : unitInterval, (s : ℝ) ≤ r → (r : ℝ) ≤ t →
        dist p (edgePoint d r) = α + β * r := by
    rcases avoids hmem with hle | hle <;> rw [Set.coe_projIcc] at hle
    · refine ⟨u, -w, fun r hrs hrt => ?_⟩
      have hc : (u - v) / (2 * w) ≤ r :=
        ((min_le_iff.mp ((le_max_right _ _).trans hle)).resolve_left
          (hst.trans_le t.property.2).not_ge).trans hrs
      rw [div_le_iff₀ (by linarith)] at hc
      rw [hs' r hrs hrt, min_eq_left (by linarith)]; ring
    · refine ⟨v, w, fun r hrs hrt => ?_⟩
      have hc : (r : ℝ) ≤ (u - v) / (2 * w) :=
        hrt.trans
          (le_min_iff.mp ((le_max_iff.mp hle).resolve_left (s.property.1.trans_lt hst).not_ge)).2
      rw [le_div_iff₀ (by linarith)] at hc
      rw [hs' r hrs hrt, min_eq_right (by linarith)]; ring
  by_cases hp : ∃ s₀ : unitInterval, edgePoint d s₀ = p
  · obtain ⟨s₀, rfl⟩ := hp
    let c₁ := min ((s₀ : ℝ) * w) (b + w)
    let c₂ := min (-(s₀ : ℝ) * w) a
    let t₂ := Set.projIcc 0 1 zero_le_one ((c₁ - a) / (2 * w))
    let t₃ := Set.projIcc 0 1 zero_le_one ((b + w - c₂) / (2 * w))
    have hformula (r : unitInterval) :
        dist (edgePoint d s₀) (edgePoint d r) =
          min (|(s₀ : ℝ) - r| * w) (min (a + (r : ℝ) * w) (b + (1 - (r : ℝ)) * w)) :=
      dist_edgePoint_eq_min_same d s₀ r
    have hmem : edgePoint d s₀ ∈ dartBreakpoints W (edgePoint d s₀) d ∧
        edgePoint d t₂ ∈ dartBreakpoints W (edgePoint d s₀) d ∧
        edgePoint d t₃ ∈ dartBreakpoints W (edgePoint d s₀) d := by
      simp [dartBreakpoints, (edgePoint_injective d).extend_apply, t₂, t₃, c₁, c₂, a, b, w]
    rcases avoids hmem.1 with hs₀s | hts₀
    · refine affine_min (fun r hrs _ => ?_) hmem.2.2
      rw [hformula r, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hs₀s.trans hrs))]
      have hc2eq : c₂ + (r : ℝ) * w = min (((r : ℝ) - s₀) * w) (a + (r : ℝ) * w) := by
        dsimp only [c₂]; rw [← min_add_add_right]; congr 1; ring
      rw [← min_assoc, min_comm _ (b + (1 - (r : ℝ)) * w), ← hc2eq]; congr 1; ring
    · refine affine_min (fun r _ hrt => ?_) hmem.2.1
      rw [hformula r, abs_of_nonneg (sub_nonneg.mpr (hrt.trans hts₀))]
      have hc1eq : c₁ - (r : ℝ) * w = min (((s₀ : ℝ) - r) * w) (b + (1 - (r : ℝ)) * w) := by
        dsimp only [c₁]; rw [← min_sub_sub_right]; congr 1 <;> ring
      rw [min_comm (a + (r : ℝ) * w), ← min_assoc, ← hc1eq]
  · have hformula (r : unitInterval) :
        dist p (edgePoint d r) = min (b + w - (r : ℝ) * w) (a + (r : ℝ) * w) := by
      have hm : dist p (edgePoint d r) = min (a + (r : ℝ) * w) (b + (1 - (r : ℝ)) * w) := by
        induction p using ind_simple with
        | vertex u =>
          rw [dist_vertex_edgePoint]; dsimp only [a, b, w]; rw [dist_vertex, dist_vertex]
        | edgePoint d₀ s₀ =>
          have hne : d₀.edge ≠ d.edge := fun he => by
            rcases (dart_edge_eq_iff d₀ d).mp he with rfl | rfl
            exacts [hp ⟨s₀, rfl⟩, hp ⟨_, edgePoint_symm' d s₀⟩]
          exact dist_edgePoint_eq_min_of_edge_ne hne s₀ r
      rw [hm, min_comm]; congr 1; ring
    have hmem : edgePoint d (Set.projIcc 0 1 zero_le_one ((b + w - a) / (2 * w))) ∈
        dartBreakpoints W p d := by
      rw [dartBreakpoints, Function.extend_apply' _ _ _ hp]
      exact Finset.mem_singleton_self _
    exact affine_min (fun r _ _ => hformula r) hmem

/-- On any subdivision containing `pointBreakpoints W p`, the distance from `p` is affine
along every subdivided edge. -/
theorem dist_subdivide_edgePoint_affine [Finite V] {p : MetricGraph W}
    {B : Finset (MetricGraph W)} (hV : ∀ v : V, vertex v ∈ B) (hBp : pointBreakpoints W p ⊆ B)
    (d' : (subdivide W B hV).graph.Dart) (τ : unitInterval) :
    dist p (subdivideEquiv hV (edgePoint d' τ)) =
      (1 - (τ : ℝ)) * dist p (subdivideEquiv hV (vertex d'.fst)) +
        (τ : ℝ) * dist p (subdivideEquiv hV (vertex d'.snd)) := by
  obtain ⟨d, s, t, hst, hs, ht, hno, _, heq⟩ := subdivideEquiv_edgePoint hV d' τ
  have hsub := dartBreakpoints_subset_pointBreakpoints W p d |>.trans hBp
  obtain ⟨α, β, haff⟩ := dist_point_edgePoint_piecewise_affine W p d hst
    (fun q hq r hsr hrt => fun hreq => hno r hsr hrt (hreq ▸ hsub hq))
  let u := interpUnit s t τ hst.le
  have hmem : (s : ℝ) ≤ u ∧ (u : ℝ) ≤ t := by
    constructor <;> dsimp only [u, interpUnit] <;> nlinarith [τ.property.1, τ.property.2, hst]
  change subdivideEquiv hV (edgePoint d' τ) = edgePoint d u at heq
  rw [heq, subdivideEquiv_vertex, subdivideEquiv_vertex, ← hs, ← ht,
    haff s le_rfl hst.le, haff t hst.le le_rfl, haff u hmem.1 hmem.2]
  dsimp only [u, interpUnit]
  ring

theorem dist_subdivide_edgePoint_affine' [Finite V] {B : Finset (MetricGraph W)}
    (hV : ∀ v : V, vertex v ∈ B) {p' : MetricGraph (subdivide W B hV)}
    (hBp : pointBreakpoints W (subdivideEquiv hV p') ⊆ B)
    (d' : (subdivide W B hV).graph.Dart) (τ : unitInterval) :
    dist p' (edgePoint d' τ) =
      (1 - (τ : ℝ)) * dist p' (vertex d'.fst) +
        (τ : ℝ) * dist p' (vertex d'.snd) := by
  have hiso := (subdivideEquiv hV).isometry
  rw [← hiso.dist_eq, ← hiso.dist_eq p' (vertex d'.fst), ← hiso.dist_eq p' (vertex d'.snd)]
  exact dist_subdivide_edgePoint_affine hV hBp d' τ

end Cslib.ForMathlib.SimpleGraph.MetricGraph
