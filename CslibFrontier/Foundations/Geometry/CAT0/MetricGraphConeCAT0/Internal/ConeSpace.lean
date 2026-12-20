/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MetricGraph.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Euclidean Cone Carrier, Truncated Base Metric, and Completeness (Internal)

Internal construction of the truncated base metric space `ConeBase` (gluing uniform-edge-length-`ℓ`
metric realizations of each connected component of `G` at mutual angular distance `π`) and the
complete Euclidean cone `ConeCarrier` over `ConeBase`, together with the canonical vertex ray
embedding `ofVertexCarrier` and its exact law-of-cosines distance formula.

Imported by `CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0.Internal.SectorMidpoint`
and transitively imported privately by
`CslibFrontier.Foundations.Geometry.CAT0.MetricGraphConeCAT0`.

## Main definitions

* `Cslib.CAT0.MetricGraphConeCAT0.Internal.compVert`: vertices belonging to a connected component.
* `Cslib.CAT0.MetricGraphConeCAT0.Internal.compWeightedGraph`: uniform-weight `ℓ` metric graph on
  a connected component.
* `Cslib.CAT0.MetricGraphConeCAT0.Internal.ConeBase`: disjoint union of component metric graphs
  with `π`-truncated metric.
* `Cslib.CAT0.MetricGraphConeCAT0.Internal.ConeCarrier`: apex-and-rays Euclidean cone over
  `ConeBase`.
* `Cslib.CAT0.MetricGraphConeCAT0.Internal.ofVertexCarrier`: canonical vertex ray embedding.

## Main results

* `Cslib.CAT0.MetricGraphConeCAT0.Internal.instMetricSpaceConeCarrier`: metric space instance on
  `ConeCarrier`.
* `Cslib.CAT0.MetricGraphConeCAT0.Internal.instCompleteSpaceConeCarrier`: completeness of
  `ConeCarrier`.
* `Cslib.CAT0.MetricGraphConeCAT0.Internal.dist_ofVertexCarrier`: law-of-cosines distance between
  vertex ray points.
-/

namespace Cslib.CAT0.MetricGraphConeCAT0.Internal

open SimpleGraph.MetricGraph

universe u

/-! ### 1. Euclidean-cone law of cosines and triangle inequality -/

section ConeAlgebra

private noncomputable def coneFormula (r s θ : ℝ) : ℝ :=
  Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ)

private lemma radicand_ge_sq_sub {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    (r - s) ^ 2 ≤ r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ := by
  nlinarith [Real.cos_le_one θ, mul_nonneg hr hs]

private lemma coneFormula_sq {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    coneFormula r s θ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ :=
  Real.sq_sqrt ((sq_nonneg (r - s)).trans (radicand_ge_sq_sub hr hs θ))

private lemma abs_sub_le_coneFormula {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (θ : ℝ) :
    |r - s| ≤ coneFormula r s θ := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (radicand_ge_sq_sub hr hs θ)

private lemma coneFormula_zero_right {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) : coneFormula r 0 θ = r := by
  simp [coneFormula, Real.sqrt_sq hr]

private lemma coneFormula_self (r : ℝ) : coneFormula r r 0 = 0 := by
  rw [coneFormula, Real.cos_zero, show r ^ 2 + r ^ 2 - 2 * r * r * 1 = 0 by ring, Real.sqrt_zero]

private lemma coneFormula_mono_angle {r s α β : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hα : 0 ≤ α) (hαβ : α ≤ β) (hβ : β ≤ Real.pi) :
    coneFormula r s α ≤ coneFormula r s β :=
  Real.sqrt_le_sqrt (by nlinarith [Real.cos_le_cos_of_nonneg_of_le_pi hα hβ hαβ, mul_nonneg hr hs])

private lemma euclid2_triangle (ax ay bx by_ : ℝ) :
    Real.sqrt ((ax + bx) ^ 2 + (ay + by_) ^ 2) ≤
      Real.sqrt (ax ^ 2 + ay ^ 2) + Real.sqrt (bx ^ 2 + by_ ^ 2) := by
  have hcs : ax * bx + ay * by_ ≤ Real.sqrt ((ax ^ 2 + ay ^ 2) * (bx ^ 2 + by_ ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ax * by_ - ay * bx)])
  rw [Real.sqrt_mul (by positivity)] at hcs
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt (show 0 ≤ ax ^ 2 + ay ^ 2 by positivity),
    Real.sq_sqrt (show 0 ≤ bx ^ 2 + by_ ^ 2 by positivity)]

private lemma coneFormula_add_angle_le (r₁ r₂ r₃ α β : ℝ) :
    coneFormula r₁ r₃ (α + β) ≤ coneFormula r₁ r₂ α + coneFormula r₂ r₃ β := by
  have h1 : (r₁ * Real.cos α - r₂) ^ 2 + (-r₁ * Real.sin α) ^ 2 =
      r₁ ^ 2 + r₂ ^ 2 - 2 * r₁ * r₂ * Real.cos α := by nlinarith [Real.cos_sq_add_sin_sq α]
  have h2 : (r₂ - r₃ * Real.cos β) ^ 2 + (-r₃ * Real.sin β) ^ 2 =
      r₂ ^ 2 + r₃ ^ 2 - 2 * r₂ * r₃ * Real.cos β := by nlinarith [Real.cos_sq_add_sin_sq β]
  have h3 : ((r₁ * Real.cos α - r₂) + (r₂ - r₃ * Real.cos β)) ^ 2 +
      (-r₁ * Real.sin α + -r₃ * Real.sin β) ^ 2 =
      r₁ ^ 2 + r₃ ^ 2 - 2 * r₁ * r₃ * Real.cos (α + β) := by
    rw [Real.cos_add]
    nlinarith [Real.cos_sq_add_sin_sq α, Real.cos_sq_add_sin_sq β]
  simpa only [coneFormula, h1, h2, h3] using
    euclid2_triangle (r₁ * Real.cos α - r₂) (-r₁ * Real.sin α) (r₂ - r₃ * Real.cos β)
      (-r₃ * Real.sin β)

private lemma coneFormula_triangle {r₁ r₂ r₃ θ₁₂ θ₂₃ θ₁₃ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (hr₃ : 0 ≤ r₃)
    (h12_0 : 0 ≤ θ₁₂) (h12_π : θ₁₂ ≤ Real.pi) (h23_π : θ₂₃ ≤ Real.pi)
    (h13_0 : 0 ≤ θ₁₃) (h13_π : θ₁₃ ≤ Real.pi) (htri : θ₁₃ ≤ θ₁₂ + θ₂₃) :
    coneFormula r₁ r₃ θ₁₃ ≤ coneFormula r₁ r₂ θ₁₂ + coneFormula r₂ r₃ θ₂₃ := by
  let α := min θ₁₂ (Real.pi - θ₂₃)
  calc coneFormula r₁ r₃ θ₁₃
      ≤ coneFormula r₁ r₃ (α + θ₂₃) := coneFormula_mono_angle hr₁ hr₃ h13_0
        (by rw [min_add]; exact le_min htri (by linarith))
        (by linarith [min_le_right θ₁₂ (Real.pi - θ₂₃)])
    _ ≤ coneFormula r₁ r₂ α + coneFormula r₂ r₃ θ₂₃ := coneFormula_add_angle_le r₁ r₂ r₃ α θ₂₃
    _ ≤ coneFormula r₁ r₂ θ₁₂ + coneFormula r₂ r₃ θ₂₃ := by
        linarith [coneFormula_mono_angle hr₁ hr₂ (le_min h12_0 (sub_nonneg.mpr h23_π))
          (min_le_left _ _) h12_π]

end ConeAlgebra

/-! ### 2. Connected components, induced metric graphs, and truncated base metric -/

public section BaseSpace

/-- Vertices of `G` lying in the connected component `c`. -/
abbrev compVert {V : Type u} (G : SimpleGraph V) (c : G.ConnectedComponent) : Type u :=
  { v : V // G.connectedComponentMk v = c }

/-- Finiteness of a connected component's vertex set when `V` is finite. -/
instance instFiniteCompVert {V : Type u} [Finite V] (G : SimpleGraph V)
    (c : G.ConnectedComponent) : Finite (compVert G c) :=
  Subtype.finite

/-- Induced simple graph on the connected component `c`. -/
def compGraph {V : Type u} (G : SimpleGraph V) (c : G.ConnectedComponent) :
    SimpleGraph (compVert G c) :=
  G.induce { v : V | G.connectedComponentMk v = c }

/-- Uniform-edge-length-`ℓ` weighted graph on the connected component `c`. -/
@[expose] noncomputable def compWeightedGraph {V : Type u} (G : SimpleGraph V)
    (ℓ : ℝ) (hℓ : 0 < ℓ) (c : G.ConnectedComponent) :
    SimpleGraph.WeightedGraph (compVert G c) where
  graph := compGraph G c
  weight _ := ℓ
  weight_pos _ _ _ := hℓ
  connected := by
    have hne : Nonempty (compVert G c) := by
      obtain ⟨v, rfl⟩ := Quot.exists_rep c
      exact ⟨⟨v, rfl⟩⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (u.property.trans v.property.symm)
    exact ⟨p.induce { w : V | G.connectedComponentMk w = c } fun w hw =>
      (SimpleGraph.ConnectedComponent.sound
        (p.reachable_of_mem_support p.start_mem_support hw)).symm.trans u.property⟩

/-- A girth lower bound on `G` transfers to every connected component `compGraph G c`. -/
theorem compGraph_girth {V : Type u} {G : SimpleGraph V} {ℓ : ℝ}
    (hgirth : ∀ (u : V) (p : G.Walk u u), p.IsCycle → 2 * Real.pi ≤ (p.length : ℝ) * ℓ)
    (c : G.ConnectedComponent) (u : compVert G c) (p : (compGraph G c).Walk u u)
    (hp : p.IsCycle) : 2 * Real.pi ≤ (p.length : ℝ) * ℓ := by
  let emb : compGraph G c ↪g G := SimpleGraph.Embedding.induce _
  exact (SimpleGraph.Walk.length_map emb.toHom p) ▸
    hgirth u.val (p.map emb.toHom) (SimpleGraph.Walk.IsCycle.map emb.injective hp)

private lemma dist_compVertex {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (c : G.ConnectedComponent) (u v : compVert G c) :
    dist (vertex u : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)) (vertex v) =
      ((G.edist u.val v.val).toNat : ℝ) * ℓ := by
  rw [dist_vertex]
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top <|
    SimpleGraph.edist_ne_top_iff_reachable.mpr <|
      SimpleGraph.ConnectedComponent.exact (u.property.trans v.property.symm)
  refine le_antisymm ?_ ?_
  · let p' := p.induce { w : V | G.connectedComponentMk w = c } fun w hw =>
      (SimpleGraph.ConnectedComponent.sound
        (p.reachable_of_mem_support p.start_mem_support hw)).symm.trans u.property
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((SimpleGraph.vertexDist_le (G := compGraph G c) p').trans_eq ?_)
    change ENNReal.ofReal (SimpleGraph.walkLength (fun _ => ℓ) p') = _
    simp [SimpleGraph.walkLength, p', SimpleGraph.Walk.length_induce, ← hp]
  · obtain ⟨q, -, hq⟩ := SimpleGraph.exists_isPath_walkLength_eq_vertexDist
      (G := compGraph G c) (w := fun _ => ℓ) (fun _ _ _ => hℓ.le)
      ((compWeightedGraph G ℓ hℓ c).connected u v)
    have hlen : SimpleGraph.walkLength (fun _ => ℓ) q = (q.length : ℝ) * ℓ := by
      simp [SimpleGraph.walkLength]
    rw [show (compWeightedGraph G ℓ hℓ c).graph = compGraph G c from rfl,
      show (compWeightedGraph G ℓ hℓ c).weight = fun _ => ℓ from rfl, ← hq,
      ENNReal.toReal_ofReal (hlen ▸ by positivity), hlen]
    let emb : compGraph G c ↪g G := SimpleGraph.Embedding.induce _
    have hed : G.edist u.val v.val ≤ (q.length : ℕ∞) :=
      SimpleGraph.Walk.length_map emb.toHom q ▸ SimpleGraph.edist_le (q.map emb.toHom)
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (ENat.toNat_le_toNat hed (ENat.natCast_ne_top _))) hℓ.le

/-- Disjoint union of component metric graphs forming the base space of `MetricGraphCone`. -/
structure ConeBase {V : Type u} (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : Type u where
  /-- Connected component of `G`. -/
  comp : G.ConnectedComponent
  /-- Point in the induced metric graph of `comp`. -/
  pt : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ comp)

section BaseMetric

variable {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ)

private noncomputable def baseDist (p q : ConeBase G ℓ hℓ) : ℝ :=
  @dite ℝ (p.comp = q.comp) (Classical.propDecidable _)
    (fun h => min Real.pi (dist (h ▸ p.pt) q.pt))
    (fun _ => Real.pi)

private lemma baseDist_nonneg (p q : ConeBase G ℓ hℓ) : 0 ≤ baseDist G ℓ hℓ p q := by
  unfold baseDist
  split_ifs <;> positivity

private lemma baseDist_le_pi (p q : ConeBase G ℓ hℓ) : baseDist G ℓ hℓ p q ≤ Real.pi := by
  unfold baseDist
  split_ifs <;> simp

private lemma baseDist_comm : ∀ p q : ConeBase G ℓ hℓ,
    baseDist G ℓ hℓ p q = baseDist G ℓ hℓ q p
  | ⟨c₁, x₁⟩, ⟨c₂, x₂⟩ => by
    by_cases h : c₁ = c₂
    · subst h
      simp only [baseDist, ↓reduceDIte, dist_comm]
    · rw [baseDist, baseDist, dite_eq_right h, dite_eq_right (Ne.symm h)]

private lemma baseDist_triangle : ∀ p q r : ConeBase G ℓ hℓ,
    baseDist G ℓ hℓ p r ≤ baseDist G ℓ hℓ p q + baseDist G ℓ hℓ q r
  | ⟨c₁, x₁⟩, ⟨c₂, x₂⟩, ⟨c₃, x₃⟩ => by
    by_cases h12 : c₁ = c₂
    · subst h12
      by_cases h23 : c₁ = c₃
      · subst h23
        simp only [baseDist, ↓reduceDIte]
        rcases min_choice Real.pi (dist x₁ x₂) with h1 | h1 <;>
          rcases min_choice Real.pi (dist x₂ x₃) with h2 | h2 <;>
          linarith [min_le_left Real.pi (dist x₁ x₃), min_le_right Real.pi (dist x₁ x₃),
            Real.pi_pos, dist_triangle x₁ x₂ x₃, dist_nonneg (x := x₁) (y := x₂),
            dist_nonneg (x := x₂) (y := x₃)]
      · rw [show baseDist G ℓ hℓ ⟨c₁, x₂⟩ ⟨c₃, x₃⟩ = Real.pi from dite_eq_right h23]
        linarith [baseDist_le_pi G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₃, x₃⟩,
          baseDist_nonneg G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₁, x₂⟩]
    · rw [show baseDist G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ = Real.pi from dite_eq_right h12]
      linarith [baseDist_le_pi G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₃, x₃⟩,
        baseDist_nonneg G ℓ hℓ ⟨c₂, x₂⟩ ⟨c₃, x₃⟩]

private lemma eq_of_baseDist_eq_zero : ∀ {p q : ConeBase G ℓ hℓ},
    baseDist G ℓ hℓ p q = 0 → p = q
  | ⟨c₁, x₁⟩, ⟨c₂, x₂⟩, h0 => by
    by_cases hc : c₁ = c₂
    · subst hc
      rw [show baseDist G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₁, x₂⟩ = min Real.pi (dist x₁ x₂) from
        dite_eq_left rfl] at h0
      exact congrArg (ConeBase.mk c₁) (eq_of_dist_eq_zero (by
        rcases min_choice Real.pi (dist x₁ x₂) with hm | hm <;> linarith [Real.pi_pos]))
    · rw [show baseDist G ℓ hℓ ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ = Real.pi from dite_eq_right hc] at h0
      linarith [Real.pi_pos]

/-- Metric space structure on `ConeBase` with distances truncated at `π`. -/
@[no_expose] noncomputable instance instMetricSpaceConeBase : MetricSpace (ConeBase G ℓ hℓ) where
  dist := baseDist G ℓ hℓ
  dist_self := fun ⟨c, x⟩ => by
    rw [show baseDist G ℓ hℓ ⟨c, x⟩ ⟨c, x⟩ = min Real.pi (dist x x) from dite_eq_left rfl,
      dist_self, min_eq_right Real.pi_pos.le]
  dist_comm := baseDist_comm G ℓ hℓ
  dist_triangle := baseDist_triangle G ℓ hℓ
  eq_of_dist_eq_zero := eq_of_baseDist_eq_zero G ℓ hℓ

/-- Distance between two points of `ConeBase` in the same connected component. -/
theorem dist_coneBase_same (c : G.ConnectedComponent)
    (x y : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)) :
    dist (ConeBase.mk c x) (ConeBase.mk c y) = min Real.pi (dist x y) :=
  dite_eq_left rfl

/-- Distance between two points of `ConeBase` in the same component strictly below `π` equals
their metric-graph distance. -/
theorem dist_coneBase_eq_of_lt_pi (c : G.ConnectedComponent)
    {x y : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c)}
    (h : dist (ConeBase.mk c x) (ConeBase.mk c y) < Real.pi) :
    dist (ConeBase.mk c x) (ConeBase.mk c y) = dist x y := by
  rw [dist_coneBase_same] at h ⊢
  exact min_eq_right ((min_lt_iff.mp h).resolve_left (lt_irrefl _)).le

/-- Distance between points in distinct connected components of `ConeBase` is `π`. -/
theorem dist_coneBase_of_ne {p q : ConeBase G ℓ hℓ} (h : p.comp ≠ q.comp) :
    dist p q = Real.pi :=
  dite_eq_right h

/-- Every pair of points in `ConeBase` has distance at most `π`. -/
theorem dist_coneBase_le_pi (p q : ConeBase G ℓ hℓ) : dist p q ≤ Real.pi :=
  baseDist_le_pi G ℓ hℓ p q

private noncomputable instance instCompactSpaceConeBase : CompactSpace (ConeBase G ℓ hℓ) := by
  have _ : Finite G.ConnectedComponent := Finite.of_surjective _ Quot.exists_rep
  have hcont (c : G.ConnectedComponent) : Continuous (ConeBase.mk (ℓ := ℓ) (hℓ := hℓ) c) :=
    Metric.continuous_iff.mpr fun x ε hε =>
      ⟨ε, hε, fun y hy =>
        (dist_coneBase_same G ℓ hℓ c y x).trans_lt ((min_le_right _ _).trans_lt hy)⟩
  rw [← isCompact_univ_iff, show (Set.univ : Set (ConeBase G ℓ hℓ)) =
      ⋃ c, Set.range (ConeBase.mk c) from Set.ext fun p =>
        ⟨fun _ => Set.mem_iUnion.mpr ⟨p.comp, p.pt, rfl⟩, fun _ => trivial⟩]
  exact isCompact_iUnion fun c => isCompact_range (hcont c)

scoped grind_pattern dist_coneBase_le_pi => dist p q

end BaseMetric

end BaseSpace

/-! ### 3. Metric space, completeness, and vertex embedding on the Euclidean cone -/

public section ConeCarrierDef

/-- Carrier of the Euclidean cone over `ConeBase G ℓ hℓ`: an apex and strictly positive rays. -/
inductive ConeCarrier {V : Type u} (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ) : Type u
  /-- The cone apex (radius `0`). -/
  | apex : ConeCarrier G ℓ hℓ
  /-- A point at positive radius `rad` along the ray through `base`. -/
  | ray (base : ConeBase G ℓ hℓ) (rad : ℝ) (rad_pos : 0 < rad) : ConeCarrier G ℓ hℓ

/-- Radial coordinate on `ConeCarrier` (`0` at the apex). -/
def coneRad {V : Type u} {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ} :
    ConeCarrier G ℓ hℓ → ℝ
  | .apex => 0
  | .ray _ r _ => r

/-- The radial coordinate of the cone apex is `0`. -/
@[scoped grind =]
theorem coneRad_apex {V : Type u} {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ} :
    coneRad (.apex : ConeCarrier G ℓ hℓ) = 0 := by rfl

/-- The radial coordinate of a ray point is its radius. -/
@[scoped grind =]
theorem coneRad_ray {V : Type u} {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (p : ConeBase G ℓ hℓ) (r : ℝ) (hr : 0 < r) :
    coneRad (.ray p r hr : ConeCarrier G ℓ hℓ) = r := by rfl

/-- The radial coordinate on `ConeCarrier` is nonnegative. -/
theorem coneRad_nonneg {V : Type u} {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (x : ConeCarrier G ℓ hℓ) : 0 ≤ coneRad x :=
  match x with | .apex => le_rfl | .ray _ _ hr => hr.le

/-- Angular distance between two points of `ConeCarrier`. -/
noncomputable def coneAng {V : Type u} [Finite V] {G : SimpleGraph V}
    {ℓ : ℝ} {hℓ : 0 < ℓ} : ConeCarrier G ℓ hℓ → ConeCarrier G ℓ hℓ → ℝ
  | .apex, .apex => 0
  | .ray p _ _, .ray q _ _ => dist p q
  | _, _ => Real.pi

/-- The angular distance between the cone apex and a ray point is `π`. -/
@[scoped grind =]
theorem coneAng_apex_ray {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (q : ConeBase G ℓ hℓ) {r : ℝ} (hr : 0 < r) :
    coneAng (.apex : ConeCarrier G ℓ hℓ) (.ray q r hr) = Real.pi := by rfl

/-- The angular distance between two ray points is the distance of their base points. -/
@[scoped grind =]
theorem coneAng_ray_ray {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (p q : ConeBase G ℓ hℓ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    coneAng (.ray p r₁ hr₁ : ConeCarrier G ℓ hℓ) (.ray q r₂ hr₂) = dist p q := by rfl

/-- The angular distance to a ray point depends only on its base direction, not its radius. -/
theorem coneAng_ray_right {V : Type u} [Finite V] {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (z : ConeCarrier G ℓ hℓ) (q : ConeBase G ℓ hℓ) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') :
    coneAng z (.ray q r hr) = coneAng z (.ray q r' hr') := by
  cases z <;> rfl

section ConeMetric

variable {V : Type u} [Finite V] (G : SimpleGraph V) (ℓ : ℝ) (hℓ : 0 < ℓ)

private lemma coneAng_nonneg (x y : ConeCarrier G ℓ hℓ) : 0 ≤ coneAng x y := by
  cases x <;> cases y <;> simp [coneAng, Real.pi_pos.le, dist_nonneg]

private lemma coneAng_le_pi (x y : ConeCarrier G ℓ hℓ) : coneAng x y ≤ Real.pi := by
  cases x <;> cases y <;> simp [coneAng, Real.pi_pos.le, dist_coneBase_le_pi]

private lemma coneAng_comm (x y : ConeCarrier G ℓ hℓ) : coneAng x y = coneAng y x := by
  cases x <;> cases y <;> simp [coneAng, dist_comm]

private lemma coneAng_triangle (x y z : ConeCarrier G ℓ hℓ) :
    coneAng x z ≤ coneAng x y + coneAng y z := by
  cases x <;> cases y <;> cases z <;> grind [coneAng, dist_triangle, Real.pi_pos, dist_nonneg]

private noncomputable def coneDist (x y : ConeCarrier G ℓ hℓ) : ℝ :=
  coneFormula (coneRad x) (coneRad y) (coneAng x y)

private theorem eq_of_coneDist_eq_zero {x y : ConeCarrier G ℓ hℓ}
    (h0 : coneDist G ℓ hℓ x y = 0) : x = y := by
  have hrad : coneRad x = coneRad y :=
    sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      ((abs_sub_le_coneFormula (coneRad_nonneg x) (coneRad_nonneg y) (coneAng x y)).trans_eq h0)
      (abs_nonneg _)))
  match x, y with
  | .apex, .apex => rfl
  | .apex, .ray _ _ hr₂ | .ray _ _ hr₂, .apex => grind
  | .ray p r₁ hr₁, .ray q r₂ hr₂ =>
    obtain rfl : r₁ = r₂ := hrad
    have hsq : r₁ ^ 2 + r₁ ^ 2 - 2 * r₁ * r₁ * Real.cos (dist p q) = 0 := by
      rw [← coneFormula_sq hr₁.le hr₁.le (dist p q)]
      exact sq_eq_zero_iff.mpr h0
    have hcos : Real.cos (dist p q) = 1 := by nlinarith [sq_pos_of_pos hr₁]
    cases eq_of_dist_eq_zero (Real.injOn_cos ⟨dist_nonneg, dist_coneBase_le_pi G ℓ hℓ p q⟩
      ⟨le_rfl, Real.pi_pos.le⟩ (hcos.trans Real.cos_zero.symm))
    rfl

/-- Metric space structure on `ConeCarrier`. -/
@[no_expose] noncomputable instance instMetricSpaceConeCarrier :
    MetricSpace (ConeCarrier G ℓ hℓ) where
  dist := coneDist G ℓ hℓ
  dist_self
    | .apex => coneFormula_self 0
    | .ray p r _ => by simpa [coneDist, coneRad, coneAng] using coneFormula_self r
  dist_comm x y := by
    simp only [coneDist, coneFormula, coneAng_comm]
    ring_nf
  dist_triangle x y z :=
    coneFormula_triangle (coneRad_nonneg x) (coneRad_nonneg y) (coneRad_nonneg z)
      (coneAng_nonneg G ℓ hℓ x y) (coneAng_le_pi G ℓ hℓ x y) (coneAng_le_pi G ℓ hℓ y z)
      (coneAng_nonneg G ℓ hℓ x z) (coneAng_le_pi G ℓ hℓ x z) (coneAng_triangle G ℓ hℓ x y z)
  eq_of_dist_eq_zero := eq_of_coneDist_eq_zero G ℓ hℓ

/-- Squared Euclidean-cone distance formula for arbitrary points of `ConeCarrier` (apex or ray). -/
theorem dist_sq_coneCarrier {G : SimpleGraph V} {ℓ : ℝ} {hℓ : 0 < ℓ}
    (x y : ConeCarrier G ℓ hℓ) :
    dist x y ^ 2 =
      coneRad x ^ 2 + coneRad y ^ 2 - 2 * coneRad x * coneRad y * Real.cos (coneAng x y) :=
  coneFormula_sq (coneRad_nonneg x) (coneRad_nonneg y) (coneAng x y)

private lemma tendsto_coneCarrier_ray_subseq {u : ℕ → ConeCarrier G ℓ hℓ}
    {p₀ pLim : ConeBase G ℓ hℓ} {rLim : ℝ} (hr_pos : 0 < rLim) {φ : ℕ → ℕ}
    (hrad_sub : Filter.Tendsto (fun k => coneRad (u (φ k))) Filter.atTop (nhds rLim))
    (hφ_lim : Filter.Tendsto
      (fun k => match u (φ k) with | .apex => p₀ | .ray p _ _ => p)
      Filter.atTop (nhds pLim)) :
    Filter.Tendsto (u ∘ φ) Filter.atTop (nhds (.ray pLim rLim hr_pos)) := by
  let b k := match u (φ k) with | .apex => p₀ | .ray p _ _ => p
  have hcos : Filter.Tendsto (fun k => Real.cos (dist (b k) pLim)) Filter.atTop (nhds 1) :=
    Real.cos_zero ▸ Real.continuous_cos.continuousAt.tendsto.comp
      (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
  have hform : Filter.Tendsto (fun k => coneFormula (coneRad (u (φ k))) rLim (dist (b k) pLim))
      Filter.atTop (nhds 0) :=
    Real.sqrt_zero ▸ Real.continuous_sqrt.continuousAt.tendsto.comp
      ((((hrad_sub.pow 2).add tendsto_const_nhds).sub
        (((tendsto_const_nhds.mul hrad_sub).mul tendsto_const_nhds).mul hcos)).mono_right
        (le_of_eq (congrArg nhds (by ring))))
  refine tendsto_iff_dist_tendsto_zero.mpr (hform.congr' ?_)
  filter_upwards [hrad_sub.eventually (Ioi_mem_nhds hr_pos)] with k hk
  dsimp only [Function.comp_apply, b]
  cases huk : u (φ k) with | apex => grind | ray _ _ _ => rfl

/-- Completeness of `ConeCarrier` for finite graphs `G`. -/
noncomputable instance instCompleteSpaceConeCarrier : CompleteSpace (ConeCarrier G ℓ hℓ) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hrad_lip : LipschitzWith 1 (coneRad : ConeCarrier G ℓ hℓ → ℝ) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Real.dist_eq]
      exact abs_sub_le_coneFormula (coneRad_nonneg x) (coneRad_nonneg y) (coneAng x y)
  obtain ⟨rLim, hrLim⟩ := cauchySeq_tendsto_of_complete
    (hrad_lip.uniformContinuous.comp_cauchySeq hu)
  rcases eq_or_lt_of_le (ge_of_tendsto' hrLim fun n => coneRad_nonneg (u n)) with rfl | hr_pos
  · exact ⟨.apex, tendsto_iff_dist_tendsto_zero.mpr (hrLim.congr fun n =>
      (coneFormula_zero_right (coneRad_nonneg (u n)) _).symm)⟩
  · obtain ⟨N₀, hN₀⟩ := (hrLim.eventually (Ioi_mem_nhds hr_pos)).exists
    obtain ⟨p₀⟩ : Nonempty (ConeBase G ℓ hℓ) := by
      cases hu0 : u N₀ with
      | apex => grind
      | ray p _ _ => exact ⟨p⟩
    obtain ⟨pLim, -, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq
      fun n => Set.mem_univ (match u n with | .apex => p₀ | .ray p _ _ => p)
    exact ⟨.ray pLim rLim hr_pos, tendsto_nhds_of_cauchySeq_of_subseq hu hφ_mono.tendsto_atTop
      (tendsto_coneCarrier_ray_subseq G ℓ hℓ hr_pos (hrLim.comp hφ_mono.tendsto_atTop) hφ_lim)⟩

end ConeMetric

/-- Canonical ray point `[vertex v, r]` inside `ConeCarrier G ℓ hℓ`. -/
noncomputable def ofVertexCarrier {V : Type u} (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (v : V) (r : ℝ) : ConeCarrier G ℓ hℓ :=
  @dite (ConeCarrier G ℓ hℓ) (0 < r) (Classical.propDecidable _)
    (fun hpos => ConeCarrier.ray ⟨G.connectedComponentMk v, vertex ⟨v, rfl⟩⟩ r hpos)
    (fun _ => ConeCarrier.apex)

private lemma baseDist_ofVertex {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u v : V) :
    baseDist G ℓ hℓ ⟨G.connectedComponentMk u, vertex ⟨u, rfl⟩⟩
      ⟨G.connectedComponentMk v, vertex ⟨v, rfl⟩⟩ =
      if G.edist u v = ⊤ then Real.pi else min Real.pi (((G.edist u v).toNat : ℝ) * ℓ) := by
  by_cases hreach : G.Reachable u v
  · have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound hreach
    rw [ite_eq_right (SimpleGraph.edist_ne_top_iff_reachable.mpr hreach), baseDist, dite_eq_left hc]
    have htr : ∀ (c₁ c₂ : G.ConnectedComponent) (h : c₁ = c₂)
        (h₁ : G.connectedComponentMk u = c₁),
        (h ▸ (vertex ⟨u, h₁⟩ : SimpleGraph.MetricGraph (compWeightedGraph G ℓ hℓ c₁))) =
          vertex ⟨u, h₁.trans h⟩ := by rintro c₁ _ rfl _; rfl
    rw [htr _ _ hc rfl, dist_compVertex G hℓ (G.connectedComponentMk v) ⟨u, hc⟩ ⟨v, rfl⟩]
  · rw [ite_eq_left (SimpleGraph.edist_eq_top_of_not_reachable hreach)]
    exact dite_eq_right fun hc => hreach (SimpleGraph.ConnectedComponent.exact hc)

/-- Exact Euclidean-cone law of cosines between vertex ray points in `ConeCarrier`. -/
theorem dist_ofVertexCarrier {V : Type u} [Finite V] (G : SimpleGraph V)
    {ℓ : ℝ} (hℓ : 0 < ℓ) (u v : V) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (ofVertexCarrier G hℓ u r) (ofVertexCarrier G hℓ v s) =
      Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s *
        Real.cos (if G.edist u v = ⊤ then Real.pi
          else min Real.pi (((G.edist u v).toNat : ℝ) * ℓ))) := by
  have hrad_of (w : V) {t : ℝ} (ht : 0 ≤ t) : coneRad (ofVertexCarrier G hℓ w t) = t := by
    unfold ofVertexCarrier
    split_ifs <;> grind
  change coneDist G ℓ hℓ (ofVertexCarrier G hℓ u r) (ofVertexCarrier G hℓ v s) = _
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp [coneDist, coneFormula, hrad_of u le_rfl, hrad_of v hs, Real.sqrt_sq hs]
  · rcases eq_or_lt_of_le hs with rfl | hs_pos
    · simp [coneDist, coneFormula, hrad_of u hr, hrad_of v le_rfl, Real.sqrt_sq hr]
    · simp only [ofVertexCarrier, hr_pos, hs_pos, ↓reduceDIte, coneDist, coneFormula,
        coneRad_ray, coneAng_ray_ray]
      exact congrArg (fun θ => Real.sqrt (r ^ 2 + s ^ 2 - 2 * r * s * Real.cos θ))
        (baseDist_ofVertex G hℓ u v)

end ConeCarrierDef

end Cslib.CAT0.MetricGraphConeCAT0.Internal
