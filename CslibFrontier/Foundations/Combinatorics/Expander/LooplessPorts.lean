/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.MetricPoincare
public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import CslibFrontier.Foundations.Data.Finset.Expect

/-!
# Removing holding arcs from a port graph

On two copies of a regular graph, keep nonloop darts in each copy, turn holding arcs into
crossings, and add a full matching between the copies. Degree and order double. Squared
Poincaré bounds are preserved up to a factor and additive constant independent of the order.
This is the loop-removal construction in [OpenAI2026EuclideanSpectrum,
`build/port-graphs.tex`, lines 49–54].

## Main definitions

* `looplessDouble` replaces holding arcs by crossings and adds a matching.

## Main results

* `neighbor_looplessDouble_ne` and `connected_looplessDouble` show that `looplessDouble`
  has no holding arcs and preserves connectivity.
* `hasPoincareBound_looplessDouble` bounds the new comparison constant by `4 * (γ + 1)`.
-/

public section

namespace Cslib.RotationMap

open Finset
open scoped BigOperators

variable {V D : Type*} [DecidableEq V]

private def liftDart (G : RotationMap V D) (p : (V × Bool) × (Bool × D)) :
    (V × Bool) × (Bool × D) :=
  let (v, b) := p.1
  let (cross, i) := p.2
  if cross then ((v, !b), (true, i)) else
    let (w, j) := G.rot (v, i)
    ((w, if w = v then !b else b), (false, j))

/-- The two-copy lift with no self-neighbors, with one matching dart per old port. -/
def looplessDouble (G : RotationMap V D) : RotationMap (V × Bool) (Bool × D) where
  rot := liftDart G
  rot_involutive := by
    rintro ⟨⟨v, b⟩, cross, i⟩
    cases cross
    · obtain ⟨w, j, hj⟩ : ∃ w j, G.rot (v, i) = (w, j) := ⟨_, _, rfl⟩
      have hi : G.rot (w, j) = (v, i) := hj ▸ G.rot_rot _
      by_cases h : w = v
      · subst w; simp [liftDart, hj, hi]
      · simp [liftDart, hj, hi, h, Ne.symm h]
    · simp [liftDart]

/-- Every dart changes the vertex in the doubled graph. -/
theorem neighbor_looplessDouble_ne (G : RotationMap V D) (x : V × Bool) (k : Bool × D) :
    (G.looplessDouble).neighbor x k ≠ x := by
  rcases x, k with ⟨⟨v, _ | _⟩, _ | _, i⟩ <;> simp [neighbor, looplessDouble, liftDart]

/-- An old path lifts inside each layer and the added matching joins the layers. -/
theorem connected_looplessDouble [Nonempty D] (G : RotationMap V D)
    (hG : G.toSimpleGraph.Connected) : G.looplessDouble.toSimpleGraph.Connected := by
  have := hG.nonempty
  refine ⟨fun ⟨u, b⟩ ⟨v, c⟩ => ?_⟩
  have hu : G.looplessDouble.toSimpleGraph.Reachable (u, b) (v, b) :=
    (hG u v).map ({ toFun := (·, b), map_rel' := fun {s t} ⟨hne, i, hi⟩ =>
      ⟨fun h => hne (congrArg Prod.fst h), (false, i), by
        dsimp only [neighbor] at hi
        simp [neighbor, looplessDouble, liftDart, hi, hne.symm]⟩ } :
      G.toSimpleGraph →g G.looplessDouble.toSimpleGraph)
  exact if h : b = c then h ▸ hu else
    hu.trans (SimpleGraph.Adj.reachable ⟨fun he => h (congrArg Prod.snd he),
      (true, Classical.arbitrary D), by
        cases b <;> cases c <;> simp_all [neighbor, looplessDouble, liftDart]⟩)

variable [Fintype V] [Fintype D] [Nonempty D]

/-- Filling the second half of the ports with the full matching controls the distance between
copies. The estimate is uniform in the size and degree of the graph. -/
theorem hasPoincareBound_looplessDouble (G : RotationMap V D) {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ} (hγ : 0 ≤ γ) (hG : G.HasPoincareBound X γ) :
    G.looplessDouble.HasPoincareBound X (4 * (γ + 1)) := by
  intro f
  rcases isEmpty_or_nonempty V with _ | _
  · simp
  let δ (x y : V × Bool) := dist (f x) (f y) ^ 2
  let edge (v : V) (b c : Bool) (i : D) := δ (v, b) (G.looplessDouble.neighbor (v, b) (c, i))
  let arc (c : Bool) := 𝔼 v, 𝔼 b, 𝔼 i, edge v b c i
  have pair (v w : V) (b c : Bool) :
      δ (v, b) (w, c) ≤ 2 * (δ (v, b) (w, b) + δ (w, b) (w, !b)) :=
    ((sq_le_sq₀ dist_nonneg (add_nonneg dist_nonneg dist_nonneg)).mpr <| by
      cases b <;> cases c <;>
        first | exact le_add_of_nonneg_right dist_nonneg | exact dist_triangle ..).trans add_sq_le
  have old (b : Bool) : (𝔼 v, 𝔼 w, δ (v, b) (w, b)) ≤ γ * 𝔼 v, 𝔼 i, edge v b false i := by
    refine (hG fun v => f (v, b)).trans (mul_le_mul_of_nonneg_left ?_ hγ)
    rw [Fintype.expect_prod_type]
    refine expect_le_expect fun v _ => expect_le_expect fun i _ => ?_
    by_cases h : (G.rot (v, i)).fst = v <;>
      simp [edge, δ, neighbor, looplessDouble, liftDart, h]
  have htrue : (𝔼 b, 𝔼 w, δ (w, b) (w, !b)) = arc true := by
    simp only [arc, edge, neighbor, looplessDouble, liftDart, ↓reduceIte, Fintype.expect_const]
    exact expect_comm ..
  have hn (c) : 0 ≤ arc c :=
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _
  change (𝔼 x, 𝔼 y, δ x y) ≤ 4 * (γ + 1) * 𝔼 p, δ p.fst (G.looplessDouble.rot p).fst
  calc (𝔼 x, 𝔼 y, δ x y)
      ≤ 𝔼 v, 𝔼 b, 𝔼 w, 𝔼 _c : Bool, 2 * (δ (v, b) (w, b) + δ (w, b) (w, !b)) := by
        simp only [Fintype.expect_prod_type]
        exact expect_le_expect fun v _ => expect_le_expect fun b _ =>
          expect_le_expect fun w _ => expect_le_expect fun c _ => pair v w b c
    _ = 2 * ((𝔼 b, 𝔼 v, 𝔼 w, δ (v, b) (w, b)) + arc true) := by
        simp only [Fintype.expect_const, ← mul_expect, expect_add_distrib, ← htrue]
        rw [expect_comm (f := fun v b => 𝔼 w, δ (v, b) (w, b))]
    _ ≤ 2 * (γ * arc false + arc true) := by
        gcongr
        dsimp only [arc]
        rw [expect_comm (f := fun v b => 𝔼 i, edge v b false i), mul_expect]
        exact expect_le_expect fun b _ => old b
    _ ≤ 4 * (γ + 1) * ((arc false + arc true) / 2) := by
        nlinarith only [hn false, mul_nonneg hγ (hn true)]
    _ = 4 * (γ + 1) * 𝔼 p, δ p.fst (G.looplessDouble.rot p).fst := by
        congr 1
        rw [← Fintype.expect_bool arc]
        simp only [Fintype.expect_prod_type, arc, edge, neighbor]
        exact ((expect_congr rfl fun _ _ => expect_comm ..).trans (expect_comm ..)).symm

end Cslib.RotationMap
