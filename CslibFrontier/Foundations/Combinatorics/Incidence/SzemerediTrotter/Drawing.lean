/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
import CslibFrontier.Foundations.Combinatorics.Incidence.SzemerediTrotter.PlaneSegment
import Mathlib.Tactic.LinearCombination

/-!
# Straight-Line Graph Drawings and Crossing Counts

Basic definitions and structural lemmas for straight-line drawings of simple graphs in `ℝ²`:
proper edge crossings, crossing pairs, crossing counts, and restriction to subgraphs and induced
subgraphs.

## Main definitions

* `Cslib.Incidence.StraightLineDrawing`: injective vertex placement `V → ℝ × ℝ` with no vertex
  lying in the open segment of any edge.
* `Cslib.Incidence.StraightLineDrawing.Crosses`: proper crossing predicate for two edges.
* `Cslib.Incidence.StraightLineDrawing.crossingPairs`: unordered pairs of distinct crossing edges.
* `Cslib.Incidence.StraightLineDrawing.crossingCount`: number of crossing edge pairs.
* `Cslib.Incidence.StraightLineDrawing.ofLE`,
  `Cslib.Incidence.StraightLineDrawing.induce`: subgraph and induced-subgraph restrictions.

## Main results

* `Cslib.Incidence.StraightLineDrawing.crosses_symm`: crossing is symmetric in its two edges.
* `Cslib.Incidence.StraightLineDrawing.disjoint_of_crosses`: distinct crossing edges share no
  endpoints.
* `Cslib.Incidence.StraightLineDrawing.crossingCount_eq_zero_iff`: `D.crossingCount = 0` iff no
  two distinct edges cross.

## Implementation notes

* `Crosses`, `crossingPairs`, and `crossingCount` are kept opaque behind `@[simp]` / interface
  theorems (`crosses_mk`, `mem_crossingPairs_mk`, `crossingCount_eq_card`, `ofLE_pos`,
  `induce_pos`) so clients work uniformly in terms of `openSegment ℝ` and `G.edgeFinset`.
-/

namespace Cslib.Incidence

open PlanarEuler

/-- A straight-line drawing of `G : SimpleGraph V` in `ℝ²`: an injective vertex placement such
that no vertex lies inside the open segment of any edge of `G`. -/
public structure StraightLineDrawing (V : Type*) (G : SimpleGraph V) where
  /-- Placement of each vertex in `ℝ × ℝ`. -/
  pos : V → ℝ × ℝ
  /-- Distinct vertices occupy distinct points in `ℝ²`. -/
  inj : Function.Injective pos
  /-- No vertex lies on the open straight-line segment of any edge. -/
  no_vertex_on_edge : ∀ u v w : V, G.Adj u v → pos w ∉ openSegment ℝ (pos u) (pos v)

namespace StraightLineDrawing

section Basic

variable {V : Type*} {G : SimpleGraph V}

/-- Two edges `e₁, e₂ : Sym2 V` cross under `D` when their open segments intersect. -/
public def Crosses (D : StraightLineDrawing V G) (e₁ e₂ : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u₁ v₁ => Sym2.lift ⟨fun u₂ v₂ =>
    (openSegment ℝ (D.pos u₁) (D.pos v₁) ∩ openSegment ℝ (D.pos u₂) (D.pos v₂)).Nonempty,
    fun a b => by simp only [openSegment_symm ℝ]⟩ e₂,
    fun a b => by
      induction e₂ using Sym2.ind
      simp only [openSegment_symm ℝ]⟩ e₁

/-- Characterization of `D.Crosses` on explicit unordered pairs `s(u₁, v₁)` and `s(u₂, v₂)`. -/
@[simp]
public theorem crosses_mk (D : StraightLineDrawing V G) (u₁ v₁ u₂ v₂ : V) :
    D.Crosses s(u₁, v₁) s(u₂, v₂) ↔
      (openSegment ℝ (D.pos u₁) (D.pos v₁) ∩ openSegment ℝ (D.pos u₂) (D.pos v₂)).Nonempty :=
  Iff.rfl

/-- Crossing is symmetric in its two edges. -/
public theorem crosses_symm (D : StraightLineDrawing V G) (e₁ e₂ : Sym2 V) :
    D.Crosses e₁ e₂ ↔ D.Crosses e₂ e₁ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁
  induction e₂ using Sym2.ind with | _ u₂ v₂
  simp only [crosses_mk, Set.inter_comm]

private theorem crosses_noncollinear_of_mem (D : StraightLineDrawing V G) {u₁ v₁ u₂ v₂ : V}
    (h1 : G.Adj u₁ v₁) (h2 : G.Adj u₂ v₂) (hne : s(u₁, v₁) ≠ s(u₂, v₂))
    (hx : D.Crosses s(u₁, v₁) s(u₂, v₂)) :
    ¬ (cross2 (sub2 (D.pos v₁) (D.pos u₁)) (sub2 (D.pos u₂) (D.pos u₁)) = 0 ∧
       cross2 (sub2 (D.pos v₁) (D.pos u₁)) (sub2 (D.pos v₂) (D.pos u₁)) = 0) := by
  rintro ⟨hc, hd⟩
  have h1' : D.pos u₁ ≠ D.pos v₁ := fun heq => h1.ne (D.inj heq)
  have h2' : D.pos u₂ ≠ D.pos v₂ := fun heq => h2.ne (D.inj heq)
  have hne' : ¬ ((D.pos u₁ = D.pos u₂ ∧ D.pos v₁ = D.pos v₂) ∨
      (D.pos u₁ = D.pos v₂ ∧ D.pos v₁ = D.pos u₂)) := by
    rintro (⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact hne (by rw [D.inj ha, D.inj hb])
    · exact hne (by rw [D.inj ha, D.inj hb, Sym2.eq_swap])
  rcases mem_openSegment_or_of_collinear_inter h1' h2' hne' hc hd
      ((D.crosses_mk _ _ _ _).mp hx) with hm | hm | hm | hm
  · exact D.no_vertex_on_edge u₂ v₂ u₁ h2 hm
  · exact D.no_vertex_on_edge u₂ v₂ v₁ h2 hm
  · exact D.no_vertex_on_edge u₁ v₁ u₂ h1 hm
  · exact D.no_vertex_on_edge u₁ v₁ v₂ h1 hm

private theorem not_crosses_of_shared_endpoint (D : StraightLineDrawing V G) {a b c : V}
    (hab : G.Adj a b) (hac : G.Adj a c) (hbc : b ≠ c) : ¬ D.Crosses s(a, b) s(a, c) := by
  intro hx'
  rcases (D.crosses_mk a b a c).mp hx' with ⟨q, hqb, hqc⟩
  rcases mem_openSegment_prod_iff.mp hqb with ⟨s, hs0, _, hqs⟩
  rcases mem_openSegment_prod_iff.mp hqc with ⟨t, _, _, hqt⟩
  have hcross : cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0 := by
    rcases Prod.ext_iff.mp (hqs.symm.trans hqt) with ⟨h1, h2⟩
    have hmul : s * cross2 (sub2 (D.pos b) (D.pos a)) (sub2 (D.pos c) (D.pos a)) = 0 := by
      simp only [cross2, sub2]
      linear_combination ((D.pos c).2 - (D.pos a).2) * h1 - ((D.pos c).1 - (D.pos a).1) * h2
    exact (mul_eq_zero.mp hmul).resolve_left hs0.ne'
  have hne_ab_ac : s(a, b) ≠ s(a, c) := fun heq =>
    (Sym2.eq_iff.mp heq).elim (fun ⟨_, h⟩ => hbc h) (fun ⟨h, _⟩ => hac.ne h)
  exact crosses_noncollinear_of_mem D hab hac hne_ab_ac hx'
    ⟨by simp only [cross2, sub2, sub_self, mul_zero], hcross⟩

/-- Distinct crossing edges of `G` in a `StraightLineDrawing` share no vertices. -/
public theorem disjoint_of_crosses (D : StraightLineDrawing V G) {e₁ e₂ : Sym2 V}
    (he₁ : e₁ ∈ G.edgeSet) (he₂ : e₂ ∈ G.edgeSet) (hne : e₁ ≠ e₂)
    (hx : D.Crosses e₁ e₂) : ∀ w : V, w ∈ e₁ → w ∉ e₂ := by
  induction e₁ using Sym2.ind with | _ u₁ v₁
  induction e₂ using Sym2.ind with | _ u₂ v₂
  rw [SimpleGraph.mem_edgeSet] at he₁ he₂
  intro w hw1 hw2
  have hpair {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
      (hne' : s(a, b) ≠ s(a, c)) (hx' : D.Crosses s(a, b) s(a, c)) : False :=
    not_crosses_of_shared_endpoint D hab hac (fun h => hne' (h ▸ rfl)) hx'
  simp only [Sym2.mem_iff] at hw1 hw2
  rcases hw1 with rfl | rfl <;> rcases hw2 with rfl | rfl
  · exact hpair he₁ he₂ hne hx
  · exact hpair he₁ he₂.symm (Sym2.eq_swap (a := u₂) ▸ hne) (Sym2.eq_swap (a := u₂) ▸ hx)
  · exact hpair he₁.symm he₂ (Sym2.eq_swap (a := u₁) ▸ hne) (Sym2.eq_swap (a := u₁) ▸ hx)
  · exact hpair he₁.symm he₂.symm (Sym2.eq_swap (a := u₁) ▸ Sym2.eq_swap (a := u₂) ▸ hne)
      (Sym2.eq_swap (a := u₁) ▸ Sym2.eq_swap (a := u₂) ▸ hx)

/-- Restrict a straight-line drawing `D` of `G` to any subgraph `H ≤ G`. -/
public def ofLE {H : SimpleGraph V} (D : StraightLineDrawing V G) (hle : H ≤ G) :
    StraightLineDrawing V H where
  pos := D.pos
  inj := D.inj
  no_vertex_on_edge u v w huv := D.no_vertex_on_edge u v w (hle huv)

/-- Restrict a straight-line drawing `D` of `G` to the induced subgraph on `S : Finset V`. -/
public def induce (D : StraightLineDrawing V G) (S : Finset V) :
    StraightLineDrawing S (G.induce S) where
  pos v := D.pos v.val
  inj _ _ h := Subtype.ext (D.inj h)
  no_vertex_on_edge u v w huv := D.no_vertex_on_edge u.val v.val w.val huv

/-- Vertex positions of `D.ofLE hle` agree with `D.pos`. -/
@[simp]
public theorem ofLE_pos {H : SimpleGraph V} (D : StraightLineDrawing V G) (hle : H ≤ G) (v : V) :
    (D.ofLE hle).pos v = D.pos v := by
  dsimp only [ofLE]

/-- Vertex positions of `D.induce S` agree with `D.pos` on the subtype `S`. -/
@[simp]
public theorem induce_pos (D : StraightLineDrawing V G) (S : Finset V) (v : S) :
    (D.induce S).pos v = D.pos v.val := by
  dsimp only [induce]

end Basic

section CrossingCount

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Unordered pairs of distinct crossing edges of `G` in a straight-line drawing `D`. -/
public noncomputable def crossingPairs (D : StraightLineDrawing V G) : Finset (Sym2 (Sym2 V)) :=
  let E := G.edgeFinset
  letI := Classical.propDecidable
  E.sym2.filter fun p =>
    Sym2.lift ⟨fun e₁ e₂ => e₁ ≠ e₂ ∧ D.Crosses e₁ e₂,
      fun a b => propext ⟨fun h => ⟨h.1.symm, (D.crosses_symm a b).mp h.2⟩,
        fun h => ⟨h.1.symm, (D.crosses_symm b a).mp h.2⟩⟩⟩ p

/-- Membership characterization for `D.crossingPairs`. -/
@[simp]
public theorem mem_crossingPairs_mk (D : StraightLineDrawing V G) (e₁ e₂ : Sym2 V) :
    s(e₁, e₂) ∈ D.crossingPairs ↔
      e₁ ∈ G.edgeFinset ∧ e₂ ∈ G.edgeFinset ∧ e₁ ≠ e₂ ∧ D.Crosses e₁ e₂ := by
  rw [crossingPairs]
  simp only [Finset.mem_filter, Finset.mem_sym2_iff, Sym2.mem_iff]
  simp only [forall_eq_or_imp, forall_eq, Sym2.lift_mk, and_assoc]

/-- Number of crossings in a straight-line drawing `D`. -/
public noncomputable def crossingCount (D : StraightLineDrawing V G) : ℕ :=
  D.crossingPairs.card

/-- `D.crossingCount` equals the cardinality of `D.crossingPairs`. -/
public theorem crossingCount_eq_card (D : StraightLineDrawing V G) :
    D.crossingCount = D.crossingPairs.card := by
  rw [crossingCount]

/-- A straight-line drawing has zero crossings iff no two distinct edges cross. -/
public theorem crossingCount_eq_zero_iff (D : StraightLineDrawing V G) :
    D.crossingCount = 0 ↔
      ∀ ⦃e₁ e₂ : Sym2 V⦄, e₁ ∈ G.edgeFinset → e₂ ∈ G.edgeFinset → e₁ ≠ e₂ → ¬ D.Crosses e₁ e₂ := by
  rw [crossingCount_eq_card, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h e₁ e₂ he₁ he₂ hne hcr
    exact h s(e₁, e₂) ((D.mem_crossingPairs_mk e₁ e₂).mpr ⟨he₁, he₂, hne, hcr⟩)
  · intro h p hp
    induction p using Sym2.ind with | _ e₁ e₂
    rcases (D.mem_crossingPairs_mk e₁ e₂).mp hp with ⟨he₁, he₂, hne, hcr⟩
    exact h he₁ he₂ hne hcr

end CrossingCount

end StraightLineDrawing

end Cslib.Incidence
