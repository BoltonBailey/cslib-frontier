/-
Copyright (c) 2026 OpenAI, Andrew Barnes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Andrew Barnes
-/

import CslibFrontier.Algorithms.Lean.Simplex.HirschLowerBound
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Admissibility
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Crossing
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Excess
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.FiniteScale
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Iteration
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Main
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Product
import CslibFrontier.Foundations.Geometry.Polyhedra.Hirsch.Readings
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Tests for rational H-polytopes, face graphs and the Hirsch statements

The unit square `[0, 1]^2`, given by the four inequalities `0 ≤ x i` and `-1 ≤ -x i`, is a
`RationalHPolytope` with a regular presentation. The tests check that it is simple, has
dimension `2` and four facets, that its vertices are the four corners, that its graph is connected
with diameter `2` (opposite corners are not adjacent), and that `x 0 + x 1` is an objective whose
extreme vertices are opposite corners, giving an `Example`. They also test products, excess
padding, blocking systems, admissibility, implicit clocks, episode grids, convex-hinge tracers,
package joins, and recursive nesting.
-/

namespace CslibFrontierTests.PolyhedraHirsch

open Set Module Cslib.Polyhedra

/-- The unit square: row `(i, false)` is `0 ≤ x i` and row `(i, true)` is `-1 ≤ -x i`. -/
noncomputable def squareSystem : InequalitySystem (Fin 2 → ℝ) (Fin 2 × Bool) where
  normal row := bif row.2 then -LinearMap.proj row.1 else LinearMap.proj row.1
  rhs row := bif row.2 then -1 else 0

theorem normal_false (i : Fin 2) (x : Fin 2 → ℝ) : squareSystem.normal (i, false) x = x i := rfl

theorem normal_true (i : Fin 2) (x : Fin 2 → ℝ) : squareSystem.normal (i, true) x = -x i := rfl

theorem rhs_false (i : Fin 2) : squareSystem.rhs (i, false) = 0 := rfl

theorem rhs_true (i : Fin 2) : squareSystem.rhs (i, true) = -1 := rfl

theorem mem_active_false {i : Fin 2} {x : Fin 2 → ℝ} :
    (i, false) ∈ squareSystem.active x ↔ x i = 0 := by
  simp [InequalitySystem.active, normal_false, rhs_false]

theorem mem_active_true {i : Fin 2} {x : Fin 2 → ℝ} :
    (i, true) ∈ squareSystem.active x ↔ x i = 1 := by
  simp [InequalitySystem.active, normal_true, rhs_true]

theorem mem_body {x : Fin 2 → ℝ} : x ∈ squareSystem.body ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
  simp [InequalitySystem.body, Prod.forall, Bool.forall_bool, normal_false, normal_true,
    rhs_false, rhs_true]

theorem body_eq : squareSystem.body = Icc 0 1 := by
  ext x
  simp [mem_body, Pi.le_def, forall_and]

/-- The presentation of the square is regular: at each point, at most one row per coordinate is
active, so the active normals are independent. -/
theorem isRegular : squareSystem.IsRegular := by
  intro x _ values
  refine ⟨fun i => if x i = 0 then values (i, false) else -values (i, true), ?_⟩
  rintro ⟨i, b⟩ hb
  cases b
  · rw [mem_active_false] at hb
    simp [normal_false, hb]
  · rw [mem_active_true] at hb
    simp [normal_true, hb]

/-- The unit square as a bounded rational polytope given by inequalities. -/
noncomputable abbrev square : RationalHPolytope where
  Space := Fin 2 → ℝ
  Coord := Fin 2
  basis := Pi.basisFun ℝ (Fin 2)
  Row := Fin 2 × Bool
  sys := squareSystem
  rationalNormal := by
    rintro ⟨i, b⟩ j
    refine ⟨(bif b then -1 else 1) * (if i = j then 1 else 0), ?_⟩
    cases b <;> by_cases h : i = j <;> simp [normal_false, normal_true, h]
  rationalRhs := by
    rintro ⟨i, b⟩
    exact ⟨bif b then -1 else 0, by cases b <;> simp [rhs_false, rhs_true]⟩
  compact := by rw [body_eq]; exact isCompact_Icc
  nonempty := ⟨0, mem_body.mpr fun _ => by simp⟩

/-! ### Simplicity, dimension and facets -/

example : IsSimple square.body := isRegular.isSimple

theorem square_dimension : square.dimension = 2 := by
  rw [RationalHPolytope.dimension, isRegular.dim_body square.nonempty, finrank_fin_fun]

/-- Every row is active somewhere: at the corner `0` for `(i, false)` and `1` for `(i, true)`. -/
theorem used_eq_univ : squareSystem.used = univ := by
  refine eq_univ_of_forall fun ⟨i, b⟩ => ?_
  cases b
  · exact ⟨0, mem_body.mpr fun _ => by simp, mem_active_false.mpr rfl⟩
  · exact ⟨1, mem_body.mpr fun _ => by simp, mem_active_true.mpr rfl⟩

theorem square_facetCount : square.facetCount = 4 := by
  rw [RationalHPolytope.facetCount, isRegular.ncard_facets, used_eq_univ, ncard_univ]
  simp

example : IsPolytope square.body := square.isPolytope

/-! ### Vertices -/

/-- The vertices of the square are its four corners. -/
theorem mem_extremePoints {x : Fin 2 → ℝ} :
    x ∈ squareSystem.body.extremePoints ℝ ↔ ∀ i, x i = 0 ∨ x i = 1 := by
  constructor
  · intro hv i
    have hb := (InequalitySystem.vertex_iff hv.1).mp hv
    by_contra! hi
    have hd : Pi.single i 1 ∈ squareSystem.directions (squareSystem.active x) := by
      refine squareSystem.mem_directions.mpr fun ⟨j, b⟩ hr => ?_
      have hj : j ≠ i := by
        rintro rfl
        cases b
        · exact hi.1 (mem_active_false.mp hr)
        · exact hi.2 (mem_active_true.mp hr)
      cases b <;> simp [normal_false, normal_true, hj]
    rw [hb, Submodule.mem_bot] at hd
    simpa using congrFun hd i
  · intro hx
    have hb : x ∈ squareSystem.body :=
      mem_body.mpr fun i => by rcases hx i with h | h <;> simp [h]
    refine (InequalitySystem.vertex_iff hb).mpr (eq_bot_iff.mpr fun d hd => ?_)
    rw [Submodule.mem_bot]
    funext i
    have hz := squareSystem.mem_directions.mp hd
    rcases hx i with h | h
    · simpa [normal_false] using hz (i, false) (mem_active_false.mpr h)
    · simpa [normal_true] using hz (i, true) (mem_active_true.mpr h)

/-- The corner of the square with coordinates `x`, each `0` or `1`. -/
def corner (x : Fin 2 → ℝ) (hx : ∀ i, x i = 0 ∨ x i = 1) : square.V :=
  ⟨x, mem_extremePoints.mpr hx⟩

/-! ### The graph -/

theorem connected : (faceGraph square.body 1).Connected := square.connected isRegular le_rfl

/-- Two corners agreeing in one coordinate share an active row, so they are equal or adjacent. -/
theorem dist_le_one_of_eq {u v : square.V} (i : Fin 2) (h : u.val i = v.val i) :
    square.dist 1 u v ≤ 1 := by
  by_cases huv : u = v
  · simp [huv]
  refine (SimpleGraph.dist_eq_one_iff_adj.mpr ((square.adj_iff isRegular).mpr ⟨huv, ?_⟩)).le
  have hrow : ∃ b, (i, b) ∈ squareSystem.active u.val ∩ squareSystem.active v.val := by
    rcases mem_extremePoints.mp u.property i with hu | hu
    · exact ⟨false, mem_active_false.mpr hu, mem_active_false.mpr (h.symm.trans hu)⟩
    · exact ⟨true, mem_active_true.mpr hu, mem_active_true.mpr (h.symm.trans hu)⟩
  obtain ⟨b, hb⟩ := hrow
  have hpos := (ncard_pos (toFinite _)).mpr ⟨_, hb⟩
  change finrank ℝ (Fin 2 → ℝ) ≤
    (squareSystem.active u.val ∩ squareSystem.active v.val).ncard + 1
  rw [finrank_fin_fun]
  omega

/-- Any two vertices of the square are at distance at most `2`, through the corner that agrees
with the first in coordinate `0` and with the second in coordinate `1`. -/
theorem dist_le_two (u v : square.V) : square.dist 1 u v ≤ 2 := by
  have hu := mem_extremePoints.mp u.property
  have hv := mem_extremePoints.mp v.property
  let w := corner (fun j => if j = 0 then u.val 0 else v.val 1) fun j => by
    split
    · exact hu 0
    · exact hv 1
  calc
    square.dist 1 u v ≤ square.dist 1 u w + square.dist 1 w v := connected.dist_triangle
    _ ≤ 1 + 1 := add_le_add (dist_le_one_of_eq 0 (by simp [w, corner]))
      (dist_le_one_of_eq 1 (by simp [w, corner]))

/-- The corner `(0, 0)`. -/
def bottom : square.V := corner 0 fun _ => Or.inl rfl

/-- The corner `(1, 1)`. -/
def top : square.V := corner 1 fun _ => Or.inr rfl

/-- Opposite corners share no active row, so they are not adjacent. -/
theorem not_adj_bottom_top : ¬ (faceGraph square.body 1).Adj bottom top := by
  rw [square.adj_iff isRegular]
  rintro ⟨-, h⟩
  have hempty : squareSystem.active (0 : Fin 2 → ℝ) ∩ squareSystem.active 1 = ∅ := by
    refine eq_empty_of_forall_notMem fun ⟨i, b⟩ ⟨h0, h1⟩ => ?_
    cases b
    · simp [mem_active_false] at h1
    · simp [mem_active_true] at h0
  change finrank ℝ (Fin 2 → ℝ) ≤ (squareSystem.active 0 ∩ squareSystem.active 1).ncard + 1 at h
  rw [hempty, ncard_empty, finrank_fin_fun] at h
  omega

theorem dist_bottom_top : square.dist 1 bottom top = 2 := by
  have hne : bottom ≠ top := fun h => by
    simpa [bottom, top, corner] using congrFun (congrArg Subtype.val h) 0
  have h0 : square.dist 1 bottom top ≠ 0 := fun h => hne (connected.dist_eq_zero_iff.mp h)
  have h1 : square.dist 1 bottom top ≠ 1 :=
    fun h => not_adj_bottom_top (SimpleGraph.dist_eq_one_iff_adj.mp h)
  have h2 := dist_le_two bottom top
  omega

/-- The diameter of the graph of the square is `2`. -/
example : (faceGraph square.body 1).diam = 2 := by
  have hle : (faceGraph square.body 1).ediam ≤ 2 := SimpleGraph.ediam_le_iff.mpr fun u v => by
    obtain ⟨p, hp⟩ := (connected u v).exists_walk_length_eq_dist
    refine (SimpleGraph.edist_le p).trans ?_
    rw [hp]
    exact_mod_cast dist_le_two u v
  have hfin : (faceGraph square.body 1).ediam ≠ ⊤ := ne_top_of_le_ne_top (by simp) hle
  have hdiam : ((faceGraph square.body 1).diam : ℕ∞) ≤ 2 :=
    (SimpleGraph.natCast_diam_eq_ediam_iff.mpr hfin) ▸ hle
  have hlow := SimpleGraph.dist_le_diam (u := bottom) (v := top) hfin
  have htwo : (faceGraph square.body 1).dist bottom top = 2 := dist_bottom_top
  have hup : (faceGraph square.body 1).diam ≤ 2 := by exact_mod_cast hdiam
  omega

/-! ### An objective and an `Example` -/

/-- The linear form `x 0 + x 1`. -/
def sumForm : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
    LinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1

theorem sumForm_apply (x : Fin 2 → ℝ) : sumForm x = x 0 + x 1 := rfl

/-- The objective `x 0 + x 1`, minimized at `(0, 0)` and maximized at `(1, 1)`. -/
noncomputable def sumObjective : square.Objective where
  lin := sumForm
  low := bottom
  high := top
  bounds point hp := by
    have h := mem_body.mp hp
    change sumForm 0 ≤ sumForm point ∧ sumForm point ≤ sumForm 1
    simp only [sumForm_apply, Pi.zero_apply, Pi.one_apply]
    constructor <;> linarith [h 0, h 1]
  positive := by
    change sumForm 0 < sumForm 1
    norm_num [sumForm_apply]

example : sumObjective.gap sumObjective.high sumObjective.low = 1 :=
  sumObjective.gap_extremes

/-- The square with the objective `x 0 + x 1` is an `Example`, the shape of the members of the
families in `MainTheorem`. -/
noncomputable def squareExample : Hirsch.Example := ⟨square, sumObjective⟩

/-! ### The Hirsch statements -/

example : Hirsch.MainTheorem → ¬ Hirsch.PolynomialHirsch := Hirsch.not_polynomialHirsch_of_main

/-! ### Products, padding, and the `CapLemma` reductions -/

/-- The product of two unit squares is a regular `4`-dimensional rational H-polytope with `8`
facets, distance at least `2` between lifted opposite corners, and lifted objective gap `1`. -/
example :
    let cube4 := square.product square
    cube4.sys.IsRegular ∧ cube4.dimension = 4 ∧ cube4.facetCount = 8 ∧
      2 ≤ cube4.dist 1 (square.pair square bottom bottom) (square.pair square top top) ∧
      (square.productObjective square sumObjective).gap
        (square.pair square top top) (square.pair square bottom bottom) = 1 := by
  refine ⟨square.product_isRegular square isRegular isRegular, ?_, ?_, ?_, ?_⟩
  · rw [square.product_dimension square, square_dimension]
  · rw [square.product_facetCount square isRegular isRegular, square_facetCount]
  · have hdist := square.product_dist square isRegular isRegular le_rfl
      (square.pair square bottom bottom) (square.pair square top top)
    simpa [dist_bottom_top] using hdist
  · simp only [RationalHPolytope.productObjective_gap, RationalHPolytope.project_pair]
    exact sumObjective.gap_extremes

/-- Padding the unit square with `pad_excess` at the tight boundary `d = 5, excess = 4`
(`facetCount + 2 = 6 = excess + dimension`) yields a regular `5`-polytope with `9` facets and two
vertices at edge distance at least `2`. -/
example :
    ∃ padded : RationalHPolytope, padded.sys.IsRegular ∧ padded.dimension = 5 ∧
      padded.facetCount = 9 ∧ ∃ src dst : padded.V, 2 ≤ padded.dist 1 src dst := by
  obtain ⟨padded, hreg, hdim, hfac, src, dst, hdist⟩ :=
    Hirsch.pad_excess square isRegular (d := 5) (excess := 4)
      (by rw [square_dimension]) (by rw [square_facetCount, square_dimension]) le_rfl bottom top
  exact ⟨padded, hreg, hdim, hfac, src, dst, dist_bottom_top ▸ hdist⟩

/-! ### Blocking systems, admissibility, implicit clocks, and episode grids -/

/-- A one-coordinate static blocking system `0 ≤ x ()`. -/
noncomputable def unitBlocking : Hirsch.Blocking Unit Unit where
  coeff _ := LinearMap.proj ()
  slope _ := 0
  offset _ := 0
  monotone _ _ _ h := h ()
  positive _ := by norm_num
  individual _ := ⟨(), 1, by norm_num, by simp⟩

/-- At the interior point `x = 1` no row is tight, and the tangent dimension is nonzero. -/
example : unitBlocking.system.active (0, 1) = ∅ ∧ (0, 1) ∉ unitBlocking.thin 0 := by
  have hact : unitBlocking.system.active (0, 1) = ∅ := by
    ext i
    simp [unitBlocking, Hirsch.Blocking.system, InequalitySystem.active]
  refine ⟨hact, fun hthin => ?_⟩
  have hadm := unitBlocking.thin_admissible (viable := fun s => s = univ) rfl hthin
  have htight := unitBlocking.exists_tight (fun s hs => by simp [hs]) hadm
  rw [hact] at htight
  exact Set.not_nonempty_empty htight

/-- At `(0, 0)`, the single row of `unitBlocking` is active, so `(0, 0)` is `0`-thin, admissible
for `Set.univ`, and has a tight row; the capped system is compact and admits strict witnesses. -/
example :
    (0, 0) ∈ unitBlocking.thin 0 ∧
      (0, 0) ∈ unitBlocking.admissible (fun s => s = univ) 0 ∧
      (unitBlocking.system.active (0, 0)).Nonempty ∧
      IsCompact (unitBlocking.capped 1 5).body ∧
      ∃ roof vec, ∀ t ∈ Icc (0 : ℝ) 1,
        (Hirsch.Data.ofSystem (unitBlocking.capped 1 roof)).Strict (t, vec) := by
  have hmem : (0, 0) ∈ unitBlocking.system.body := fun _ => by
    simp [unitBlocking, Hirsch.Blocking.system]
  have hact : () ∈ unitBlocking.system.active (0, 0) := by
    simp [unitBlocking, Hirsch.Blocking.system, InequalitySystem.active]
  have hdirs : (unitBlocking.slice 0).directions (unitBlocking.system.active (0, 0)) = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    ext u
    exact (InequalitySystem.mem_directions _).mp hv () hact
  have hthin : (0, 0) ∈ unitBlocking.thin 0 :=
    ⟨hmem, inferInstance, by simp [hdirs]⟩
  have hadm : (0, 0) ∈ unitBlocking.admissible (fun s => s = univ) 0 :=
    unitBlocking.thin_admissible (viable := fun s => s = univ) rfl hthin
  have htight : (unitBlocking.system.active (0, 0)).Nonempty :=
    unitBlocking.exists_tight (fun s hs => by simp [hs]) hadm
  exact ⟨hthin, hadm, htight, unitBlocking.compact_capped 1 5,
    unitBlocking.strict_witnesses one_pos⟩

/-- A constant early bound `1` and late bound `0` yield implicit clock `1`, and a time gap `[0, 1]`
spans some episode of `grid 8`. -/
example :
    let early : Hirsch.Readings.Upper Unit := ⟨fun _ => 0, fun _ => 1, fun _ => by norm_num⟩
    let late : Hirsch.Readings.Upper Unit := ⟨fun _ => 0, fun _ => 0, fun _ => by norm_num⟩
    Hirsch.Readings.clock early late = 1 ∧
      ∃ idx, Hirsch.Spans 0 1 ((Hirsch.grid 8).left idx) ((Hirsch.grid 8).right idx) := by
  intro early late
  refine ⟨((Hirsch.Readings.fixed_point early late 1).mpr ?_).symm,
    Hirsch.grid_spanned (scale := 8) (by decide) (by norm_num) (by norm_num) (by norm_num)⟩
  simp [early, late, Hirsch.Readings.Upper.bound, Hirsch.Readings.Upper.line]

/-! ### Convex-hinge tracers, package joins, and recursive nesting -/

/-- Two marks `1/4` and `3/4` inside `(0, 1)` force a crossing bound of `3` on the admissible
region of `Tracer.block`. -/
example :
    let marks : Finset ℝ := {1 / 4, 3 / 4}
    Hirsch.CrossingBound
      ((Hirsch.Tracer.block marks Unit).admissible (fun s => s = univ) 0) 0 1 3 := by
  intro marks
  have hcard : (marks.filter (· ∈ Ioo (0 : ℝ) 1)).card = 2 := by
    have heq : marks.filter (· ∈ Ioo (0 : ℝ) 1) = marks := by
      refine Finset.filter_true_of_mem fun x hx => ?_
      simp only [marks, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> constructor <;> norm_num
    rw [heq]
    exact Finset.card_pair (by norm_num)
  have hcross := Hirsch.Tracer.crossing (Coord := Unit) (limit := 0) (viable := fun s => s = univ)
    marks (fun s hs => by simp [hs]) zero_lt_one
  rwa [hcard] at hcross

/-- A one-coordinate program in the universal bank produces a fitting terminal tracer package over
`grid 4`, its two-way join doubles size and rows, and `nestCost_lower` matches the concrete
recurrence bound. -/
example :
    let bank : Hirsch.Bank := ⟨fun _ => True, fun _ _ => trivial⟩
    (∃ pkg : Hirsch.Package,
      pkg.Fits bank 1 17 1 ∧ pkg.Hard 0 (Hirsch.grid 4) 2 ∧
      (Hirsch.Package.join (fun _ : Bool => pkg)).size = 2 * pkg.size ∧
      (Hirsch.Package.join (fun _ : Bool => pkg)).rows = 2 * pkg.rows) ∧
    12 ≤ Hirsch.nestCost 4 3 2 2 := by
  intro bank
  let prog : Hirsch.Program := ⟨Unit, fun s => s = univ, rfl, fun _ => univ, fun _ => trivial⟩
  have htr : bank.Tracer 0 1 1 :=
    ⟨prog, trivial, fun s hs => by
      change s = univ at hs
      simp [hs], by simp [prog], fun _ => by simp [prog]⟩
  obtain ⟨pkg, hfit, hhard⟩ := htr.terminal (Hirsch.grid 4) 2
  refine ⟨⟨pkg, hfit, hhard, ?_, ?_⟩, ?_⟩
  · simp [Hirsch.Package.join_size, two_mul]
  · simp [Hirsch.Package.join_rows, two_mul]
  · simpa using Hirsch.nestCost_lower 4 3 2 2 (by decide)

/-! ### First-contact completion, `FiniteScale`, and `CapLemma` -/

/-- Completing the edge midpoint `(1/2, 0)` of the unit square yields a corner preserving the
active bottom constraint `(1, false)`, and moving from `0` along `e₀` hits `(0, true)` at `1`. -/
example :
    (∃ scale : ℝ, 0 ≤ scale ∧ (0 : Fin 2 → ℝ) + scale • Pi.single 0 1 ∈ squareSystem.body ∧
      ∃ row ∈ squareSystem.active ((0 : Fin 2 → ℝ) + scale • Pi.single 0 1),
        squareSystem.normal row (Pi.single 0 1) < 0) ∧
    (∃ v ∈ squareSystem.body.extremePoints ℝ,
      squareSystem.active (fun i : Fin 2 => if i = 0 then (1 / 2 : ℝ) else 0) ⊆
        squareSystem.active v) := by
  have hpointed : squareSystem.directions univ = ⊥ := by
    rw [eq_bot_iff]
    intro d hd
    funext i
    exact (squareSystem.mem_directions.mp hd) (i, false) (mem_univ _)
  have hmid : (fun i : Fin 2 => if i = 0 then (1 / 2 : ℝ) else 0) ∈ squareSystem.body := by
    rw [mem_body]
    intro i
    fin_cases i <;> norm_num
  refine ⟨squareSystem.first_contact (mem_body.mpr fun _ => by simp)
    ⟨(0, true), by simp [normal_true]⟩, squareSystem.complete_vertex hpointed hmid⟩

/-- Concrete non-vacuity checks for `InequalitySystem.deletion`, `Layer.numericalLayers`,
`scheduler`, `finiteScale`, and `capped` (`CapLemma`) at `degree = 2, eta = 1 / 2`. -/
example :
    (0 : Fin 2 → ℝ) ∈ squareSystem.body ∧
      Hirsch.Layer.NumericalLayers ∧ Hirsch.SchedulerTheorem ∧ Hirsch.FiniteScale ∧
      ∃ base gamma height, 2 ≤ base ∧ 0 < gamma ∧
        Hirsch.CappedSeed 2 (base ^ height) 1 (1 / 2 : ℝ) gamma := by
  have hdel : (0 : Fin 2 → ℝ) ∈ squareSystem.body :=
    squareSystem.deletion univ (subset_univ _) ⟨1, mem_body.mpr fun _ => by simp⟩
      fun ⟨i, b⟩ _ => by cases b <;> simp [normal_false, normal_true, rhs_false, rhs_true]
  obtain ⟨base, hbase, gamma, hgamma, hev⟩ :=
    Hirsch.capped 2 (by norm_num) (1 / 2 : ℝ) (by norm_num) (by norm_num)
  obtain ⟨height, hseed⟩ := hev.exists
  exact ⟨hdel, Hirsch.Layer.numericalLayers, Hirsch.scheduler, Hirsch.finiteScale,
    base, gamma, height, hbase, hgamma, hseed 1 le_rfl⟩

/-! ### Unconditional Hirsch disproof and concrete simplex bridge on the unit square -/

/-- Unconditional disproof of the polynomial Hirsch conjecture, Theorem 1.1 (`main`,
`theorem_1_1`, `superpolynomial_graph_diameter`, `graph_diameter_beats_polynomials`), and
Theorem 1.2 (`theorem_1_2`). -/
example :
    ¬ Hirsch.PolynomialHirsch ∧ Hirsch.MainTheorem ∧ Hirsch.ExcessTheorem ∧
      ∃ poly : RationalHPolytope, IsSimple poly.body ∧ (faceGraph poly.body 1).Connected ∧
        (poly.facetCount : ℝ) ^ (3 : ℕ) < (faceGraph poly.body 1).diam := by
  obtain ⟨F, hF, -, hbeat⟩ := Hirsch.graph_diameter_beats_polynomials
  obtain ⟨n, ⟨hs, hc, hfac⟩, hgt⟩ := (hF.and (hbeat (Polynomial.X ^ 3))).exists
  refine ⟨Hirsch.not_polynomialHirsch, Hirsch.main, Hirsch.theorem_1_2, F n, hs, hc, ?_⟩
  simpa [hfac] using hgt

/-- Concrete check of `PolytopeLP.exists_of_regular`, `dist_le_of_pivotChain`,
`objRange_bounds_of_approx`, `gap_of_optimal_dict`, and `gap_of_dict_pair` on the unit square
anchored at `sumObjective.low` (`bottom`). -/
example :
    ∃ P : Cslib.Algorithms.Lean.Simplex.PolytopeLP square isRegular sumObjective.low,
      P.ineqs = 2 ∧ (∀ i, 0 < P.b i) ∧
      (∀ (c : Fin square.dimension → ℚ) (k : ℕ) (D' : Cslib.Algorithms.Lean.Simplex.Dictionary _ ℚ)
        (hch : (P.toStandardLP c).dict.PivotChain D' k),
        P.vertexOf D' hch.equivalent (hch.feasible_right (P.toStandardLP c).dict_feasible) = top →
          2 ≤ k) ∧
      ∃ c : Fin square.dimension → ℚ,
        (3 / 2 : ℝ) ≤ (P.toStandardLP c).objRange ∧ (P.toStandardLP c).objRange ≤ 5 / 2 ∧
        (∀ D' (heq : (P.toStandardLP c).dict.Equivalent D') (hf : D'.Feasible),
          (∀ j ∉ D'.basis, D'.objCoeff j ≤ 0) →
            (1 / 2 : ℝ) ≤ sumObjective.gap (P.vertexOf D' heq hf) sumObjective.low) ∧
        (∀ D₀ D₁ (heq₀ : (P.toStandardLP c).dict.Equivalent D₀) (hf₀ : D₀.Feasible)
          (heq₁ : (P.toStandardLP c).dict.Equivalent D₁) (hf₁ : D₁.Feasible),
          |(((D₁.objConst - D₀.objConst : ℚ) : ℝ))| - 1 / 2 ≤
            |sumObjective.lin (P.vertexOf D₁ heq₁ hf₁).val -
              sumObjective.lin (P.vertexOf D₀ heq₀ hf₀).val|) := by
  obtain ⟨P⟩ :=
    Cslib.Algorithms.Lean.Simplex.PolytopeLP.exists_of_regular square isRegular sumObjective.low
  obtain ⟨c, hc⟩ := P.exists_rat_objective sumObjective (δ := 1 / 4) (by norm_num)
  have hR : sumObjective.lin sumObjective.high.val - sumObjective.lin sumObjective.low.val = 2 := by
    change sumForm 1 - sumForm 0 = 2
    norm_num [sumForm_apply]
  have hrg := P.objRange_bounds_of_approx hc
  dsimp only at hrg
  rw [hR] at hrg
  refine ⟨P, ?_, P.b_pos, fun c' k D' hch htop => ?_, c, by linarith, by linarith,
    fun D' heq hf hopt => P.gap_of_optimal_dict (by linarith) hc heq hf hopt,
    fun D₀ D₁ heq₀ hf₀ heq₁ hf₁ => ?_⟩
  · have h := P.dim_add_ineqs
    rw [square_dimension, square_facetCount] at h
    omega
  · have hdist := P.dist_le_of_pivotChain (.refl _) (P.toStandardLP c').dict_feasible hch
    rw [P.vertexOf_dict, htop] at hdist
    exact dist_bottom_top ▸ hdist
  · have hp := P.gap_of_dict_pair hc heq₀ hf₀ heq₁ hf₁
    linarith

end CslibFrontierTests.PolyhedraHirsch
