/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth
import CslibFrontier.Logics.FirstOrder.FiniteVariable.CliqueThreshold
import CslibFrontierTests.CountingPebbleGames

/-! # Tests for CFI graphs, WL indistinguishability, and pebble games -/

set_option linter.privateModule false

/-! ## Logics/FirstOrder/FiniteVariable/CFI.lean -/

section
namespace Cslib.Tests.CFI

open FirstOrder Language Structure SimpleGraph
open Cslib.Logic.FO
open Cslib.Tests.FOPebbleGames

/-! ### Concrete vertices, triangles, and supports in `cfiEven 0` -/

/-- The all-zero gadget vertex over base vertex `0` in `cfiEven k`. -/
def zeroGadget (k : ℕ) : CFIVertex (2 * k + 4) 0 :=
  .gadget 0 0 (by simp only [Pi.zero_apply, Finset.sum_const_zero])

/-- In `cfiEven 0`, `zeroGadget 0` is adjacent to `edge s(0, 1) _ 0` and not to `edge s(0, 1) _ 1`.
-/
theorem zeroGadget_adj_edge_zero_and_not_one :
    let he : s((0 : Fin 4), 1) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := Fin.zero_ne_one
    (cfiEven 0).Adj (zeroGadget 0) (.edge s(0, 1) he 0) ∧
      ¬ (cfiEven 0).Adj (zeroGadget 0) (.edge s(0, 1) he 1) := by
  intro he
  refine ⟨?_, ?_⟩
  · rw [zeroGadget, cfiGraphOn_adj_gadget_edge]
    exact ⟨⟨1, by decide⟩, rfl, rfl⟩
  · rw [zeroGadget, cfiGraphOn_adj_gadget_edge]
    rintro ⟨w, -, hb⟩
    rw [Pi.zero_apply] at hb
    exact one_ne_zero hb

/-- The pair `edge s(0, 1) _ 0`, `edge s(0, 1) _ 1` and `apex s(0, 1) _` form a triangle in
`cfiEven 0`. -/
theorem edge_pair_apex_triangle :
    let he : s((0 : Fin 4), 1) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := Fin.zero_ne_one
    (cfiEven 0).Adj (.edge s(0, 1) he 0) (.edge s(0, 1) he 1) ∧
      (cfiEven 0).Adj (.edge s(0, 1) he 1) (.apex s(0, 1) he) ∧
      (cfiEven 0).Adj (.apex s(0, 1) he) (.edge s(0, 1) he 0) := by
  intro he
  refine ⟨?_, ?_, ?_⟩
  · rw [cfiGraphOn_adj_edge_edge]
    exact ⟨rfl, by decide⟩
  · rw [cfiGraphOn_adj_edge_apex]
  · rw [cfiGraphOn_adj_apex_edge]

/-- Concrete support cardinalities on `cfiEven 0`: `1` on a gadget vertex and `2` on an edge or
apex vertex. -/
example :
    let he : s((0 : Fin 4), 1) ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := Fin.zero_ne_one
    (zeroGadget 0).support = {0} ∧
      (CFIVertexOn.edge s(0, 1) he 0 : CFIVertex 4 0).support.card = 2 ∧
      (CFIVertexOn.apex s(0, 1) he : CFIVertex 4 0).support.card = 2 := by
  intro he
  refine ⟨?_, ?_, ?_⟩
  · rw [zeroGadget, CFIVertexOn.support_gadget]
  · rw [CFIVertexOn.support_edge]
    decide
  · rw [CFIVertexOn.support_apex]
    decide

/-! ### Positive twist isomorphisms, negative parity controls, and small-`m` boundaries -/

/-- Twisting two distinct base vertices (`0` and `2`) on `K₄` produces a graph isomorphic to
`cfiEven 0`. -/
theorem nonempty_iso_double_twist_cfiEven_zero :
    Nonempty (cfiGraph 4 (Pi.single 0 1 + Pi.single 2 1) ≃g cfiEven 0) :=
  ⟨(cfiFlipIsoOn (B := (⊤ : SimpleGraph (Fin 4))) (u := 0) (w := 2) (by decide)
    (by simp only [zero_add])).symm⟩

/-- Twisting all four base vertices of `K₄` (`∑ v, 1 = 0` in `ZMod 2`) also yields a graph
isomorphic to `cfiEven 0`. -/
theorem nonempty_iso_all_ones_cfiEven_zero :
    Nonempty (cfiGraph 4 (fun _ => 1) ≃g cfiEven 0) := by
  rw [nonempty_iso_cfiGraph_iff_sum_eq (by omega)]
  decide

/-- Twisting three base vertices of `K₄` gives a graph isomorphic to `cfiOdd 0` and non-isomorphic
to `cfiEven 0`. -/
theorem triple_twist_iso_cfiOdd_and_not_cfiEven :
    let f : Fin 4 → ZMod 2 := Pi.single 0 1 + Pi.single 1 1 + Pi.single 2 1
    Nonempty (cfiGraph 4 f ≃g cfiOdd 0) ∧ IsEmpty (cfiGraph 4 f ≃g cfiEven 0) := by
  intro f
  refine ⟨?_, ?_⟩
  · rw [nonempty_iso_cfiGraph_iff_sum_eq (by omega)]
    decide
  · exact isEmpty_iso_cfiGraph_of_sum_ne (by omega) (by decide)

/-- Non-isomorphism already holds at the minimum base size `m = 3` (`K₃`). -/
theorem isEmpty_iso_cfiGraph_three_zero_single :
    IsEmpty (cfiGraph 3 0 ≃g cfiGraph 3 (Pi.single 0 1)) :=
  isEmpty_iso_cfiGraph_of_sum_ne le_rfl (by decide)

/-- Sharpness of `2 ≤ Fintype.card V` in `CFIVertexOn.nonempty_of_connected` (and `n + 2` in
`Inhabited (CFIVertex (n + 2) f)`): at `m = 1`, the vertex type `CFIVertex 1 (Pi.single 0 1)` is
empty because the empty sum on `{w : Fin 1 // (0 : Fin 1) ≠ w}` is `0 ≠ 1` and `K₁` has no edges.
-/
theorem isEmpty_cfiVertex_one_single : IsEmpty (CFIVertex 1 (Pi.single 0 1)) := by
  refine ⟨fun x => ?_⟩
  cases x with
  | gadget v α hα =>
    have hv0 : v = 0 := Subsingleton.elim v 0
    subst hv0
    have hemp : IsEmpty {w : Fin 1 // (⊤ : SimpleGraph (Fin 1)).Adj 0 w} :=
      ⟨fun w => w.property (Subsingleton.elim 0 w.val)⟩
    rw [Fintype.sum_empty, Pi.single_eq_same] at hα
    exact zero_ne_one hα
  | edge e he _ | apex e he =>
    induction e using Sym2.ind with
    | _ v w => exact he (Subsingleton.elim v w)

/-! ### Non-regularity of `cfiEven k` -/

/-- `cfiEven k` is not `d`-regular for any `d : ℕ`: every apex vertex has degree `2`, whereas
`zeroGadget k` has at least `3` distinct neighbors (`edge s(0, 1) _ 0`, `edge s(0, 2) _ 0`,
`edge s(0, 3) _ 0`). -/
theorem not_isRegularOfDegree_cfiEven (k d : ℕ) : ¬ (cfiEven k).IsRegularOfDegree d := by
  intro hreg
  let u0 : Fin (2 * k + 4) := ⟨0, by omega⟩
  let u1 : Fin (2 * k + 4) := ⟨1, by omega⟩
  let u2 : Fin (2 * k + 4) := ⟨2, by omega⟩
  let u3 : Fin (2 * k + 4) := ⟨3, by omega⟩
  have h10 : u1 ≠ u0 := by simp only [u0, u1, ne_eq, Fin.mk.injEq, one_ne_zero, not_false_eq_true]
  have h20 : u2 ≠ u0 := by simp only [u0, u2, ne_eq, Fin.mk.injEq]; omega
  have h30 : u3 ≠ u0 := by simp only [u0, u3, ne_eq, Fin.mk.injEq]; omega
  have h12 : u1 ≠ u2 := by simp only [u1, u2, ne_eq, Fin.mk.injEq]; omega
  have h13 : u1 ≠ u3 := by simp only [u1, u3, ne_eq, Fin.mk.injEq]; omega
  have h23 : u2 ≠ u3 := by simp only [u2, u3, ne_eq, Fin.mk.injEq]; omega
  have he01 : s(u0, u1) ∈ (⊤ : SimpleGraph (Fin (2 * k + 4))).edgeSet := h10.symm
  have he02 : s(u0, u2) ∈ (⊤ : SimpleGraph (Fin (2 * k + 4))).edgeSet := h20.symm
  have he03 : s(u0, u3) ∈ (⊤ : SimpleGraph (Fin (2 * k + 4))).edgeSet := h30.symm
  let a : CFIVertex (2 * k + 4) 0 := .apex s(u0, u1) he01
  let e₀ : CFIVertex (2 * k + 4) 0 := .edge s(u0, u1) he01 0
  let e₁ : CFIVertex (2 * k + 4) 0 := .edge s(u0, u1) he01 1
  have hapex_sub : (cfiEven k).neighborFinset a ⊆ {e₀, e₁} := by
    intro y hy
    rw [mem_neighborFinset] at hy
    cases y with
    | gadget _ _ _ => exact absurd hy (not_cfiGraphOn_adj_apex_gadget _ _ _ _ _)
    | apex _ _ => exact absurd hy (not_cfiGraphOn_adj_apex_apex _ _ _ _)
    | edge e he b =>
      rw [cfiGraphOn_adj_apex_edge] at hy
      subst hy
      rw [Finset.mem_insert, Finset.mem_singleton]
      fin_cases b
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hapex_le : (cfiEven k).degree a ≤ 2 :=
    (Finset.card_le_card hapex_sub).trans Finset.card_le_two
  let n₁ : CFIVertex (2 * k + 4) 0 := .edge s(u0, u1) he01 0
  let n₂ : CFIVertex (2 * k + 4) 0 := .edge s(u0, u2) he02 0
  let n₃ : CFIVertex (2 * k + 4) 0 := .edge s(u0, u3) he03 0
  have hg_sub : ({n₁, n₂, n₃} : Finset (CFIVertex (2 * k + 4) 0)) ⊆
      (cfiEven k).neighborFinset (zeroGadget k) := by
    intro y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rw [mem_neighborFinset, zeroGadget]
    rcases hy with rfl | rfl | rfl
    · exact (cfiGraphOn_adj_gadget_edge _ _ _ _ _ _).2 ⟨⟨u1, h10.symm⟩, rfl, rfl⟩
    · exact (cfiGraphOn_adj_gadget_edge _ _ _ _ _ _).2 ⟨⟨u2, h20.symm⟩, rfl, rfl⟩
    · exact (cfiGraphOn_adj_gadget_edge _ _ _ _ _ _).2 ⟨⟨u3, h30.symm⟩, rfl, rfl⟩
  have hn12 : n₁ ≠ n₂ := fun h => h12 (Sym2.congr_right.1 (by injection h))
  have hn13 : n₁ ≠ n₃ := fun h => h13 (Sym2.congr_right.1 (by injection h))
  have hn23 : n₂ ≠ n₃ := fun h => h23 (Sym2.congr_right.1 (by injection h))
  have hcard3 : ({n₁, n₂, n₃} : Finset (CFIVertex (2 * k + 4) 0)).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp only [Finset.mem_singleton]
      exact hn23
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hn12, hn13⟩
  have hg_ge : 3 ≤ (cfiEven k).degree (zeroGadget k) := by
    rw [← hcard3]
    exact Finset.card_le_card hg_sub
  have hda : (cfiEven k).degree a = d := hreg a
  have hdg : (cfiEven k).degree (zeroGadget k) = d := hreg (zeroGadget k)
  omega

/-! ### Separations at `k = 0`, `k = 1`, and `k = 2` -/

/-- At `k = 0`, `cfiEven 0` and `cfiOdd 0` are non-isomorphic yet agree on `0`-WL and `C¹`. -/
theorem cfi_zero_separates_zero_wl :
    ¬ Nonempty (cfiEven 0 ≃g cfiOdd 0) ∧
      (∀ n, (cfiEven 0).wlHistogram 0 n = (cfiOdd 0).wlHistogram 0 n) ∧
      ∀ φ : FiniteVariable.CountingFormula Language.graph 1,
        φ.freeVars = ∅ →
          ∀ (a : Fin 1 → CFIVertex 4 0) (b : Fin 1 → CFIVertex 4 (Pi.single 0 1)),
            ((letI := (cfiEven 0).structure; φ.Realize a) ↔
              (letI := (cfiOdd 0).structure; φ.Realize b)) :=
  ⟨not_nonempty_iso_cfiEven_cfiOdd 0, wlHistogram_cfiEven_eq_cfiOdd 0,
    fun _ hφ a b => realize_countingFormula_cfiEven_iff_cfiOdd hφ a b⟩

/-- At `k = 1`, `cfiEven 1` and `cfiOdd 1` are non-isomorphic and non-regular, yet agree on both
`1`-WL (`wlHistogram 1`), vertex color refinement (`colorHistogram`), and `C²`. -/
theorem cfi_one_separates_one_wl_and_colorRefinement :
    ¬ Nonempty (cfiEven 1 ≃g cfiOdd 1) ∧
      (∀ d, ¬ (cfiEven 1).IsRegularOfDegree d) ∧
      (∀ n, (cfiEven 1).wlHistogram 1 n = (cfiOdd 1).wlHistogram 1 n) ∧
      (∀ n, (cfiEven 1).colorHistogram (fun _ => ()) n =
        (cfiOdd 1).colorHistogram (fun _ => ()) n) ∧
      ∀ φ : FiniteVariable.CountingFormula Language.graph 2,
        φ.freeVars = ∅ →
          ∀ (a : Fin 2 → CFIVertex 6 0) (b : Fin 2 → CFIVertex 6 (Pi.single 0 1)),
            ((letI := (cfiEven 1).structure; φ.Realize a) ↔
              (letI := (cfiOdd 1).structure; φ.Realize b)) :=
  ⟨not_nonempty_iso_cfiEven_cfiOdd 1, not_isRegularOfDegree_cfiEven 1,
    wlHistogram_cfiEven_eq_cfiOdd 1, colorHistogram_cfiEven_eq_cfiOdd le_rfl,
    fun _ hφ a b => realize_countingFormula_cfiEven_iff_cfiOdd hφ a b⟩

/-- At `k = 2`, `cfiEven 2` and `cfiOdd 2` are non-isomorphic yet agree on `2`-WL and all `C³`
sentences — and both explicitly satisfy the `3`-variable rank-`3` triangle sentence
`triangle.toCounting` (unlike `C₆` vs `C₃ ⊕ C₃`, which `2`-WL and `triangle.toCounting` separate).
-/
theorem cfi_two_separates_two_wl_and_realizes_triangle :
    let he : s((0 : Fin 8), 1) ∈ (⊤ : SimpleGraph (Fin 8)).edgeSet := Fin.zero_ne_one
    let b₀ : CFIVertex 8 (Pi.single 0 1) := .apex s(0, 1) he
    ¬ Nonempty (cfiEven 2 ≃g cfiOdd 2) ∧
      (∀ n, (cfiEven 2).wlHistogram 2 n = (cfiOdd 2).wlHistogram 2 n) ∧
      (∀ φ : FiniteVariable.CountingFormula Language.graph 3,
        φ.freeVars = ∅ →
          ∀ (a : Fin 3 → CFIVertex 8 0) (b : Fin 3 → CFIVertex 8 (Pi.single 0 1)),
            ((letI := (cfiEven 2).structure; φ.Realize a) ↔
              (letI := (cfiOdd 2).structure; φ.Realize b))) ∧
      triangle.freeVars = ∅ ∧ triangle.quantifierRank = 3 ∧
        (letI := (cfiEven 2).structure;
          triangle.toCounting.Realize fun _ => zeroGadget 2) ∧
        (letI := (cfiOdd 2).structure;
          triangle.toCounting.Realize fun _ => b₀) := by
  intro he b₀
  have htri_even : (letI := (cfiEven 2).structure;
      triangle.toCounting.Realize fun _ => zeroGadget 2) := by
    let := (cfiEven 2).structure
    rw [FiniteVariable.Formula.realize_toCounting, realize_triangle_iff]
    exact ⟨.edge s(0, 1) he 0, .edge s(0, 1) he 1, .apex s(0, 1) he,
      (cfiGraphOn_adj_edge_edge _ _ _ _ _ _).2 ⟨rfl, by decide⟩,
      (cfiGraphOn_adj_edge_apex _ _ _ _ _).2 rfl,
      (cfiGraphOn_adj_edge_apex _ _ _ _ _).2 rfl⟩
  have htri_odd : (letI := (cfiOdd 2).structure;
      triangle.toCounting.Realize fun _ => b₀) :=
    (realize_countingFormula_cfiEven_iff_cfiOdd (k := 2) (φ := triangle.toCounting)
      (by rw [FiniteVariable.Formula.freeVars_toCounting, freeVars_triangle])
      (fun _ => zeroGadget 2) (fun _ => b₀)).1 htri_even
  exact ⟨not_nonempty_iso_cfiEven_cfiOdd 2, wlHistogram_cfiEven_eq_cfiOdd 2,
    fun _ hφ a b => realize_countingFormula_cfiEven_iff_cfiOdd hφ a b,
    freeVars_triangle, quantifierRank_triangle, htri_even, htri_odd⟩

end Cslib.Tests.CFI
end

/-! ## Logics/FirstOrder/FiniteVariable/CFI/LinearWidth.lean -/

section
open FirstOrder Language Structure SimpleGraph Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth

/-! ### Concrete small-`n` torus non-vacuity -/

/-- Explicit non-vacuity of `torusHaven 5`: after removing the four diagonal vertices
`{(0, 0), (1, 1), (2, 2), (3, 3)}`, row `4` and column `4` remain untouched and `(4, 4)` lies in
the haven component. -/
example :
    let S : Finset (ZMod 5 × ZMod 5) := {(0, 0), (1, 1), (2, 2), (3, 3)}
    S.card ≤ 4 ∧ ((4 : ZMod 5), (4 : ZMod 5)) ∈ (torusHaven 5 (by omega)).β S := by
  intro S
  refine ⟨by decide, (mem_torusHaven_β (by omega) S (4, 4)).2
    ⟨(4 : ZMod 5), (4 : ZMod 5), ?_, ?_, Walk.nil, ?_⟩⟩
  · intro c hc
    have : (4 : ZMod 5) = 0 ∨ (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = 2 ∨ (4 : ZMod 5) = 3 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hc
      tauto
    revert this
    decide
  · intro r hr
    have : (4 : ZMod 5) = 0 ∨ (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = 2 ∨ (4 : ZMod 5) = 3 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hr
      tauto
    revert this
    decide
  · intro x hx
    rw [Walk.support_nil, List.mem_singleton] at hx
    subst hx
    decide

/-- Concrete `3 × 3` torus separation (`126` vertices): non-isomorphic yet `0`-WL and
`C¹`-indistinguishable. -/
example :
    ∃ G G' : SimpleGraph (Fin 126),
      IsEmpty (G ≃g G') ∧
        (∀ r, G.wlHistogram 0 r = G'.wlHistogram 0 r) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 1,
          φ.freeVars = ∅ →
            ∀ a b : Fin 1 → Fin 126,
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  obtain ⟨G, G', hnoniso, -, hwl, hC⟩ := exists_nonisomorphic_torus (n := 3) (d := 0) (by omega)
  exact ⟨G, G', hnoniso, hwl, hC⟩

/-- Concrete `5 × 5` torus separation (`350` vertices): non-isomorphic yet `1`-WL and
`C²`-indistinguishable. -/
example :
    ∃ G G' : SimpleGraph (Fin 350),
      IsEmpty (G ≃g G') ∧
        (∀ r, G.wlHistogram 1 r = G'.wlHistogram 1 r) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 2,
          φ.freeVars = ∅ →
            ∀ a b : Fin 2 → Fin 350,
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  obtain ⟨G, G', hnoniso, -, hwl, hC⟩ := exists_nonisomorphic_torus (n := 5) (d := 1) (by omega)
  exact ⟨G, G', hnoniso, hwl, hC⟩

/-- Concrete `7 × 7` torus separation (`686` vertices): non-isomorphic yet `2`-WL and
`C³`-indistinguishable. -/
example :
    ∃ G G' : SimpleGraph (Fin 686),
      IsEmpty (G ≃g G') ∧
        (∀ r, G.wlHistogram 2 r = G'.wlHistogram 2 r) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 3,
          φ.freeVars = ∅ →
            ∀ a b : Fin 3 → Fin 686,
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  obtain ⟨G, G', hnoniso, -, hwl, hC⟩ := exists_nonisomorphic_torus (n := 7) (d := 2) (by omega)
  exact ⟨G, G', hnoniso, hwl, hC⟩

/-- Instantiating the linear-width theorem with universal constants `c > 0`, `C`, `Δ`: for every
`k : ℕ`, there exist `N` with `max 1000 k ≤ N ≤ C * (k + 1)` and `k ≤ ⌊c * N⌋₊`, together with
non-isomorphic `N`-vertex graphs of maximum degree at most `Δ` that are `⌊c * N⌋₊`-WL-equivalent. -/
example :
    ∃ (c : ℝ) (C Δ : ℕ), 0 < c ∧ ∀ k : ℕ, ∃ (N : ℕ) (G H : SimpleGraph (Fin N))
      (_ : DecidableRel G.Adj) (_ : DecidableRel H.Adj),
      max 1000 k ≤ N ∧ N ≤ C * (k + 1) ∧ k ≤ ⌊c * (N : ℝ)⌋₊ ∧
        IsEmpty (G ≃g H) ∧ (∀ v, G.degree v ≤ Δ) ∧ (∀ v, H.degree v ≤ Δ) ∧
        (∀ r, G.wlHistogram ⌊c * (N : ℝ)⌋₊ r = H.wlHistogram ⌊c * (N : ℝ)⌋₊ r) := by
  obtain ⟨c, N₀, Δ, hc, hlin⟩ := exists_nonisomorphic_linear_width
  let C : ℕ := max (max N₀ 1000) (max 1 ⌈(1 : ℝ) / c⌉₊)
  refine ⟨c, C, Δ, hc, fun k => ?_⟩
  let N : ℕ := max (max N₀ (max 1000 k)) ⌈(k : ℝ) / c⌉₊
  obtain ⟨G, H, hdecG, hdecH, hnoniso, hdegG, hdegH, -, hwl, -⟩ :=
    hlin N ((le_max_left _ _).trans (le_max_left _ _))
  have hNmax : max 1000 k ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hceil : ⌈(k : ℝ) / c⌉₊ ≤ N := le_max_right _ _
  have hk : (k : ℝ) ≤ c * (N : ℝ) := by
    have hinv : (k : ℝ) / c ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hceil)
    exact ((div_le_iff₀ hc).mp hinv).trans_eq (mul_comm _ _)
  have hceil_le : ⌈(k : ℝ) / c⌉₊ ≤ ⌈(1 : ℝ) / c⌉₊ * k := by
    refine Nat.ceil_le.2 ?_
    have h1 : (1 : ℝ) / c ≤ (⌈(1 : ℝ) / c⌉₊ : ℝ) := Nat.le_ceil _
    calc (k : ℝ) / c = (k : ℝ) * ((1 : ℝ) / c) := by ring
      _ ≤ (k : ℝ) * (⌈(1 : ℝ) / c⌉₊ : ℝ) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg k)
      _ = ((⌈(1 : ℝ) / c⌉₊ * k : ℕ) : ℝ) := by
        push_cast
        ring
  have hC1 : 1 ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCN₀ : N₀ ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hC1000 : 1000 ≤ C := (le_max_right _ _).trans (le_max_left _ _)
  have hCceil : ⌈(1 : ℝ) / c⌉₊ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hN_le : N ≤ C * (k + 1) := by
    refine max_le (max_le ?_ (max_le ?_ ?_)) (hceil_le.trans ?_)
    · exact hCN₀.trans (Nat.le_mul_of_pos_right C (Nat.succ_pos k))
    · exact hC1000.trans (Nat.le_mul_of_pos_right C (Nat.succ_pos k))
    · exact (Nat.le_mul_of_pos_left k hC1).trans (Nat.mul_le_mul_left C (Nat.le_succ k))
    · exact (Nat.mul_le_mul_right k hCceil).trans (Nat.mul_le_mul_left C (Nat.le_succ k))
  exact ⟨N, G, H, hdecG, hdecH, hNmax, hN_le, Nat.le_floor hk, hnoniso, hdegG, hdegH, hwl⟩

/-- Boundary witness: on `Fin 0` and `Fin 1`, any two simple graphs are isomorphic, so a positive
threshold `N₀ ≥ 2` is necessary in `exists_nonisomorphic_linear_width` (and `n = 0` cannot yield a
non-isomorphic pair). -/
example :
    (¬ ∃ G H : SimpleGraph (Fin 0), IsEmpty (G ≃g H)) ∧
    (¬ ∃ G H : SimpleGraph (Fin 1), IsEmpty (G ≃g H)) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨G, H, h⟩
    exact h.false ⟨Equiv.refl _, fun {a} => Fin.elim0 a⟩
  · rintro ⟨G, H, h⟩
    exact h.false ⟨Equiv.refl _, fun {a b} => by
      obtain rfl : a = b := Subsingleton.elim a b
      exact iff_of_false H.irrefl G.irrefl⟩

/-! ### Concrete `K₄` non-vacuity and `.β` interface of `havenOfMinBalancedCut` -/

private def k4Ends : Fin 6 → Sym2 (Fin 4)
  | 0 => s(0, 1)
  | 1 => s(0, 2)
  | 2 => s(0, 3)
  | 3 => s(1, 2)
  | 4 => s(1, 3)
  | 5 => s(2, 3)

private theorem k4Ends_deg : ∀ v : Fin 4, (Cslib.Multigraph.incidence k4Ends v).card ≤ 3 := by
  decide

private theorem k4Ends_cut :
    ((3 : ℕ) * (1 : ℕ) : ℕ∞) < Cslib.Multigraph.minBalancedCut k4Ends := by
  have h4 : (4 : ℕ∞) ≤ Cslib.Multigraph.minBalancedCut k4Ends := by
    refine (Cslib.Multigraph.le_minBalancedCut_iff k4Ends).2 fun S hSne h1 h2 => ?_
    have hcard : 4 ≤ (Cslib.Multigraph.edgeCut k4Ends S).card := by
      revert S hSne h1 h2
      decide
    exact_mod_cast hcard
  have hlt : ((3 : ℕ) * (1 : ℕ) : ℕ∞) < (4 : ℕ∞) := by
    exact_mod_cast (by decide : 3 * 1 < 4)
  exact lt_of_lt_of_le hlt h4

/-- External-`module` witness for `havenOfMinBalancedCut` on `K₄` (`Δ = 3`, `t = 1`):
`mem_havenOfMinBalancedCut_β` both introduces membership in `.β {0}` and refutes membership in
`.β {0, 1}`, and `two_mul_card_lt_three_mul_ncard_havenOfMinBalancedCut_β` gives
`8 < 3 * |β {0}|`. -/
example :
    let H := havenOfMinBalancedCut (Δ := 3) (t := 1) k4Ends k4Ends_deg k4Ends_cut (by decide)
    (1 : Fin 4) ∈ H.β {0} ∧ (2 : Fin 4) ∉ H.β {0, 1} ∧
      2 * Fintype.card (Fin 4) < 3 * (H.β {0}).ncard := by
  let ht_card : 3 * 1 < Fintype.card (Fin 4) := by decide
  refine ⟨?_, ?_,
    two_mul_card_lt_three_mul_ncard_havenOfMinBalancedCut_β (Δ := 3) (t := 1)
      k4Ends k4Ends_deg k4Ends_cut ht_card (S := {0}) (by decide)⟩
  · refine (mem_havenOfMinBalancedCut_β (Δ := 3) (t := 1)
      k4Ends k4Ends_deg k4Ends_cut ht_card {0} 1).2 ⟨by decide, ?_⟩
    have hsub : (({1, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) ⊆
        {w : Fin 4 | ∃ p : (Cslib.Multigraph.toSimpleGraph k4Ends).Walk 1 w,
          ∀ x ∈ p.support, x ∉ ({0} : Finset (Fin 4))} := by
      intro w hw
      have hw' : w = 1 ∨ w = 2 ∨ w = 3 := by simpa using hw
      rcases hw' with rfl | rfl | rfl
      · exact ⟨Walk.nil, fun x hx => by
          rw [Walk.support_nil, List.mem_singleton] at hx
          subst hx
          decide⟩
      · exact ⟨Walk.cons (Cslib.Multigraph.toSimpleGraph_adj.2 ⟨by decide, 3, rfl⟩) Walk.nil,
          fun x hx => by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            rcases hx with rfl | rfl <;> decide⟩
      · exact ⟨Walk.cons (Cslib.Multigraph.toSimpleGraph_adj.2 ⟨by decide, 4, rfl⟩) Walk.nil,
          fun x hx => by
            simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            rcases hx with rfl | rfl <;> decide⟩
    have hle : 3 ≤ {w : Fin 4 | ∃ p : (Cslib.Multigraph.toSimpleGraph k4Ends).Walk 1 w,
        ∀ x ∈ p.support, x ∉ ({0} : Finset (Fin 4))}.ncard := by
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hcard
      exact le_trans (by decide) hcard
    have hV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega
  · intro hmem
    have hgt := ((mem_havenOfMinBalancedCut_β (Δ := 3) (t := 1)
      k4Ends k4Ends_deg k4Ends_cut ht_card {0, 1} 2).1 hmem).2
    have hsub : {w : Fin 4 | ∃ p : (Cslib.Multigraph.toSimpleGraph k4Ends).Walk 2 w,
        ∀ x ∈ p.support, x ∉ ({0, 1} : Finset (Fin 4))} ⊆
        (({2, 3} : Finset (Fin 4)) : Set (Fin 4)) := by
      rintro w ⟨p, hp⟩
      have hw : w ∉ ({0, 1} : Finset (Fin 4)) := hp w p.end_mem_support
      fin_cases w <;> simp_all
    have hle : {w : Fin 4 | ∃ p : (Cslib.Multigraph.toSimpleGraph k4Ends).Walk 2 w,
        ∀ x ∈ p.support, x ∉ ({0, 1} : Finset (Fin 4))}.ncard ≤ 2 := by
      have hcard := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset] at hcard
      exact hcard.trans (by decide)
    have hV : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    omega

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.LinearWidth
end

/-! ## Logics/FirstOrder/FiniteVariable/CFI/Separator.lean -/

section
open FirstOrder Language Structure SimpleGraph Cslib.Logic.FO

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.Separator

/-- A coloring mismatch immediately blocks `PartialIsoOn` in `coloredGraphLanguage`. -/
example :
    letI := coloredGraphStructure (⊤ : SimpleGraph (Fin 2)) id
    ¬ @PartialIsoOn (coloredGraphLanguage (Fin 2)) (Fin 2) (Fin 2) _ _ 1 {0}
        (fun _ => 0) (fun _ => 1) := by
  let := coloredGraphStructure (⊤ : SimpleGraph (Fin 2)) id
  rw [partialIsoOn_coloredGraph_iff]
  rintro ⟨hcol, -⟩
  have h := hcol 0 rfl
  simp at h

/-- On `K₅`, the order-`4` haven forces `1`-WL and `C²` indistinguishability alongside
non-isomorphism between `0` and `Pi.single 0 1` twists. -/
example :
    let B : SimpleGraph (Fin 5) := ⊤
    IsEmpty (cfiGraphOn B 0 ≃g cfiGraphOn B (Pi.single 0 1)) ∧
      (∀ n, (cfiGraphOn B 0).wlHistogram 1 n = (cfiGraphOn B (Pi.single 0 1)).wlHistogram 1 n) ∧
      ∀ φ : FiniteVariable.CountingFormula Language.graph 2,
        φ.freeVars = ∅ →
          ∀ (a : Fin 2 → CFIVertexOn B 0) (b : Fin 2 → CFIVertexOn B (Pi.single 0 1)),
            ((letI := (cfiGraphOn B 0).structure; φ.Realize a) ↔
              (letI := (cfiGraphOn B (Pi.single 0 1)).structure; φ.Realize b)) := by
  intro B
  have hconn : B.Connected := SimpleGraph.connected_top
  have H : B.Haven 4 := Haven.top 4 (by simp)
  refine ⟨?_, wlHistogram_cfiGraphOn_eq hconn H le_rfl 0 (Pi.single 0 1), ?_⟩
  · refine isEmpty_iso_cfiGraphOn_of_sum_ne hconn ?_
    simp only [Pi.zero_apply, Finset.sum_const_zero, Fintype.sum_pi_single']
    decide
  · intro φ hφ a b
    exact realize_countingFormula_cfiGraphOn_iff hconn H le_rfl hφ a b

/-- On `K₃`, the order-`2` haven produces non-isomorphic graphs indistinguishable by `0`-WL,
`1`-pebble bijective games, and `C¹`. -/
example :
    let B : SimpleGraph (Fin 3) := ⊤
    ∃ G G' : SimpleGraph (Fin (Fintype.card (CFIVertexOn B 0))),
      IsEmpty (G ≃g G') ∧
        (∀ n, G.wlHistogram 0 n = G'.wlHistogram 0 n) ∧
        ∀ φ : FiniteVariable.CountingFormula Language.graph 1,
          φ.freeVars = ∅ →
            ∀ a b : Fin 1 → Fin (Fintype.card (CFIVertexOn B 0)),
              ((letI := G.structure; φ.Realize a) ↔ (letI := G'.structure; φ.Realize b)) := by
  intro B
  obtain ⟨G, G', hne, -, hwl, hC⟩ :=
    exists_nonisomorphic_cfiGraphOn_of_haven (d := 0) SimpleGraph.connected_top
      (Haven.top (V := Fin 3) 2 (by simp)) le_rfl
  exact ⟨G, G', hne, hwl, hC⟩

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CFI.Separator
end

/-! ## Logics/FirstOrder/FiniteVariable/CliqueThreshold.lean -/

section
open FirstOrder Language Structure Finset Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CliqueThreshold

/-! ### 1. Concrete `ℤ_q`-CFI vertices, adjacency, and exact clique counts -/

/-- All-zero vertex over base coordinate `u` in `ZqCfiVert k q 0`. -/
def zeroVert (k q : ℕ) (u : Fin k) : ZqCfiVert k q 0 :=
  ⟨u, ⟨0, by simp only [Pi.zero_apply, Finset.sum_const_zero]⟩⟩

/-- Concrete vertex over base coordinate `0` in `ZqCfiVert 3 3 (Pi.single 0 1)`. -/
def singleVert3 : ZqCfiVert 3 3 (Pi.single 0 1) :=
  ⟨0, ⟨Pi.single ⟨1, by decide⟩ 1, by
    rw [Fintype.sum_eq_single (⟨1, by decide⟩ : {w : Fin 3 // w ≠ 0})
      (fun x hx => by simp only [Pi.single_eq_of_ne hx]),
      Pi.single_eq_same, Pi.single_eq_same]⟩⟩

/-- In `zqCfiGraph 3 3 0`, `zeroVert 3 3 0` and `zeroVert 3 3 1` are adjacent, while
`zeroVert 3 3 0` is not adjacent to itself. -/
theorem zqCfiGraph_adj_witness :
    (zqCfiGraph 3 3 0).Adj (zeroVert 3 3 0) (zeroVert 3 3 1) ∧
      ¬ (zqCfiGraph 3 3 0).Adj (zeroVert 3 3 0) (zeroVert 3 3 0) :=
  ⟨⟨by decide, by simp only [Pi.zero_apply, add_zero]⟩, (zqCfiGraph 3 3 0).loopless.irrefl _⟩

open Classical in
/-- Exact `2`-clique count at `k = 2, q = 2`: `2 ^ 0 = 1` vs `0`, and `3`-clique counts at
`(k, q) = (3, 3)` (`3` vs `0`) and `(3, 2)` (`2` vs `0`). -/
theorem zqCfiGraph_clique_counts :
    #((zqCfiGraph 2 2 0).cliqueFinset 2) = 1 ∧
      #((zqCfiGraph 2 2 (Pi.single 0 1)).cliqueFinset 2) = 0 ∧
      #((zqCfiGraph 3 3 0).cliqueFinset 3) = 3 ∧
      #((zqCfiGraph 3 3 (Pi.single 0 1)).cliqueFinset 3) = 0 ∧
      #((zqCfiGraph 3 2 0).cliqueFinset 3) = 2 ∧
      #((zqCfiGraph 3 2 (Pi.single 0 1)).cliqueFinset 3) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [card_cliqueFinset_zqCfiGraph_zero (k := 2) (q := 2) le_rfl]
    decide
  · exact card_cliqueFinset_zqCfiGraph_eq_zero (k := 2) (q := 2) (by decide)
  · simpa only [Nat.reduceSub, Nat.choose_self, pow_one] using
      card_cliqueFinset_zqCfiGraph_zero (k := 3) (q := 3) (by omega)
  · exact card_cliqueFinset_zqCfiGraph_eq_zero (k := 3) (q := 3) (by decide)
  · simpa only [Nat.reduceSub, Nat.choose_self, pow_one] using
      card_cliqueFinset_zqCfiGraph_zero (k := 3) (q := 2) (by omega)
  · exact card_cliqueFinset_zqCfiGraph_eq_zero (k := 3) (q := 2) (by decide)

/-! ### 2. Pebble game and `C^{k-1}_{∞ω}` sentence transfer -/

/-- Concrete `2`-pebble bijective equivalence at `(k, q) = (3, 3)` and boundary `1`-pebble
equivalence at `(k, q) = (2, 1)` without a `2 ≤ q` premise. -/
theorem zqCfiGraph_pebble_witnesses :
    @BijPebbleWinsForever Language.graph _ _
      (zqCfiGraph 3 3 0).structure (zqCfiGraph 3 3 (Pi.single 0 1)).structure 2 ∅
      (fun _ => zeroVert 3 3 0) (fun _ => singleVert3) ∧
    @BijPebbleWinsForever Language.graph _ _
      (zqCfiGraph 2 1 0).structure (zqCfiGraph 2 1 (Pi.single 0 1)).structure 1 ∅
      (fun _ => zeroVert 2 1 0)
      (fun _ => ⟨0, ⟨0, Subsingleton.elim _ _⟩⟩) :=
  ⟨bijPebbleWinsForever_zqCfiGraph (k := 3) (q := 3) (by omega) 0 _ _,
   bijPebbleWinsForever_zqCfiGraph (k := 2) (q := 1) le_rfl 0 _ _⟩

/-- Closed `C^2_{∞ω}` sentence asserting that the graph has at least one edge:
`∃^{≥ 1} x₀ ∃^{≥ 1} x₁ E(x₀, x₁)`. -/
def hasEdgeInfinitary : InfinitaryCountingFormula.{0, 0, 0} Language.graph 2 :=
  InfinitaryCountingFormula.atLeast 1 0
    (InfinitaryCountingFormula.atLeast 1 1 (.rel adj ![0, 1]))

/-- `hasEdgeInfinitary` is a closed sentence (`freeVars = ∅`). -/
theorem freeVars_hasEdgeInfinitary : hasEdgeInfinitary.freeVars = ∅ := by
  ext i
  simp only [hasEdgeInfinitary, InfinitaryCountingFormula.freeVars_atLeast,
    InfinitaryGenFormula.freeVars_rel, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_range,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨⟨t, rfl⟩, h1⟩, h0⟩
  fin_cases t
  · exact h0 rfl
  · exact h1 rfl

open Classical in
/-- Concrete `C^2_{∞ω}` witness at `k = 3, m = 3` (`#K₃ = 4 ≡ 1 (mod 3)` vs `0`) transferring
`hasEdgeInfinitary`, and `C^1_{∞ω}` witness at `k = 2, m = 2` (`#K₂ = 1` vs `0`) transferring
`evenCardInfinitary`. -/
theorem infinitaryCounting_sentence_transfer :
    (∃ (n : ℕ) (hn : 0 < n) (G₀ G₁ : SimpleGraph (Fin n)),
      #(G₀.cliqueFinset 3) = 4 ∧
      #(G₀.cliqueFinset 3) % 3 = 1 ∧
      #(G₁.cliqueFinset 3) = 0 ∧
      ((letI := G₀.structure; hasEdgeInfinitary.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := G₁.structure; hasEdgeInfinitary.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) ∧
    (∃ (n : ℕ) (hn : 0 < n) (G₀ G₁ : SimpleGraph (Fin n)),
      #(G₀.cliqueFinset 2) = 1 ∧
      #(G₀.cliqueFinset 2) % 2 = 1 ∧
      #(G₁.cliqueFinset 2) = 0 ∧
      ((letI := G₀.structure;
          (evenCardInfinitary Language.graph : InfinitaryCountingFormula.{0, 0, 0} Language.graph 1)
            |>.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := G₁.structure;
          (evenCardInfinitary Language.graph : InfinitaryCountingFormula.{0, 0, 0} Language.graph 1)
            |>.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) := by
  constructor
  · obtain ⟨n, hn, G₀, G₁, h0, hmod, h1, _, hsent⟩ :=
      exists_infinitaryCounting_equiv_cliqueCount_mod.{0} (k := 3) (m := 3) (by omega) (by omega)
    exact ⟨n, hn, G₀, G₁, h0, hmod, h1, hsent hasEdgeInfinitary freeVars_hasEdgeInfinitary⟩
  · obtain ⟨n, hn, G₀, G₁, h0, hmod, h1, _, hsent⟩ :=
      exists_infinitaryCounting_equiv_cliqueCount_mod.{0} (k := 2) (m := 2) le_rfl le_rfl
    exact ⟨n, hn, G₀, G₁, h0, hmod, h1,
      hsent (evenCardInfinitary Language.graph) (freeVars_evenCardInfinitary Language.graph)⟩

/-! ### 3. Unordered `FO + MOD_2` sentence and `k`-clique count parity undefinability tests -/

/-- Closed `FO + MOD_2` sentence asserting that an odd number of vertices have at least one
neighbor: `Q_{MOD_2} x₀ (∃ x₁ E(x₀, x₁))`. -/
def oddNonIsolatedSentence : GenFormula ModTwoQuant Language.graph 2 :=
  .quant .modTwo 0 (.ex 1 (.rel adj ![0, 1]))

/-- `oddNonIsolatedSentence` is a closed sentence (`freeVars = ∅`). -/
theorem freeVars_oddNonIsolatedSentence : oddNonIsolatedSentence.freeVars = ∅ := by
  ext i
  simp only [oddNonIsolatedSentence, GenFormula.freeVars_quant, GenFormula.freeVars_ex,
    GenFormula.freeVars_rel, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false, not_and]
  intro h0 h1 ⟨t, ht⟩
  fin_cases t
  · exact h0 ht.symm
  · exact h1 ht.symm

private theorem realize_oddNonIsolatedSentence_top {n : ℕ} (hn : 2 ≤ n) :
    (letI := (⊤ : SimpleGraph (Fin n)).structure;
      oddNonIsolatedSentence.Realize (fun _ => (⟨0, by omega⟩ : Fin n))) ↔ Odd n := by
  let _ := (⊤ : SimpleGraph (Fin n)).structure
  simp only [oddNonIsolatedSentence, GenFormula.realize_quant, GenFormula.realize_ex,
    GenFormula.realize_rel]
  change Odd (Nat.card {c : Fin n // ∃ d : Fin n, (⊤ : SimpleGraph (Fin n)).Adj c d}) ↔ Odd n
  have hcard : Nat.card {c : Fin n // ∃ d : Fin n, (⊤ : SimpleGraph (Fin n)).Adj c d} = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hall : ∀ c : Fin n, ∃ d : Fin n, (⊤ : SimpleGraph (Fin n)).Adj c d := fun c => by
      by_cases hc : c.val = 0
      · refine ⟨⟨1, by omega⟩, ?_⟩
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
      · refine ⟨⟨0, by omega⟩, ?_⟩
        intro h
        have hv := congrArg Fin.val h
        dsimp only at hv
        omega
    simp only [Finset.filter_true_of_mem (fun c _ => hall c), Finset.card_univ, Fintype.card_fin]
  rw [hcard]

/-- `oddNonIsolatedSentence` holds on `K₃` and fails on `K₂`. -/
theorem oddNonIsolatedSentence_top_witness :
    (letI := (⊤ : SimpleGraph (Fin 3)).structure;
      oddNonIsolatedSentence.Realize (fun _ => (0 : Fin 3))) ∧
    ¬ (letI := (⊤ : SimpleGraph (Fin 2)).structure;
      oddNonIsolatedSentence.Realize (fun _ => (0 : Fin 2))) :=
  ⟨(realize_oddNonIsolatedSentence_top (n := 3) (by omega)).2 ⟨1, rfl⟩,
    fun h => by
      have hodd := (realize_oddNonIsolatedSentence_top (n := 2) le_rfl).1 h
      exact (by decide : ¬ Odd 2) hodd⟩

open Classical in
/-- Concrete unordered `FO + MOD_2` `k`-clique count parity (`#K_k mod 2`) undefinability
instantiations at `k = 2` and `k = 3` on `oddNonIsolatedSentence`. -/
theorem foModTwo_clique_parity_witnesses :
    (∃ (n : ℕ) (hn : 0 < n) (G H : SimpleGraph (Fin n)),
      Odd #(G.cliqueFinset 2) ∧ Even #(H.cliqueFinset 2) ∧
      ((letI := G.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := H.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) ∧
    (∃ (n : ℕ) (hn : 0 < n) (G H : SimpleGraph (Fin n)),
      Odd #(G.cliqueFinset 3) ∧ Even #(H.cliqueFinset 3) ∧
      ((letI := G.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))) ↔
       (letI := H.structure; oddNonIsolatedSentence.Realize (fun _ => (⟨0, hn⟩ : Fin n))))) :=
  ⟨exists_foModTwo_equiv_odd_even_cliqueCount (k := 2) le_rfl oddNonIsolatedSentence,
   exists_foModTwo_equiv_odd_even_cliqueCount (k := 3) (by omega) oddNonIsolatedSentence⟩

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.CliqueThreshold
end

/-! ## Logics/FirstOrder/FiniteVariable/GenPebbleGame.lean -/

section
open FirstOrder Language Structure Cslib.Logic.FO Cslib.Logic.FO.FiniteVariable
open Cslib.Tests.CountingPebbleGames

namespace CslibFrontierTests.Logics.FirstOrder.FiniteVariable.GenPebbleGame

/-! ### 1. Bounded-threshold counting quantifier `ThresholdQuant t` -/

/-- Bounded-threshold counting quantifier tags `∃^{≥ m}` for `m ≤ t`. -/
structure ThresholdQuant (t : ℕ) : Type where
  /-- Threshold bound `m ≤ t`. -/
  bound : Fin (t + 1)

instance (t : ℕ) {M : Type*} : Quantifier (ThresholdQuant t) M where
  eval q p := (q.bound.val : ℕ∞) ≤ {c | p c}.encard
  eval_congr _ {_ _} h := by rw [Set.ext h]

@[simp] theorem ThresholdQuant.eval_mk {t : ℕ} {M : Type*} (m : Fin (t + 1)) (p : M → Prop) :
    Quantifier.eval (ThresholdQuant.mk m) p ↔ (m.val : ℕ∞) ≤ {c | p c}.encard :=
  Iff.rfl

/-- Hella's monotone subset-matching step for `ThresholdQuant t`: every subset of size at least
`m ≤ t` on either side can be matched by a subset of size at least `m` on the other side whose
elements are all `R`-related to elements of the chosen subset. -/
instance (t : ℕ) {M N : Type*} : QuantGameStep (ThresholdQuant t) M N where
  Step R := ∀ m : Fin (t + 1),
    (∀ A : Set M, (m.val : ℕ∞) ≤ A.encard →
      ∃ B : Set N, (m.val : ℕ∞) ≤ B.encard ∧ ∀ d ∈ B, ∃ c ∈ A, R c d) ∧
    (∀ B : Set N, (m.val : ℕ∞) ≤ B.encard →
      ∃ A : Set M, (m.val : ℕ∞) ≤ A.encard ∧ ∀ c ∈ A, ∃ d ∈ B, R c d)
  step_mono hR h m :=
    ⟨fun A hA => let ⟨B, hB, hAB⟩ := (h m).1 A hA
      ⟨B, hB, fun d hd => let ⟨c, hc, hcd⟩ := hAB d hd; ⟨c, hc, hR c d hcd⟩⟩,
     fun B hB => let ⟨A, hA, hBA⟩ := (h m).2 B hB
      ⟨A, hA, fun c hc => let ⟨d, hd, hcd⟩ := hBA c hc; ⟨d, hd, hR c d hcd⟩⟩⟩
  step_of_equiv f h m :=
    ⟨fun A hA => ⟨f '' A, by rwa [f.injective.encard_image],
        fun _ ⟨c, hc, hd⟩ => ⟨c, hc, hd ▸ h c⟩⟩,
     fun B hB => ⟨f ⁻¹' B, by rwa [Set.encard_preimage_of_bijective f.bijective],
        fun c hc => ⟨f c, hc, h c⟩⟩⟩
  eval_iff_of_step q hstep ih := by
    rcases q with ⟨m⟩
    simp only [ThresholdQuant.eval_mk]
    constructor
    · intro hM
      obtain ⟨B, hB, hAB⟩ := (hstep m).1 _ hM
      refine hB.trans (Set.encard_le_encard fun d hd => ?_)
      obtain ⟨c, hc, hcd⟩ := hAB d hd
      exact (ih hcd).1 hc
    · intro hN
      obtain ⟨A, hA, hBA⟩ := (hstep m).2 _ hN
      refine hA.trans (Set.encard_le_encard fun c hc => ?_)
      obtain ⟨d, hd, hcd⟩ := hBA c hc
      exact (ih hcd).2 hd

/-- Every bijective step implies a `ThresholdQuant t` step (via `QuantGameStep.step_of_equiv`). -/
theorem step_threshold_of_counting (t : ℕ) {M N : Type*} {R : M → N → Prop}
    (h : QuantGameStep.Step (Q := CountingQuant) R) :
    QuantGameStep.Step (Q := ThresholdQuant t) R :=
  let ⟨f, hf⟩ := h
  QuantGameStep.step_of_equiv f hf

/-- Every `ThresholdQuant (t + 1)` step implies an existential step
(testing `m = 1` on singletons). -/
theorem step_existential_of_threshold (t : ℕ) {M N : Type*} {R : M → N → Prop}
    (h : QuantGameStep.Step (Q := ThresholdQuant (t + 1)) R) :
    QuantGameStep.Step (Q := ExistentialQuant) R := by
  have h1 := h ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ t)⟩
  refine ⟨fun c => ?_, fun d => ?_⟩
  · obtain ⟨B, hB, hAB⟩ := h1.1 {c} (by simp only [Set.encard_singleton, Nat.cast_one, le_rfl])
    obtain ⟨d, hd⟩ := Set.one_le_encard_iff_nonempty.1 (by simpa only [Nat.cast_one] using hB)
    obtain ⟨c', hc', hcd⟩ := hAB d hd
    exact ⟨d, (Set.mem_singleton_iff.1 hc') ▸ hcd⟩
  · obtain ⟨A, hA, hBA⟩ := h1.2 {d} (by simp only [Set.encard_singleton, Nat.cast_one, le_rfl])
    obtain ⟨c, hc⟩ := Set.one_le_encard_iff_nonempty.1 (by simpa only [Nat.cast_one] using hA)
    obtain ⟨d', hd', hcd⟩ := hBA c hc
    exact ⟨c, (Set.mem_singleton_iff.1 hd') ▸ hcd⟩

/-- Monotonicity chain for infinite games: `BijPebbleWinsForever` → `ThresholdQuant (t + 1)` →
`PebbleWinsForever`, exercising `GenPebbleWinsForever.of_step_imp`. -/
theorem bijPebbleWinsForever_to_threshold_to_pebble {L : Language} {M N : Type*}
    [L.Structure M] [L.Structure N] {k t : ℕ} {S : Set (Fin k)} {a : Fin k → M} {b : Fin k → N}
    (h : BijPebbleWinsForever L S a b) :
    GenPebbleWinsForever (ThresholdQuant (t + 1)) L S a b ∧ PebbleWinsForever L S a b :=
  let ht := GenPebbleWinsForever.of_step_imp h (step_threshold_of_counting (t + 1))
  ⟨ht, GenPebbleWinsForever.of_step_imp ht (step_existential_of_threshold t)⟩

/-! ### 2. Strict hierarchy `FO^1 ⊊ C^1_2 ⊊ C^1` on `Fin 1`, `Fin 2`, `Fin 3` -/

/-- Helper: on finite sets of size at least `2`, the all-true relation satisfies the
`ThresholdQuant 2` step. -/
private theorem thresholdTwo_step_true {M N : Type*} (hM : 2 ≤ (Set.univ : Set M).encard)
    (hN : 2 ≤ (Set.univ : Set N).encard) :
    QuantGameStep.Step (Q := ThresholdQuant 2) (fun (_ : M) (_ : N) => True) := by
  intro m
  have hm : (m.val : ℕ∞) ≤ 2 := by
    have := m.isLt
    exact_mod_cast (show m.val ≤ 2 by omega)
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · rcases eq_or_ne m.val 0 with hm0 | hm0
    · exact ⟨∅, by simp [hm0], fun _ hd => False.elim hd⟩
    · obtain ⟨c, hc⟩ := Set.one_le_encard_iff_nonempty.1
        (le_trans (by exact_mod_cast (show 1 ≤ m.val by omega)) hA)
      exact ⟨Set.univ, hm.trans hN, fun _ _ => ⟨c, hc, trivial⟩⟩
  · rcases eq_or_ne m.val 0 with hm0 | hm0
    · exact ⟨∅, by simp [hm0], fun _ hc => False.elim hc⟩
    · obtain ⟨d, hd⟩ := Set.one_le_encard_iff_nonempty.1
        (le_trans (by exact_mod_cast (show 1 ≤ m.val by omega)) hB)
      exact ⟨Set.univ, hm.trans hM, fun _ _ => ⟨d, hd, trivial⟩⟩

/-- **Level 1 vs Level 2:** On `Fin 1` vs `Fin 2` (empty language, `1` pebble), Duplicator wins
`PebbleWinsForever`, yet Spoiler wins the `1`-round `ThresholdQuant 2` game (via `∃^{≥ 2} x₀ ⊤`). -/
theorem fo1_holds_threshold2_fails_fin_one_two (a : Fin 1 → Fin 1) (b : Fin 1 → Fin 2) :
    PebbleWinsForever Language.empty ∅ a b ∧
      ¬GenPebbleWins (ThresholdQuant 2) Language.empty 1 ∅ a b := by
  refine ⟨(show IsPebbleBackAndForth Language.empty (fun _ _ _ => True) from
      ⟨fun {S x y} _ => partialIsoOn_empty_one S x y,
        fun _ _ => ⟨fun _ => ⟨0, trivial⟩, fun _ => ⟨0, trivial⟩⟩⟩).genPebbleWinsForever trivial,
    fun h => ?_⟩
  let φ : GenFormula (ThresholdQuant 2) Language.empty 1 := .quant ⟨⟨2, by decide⟩⟩ 0 ⊤
  have hiff := h.realize_iff (φ := φ) (by simp [φ]) (by simp [φ])
  have hfalse : ¬φ.Realize a := by
    simp only [φ, GenFormula.realize_quant, ThresholdQuant.eval_mk, GenFormula.realize_top,
      Set.ofPred_true, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  have htrue : φ.Realize b := by
    simp only [φ, GenFormula.realize_quant, ThresholdQuant.eval_mk, GenFormula.realize_top,
      Set.ofPred_true, Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  exact hfalse (hiff.2 htrue)

/-- **Level 2 vs Level 3:** On `Fin 2` vs `Fin 3` (empty language, `1` pebble), Duplicator wins
`GenPebbleWinsForever (ThresholdQuant 2)`, yet Spoiler wins the `1`-round bijective game. -/
theorem threshold2_holds_bij_fails_fin_two_three (a : Fin 1 → Fin 2) (b : Fin 1 → Fin 3) :
    GenPebbleWinsForever (ThresholdQuant 2) Language.empty ∅ a b ∧
      ¬BijPebbleWins Language.empty 1 ∅ a b := by
  have h2 : (2 : ℕ∞) ≤ (Set.univ : Set (Fin 2)).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  have h3 : (2 : ℕ∞) ≤ (Set.univ : Set (Fin 3)).encard := by
    rw [Set.encard_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
    decide
  refine ⟨(show IsGenPebbleBackAndForth (ThresholdQuant 2) Language.empty (fun _ _ _ => True) from
      ⟨fun {S x y} _ => partialIsoOn_empty_one S x y,
        fun _ _ => thresholdTwo_step_true h2 h3⟩).genPebbleWinsForever trivial,
    fun h => ?_⟩
  have hcard := card_eq_of_bijPebbleWins h 0
  simp only [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
  omega

end CslibFrontierTests.Logics.FirstOrder.FiniteVariable.GenPebbleGame
end
