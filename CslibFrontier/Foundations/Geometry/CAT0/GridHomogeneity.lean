/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Multicolor
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith

/-!
# Selecting coordinates with nearly constant profiles and cross terms

Suppose the coordinates of a grid have finite labels and uniformly bounded real profiles.
Each increasing pair also carries a bounded table of cross terms. For a large enough
coordinate set, a subgrid has the same label at every coordinate and each of the two
families of tables varies by less than a prescribed tolerance.

## Main results

* `exists_homogeneous_coordinates` selects the ordered indices. The threshold is uniform
  over the coordinate set and the tables. The conclusion compares actual values, so the
  selected representatives retain any extra conditions on the original profiles.

## References

* [OpenAI2026HamiltonianPermanent], coordinate selection in the proof of Lemma 6.2.
-/

public section

open Finset
open Cslib.ForMathlib.SimpleGraph (multicolorRamsey exists_monochromatic_ordered_pairs)

namespace Cslib.CAT0.GridExtract

/-- The cell of mesh `h` of a real number, clipped to `[-N, N]`. -/
private noncomputable def cell (h : ℝ) (N : ℕ) (v : ℝ) : Finset.Icc (-(N : ℤ)) N :=
  ⟨max (min ⌊v / h⌋ N) (-N), Finset.mem_Icc.2 ⟨le_max_right _ _,
    max_le (min_le_right _ _) (by omega)⟩⟩

/-- Two numbers of absolute value at most `N h` in the same cell of mesh `h` are less than `h`
apart. -/
private theorem abs_sub_lt_of_cell_eq {h : ℝ} (hh : 0 < h) {N : ℕ} {v v' : ℝ} (hv : |v| ≤ N * h)
    (hv' : |v'| ≤ N * h) (hc : cell h N v = cell h N v') : |v - v'| < h := by
  have hclip : ∀ w : ℝ, |w| ≤ N * h → max (min ⌊w / h⌋ (N : ℤ)) (-N) = ⌊w / h⌋ := by
    intro w hw
    have h1 : w / h ≤ N := by rw [div_le_iff₀ hh]; linarith [le_abs_self w]
    have h2 : -(N : ℝ) ≤ w / h := by
      rw [le_div_iff₀ hh]; linarith [neg_abs_le w]
    have h3 : ⌊w / h⌋ ≤ N := Int.floor_le_iff.2 (by push_cast; linarith)
    have h4 : -(N : ℤ) ≤ ⌊w / h⌋ := Int.le_floor.2 (by push_cast; linarith)
    rw [min_eq_left h3, max_eq_left h4]
  have hc' := congrArg Subtype.val hc
  simp only [cell] at hc'
  rw [hclip v hv, hclip v' hv'] at hc'
  have := Int.abs_sub_lt_one_of_floor_eq_floor hc'
  rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at this
  exact this

private noncomputable abbrev Cells (R h : ℝ) := Finset.Icc (-(⌈R / h⌉₊ : ℤ)) ⌈R / h⌉₊

private theorem abs_sub_lt_of_bound {R h x y : ℝ} (hh : 0 < h) (hx : |x| ≤ R) (hy : |y| ≤ R)
    (he : cell h ⌈R / h⌉₊ x = cell h ⌈R / h⌉₊ y) : |x - y| < h := by
  have hr := (div_le_iff₀ hh).mp (Nat.le_ceil (R / h))
  exact abs_sub_lt_of_cell_eq hh (hx.trans hr) (hy.trans hr) he

/-- With enough coordinates, select `n` in increasing order with constant labels, profiles
within `h` of each other and cross terms within `h` on all increasing pairs. -/
theorem exists_homogeneous_coordinates (A B C : Type*) [Finite A] [Finite B] [Finite C]
    (R T : ℝ) {h : ℝ} (hh : 0 < h) (n : ℕ) :
    ∃ N : ℕ, ∀ {ι : Type*} [Fintype ι] [LinearOrder ι], N ≤ Fintype.card ι →
      ∀ (o : ι → A) (p : ι → B → ℝ) (q : ι → ι → C → ℝ),
        (∀ i b, |p i b| ≤ R) → (∀ i j, i < j → ∀ c, |q i j c| ≤ T) →
        ∃ e : Fin n ↪o ι, (∀ i j, o (e i) = o (e j)) ∧
          (∀ i j b, |p (e i) b - p (e j) b| < h) ∧
          ∀ i j k l, i < j → k < l → ∀ c, |q (e i) (e j) c - q (e k) (e l) c| < h := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  let := Fintype.ofFinite C
  let Color := A × (B → ↥(Cells R h)) × (C → ↥(Cells T h))
  refine ⟨multicolorRamsey (Fintype.card Color) (n + 1), ?_⟩
  intro ι _ _ hι o p q hp hq
  let χ (i j : ι) : Color :=
    (o i, fun b => cell h ⌈R / h⌉₊ (p i b), fun c => cell h ⌈T / h⌉₊ (q i j c))
  obtain ⟨color, S, hS, hmono⟩ := exists_monochromatic_ordered_pairs hι χ
  -- The last coordinate supplies a later endpoint for every selected coordinate.
  let f := S.orderEmbOfFin hS
  let e : Fin n ↪o ι := Fin.castSuccOrderEmb.trans f
  have pair (i j : Fin (n + 1)) (hij : i < j) : χ (f i) (f j) = color :=
    hmono _ (S.orderEmbOfFin_mem hS i) _ (S.orderEmbOfFin_mem hS j) (f.strictMono hij)
  have vertex (i : Fin n) : χ (e i) (f (Fin.last n)) = color :=
    pair _ _ i.castSucc_lt_last
  refine ⟨e, ?_, ?_, ?_⟩
  · exact fun i j => congrArg Prod.fst ((vertex i).trans (vertex j).symm)
  · intro i j b
    exact abs_sub_lt_of_bound hh (hp _ _) (hp _ _)
      (congrArg (fun v => v.2.1 b) ((vertex i).trans (vertex j).symm))
  · intro i j k l hij hkl c
    refine abs_sub_lt_of_bound hh (hq _ _ (e.strictMono hij) c) (hq _ _ (e.strictMono hkl) c) ?_
    have same (a b : Fin n) (hab : a < b) : χ (e a) (e b) = color :=
      pair _ _ (Fin.castSucc_lt_castSucc_iff.mpr hab)
    exact congrArg (fun v => v.2.2 c) ((same i j hij).trans (same k l hkl).symm)

end Cslib.CAT0.GridExtract
