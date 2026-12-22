/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticMoments.Eighth.Weighted
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The sharp gap in the eighth moment for unit weights

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment_sub_eight_one` counts failed flats.
* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment_sub_eight_lt_iff` tests membership.
* `Cslib.BooleanAnalysis.DicksonBent.le_quadraticMoment_sub_eight` gives a uniform lower bound.
* `Cslib.BooleanAnalysis.DicksonBent.quadraticMoment_sub_eight_cubic` attains the bound.

## References

These are consequences of the weighted identity in `QuadraticMoments.Eighth.Weighted`
and the positive-weight equality criterion `quadraticMoment_eq_iff`.
-/

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

variable {n : ℕ}

/-- With unit weights the deficit is a nonnegative integral multiple of `80640`.
Its multiplier counts point sets, with no multiplicity from choices of coordinates. -/
public theorem quadraticMoment_sub_eight_one (f : (Fin n → ZMod 2) → ZMod 2) :
    quadraticMoment (n := n) (fun _ => 1) 0 8 - quadraticMoment (fun _ => 1) f 8 =
      80640 * (badThreeFlats f).card := by
  simp [quadraticMoment_sub_eight]

/-- A deficit of less than one failed flat characterizes degree at most two. -/
public theorem quadraticMoment_sub_eight_lt_iff (f : (Fin n → ZMod 2) → ZMod 2) :
    quadraticMoment (n := n) (fun _ => 1) 0 8 - quadraticMoment (fun _ => 1) f 8 < 80640 ↔
      boolAlgDeg f ≤ 2 := by
  rw [← quadraticMoment_eq_iff (fun _ => one_pos) f (le_refl 8) (by decide),
    eq_comm (a := quadraticMoment _ f _), ← sub_eq_zero, quadraticMoment_sub_eight_one,
    mul_lt_iff_lt_one_right (by norm_num : (0 : ℝ) < 80640)]
  simp

/-- Every nonquadratic sign twist loses at least `2 · 8!` in the eighth moment. -/
public theorem le_quadraticMoment_sub_eight {f : (Fin n → ZMod 2) → ZMod 2}
    (hf : 2 < boolAlgDeg f) :
    80640 ≤ quadraticMoment (n := n) (fun _ => 1) 0 8 - quadraticMoment (fun _ => 1) f 8 :=
  le_of_not_gt (mt (quadraticMoment_sub_eight_lt_iff f).mp hf.not_ge)

/-- Sharpness in dimension three. The cubic monomial is one only at the all-ones
point, so it fails the unique three-flat test. -/
public theorem quadraticMoment_sub_eight_cubic :
    quadraticMoment (n := 3) (fun _ => 1) 0 8 -
      quadraticMoment (fun _ => 1) (fun x : Fin 3 → ZMod 2 => x 0 * x 1 * x 2) 8 = 80640 := by
  classical
  let f (x : Fin 3 → ZMod 2) := x 0 * x 1 * x 2
  have hu : univ ∈ badThreeFlats f := by
    refine mem_filter.mpr ⟨mem_univ _, ⟨⊤, by ext; simp, ?_⟩, ?_⟩
    · rw [AffineSubspace.direction_top, finrank_top, Module.finrank_pi, Fintype.card_fin]
    · have h : (∑ z : ZMod 2, z) = 1 := by decide
      simpa [h, f, Fin.prod_univ_three] using
        (Fintype.prod_sum (fun (_ : Fin 3) (z : ZMod 2) => z)).symm
  have he : badThreeFlats f = {univ} := by
    ext s
    rw [mem_singleton]
    refine ⟨fun hs => eq_univ_of_card s ?_, by rintro rfl; exact hu⟩
    rw [card_eq_eight_of_mem_badThreeFlats hs, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rfl
  rw [quadraticMoment_sub_eight_one f, he, card_singleton, Nat.cast_one, mul_one]

end Cslib.BooleanAnalysis.DicksonBent
