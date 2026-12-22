/-
Copyright (c) 2026 pjscruggs. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: pjscruggs
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.DicksonSloaneBerlekampAndBent.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The smallest supports annihilating binary quadratics

A nonempty set of at most eight points sums every quadratic to zero precisely
when it is an affine three-flat. This is the minimum-weight support classification
for the dual of the binary second-order Reed–Muller code, with a direct proof
that also applies when the ambient dimension is less than three.

Multiplication by the indicator of either side of a hyperplane takes affine
functions to quadratics. Thus each nonempty side has at least four points.
Every proper cut is balanced, so the Walsh transform of the indicator vanishes
on all characters varying on the support. Inversion gives affine closure.

## Main definitions

* `Cslib.BooleanAnalysis.DicksonBent.badThreeFlats` records failed tests as point sets.

## Main results

* `Cslib.BooleanAnalysis.DicksonBent.sum_quadratics_eq_zero_iff_threeFlat` classifies
  the nonempty supports of weight at most eight.
* `Cslib.BooleanAnalysis.DicksonBent.card_eq_eight_of_mem_badThreeFlats` counts their points.

## References

For the classical geometry see Delsarte, Goethals and MacWilliams, as restated
in [Leducq, Theorem 1][Leducq2010] with `q = 2` and `r = n - 3` for `n ≥ 3`.
Here the proof starts directly from orthogonality, without using code duality.
-/

namespace Cslib.BooleanAnalysis.DicksonBent

open Finset

variable {n : ℕ} {s : Finset (Fin n → ZMod 2)}

private theorem four_le_card (hs : s.Nonempty)
    (h : ∀ g : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg g ≤ 1 → ∑ x ∈ s, g x = 0) :
    4 ≤ s.card := by
  have he : 2 ∣ s.card := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simpa using h (fun _ => 1) (by simp [boolAlgDeg_const])
  have hn : s.card ≠ 2 := by
    intro htwo
    obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp htwo
    apply hxy
    funext i
    simpa [hxy, CharTwo.add_eq_zero] using h (fun z => z i) (boolAlgDeg_coord_le_one i)
  have := hs.card_pos
  omega

private theorem four_le_slice
    (h : ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ x ∈ s, q x = 0)
    (g : (Fin n → ZMod 2) → ZMod 2) (hg : boolAlgDeg g ≤ 1)
    (hs : (s.filter fun x => g x ≠ 0).Nonempty) :
    4 ≤ (s.filter fun x => g x ≠ 0).card := by
  apply four_le_card hs
  intro r hr
  rw [sum_filter]
  refine Eq.trans ?_ (h (g * r) ((boolAlgDeg_mul_le _ _).trans (Nat.add_le_add hg hr)))
  refine sum_congr rfl fun x _ => ?_
  rcases ZMod.eq_zero_or_one (g x) with hx | hx <;> simp [hx]

private theorem balanced_cut
    (hc : s.card ≤ 8)
    (h : ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ x ∈ s, q x = 0)
    {x y : Fin n → ZMod 2} (hx : x ∈ s) (hy : y ∈ s)
    (v : Fin n → ZMod 2) (hxy : x ⬝ᵥ v ≠ y ⬝ᵥ v) :
    s.card = 8 ∧ ∑ z ∈ s, zmod2Sign (z ⬝ᵥ v) = 0 := by
  let g := fun z : Fin n → ZMod 2 => z ⬝ᵥ v
  have hg : boolAlgDeg g ≤ 1 := boolAlgDeg_dotProduct_le_one v
  have slice (c : ZMod 2) : 4 ≤ (s.filter fun z => g z ≠ c).card := by
    let k : (Fin n → ZMod 2) → ZMod 2 := fun _ => c
    have he : (s.filter fun z => g z ≠ c) = s.filter fun z => (g + k) z ≠ 0 := by
      ext z
      simp [k, CharTwo.add_eq_zero]
    rw [he]
    apply four_le_slice h (g + k) ((boolAlgDeg_add_le g k).trans
      (max_le hg (by simp [k, boolAlgDeg_const])))
    rw [← he]
    by_cases hx' : g x = c
    · exact ⟨y, mem_filter.mpr ⟨hy, fun hy' => hxy (hx'.trans hy'.symm)⟩⟩
    · exact ⟨x, mem_filter.mpr ⟨hx, hx'⟩⟩
  have h₀ : 4 ≤ (s.filter fun z => g z = 0).card := by
    have he (z) : g z ≠ 1 ↔ g z = 0 := by
      rcases ZMod.eq_zero_or_one (g z) with hz | hz <;> simp [hz]
    simpa only [he] using slice 1
  have h₁ := slice 0
  have ht := card_filter_add_card_filter_not (s := s) (fun z => g z = 0)
  unfold Ne at h₁
  refine ⟨by omega, ?_⟩
  change ∑ z ∈ s, zmod2Sign (g z) = 0
  simp only [zmod2Sign, sum_ite, sum_const, nsmul_eq_mul, mul_one, mul_neg]
  omega

private theorem recover_point (s : Finset (Fin n → ZMod 2)) (p : Fin n → ZMod 2) :
    (∑ v, (∑ u ∈ s, zmod2Sign (u ⬝ᵥ v)) * zmod2Sign (p ⬝ᵥ v)) =
      if p ∈ s then (2 : ℤ) ^ n else 0 := by
  simp only [sum_mul, ← zmod2Sign_add, ← add_dotProduct]
  rw [sum_comm]
  have he (u : Fin n → ZMod 2) : (∑ v, zmod2Sign ((u + p) ⬝ᵥ v)) =
      if u = p then (2 : ℤ) ^ n else 0 := by
    have hneg : -p = p := funext fun i => CharTwo.neg_eq (p i)
    simp_rw [dotProduct_comm (u + p)]
    simp only [sum_zmod2Sign_dotProduct, add_eq_zero_iff_eq_neg, hneg]
  simp only [he, sum_ite_eq']

private theorem closed_under_translation
    (hc : s.card ≤ 8)
    (h : ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ x ∈ s, q x = 0)
    {x y z : Fin n → ZMod 2} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) :
    x - y + z ∈ s := by
  by_contra hn
  have hzero : (if x - y + z ∈ s then (2 : ℤ) ^ n else 0) =
      if z ∈ s then (2 : ℤ) ^ n else 0 := by
    rw [← recover_point, ← recover_point]
    refine sum_congr rfl fun v _ => ?_
    by_cases he : x ⬝ᵥ v = y ⬝ᵥ v
    · rw [add_dotProduct, sub_dotProduct, he, sub_self, zero_add]
    · rw [(balanced_cut hc h hx hy v he).2, zero_mul, zero_mul]
  rw [ite_eq_right hn, ite_eq_left hz] at hzero
  exact (pow_ne_zero n (by decide : (2 : ℤ) ≠ 0)) hzero.symm

private theorem flat_coordinates
    (hs : s.Nonempty) (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hA : (A : Set (Fin n → ZMod 2)) = ↑s) {d : ℕ} (hd : Module.finrank (ZMod 2) A.direction = d) :
    ∃ (L : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin n → ZMod 2)) (b : Fin n → ZMod 2),
      Function.Injective (fun x => L x + b) ∧ s = univ.image (fun x => L x + b) := by
  obtain ⟨b, hb⟩ := hs
  have hb' : b ∈ A := show b ∈ (A : Set (Fin n → ZMod 2)) by rw [hA]; exact hb
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] A.direction :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hd, Module.finrank_pi, Fintype.card_fin])
  refine ⟨A.direction.subtype.comp e.toLinearMap, b, fun x y hxy =>
    e.injective (Subtype.ext (add_right_cancel hxy)), ?_⟩
  ext y
  rw [← mem_coe, ← hA, mem_image]
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := e.surjective ⟨y - b, AffineSubspace.vsub_mem_direction hy hb'⟩
    refine ⟨x, mem_univ _, ?_⟩
    change (e x).val + b = y
    rw [hx, sub_add_cancel]
  · rintro ⟨x, _, rfl⟩
    exact AffineSubspace.vadd_mem_of_mem_direction (e x).property hb'

private theorem card_flat (hs : s.Nonempty)
    (A : AffineSubspace (ZMod 2) (Fin n → ZMod 2))
    (hA : (A : Set (Fin n → ZMod 2)) = ↑s) :
    s.card = 2 ^ Module.finrank (ZMod 2) A.direction := by
  obtain ⟨L, b, hL, he⟩ := flat_coordinates hs A hA rfl
  rw [he, card_image_of_injective _ hL, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]

/-- The nonzero binary words of weight at most eight orthogonal to every quadratic
are exactly the indicators of three-dimensional affine subspaces. The empty support
is excluded because it represents the zero word. -/
public theorem sum_quadratics_eq_zero_iff_threeFlat (hs : s.Nonempty) :
    (s.card ≤ 8 ∧ ∀ q : (Fin n → ZMod 2) → ZMod 2, boolAlgDeg q ≤ 2 → ∑ x ∈ s, q x = 0) ↔
      ∃ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
        (A : Set (Fin n → ZMod 2)) = ↑s ∧ Module.finrank (ZMod 2) A.direction = 3 := by
  constructor
  · rintro ⟨hc, h⟩
    let A : AffineSubspace (ZMod 2) (Fin n → ZMod 2) :=
      { carrier := ↑s
        smul_vsub_vadd_mem' := by
          intro c x y z hx hy hz
          rcases ZMod.eq_zero_or_one c with rfl | rfl
          · simpa using hz
          · rw [one_smul]
            exact closed_under_translation hc h hx hy hz }
    refine ⟨A, rfl, ?_⟩
    have hfour := four_le_card hs (fun g hg => h g (hg.trans (by decide)))
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp (show 1 < s.card by omega)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    have h8 := (balanced_cut hc h hx hy (Pi.single i 1) (by simpa using hi)).1
    rw [card_flat hs A rfl] at h8
    exact Nat.pow_right_injective (a := 2) le_rfl (show 2 ^ _ = 2 ^ 3 from h8)
  · rintro ⟨A, hA, hd⟩
    refine ⟨by rw [card_flat hs A hA, hd]; decide, ?_⟩
    intro q hq
    obtain ⟨L, b, hL, he⟩ := flat_coordinates hs A hA hd
    rw [he, sum_image hL.injOn]
    have hdeg := (boolAlgDeg_affine_le q L b).trans hq
    simpa [boolAnfCoeff] using (boolAlgDeg_le_iff _ _).mp hdeg univ (by simp)

open scoped Classical in
/-- The failed three-flat parity tests of `f`. The elements are the underlying
point sets, so different choices of origin and basis give the same element. -/
@[expose] public noncomputable def badThreeFlats (f : (Fin n → ZMod 2) → ZMod 2) :
    Finset (Finset (Fin n → ZMod 2)) :=
  univ.filter fun s =>
    (∃ A : AffineSubspace (ZMod 2) (Fin n → ZMod 2),
      (A : Set (Fin n → ZMod 2)) = ↑s ∧ Module.finrank (ZMod 2) A.direction = 3) ∧
    ∑ x ∈ s, f x = 1

/-- A failed parity test involves exactly eight distinct evaluations. -/
public theorem card_eq_eight_of_mem_badThreeFlats {f : (Fin n → ZMod 2) → ZMod 2}
    (h : s ∈ badThreeFlats f) : s.card = 8 := by
  classical
  obtain ⟨_, ⟨A, hA, hd⟩, hf⟩ := mem_filter.mp h
  have hs : s.Nonempty := nonempty_of_ne_empty fun he => by simp [he] at hf
  rw [card_flat hs A hA, hd]
  rfl

end Cslib.BooleanAnalysis.DicksonBent
