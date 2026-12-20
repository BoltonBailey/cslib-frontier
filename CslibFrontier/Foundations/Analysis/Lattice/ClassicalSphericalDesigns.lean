/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Lattice.Minimum
public import CslibFrontier.Foundations.Analysis.Lattice.SiegelWeilEisenstein
public import CslibFrontier.Foundations.Geometry.Euclidean.SphericalDesign
public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Submodule.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import CslibFrontier.Foundations.Data.Finset.SymmOffDiag
import CslibFrontier.Foundations.Geometry.Euclidean.RademacherShellAveraging
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spherical `t`-designs of the `D_4` and `E_8` root lattices

This module proves spherical `t`-design results (cf. [DelsarteGoethalsSeidel1977], [Venkov2001]
for background) for the `D_4` root lattice and the canonical `E_8` root lattice from
`CslibFrontier.Foundations.Analysis.Lattice.SiegelWeilEisenstein`:

* **All-shell `5`-design for `D_4` (first failing degree `t^* = 6` on minimal shell):** Every
  nonempty norm shell `d4Shell r` (`r > 0`) is a spherical `5`-design
  (`Cslib.ForMathlib.ZLattice.isSphericalDesign_d4Shell`), proved via signed-permutation and
  Hadamard-reflection invariance. The `24`-root minimal shell `d4Roots` equals
  `d4Shell (ZLattice.minimum d4Lattice)` (with `ZLattice.minimum d4Lattice = √2`), is a spherical
  `5`-design (`Cslib.ForMathlib.ZLattice.isSphericalDesign_d4Roots`), and fails to be a `6`-design
  (`Cslib.ForMathlib.ZLattice.not_isSphericalDesign_d4Roots_six`).
* **All-shell `7`-design for `E_8` (first failing degree `t^* = 8` on minimal shell):** Every
  nonempty norm shell `e8Shell r` (`r > 0`) of `Cslib.ForMathlib.ZLattice.e8Lattice` is a
  spherical `7`-design (`Cslib.ForMathlib.ZLattice.isSphericalDesign_e8Shell`), proved via
  permutation, even-sign averaging, and block-Hadamard invariance. The canonical `240`-root minimal
  shell `Cslib.ForMathlib.ZLattice.e8Roots` equals `e8Shell (√2)`
  (`Cslib.ForMathlib.ZLattice.e8Roots_eq_e8Shell`), is a spherical `7`-design
  (`Cslib.ForMathlib.ZLattice.isSphericalDesign_e8Roots`), and breaks at `8`
  (`Cslib.ForMathlib.ZLattice.not_isSphericalDesign_e8Roots_eight`).

## Main definitions

* `Cslib.ForMathlib.ZLattice.d4Lattice`: the `D_4` root lattice `{x ∈ ℤ⁴ | 2 ∣ ∑ i, x_i}`.
* `Cslib.ForMathlib.ZLattice.d4Shell`: finite sphere shell `{v ∈ d4Lattice | ‖v‖ = r}`.
* `Cslib.ForMathlib.ZLattice.d4Roots`: `24`-root minimal shell of `d4Lattice` (`dTypeRoots 4 1`).
* `Cslib.ForMathlib.ZLattice.e8Shell`: finite sphere shell `{v ∈ e8Lattice | ‖v‖ = r}`.

## Main results

* `Cslib.ForMathlib.ZLattice.sqrt_two_le_norm_of_mem_d4Lattice`,
  `Cslib.ForMathlib.ZLattice.discreteTopology_d4Lattice`,
  `Cslib.ForMathlib.ZLattice.isZLattice_d4Lattice`,
  `Cslib.ForMathlib.ZLattice.minimum_d4Lattice`: discreteness, full-rank lattice structure, and
  first minimum `√2` of `d4Lattice`.
* `Cslib.ForMathlib.ZLattice.isSphericalDesign_d4Shell`,
  `Cslib.ForMathlib.ZLattice.d4Roots_card`, `Cslib.ForMathlib.ZLattice.d4Roots_eq_d4Shell`,
  `Cslib.ForMathlib.ZLattice.isSphericalDesign_d4Roots`,
  `Cslib.ForMathlib.ZLattice.not_isSphericalDesign_d4Roots_six`: spherical `5`-design property and
  first failing degree `t^* = 6` for `D_4`.
* `Cslib.ForMathlib.ZLattice.isSphericalDesign_e8Shell`,
  `Cslib.ForMathlib.ZLattice.e8Roots_eq_e8Shell`,
  `Cslib.ForMathlib.ZLattice.isSphericalDesign_e8Roots`,
  `Cslib.ForMathlib.ZLattice.not_isSphericalDesign_e8Roots_eight`: spherical `7`-design property
  and first failing degree `t^* = 8` for `E_8`.

## References

* P. Delsarte, J. M. Goethals, and J. J. Seidel, *Spherical codes and designs*, Geom. Dedicata 6
  (1977), no. 3, 363–388 ([DelsarteGoethalsSeidel1977]; bibliographic metadata only, specific
  internal theorem/page locators not inspected locally).
* B. Venkov, *Réseaux et designs sphériques*, in *Réseaux euclidiens, designs sphériques et
  formes modulaires*, Monogr. L'Enseign. Math. 37, Geneva, 2001, pp. 10–86 ([Venkov2001];
  bibliographic metadata only, specific internal theorem/page locators not inspected locally).
-/

public section

namespace Cslib.ForMathlib.ZLattice

open Cslib.BitString Cslib.ForMathlib.Finset Cslib.ForMathlib.SphericalDesign
open scoped BigOperators

section ShellHelpers

private theorem norm_pow_four_eq_sum_sq {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    ‖u‖ ^ 4 = (∑ i : Fin d, u i ^ 4) +
      2 * ∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0 := by
  have hlt := sum_lt_symm_eq Finset.univ (fun i j => u i ^ 2 * u j ^ 2) (fun _ _ => by ring)
  have h4i : (∑ i : Fin d, u i ^ 2 * u i ^ 2) = ∑ i : Fin d, u i ^ 4 :=
    Finset.sum_congr rfl fun i _ => by ring
  have hsq : (∑ i : Fin d, u i ^ 2) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, u i ^ 2 * u j ^ 2 := by
    rw [sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.mul_sum _ _ _
  rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring, EuclideanSpace.real_norm_sq_eq u, hsq]
  linarith [hlt, h4i]

private theorem int_mem_Icc_ceil_of_norm_eq {d : ℕ} {v : EuclideanSpace ℝ (Fin d)}
    {r c : ℝ} (hc : 0 < c) (hr : ‖v‖ = r) (z : ℤ) {i : Fin d}
    (hz : v i = (z : ℝ) / c) : z ∈ Finset.Icc (-⌈c * r⌉) ⌈c * r⌉ := by
  have hle : |v i| ≤ ‖v‖ := by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le v i
  rw [hr, hz, abs_div, abs_of_pos hc, div_le_iff₀ hc, abs_le] at hle
  rw [Finset.mem_Icc]
  exact ⟨Int.cast_le (R := ℝ).mp (by rw [Int.cast_neg]; linarith [Int.le_ceil (c * r)]),
    Int.cast_le (R := ℝ).mp (by linarith [Int.le_ceil (c * r)])⟩

private theorem shell_zonalMoment_odd {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hanti : ∀ v ∈ S, -v ∈ S) (k : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ (2 * k + 1)) =
      sphericalZonalCoeff d (2 * k + 1) r * S.card * ‖u‖ ^ (2 * k + 1) := by
  simp only [sphericalZonalCoeff, Nat.not_even_bit1, ↓reduceIte, zero_mul]
  exact sum_eq_zero_of_antipodal ⟨k, rfl⟩ hanti u

private theorem shell_zonalMoment_two {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hsph : ∀ v ∈ S, ‖v‖ = r)
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (hsign : ∀ i j : Fin d, i ≠ j → ∀ v ∈ S,
      flipSignVec (fun k => decide (k = i ∨ k = j)) v ∈ S)
    (hd2 : 2 < d) (u : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ u v ^ 2) = sphericalZonalCoeff d 2 r * S.card * ‖u‖ ^ 2 := by
  rw [sum_inner_sq_of_symm hsph hperm hsign hd2 u]
  simp only [sphericalZonalCoeff, show Even 2 by decide, ↓reduceIte,
    Finset.prod_range_succ, Finset.prod_range_zero]
  norm_num

private theorem shell_zonalMoment_four {d : ℕ} {S : Finset (EuclideanSpace ℝ (Fin d))} {r : ℝ}
    (hd : 2 ≤ d) (hsph : ∀ v ∈ S, ‖v‖ = r)
    (hperm : ∀ π : Equiv.Perm (Fin d), ∀ v ∈ S,
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ S)
    (u : EuclideanSpace ℝ (Fin d))
    (h4 : (∑ v ∈ S, inner ℝ u v ^ 4) =
      (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
        6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
          ∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0)
    (hrel : (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) =
      3 * ∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) :
    (∑ v ∈ S, inner ℝ u v ^ 4) = sphericalZonalCoeff d 4 r * S.card * ‖u‖ ^ 4 := by
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have htot : (∑ v ∈ S, (∑ i : Fin d, v i ^ 2) ^ 2) = r ^ 4 * S.card := by
    rw [Finset.sum_congr rfl fun v hv => by rw [← EuclideanSpace.real_norm_sq_eq, hsph v hv],
      Finset.sum_const, nsmul_eq_mul]
    ring
  have htot_eq : (∑ v ∈ S, (∑ i : Fin d, v i ^ 2) ^ 2) =
      (d : ℝ) * (∑ v ∈ S, v i₀ ^ 4) +
        (d : ℝ) * ((d : ℝ) - 1) * ∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2 := by
    have hsq (v : EuclideanSpace ℝ (Fin d)) :
        (∑ i : Fin d, v i ^ 2) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, v i ^ 2 * v j ^ 2 := by
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := S)]
    have hinner (i j : Fin d) : (∑ v ∈ S, v i ^ 2 * v j ^ 2) =
        (∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2) +
          if j = i then (∑ v ∈ S, v i₀ ^ 4) - ∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2 else 0 := by
      split_ifs with hij
      · subst hij
        simp_rw [show ∀ v : EuclideanSpace ℝ (Fin d), v j ^ 2 * v j ^ 2 = v j ^ 4 from
          fun _ => by ring]
        rw [sum_coord_pow_eq hperm 4 j i₀]
        ring
      · rw [sum_coord_pow_pair_eq hperm 2 2 (Ne.symm hij) hi₀₁, add_zero]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hinner i j]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  rw [htot_eq] at htot
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hS4 : (∑ v ∈ S, v i₀ ^ 4) = 3 * r ^ 4 * S.card / ((d : ℝ) * (d + 2)) := by
    field_simp
    linarith [show (d : ℝ) * (d + 2) * (∑ v ∈ S, v i₀ ^ 4) =
      3 * ((d : ℝ) * (∑ v ∈ S, v i₀ ^ 4) +
        (d : ℝ) * ((d : ℝ) - 1) * (∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2)) by rw [hrel]; ring]
  have hsc4 : sphericalZonalCoeff d 4 r = 3 * r ^ 4 / ((d : ℝ) * (d + 2)) := by
    simp only [sphericalZonalCoeff, show Even 4 by decide, ↓reduceIte,
      Finset.prod_range_succ, Finset.prod_range_zero]
    push_cast
    ring
  rw [h4, show (∑ v ∈ S, v i₀ ^ 2 * v i₁ ^ 2) = (∑ v ∈ S, v i₀ ^ 4) / 3 by linarith,
    hS4, hsc4, norm_pow_four_eq_sum_sq u]
  field_simp
  ring

private theorem sum_inner_pow_eq_of_selfAdj_inv {d : ℕ}
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hTS : ∀ v ∈ S, T v ∈ S) (hTinvol : Function.Involutive T)
    (hTinner : ∀ u v, inner ℝ (T u) v = inner ℝ u (T v))
    (m : ℕ) (w : EuclideanSpace ℝ (Fin d)) :
    (∑ v ∈ S, inner ℝ (T w) v ^ m) = ∑ v ∈ S, inner ℝ w v ^ m :=
  Finset.sum_bij (fun v _ => T v) (fun _ hv => hTS _ hv)
    (fun _ _ _ _ h => hTinvol.injective h)
    (fun v hv => ⟨T v, hTS _ hv, hTinvol v⟩) (fun _ _ => by rw [hTinner])

private theorem shell_deg4_relation_of_inv {d : ℕ} (hd : 2 ≤ d)
    {S : Finset (EuclideanSpace ℝ (Fin d))}
    (T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hTS : ∀ v ∈ S, T v ∈ S) (hTinvol : Function.Involutive T)
    (hTinner : ∀ u v, inner ℝ (T u) v = inner ℝ u (T v))
    (h4 : ∀ u : EuclideanSpace ℝ (Fin d),
      (∑ v ∈ S, inner ℝ u v ^ 4) =
        (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) * (∑ i : Fin d, u i ^ 4) +
          6 * (∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2) *
            ∑ i : Fin d, ∑ j : Fin d, if i < j then u i ^ 2 * u j ^ 2 else 0)
    (w : EuclideanSpace ℝ (Fin d))
    (hwT : T w = PiLp.single 2 (⟨0, by omega⟩ : Fin d) (1 : ℝ))
    (hw1 : (∑ i : Fin d, w i ^ 4) = 1 / 4)
    (hw2 : (∑ i : Fin d, ∑ j : Fin d, if i < j then w i ^ 2 * w j ^ 2 else 0) = 3 / 8) :
    (∑ v ∈ S, v ⟨0, by omega⟩ ^ 4) =
      3 * ∑ v ∈ S, v ⟨0, by omega⟩ ^ 2 * v ⟨1, by omega⟩ ^ 2 := by
  have : NeZero d := ⟨by omega⟩
  have hinv := sum_inner_pow_eq_of_selfAdj_inv T hTS hTinvol hTinner 4 w
  let e₀ : EuclideanSpace ℝ (Fin d) := PiLp.single 2 ⟨0, by omega⟩ (1 : ℝ)
  have he4 : (∑ i : Fin d, e₀ i ^ 4) = 1 := by simp [e₀]
  have he22 : (∑ i : Fin d, ∑ j : Fin d, if i < j then e₀ i ^ 2 * e₀ j ^ 2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hij
    · simp [e₀, Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)]
    · rfl
  rw [hwT, h4 e₀, h4 w, he4, he22, hw1, hw2] at hinv
  linarith

private theorem sum_dTypeRoots_e0_pow_even {d : ℕ} [NeZero d] {p : ℕ} (hp : Even p)
    (hp_pos : 0 < p) :
    (∑ v ∈ dTypeRoots d 1,
      inner ℝ (PiLp.single 2 (0 : Fin d) (1 : ℝ) : EuclideanSpace ℝ (Fin d)) v ^ p) =
      4 * ((d : ℝ) - 1) := by
  let e₀ : EuclideanSpace ℝ (Fin d) := PiLp.single 2 0 (1 : ℝ)
  rw [sum_dTypeRoots (d := d) one_ne_zero]
  have ht : ∀ i j : Fin d, i < j →
      inner ℝ e₀ (dTypeVec i j (-1) (-1)) ^ p + inner ℝ e₀ (dTypeVec i j (-1) 1) ^ p +
      inner ℝ e₀ (dTypeVec i j 1 (-1)) ^ p + inner ℝ e₀ (dTypeVec i j 1 1) ^ p =
      if i = 0 then 4 else 0 := fun i j hij => by
    have hj0 : j ≠ 0 := Fin.ne_of_gt (lt_of_le_of_lt (Fin.zero_le i) hij)
    rw [inner_dTypeVec e₀, inner_dTypeVec e₀, inner_dTypeVec e₀, inner_dTypeVec e₀]
    by_cases hi0 : i = 0
    · simp only [e₀, hi0, PiLp.single_apply, ↓reduceIte, hj0, mul_one, mul_zero,
        add_zero, hp.neg_pow, one_pow]
      norm_num
    · simp only [e₀, PiLp.single_apply, hi0, hj0, ↓reduceIte, mul_zero,
        add_zero, zero_pow hp_pos.ne']
  have hstep (i j : Fin d) :
      (if i < j then
        inner ℝ e₀ (dTypeVec i j (-1) (-1)) ^ p + inner ℝ e₀ (dTypeVec i j (-1) 1) ^ p +
          inner ℝ e₀ (dTypeVec i j 1 (-1)) ^ p + inner ℝ e₀ (dTypeVec i j 1 1) ^ p
      else (0 : ℝ)) = if i < j then (if i = 0 then 4 else 0) else 0 := by
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, ht i j hij]
    · simp only [hij, ↓reduceIte]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hstep i j,
    Finset.sum_eq_single (0 : Fin d)]
  · have hlt : ∀ j : Fin d, (if (0 : Fin d) < j then (4 : ℝ) else 0) =
        4 - if j = 0 then (4 : ℝ) else 0 := fun j => by
      by_cases hj0 : j = 0
      · simp [hj0]
      · simp [Fin.pos_iff_ne_zero.2 hj0, hj0]
    simp only [↓reduceIte, hlt, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, nsmul_eq_mul]
    ring
  · intro i _ hi0
    exact Finset.sum_eq_zero fun j _ => by simp only [hi0, ↓reduceIte, ite_self]
  · intro hnot
    exact absurd (Finset.mem_univ _) hnot

private noncomputable def had4 (x : Fin 4 → ℝ) : Fin 4 → ℝ
  | 0 => (x 0 + x 1 + x 2 + x 3) / 2
  | 1 => (x 0 + x 1 - x 2 - x 3) / 2
  | 2 => (x 0 - x 1 + x 2 - x 3) / 2
  | 3 => (x 0 - x 1 - x 2 + x 3) / 2

private theorem had4_invol (x : Fin 4 → ℝ) : had4 (had4 x) = x := by
  ext k
  fin_cases k <;> simp [had4] <;> ring

private theorem sum_sq_had4 (x : Fin 4 → ℝ) : ∑ k : Fin 4, had4 x k ^ 2 = ∑ k : Fin 4, x k ^ 2 := by
  simp only [Fin.sum_univ_four, had4]
  ring

private theorem dot_had4 (x y : Fin 4 → ℝ) :
    ∑ k : Fin 4, y k * had4 x k = ∑ k : Fin 4, had4 y k * x k := by
  simp only [Fin.sum_univ_four, had4]
  ring

end ShellHelpers

section D4Lattice

/-- The `D_4` root lattice `{x ∈ ℤ^4 | 2 ∣ ∑ i, x_i}` in `EuclideanSpace ℝ (Fin 4)`. -/
def d4Lattice : Submodule ℤ (EuclideanSpace ℝ (Fin 4)) where
  carrier := {x | (∀ i : Fin 4, ∃ z : ℤ, x i = z) ∧ ∃ s : ℤ, ∑ i : Fin 4, x i = 2 * s}
  zero_mem' := ⟨fun _ => ⟨0, by simp only [PiLp.zero_apply, Int.cast_zero]⟩,
    ⟨0, by simp only [PiLp.zero_apply, Finset.sum_const_zero, Int.cast_zero, mul_zero]⟩⟩
  add_mem' := fun {x y} hx hy =>
    ⟨fun i => let ⟨zx, hzx⟩ := hx.1 i; let ⟨zy, hzy⟩ := hy.1 i
       ⟨zx + zy, by simp only [PiLp.add_apply, Int.cast_add, hzx, hzy]⟩,
     let ⟨sx, hsx⟩ := hx.2; let ⟨sy, hsy⟩ := hy.2
     ⟨sx + sy, by simp only [PiLp.add_apply, Finset.sum_add_distrib, Int.cast_add, hsx, hsy]; ring⟩⟩
  smul_mem' := fun c {x} hx =>
    ⟨fun i => let ⟨z, hz⟩ := hx.1 i
       ⟨c * z, by simp only [PiLp.smul_apply, zsmul_eq_mul, Int.cast_mul]; rw [hz]⟩,
     let ⟨s, hs⟩ := hx.2
     ⟨c * s, by
       simp only [PiLp.smul_apply, zsmul_eq_mul, ← Finset.mul_sum, Int.cast_mul, hs]
       ring⟩⟩

theorem mem_d4Lattice_iff {v : EuclideanSpace ℝ (Fin 4)} :
    v ∈ d4Lattice ↔ (∀ i : Fin 4, ∃ z : ℤ, v i = z) ∧ ∃ s : ℤ, ∑ i : Fin 4, v i = 2 * s :=
  Iff.rfl

/-- Every nonzero vector in `d4Lattice` has norm at least `√2`. -/
theorem sqrt_two_le_norm_of_mem_d4Lattice {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ d4Lattice) (hv0 : v ≠ 0) : Real.sqrt 2 ≤ ‖v‖ := by
  choose z hz using (mem_d4Lattice_iff.1 hv).1
  obtain ⟨s, hs⟩ := (mem_d4Lattice_iff.1 hv).2
  have hsum_z : ∑ i : Fin 4, z i = 2 * s :=
    Int.cast_injective (α := ℝ) (by push_cast; simpa [hz] using hs)
  have h2_diff : 2 ∣ ∑ i : Fin 4, (z i ^ 2 - z i) :=
    Finset.dvd_sum fun i _ => by
      rcases Int.even_or_odd (z i) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨2 * t ^ 2 - t, by rw [ht]; ring⟩
      · exact ⟨2 * t ^ 2 + t, by rw [ht]; ring⟩
  rw [Finset.sum_sub_distrib, hsum_z] at h2_diff
  obtain ⟨k, hk⟩ := h2_diff
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin 4, z i ≠ 0 := by
    by_contra! h
    exact hv0 (PiLp.ext fun i => by simp [hz i, h i])
  have hpos : 0 < ∑ i : Fin 4, z i ^ 2 :=
    lt_of_lt_of_le (sq_pos_iff.2 hi₀)
      (Finset.single_le_sum (fun i _ => sq_nonneg (z i)) (Finset.mem_univ i₀))
  have h2_int : (2 : ℤ) ≤ ∑ i : Fin 4, z i ^ 2 := by omega
  refine Real.sqrt_le_iff.2 ⟨norm_nonneg v, ?_⟩
  rw [EuclideanSpace.real_norm_sq_eq]
  simpa [hz] using (show (2 : ℝ) ≤ ∑ i : Fin 4, (z i : ℝ) ^ 2 by exact_mod_cast h2_int)

/-- `d4Lattice` is discrete in `EuclideanSpace ℝ (Fin 4)`. -/
instance discreteTopology_d4Lattice : DiscreteTopology d4Lattice := by
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have hpre : ({(0 : d4Lattice)} : Set d4Lattice) =
      Subtype.val ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) (Real.sqrt 2) := by
    ext ⟨v, hv⟩
    simp only [Set.mem_singleton_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right]
    refine ⟨by rintro h; cases h; simp, fun hlt => ?_⟩
    by_contra h0
    linarith [sqrt_two_le_norm_of_mem_d4Lattice hv (fun hvz => h0 (Subtype.ext hvz))]
  rw [hpre]
  exact Metric.isOpen_ball.preimage continuous_subtypeVal

/-- `d4Lattice` is a full-rank `ℤ`-lattice in `EuclideanSpace ℝ (Fin 4)`. -/
instance isZLattice_d4Lattice : IsZLattice ℝ d4Lattice where
  span_top := by
    rw [eq_top_iff]
    intro x _
    rw [← (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr x]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    have h2 : (2 : ℝ) • (EuclideanSpace.basisFun (Fin 4) ℝ) i ∈ d4Lattice :=
      ⟨fun k => ⟨if k = i then 2 else 0, by simp [EuclideanSpace.basisFun_apply]⟩,
        ⟨1, by simp [EuclideanSpace.basisFun_apply]⟩⟩
    rw [show (EuclideanSpace.basisFun (Fin 4) ℝ) i =
        (1 / 2 : ℝ) • ((2 : ℝ) • (EuclideanSpace.basisFun (Fin 4) ℝ) i) by rw [smul_smul]; norm_num]
    exact Submodule.smul_mem _ _ (Submodule.subset_span h2)

/-- Finite sphere shell `{v ∈ d4Lattice | ‖v‖ = r}` for any radius `r : ℝ`. -/
noncomputable def d4Shell (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 4)) :=
  open Classical in
  let B : ℤ := ⌈r⌉
  ((Fintype.piFinset fun _ : Fin 4 => Finset.Icc (-B) B).image
    (fun z : Fin 4 → ℤ => WithLp.toLp 2 (fun i => (z i : ℝ)))).filter
    fun v => v ∈ d4Lattice ∧ ‖v‖ = r

theorem mem_d4Shell_iff {r : ℝ} {v : EuclideanSpace ℝ (Fin 4)} :
    v ∈ d4Shell r ↔ v ∈ d4Lattice ∧ ‖v‖ = r := by
  classical
  simp only [d4Shell, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hv⟩; exact hv
  · rintro ⟨hL, hr⟩
    choose z hz using (mem_d4Lattice_iff.1 hL).1
    refine ⟨⟨z, fun i => ?_, ?_⟩, hL, hr⟩
    · simpa only [one_mul, Finset.mem_Icc] using
        int_mem_Icc_ceil_of_norm_eq one_pos hr (z i) (by simpa only [div_one] using hz i)
    · ext i; simp only [hz i]

private noncomputable def h4Action (v : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (had4 fun k => v k)

private theorem h4Action_inner (u v : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ (h4Action u) v = inner ℝ u (h4Action v) := by
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, h4Action] using
    dot_had4 (fun k => u k) (fun k => v k)

private theorem h4Action_involutive (v : EuclideanSpace ℝ (Fin 4)) : h4Action (h4Action v) = v :=
  PiLp.ext fun k => congrFun (had4_invol fun j => v j) k

private theorem norm_h4Action (v : EuclideanSpace ℝ (Fin 4)) : ‖h4Action v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  simpa only [h4Action] using sum_sq_had4 (fun k => v k)

private theorem h4Action_mem_d4Lattice {v : EuclideanSpace ℝ (Fin 4)} (hv : v ∈ d4Lattice) :
    h4Action v ∈ d4Lattice := by
  rw [mem_d4Lattice_iff] at hv ⊢
  choose z hz using hv.1
  rcases hv.2 with ⟨s, hs⟩
  have hzsum : (z 0 + z 1 + z 2 + z 3 : ℝ) = 2 * s := by
    simpa only [Fin.sum_univ_four, hz] using hs
  refine ⟨fun k => ?_, ⟨z 0, ?_⟩⟩
  · fin_cases k
    · exact ⟨s, by simp [h4Action, had4, hz 0, hz 1, hz 2, hz 3, hzsum]⟩
    · exact ⟨s - z 2 - z 3, by simp [h4Action, had4, hz 0, hz 1, hz 2, hz 3]; linarith⟩
    · exact ⟨s - z 1 - z 3, by simp [h4Action, had4, hz 0, hz 1, hz 2, hz 3]; linarith⟩
    · exact ⟨s - z 1 - z 2, by simp [h4Action, had4, hz 0, hz 1, hz 2, hz 3]; linarith⟩
  · simp only [Fin.sum_univ_four, h4Action, had4, hz 0]
    ring

private theorem d4Shell_perm {r : ℝ} (π : Equiv.Perm (Fin 4)) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ d4Shell r) : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ d4Shell r := by
  rw [mem_d4Shell_iff, mem_d4Lattice_iff] at hv ⊢
  refine ⟨⟨fun i => hv.1.1 (π.symm i), ?_⟩, ?_⟩
  · rcases hv.1.2 with ⟨s, hs⟩
    exact ⟨s, by
      simpa only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply] using
        (Fintype.sum_equiv π.symm _ _ fun _ => rfl).trans hs⟩
  · rw [LinearIsometryEquiv.norm_map, hv.2]

private theorem d4Shell_flipSign {r : ℝ} (σ : Fin 4 → Bool) {v : EuclideanSpace ℝ (Fin 4)}
    (hv : v ∈ d4Shell r) : flipSignVec σ v ∈ d4Shell r := by
  rw [mem_d4Shell_iff, mem_d4Lattice_iff] at hv ⊢
  choose z hz using hv.1.1
  rcases hv.1.2 with ⟨s, hs⟩
  refine ⟨⟨fun i => ?_, ?_⟩, (norm_flipSignVec σ v).trans hv.2⟩
  · cases hσ : σ i
    · exact ⟨z i, by simp only [flipSignVec_apply, hσ, signVal_false, one_mul, hz]⟩
    · exact ⟨-z i, by simp only [flipSignVec_apply, hσ, signVal_true, neg_one_mul, hz,
        Int.cast_neg]⟩
  · refine ⟨s - ∑ i : Fin 4, if σ i then z i else 0, ?_⟩
    have hdiff (i : Fin 4) :
        signVal (σ i) * v i = v i - 2 * ((if σ i then z i else 0 : ℤ) : ℝ) := by
      cases σ i
      · simp
      · simp only [signVal_true, neg_one_mul, ↓reduceIte, hz i]
        ring
    simp_rw [flipSignVec_apply, hdiff, Finset.sum_sub_distrib, hs, ← Finset.mul_sum,
      ← Int.cast_sum]
    push_cast
    ring

private theorem d4Shell_h4_relation {r : ℝ} :
    (∑ v ∈ d4Shell r, v 0 ^ 4) = 3 * ∑ v ∈ d4Shell r, v 0 ^ 2 * v 1 ^ 2 := by
  let w : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
  refine shell_deg4_relation_of_inv (by omega : 2 ≤ 4) h4Action
    (fun _ hv => by
      rw [mem_d4Shell_iff] at hv ⊢
      exact ⟨h4Action_mem_d4Lattice hv.1, (norm_h4Action _).trans hv.2⟩)
    h4Action_involutive h4Action_inner
    (sum_inner_four_of_fullSign_perm (S := d4Shell r) (by omega) d4Shell_perm d4Shell_flipSign)
    w ?_ ?_ ?_
  · ext k; fin_cases k
    · simp [h4Action, had4, w]; norm_num
    all_goals simp [h4Action, had4, w]
  · simp [w]; norm_num
  · simp [w, Fin.sum_univ_four]; norm_num

/-- Every nonempty sphere shell of `d4Lattice` of positive radius is a spherical `5`-design
(cf. [DelsarteGoethalsSeidel1977], [Venkov2001]). -/
theorem isSphericalDesign_d4Shell {r : ℝ} (hr : 0 < r) (hne : (d4Shell r).Nonempty) :
    IsSphericalDesign (d4Shell r) 5 := by
  have hsph : ∀ v ∈ d4Shell r, ‖v‖ = r := fun v hv => (mem_d4Shell_iff.1 hv).2
  have hanti : ∀ v ∈ d4Shell r, -v ∈ d4Shell r := fun v hv => by
    rw [mem_d4Shell_iff] at hv ⊢
    exact ⟨d4Lattice.neg_mem hv.1, (norm_neg v).trans hv.2⟩
  refine isSphericalDesign_iff_zonalMoments hne hr hsph |>.2 fun m hm u => ?_
  interval_cases m
  · simp [sphericalZonalCoeff]
  · exact shell_zonalMoment_odd hanti 0 u
  · exact shell_zonalMoment_two hsph d4Shell_perm (fun _ _ _ _ hv => d4Shell_flipSign _ hv)
      (by omega : 2 < 4) u
  · exact shell_zonalMoment_odd hanti 1 u
  · exact shell_zonalMoment_four (by omega : 2 ≤ 4) hsph d4Shell_perm u
      (sum_inner_four_of_fullSign_perm (S := d4Shell r) (by omega) d4Shell_perm d4Shell_flipSign u)
      (d4Shell_h4_relation (r := r))
  · exact shell_zonalMoment_odd hanti 2 u

/-- Minimal `24`-root shell of `D_4` (`± e_i ± e_j` for `0 ≤ i < j < 4`, norm `√2`). -/
noncomputable def d4Roots : Finset (EuclideanSpace ℝ (Fin 4)) := dTypeRoots 4 1

theorem d4Roots_card : d4Roots.card = 24 := by
  simpa only [d4Roots] using (dTypeRoots_card (d := 4) (c := 1) one_ne_zero).trans (by decide)

theorem d4Roots_eq_d4Shell : d4Roots = d4Shell (Real.sqrt 2) := by
  ext v
  rw [d4Roots, mem_d4Shell_iff, mem_d4Lattice_iff]
  constructor
  · rw [mem_dTypeRoots_iff]
    rintro ⟨i, j, hij, b₁, b₂, rfl⟩
    have hn : ‖dTypeVec i j (signVal b₁ * 1) (signVal b₂ * 1)‖ = Real.sqrt 2 := by
      simpa only [abs_one, mul_one] using norm_dTypeVec hij.ne (c := (1 : ℝ)) b₁ b₂
    refine ⟨⟨fun k => ⟨if k = i then (if b₁ then -1 else 1) else
        if k = j then (if b₂ then -1 else 1) else 0, by
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij.ne
      · cases b₁ <;> simp [dTypeVec, hki, hij.ne, signVal]
      · cases b₂ <;> simp [dTypeVec, hkj, hij.ne', signVal]
      · simp [dTypeVec, hki, hkj]⟩,
      ⟨(if b₁ then -1 else 1) + (if b₂ then -1 else 1) |> fun s =>
        if s = 2 then 1 else if s = -2 then -1 else 0, ?_⟩⟩, hn⟩
    · have hsum : (∑ k : Fin 4, (dTypeVec i j (signVal b₁ * 1)
          (signVal b₂ * 1)) k) = signVal b₁ + signVal b₂ := by
        simp only [dTypeVec, mul_one, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte]
      rw [hsum]
      cases b₁ <;> cases b₂ <;> norm_num
  · rintro ⟨hL, hn⟩
    exact mem_dTypeRoots_one_of_int_sq_eq_two hL.1 hn

/-- The first minimum of `d4Lattice` is `√2`. -/
theorem minimum_d4Lattice : ZLattice.minimum d4Lattice = Real.sqrt 2 := by
  have hv_mem : dTypeVec (0 : Fin 4) 1 1 1 ∈ d4Roots := by
    rw [d4Roots, mem_dTypeRoots_iff]
    exact ⟨0, 1, by decide, false, false, by simp⟩
  obtain ⟨hv_lat, hv_norm⟩ := mem_d4Shell_iff.1 (d4Roots_eq_d4Shell ▸ hv_mem)
  have hv_ne : dTypeVec (0 : Fin 4) 1 1 1 ≠ 0 := by
    rw [← norm_ne_zero_iff, hv_norm]
    exact (Real.sqrt_pos.2 (by norm_num)).ne'
  have hne_bot : d4Lattice ≠ ⊥ := fun h => hv_ne (by simpa [h] using hv_lat)
  exact le_antisymm
    ((ZLattice.minimum_le_norm hv_lat hv_ne).trans_eq hv_norm)
    ((ZLattice.le_minimum_iff hne_bot).2 fun _ hv hv0 =>
      sqrt_two_le_norm_of_mem_d4Lattice hv hv0)

/-- The `24`-root minimal shell of `D_4` is a spherical `5`-design. -/
theorem isSphericalDesign_d4Roots : IsSphericalDesign d4Roots 5 := by
  rw [d4Roots_eq_d4Shell]
  refine isSphericalDesign_d4Shell (Real.sqrt_pos.2 (by norm_num)) ?_
  rw [← d4Roots_eq_d4Shell, ← Finset.card_pos, d4Roots_card]
  omega

/-- The `24`-root minimal shell of `D_4` fails to be a spherical `6`-design
(first failing degree `t^* = 6`). -/
theorem not_isSphericalDesign_d4Roots_six : ¬ IsSphericalDesign d4Roots 6 := by
  intro h6
  let u : EuclideanSpace ℝ (Fin 4) := PiLp.single 2 0 (1 : ℝ)
  have hmom := (isSphericalDesign_iff_zonalMoments h6.1 (Real.sqrt_pos.2 (by norm_num))
    (fun v hv => (mem_d4Shell_iff.1 (d4Roots_eq_d4Shell ▸ hv)).2)).1 h6 6 (le_refl 6) u
  have hlhs : (∑ v ∈ d4Roots, inner ℝ u v ^ 6) = 12 := by
    rw [d4Roots]
    exact (sum_dTypeRoots_e0_pow_even (d := 4) (by decide : Even 6) (by omega)).trans (by norm_num)
  have hrhs : sphericalZonalCoeff 4 6 (Real.sqrt 2) * d4Roots.card * ‖u‖ ^ 6 = 15 := by
    rw [d4Roots_card]
    simp only [u, PiLp.norm_single, norm_one, one_pow, mul_one, sphericalZonalCoeff,
      show Even 6 by decide, ↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero,
      show Real.sqrt 2 ^ 6 = (Real.sqrt 2 ^ 2) ^ 3 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

end D4Lattice

section E8Lattice

/-- Finite sphere shell `{v ∈ e8Lattice | ‖v‖ = r}` for any radius `r : ℝ`. -/
noncomputable def e8Shell (r : ℝ) : Finset (EuclideanSpace ℝ (Fin 8)) :=
  open Classical in
  let B : ℤ := ⌈2 * r⌉
  ((Fintype.piFinset fun _ : Fin 8 => Finset.Icc (-B) B).image
    (fun z : Fin 8 → ℤ => WithLp.toLp 2 (fun i => (z i : ℝ) / 2))).filter
    fun v => v ∈ e8Lattice ∧ ‖v‖ = r

theorem mem_e8Shell_iff {r : ℝ} {v : EuclideanSpace ℝ (Fin 8)} :
    v ∈ e8Shell r ↔ v ∈ e8Lattice ∧ ‖v‖ = r := by
  classical
  simp only [e8Shell, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_Icc]
  constructor
  · rintro ⟨_, hv⟩; exact hv
  · rintro ⟨hL, hr⟩
    rcases hL with ⟨z, hz, hpar, h4⟩
    refine ⟨⟨z, fun i => ?_, ?_⟩, ⟨z, hz, hpar, h4⟩, hr⟩
    · exact Finset.mem_Icc.1 (int_mem_Icc_ceil_of_norm_eq (by norm_num) hr (z i) (hz i))
    · ext i; exact (hz i).symm

private noncomputable def h8Action (v : EuclideanSpace ℝ (Fin 8)) : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k : Fin 8 =>
    if hk : k.val < 4 then
      had4 (fun j : Fin 4 => v ⟨j.val, by omega⟩) ⟨k.val, hk⟩
    else
      had4 (fun j : Fin 4 => v ⟨j.val + 4, by omega⟩) ⟨k.val - 4, by omega⟩

private theorem sum_univ_eight_split (f : Fin 8 → ℝ) :
    ∑ k : Fin 8, f k = (∑ j : Fin 4, f ⟨j.val, by omega⟩) +
      ∑ j : Fin 4, f ⟨j.val + 4, by omega⟩ := by
  simp only [Fin.sum_univ_eight, Fin.sum_univ_four]
  norm_num; ring

private theorem h8Action_apply_lt (v : EuclideanSpace ℝ (Fin 8)) (j : Fin 4) :
    h8Action v ⟨j.val, by omega⟩ = had4 (fun k : Fin 4 => v ⟨k.val, by omega⟩) j := by
  fin_cases j <;> simp [h8Action]

private theorem h8Action_apply_ge (v : EuclideanSpace ℝ (Fin 8)) (j : Fin 4) :
    h8Action v ⟨j.val + 4, by omega⟩ = had4 (fun k : Fin 4 => v ⟨k.val + 4, by omega⟩) j := by
  fin_cases j <;> simp [h8Action]

private theorem h8Action_inner (u v : EuclideanSpace ℝ (Fin 8)) :
    inner ℝ (h8Action u) v = inner ℝ u (h8Action v) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [sum_univ_eight_split, sum_univ_eight_split]
  simp only [h8Action_apply_lt, h8Action_apply_ge]
  rw [dot_had4, dot_had4]

private theorem h8Action_involutive (v : EuclideanSpace ℝ (Fin 8)) : h8Action (h8Action v) = v := by
  ext k
  fin_cases k <;> simp [h8Action, had4] <;> ring

private theorem norm_h8Action (v : EuclideanSpace ℝ (Fin 8)) : ‖h8Action v‖ = ‖v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq]
  rw [sum_univ_eight_split, sum_univ_eight_split]
  simp_rw [h8Action_apply_lt, h8Action_apply_ge, sum_sq_had4]

private theorem h8Action_mem_e8Lattice {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Lattice) :
    h8Action v ∈ e8Lattice := by
  rcases hv with ⟨y, hy, hpar, ⟨q, hq⟩⟩
  obtain ⟨p, a, hap⟩ : ∃ p : ℤ, ∃ a : Fin 8 → ℤ, ∀ i, y i = 2 * a i + p := by
    rcases hpar with h | h
    · choose a ha using h
      exact ⟨0, a, fun i => by linarith [ha i]⟩
    · choose a ha using h
      exact ⟨1, a, ha⟩
  let y' : Fin 8 → ℤ := fun k => match k with
    | ⟨0, _⟩ => a 0 + a 1 + a 2 + a 3 + 2 * p
    | ⟨1, _⟩ => a 0 + a 1 - a 2 - a 3
    | ⟨2, _⟩ => a 0 - a 1 + a 2 - a 3
    | ⟨3, _⟩ => a 0 - a 1 - a 2 + a 3
    | ⟨4, _⟩ => a 4 + a 5 + a 6 + a 7 + 2 * p
    | ⟨5, _⟩ => a 4 + a 5 - a 6 - a 7
    | ⟨6, _⟩ => a 4 - a 5 + a 6 - a 7
    | ⟨7, _⟩ => a 4 - a 5 - a 6 + a 7
  have hasum : ∑ i : Fin 8, a i = 2 * (q - 2 * p) := by
    simp_rw [hap, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hq
    norm_num at hq
    linarith
  have ha4567 : a 4 + a 5 + a 6 + a 7 = 2 * (q - 2 * p) - (a 0 + a 1 + a 2 + a 3) := by
    simp only [Fin.sum_univ_eight] at hasum
    linarith
  have hv : ∀ i, v i = (a i : ℝ) + (p : ℝ) / 2 := fun i => by
    rw [hy i, hap i]; push_cast; ring
  refine ⟨y', ?_, ?_, ⟨a 0 + a 4 + p, ?_⟩⟩
  · intro k; fin_cases k <;> simp [h8Action, had4, y', hv] <;> ring
  · rcases Int.even_or_odd (a 0 + a 1 + a 2 + a 3) with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inl fun k => by rw [Int.even_iff]; fin_cases k <;> dsimp only [y'] <;> omega
    · exact Or.inr fun k => by rw [Int.odd_iff]; fin_cases k <;> dsimp only [y'] <;> omega
  · simp only [Fin.sum_univ_eight]
    dsimp only [y']
    ring

private theorem e8Shell_perm {r : ℝ} (π : Equiv.Perm (Fin 8)) {v : EuclideanSpace ℝ (Fin 8)}
    (hv : v ∈ e8Shell r) : LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ π v ∈ e8Shell r := by
  rw [mem_e8Shell_iff] at hv ⊢
  rcases hv with ⟨⟨y, hy, hpar, h4⟩, hnr⟩
  refine ⟨⟨fun i => y (π.symm i), fun i => by
      simpa only [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft'_apply] using
        hy (π.symm i),
      ?_, ?_⟩, ?_⟩
  · rcases hpar with h | h
    · exact Or.inl fun i => h (π.symm i)
    · exact Or.inr fun i => h (π.symm i)
  · simpa only [Fintype.sum_equiv π.symm _ _ fun _ => rfl] using h4
  · rw [LinearIsometryEquiv.norm_map, hnr]

private theorem e8Shell_evenFlip {r : ℝ} (σ : Fin 8 → Bool)
    (hσ : (Finset.univ.filter fun k => σ k).card % 2 = 0)
    {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Shell r) :
    flipSignVec σ v ∈ e8Shell r := by
  rw [mem_e8Shell_iff] at hv ⊢
  rcases hv with ⟨⟨y, hy, hpar, ⟨q, hq⟩⟩, hnr⟩
  let y' : Fin 8 → ℤ := fun i => if σ i then -y i else y i
  refine ⟨⟨y', fun i => ?_, ?_, ?_⟩, (norm_flipSignVec σ v).trans hnr⟩
  · cases h : σ i <;> simp [flipSignVec_apply, y', h, hy i, neg_div]
  · rcases hpar with h | h
    · exact Or.inl fun i => by cases hi : σ i <;> simp [y', hi, h i]
    · exact Or.inr fun i => by
        cases hi : σ i
        · simp only [y', hi, Bool.false_eq_true, ↓reduceIte]; exact h i
        · simp only [y', hi, ↓reduceIte]; exact (h i).neg
  · have hsum_y' : (∑ i : Fin 8, y' i) = 4 * q - 2 * ∑ i : Fin 8, if σ i then y i else 0 := by
      have hy' (i : Fin 8) : y' i = y i - 2 * if σ i then y i else 0 := by
        cases hi : σ i
        · simp [y', hi]
        · simp only [y', hi, ↓reduceIte]
          ring
      simp_rw [hy', Finset.sum_sub_distrib, hq, ← Finset.mul_sum]
    suffices h2 : 2 ∣ ∑ i : Fin 8, if σ i then y i else 0 by
      rcases h2 with ⟨k, hk⟩
      exact ⟨q - k, by linarith⟩
    rcases hpar with h | h
    · exact Finset.dvd_sum fun i _ => by
        split_ifs
        · exact even_iff_two_dvd.mp (h i)
        · exact dvd_zero 2
    · have h2sub : (2 : ℤ) ∣ ∑ i : Fin 8, if σ i then y i - 1 else 0 :=
        Finset.dvd_sum fun i _ => by
          split_ifs
          · obtain ⟨k, hk⟩ := h i
            exact ⟨k, by omega⟩
          · exact dvd_zero 2
      have h2card : (2 : ℤ) ∣ ∑ i : Fin 8, if σ i then (1 : ℤ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        exact ⟨((Finset.univ.filter fun i => σ i).card / 2 : ℕ), by omega⟩
      have hsplit : (∑ i : Fin 8, if σ i then y i else 0) =
          (∑ i : Fin 8, if σ i then y i - 1 else 0) + ∑ i : Fin 8, if σ i then (1 : ℤ) else 0 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      exact hsplit ▸ dvd_add h2sub h2card

private theorem e8Shell_h8Action {r : ℝ} {v : EuclideanSpace ℝ (Fin 8)} (hv : v ∈ e8Shell r) :
    h8Action v ∈ e8Shell r := by
  rw [mem_e8Shell_iff] at hv ⊢
  exact ⟨h8Action_mem_e8Lattice hv.1, (norm_h8Action v).trans hv.2⟩

private noncomputable def w48 : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 fun k : Fin 8 => if Fin.val k < 4 then (1 / 2 : ℝ) else 0

private theorem h8Action_w48_eq_e0 : h8Action w48 = PiLp.single 2 0 (1 : ℝ) := by
  ext k; fin_cases k
  · simp [h8Action, had4, w48]; norm_num
  all_goals simp [h8Action, had4, w48]

private theorem e8Shell_h8_deg4_relation {r : ℝ} :
    (∑ v ∈ e8Shell r, v 0 ^ 4) = 3 * ∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 := by
  refine shell_deg4_relation_of_inv (by omega : 2 ≤ 8) h8Action
    (fun _ hv => e8Shell_h8Action hv) h8Action_involutive h8Action_inner
    (sum_inner_four_of_evenSign_perm (S := e8Shell r) (by omega) e8Shell_perm e8Shell_evenFlip)
    w48 h8Action_w48_eq_e0 ?_ ?_
  · simp [w48, Fin.sum_univ_eight]; norm_num
  · simp [w48, Fin.sum_univ_eight]; norm_num

private theorem e8Shell_h8_deg6_relations {r : ℝ} :
    (∑ v ∈ e8Shell r, v 0 ^ 4 * v 1 ^ 2) =
      3 * (∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) ∧
    (∑ v ∈ e8Shell r, v 0 ^ 6) =
      15 * (∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) := by
  have h6 := sum_inner_six_of_evenSign_perm (S := e8Shell r) (by omega : 6 < 8)
    e8Shell_perm e8Shell_evenFlip
  have hrel₁ := sum_inner_pow_eq_of_selfAdj_inv (S := e8Shell r) h8Action
    (fun _ hv => e8Shell_h8Action hv) h8Action_involutive h8Action_inner 6 w48
  let e₀ : EuclideanSpace ℝ (Fin 8) := PiLp.single 2 0 (1 : ℝ)
  rw [h8Action_w48_eq_e0, h6 e₀, h6 w48] at hrel₁
  have hp_w1 : (∑ i : Fin 8, w48 i ^ 2) = 1 ∧ (∑ i : Fin 8, w48 i ^ 4) = 1 / 4 ∧
      (∑ i : Fin 8, w48 i ^ 6) = 1 / 16 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [w48, Fin.sum_univ_eight] <;> norm_num
  have hp_hw1 : (∑ i : Fin 8, e₀ i ^ 2) = 1 ∧ (∑ i : Fin 8, e₀ i ^ 4) = 1 ∧
      (∑ i : Fin 8, e₀ i ^ 6) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [e₀]
  let w₂ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun _ => (1 / 2 : ℝ)
  let e₀₄ : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun k : Fin 8 =>
    (if k = 0 then (1 : ℝ) else 0) + (if k = 4 then 1 else 0)
  have hw₂ : h8Action w₂ = e₀₄ := by
    ext k; fin_cases k <;> simp [h8Action, had4, w₂, e₀₄] <;> norm_num
  have hrel₂ := sum_inner_pow_eq_of_selfAdj_inv (S := e8Shell r) h8Action
    (fun _ hv => e8Shell_h8Action hv) h8Action_involutive h8Action_inner 6 w₂
  rw [hw₂, h6 e₀₄, h6 w₂] at hrel₂
  have hp_w2 : (∑ i : Fin 8, w₂ i ^ 2) = 2 ∧ (∑ i : Fin 8, w₂ i ^ 4) = 1 / 2 ∧
      (∑ i : Fin 8, w₂ i ^ 6) = 1 / 8 := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp only [w₂, Fin.sum_univ_eight]; norm_num)
  have hp_hw2 : (∑ i : Fin 8, e₀₄ i ^ 2) = 2 ∧ (∑ i : Fin 8, e₀₄ i ^ 4) = 2 ∧
      (∑ i : Fin 8, e₀₄ i ^ 6) = 2 := by
    refine ⟨?_, ?_, ?_⟩ <;> (simp [e₀₄, Fin.sum_univ_eight]; norm_num)
  dsimp only at hrel₁ hrel₂
  have h0 : (⟨0, by omega⟩ : Fin 8) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 8) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 8) = 2 := rfl
  simp only [h0, h1, h2] at hrel₁ hrel₂
  simp only [hp_w1.1, hp_w1.2.1, hp_w1.2.2, hp_hw1.1, hp_hw1.2.1, hp_hw1.2.2] at hrel₁
  simp only [hp_w2.1, hp_w2.2.1, hp_w2.2.2, hp_hw2.1, hp_hw2.2.1, hp_hw2.2.2] at hrel₂
  constructor <;> linarith

private theorem e8Shell_norm6_sum {r : ℝ} (hsph : ∀ v ∈ e8Shell r, ‖v‖ = r) :
    (∑ v ∈ e8Shell r, v 0 ^ 2 * v 1 ^ 2 * v 2 ^ 2) = r ^ 6 / 960 * (e8Shell r).card := by
  let ones : EuclideanSpace ℝ (Fin 8) := WithLp.toLp 2 fun _ => (1 : ℝ)
  have hhp3 := sum_inner_six_hp3 (d := 8) (S := e8Shell r) (by omega) e8Shell_perm ones
  have hlhs : (∑ v ∈ e8Shell r, (∑ i : Fin 8, ones i ^ 2 * v i ^ 2) ^ 3) =
      r ^ 6 * (e8Shell r).card := by
    have hv : ∀ v ∈ e8Shell r, (∑ i : Fin 8, ones i ^ 2 * v i ^ 2) ^ 3 = r ^ 6 := fun v hv => by
      simp only [ones, one_pow, one_mul, ← EuclideanSpace.real_norm_sq_eq, hsph v hv]; ring
    rw [Finset.sum_congr rfl hv, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hones : (∑ i : Fin 8, ones i ^ 2) = 8 ∧ (∑ i : Fin 8, ones i ^ 4) = 8 ∧
      (∑ i : Fin 8, ones i ^ 6) = 8 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [ones]
  obtain ⟨hE, hD⟩ := e8Shell_h8_deg6_relations (r := r)
  have h0 : (⟨0, by omega⟩ : Fin 8) = 0 := rfl
  have h1 : (⟨1, by omega⟩ : Fin 8) = 1 := rfl
  have h2 : (⟨2, by omega⟩ : Fin 8) = 2 := rfl
  rw [hlhs, hones.1, hones.2.1, hones.2.2, h0, h1, h2] at hhp3
  change r ^ 6 * (e8Shell r).card = _ at hhp3
  linarith

/-- Every nonempty sphere shell of `e8Lattice` of positive radius is a spherical `7`-design
(cf. [DelsarteGoethalsSeidel1977], [Venkov2001]). -/
theorem isSphericalDesign_e8Shell {r : ℝ} (hr : 0 < r) (hne : (e8Shell r).Nonempty) :
    IsSphericalDesign (e8Shell r) 7 := by
  have hsph : ∀ v ∈ e8Shell r, ‖v‖ = r := fun v hv => (mem_e8Shell_iff.1 hv).2
  have hanti : ∀ v ∈ e8Shell r, -v ∈ e8Shell r := fun v hv => by
    rw [mem_e8Shell_iff] at hv ⊢
    exact ⟨e8Lattice.neg_mem hv.1, (norm_neg v).trans hv.2⟩
  refine isSphericalDesign_iff_zonalMoments hne hr hsph |>.2 fun m hm u => ?_
  interval_cases m
  · simp [sphericalZonalCoeff]
  · exact shell_zonalMoment_odd hanti 0 u
  · exact shell_zonalMoment_two hsph e8Shell_perm (fun i j hij _ hv => e8Shell_evenFlip _ (by
      have hc : (Finset.univ.filter fun k : Fin 8 => decide (k = i ∨ k = j)) = {i, j} := by
        ext k; simp
      rw [hc, Finset.card_pair hij]) hv) (by omega : 2 < 8) u
  · exact shell_zonalMoment_odd hanti 1 u
  · exact shell_zonalMoment_four (by omega : 2 ≤ 8) hsph e8Shell_perm u
      (sum_inner_four_of_evenSign_perm (S := e8Shell r) (by omega) e8Shell_perm e8Shell_evenFlip u)
      (e8Shell_h8_deg4_relation (r := r))
  · exact shell_zonalMoment_odd hanti 2 u
  · have hsc : sphericalZonalCoeff 8 6 r = r ^ 6 / 64 := by
      simp only [sphericalZonalCoeff, show Even 6 by decide, ↓reduceIte,
        Finset.prod_range_succ, Finset.prod_range_zero]
      norm_num
      ring
    obtain ⟨hE, hD⟩ := e8Shell_h8_deg6_relations (r := r)
    rw [sum_inner_six_of_evenSign_perm (S := e8Shell r) (by omega : 6 < 8)
      e8Shell_perm e8Shell_evenFlip u]
    dsimp only
    change _ = _
    rw [show (⟨0, by omega⟩ : Fin 8) = 0 from rfl, show (⟨1, by omega⟩ : Fin 8) = 1 from rfl,
      show (⟨2, by omega⟩ : Fin 8) = 2 from rfl, hE, hD, e8Shell_norm6_sum hsph,
      ← EuclideanSpace.real_norm_sq_eq u, hsc]
    ring
  · exact shell_zonalMoment_odd hanti 3 u

/-- The canonical `240`-root minimal shell `e8Roots` equals the norm-`√2` shell `e8Shell (√2)`. -/
theorem e8Roots_eq_e8Shell : e8Roots = e8Shell (Real.sqrt 2) := by
  ext v
  rw [mem_e8Shell_iff, mem_e8Roots_iff]
  refine and_congr_right fun _ => ?_
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]

/-- The `240`-root minimal shell of `E_8` is a spherical `7`-design. -/
theorem isSphericalDesign_e8Roots : IsSphericalDesign e8Roots 7 := by
  rw [e8Roots_eq_e8Shell]
  refine isSphericalDesign_e8Shell (Real.sqrt_pos.2 (by norm_num)) ?_
  rw [← e8Roots_eq_e8Shell, ← Finset.card_pos, card_e8Roots]
  omega

private theorem dTypeVec_not_bool_eq (i j : Fin 8) (hij : i ≠ j) (s₁ s₂ : Bool) :
    dTypeVec i j (signVal (!s₁) * 1) (signVal (!s₂) * 1) =
      WithLp.toLp 2 (fun k : Fin 8 =>
        if k = i then (if s₁ then (1 : ℝ) else -1)
        else if k = j then (if s₂ then 1 else -1) else 0) := by
  ext k
  by_cases hki : k = i
  · subst hki; cases s₁ <;> simp [dTypeVec, hij, signVal]
  · by_cases hkj : k = j
    · subst hkj; cases s₂ <;> simp [dTypeVec, hij.symm, signVal]
    · simp [dTypeVec, hki, hkj]

private theorem e8IntRoots_eq_dTypeRoots : e8IntRoots = dTypeRoots 8 1 := by
  ext x
  rw [mem_e8IntRoots_iff, mem_dTypeRoots_iff]
  constructor
  · rintro ⟨i, j, hij, s₁, s₂, rfl⟩
    exact ⟨i, j, hij, !s₁, !s₂, (dTypeVec_not_bool_eq i j hij.ne s₁ s₂).symm⟩
  · rintro ⟨i, j, hij, b₁, b₂, rfl⟩
    refine ⟨i, j, hij, !b₁, !b₂, ?_⟩
    simpa only [Bool.not_not] using dTypeVec_not_bool_eq i j hij.ne (!b₁) (!b₂)

private theorem sum_e8HalfRoots_e0_pow_eight :
    (∑ v ∈ e8HalfRoots,
      inner ℝ (PiLp.single 2 (0 : Fin 8) (1 : ℝ) : EuclideanSpace ℝ (Fin 8)) v ^ 8) =
      1 / 2 := by
  let u : EuclideanSpace ℝ (Fin 8) := PiLp.single 2 0 (1 : ℝ)
  have hterm : ∀ v ∈ e8HalfRoots, inner ℝ u v ^ 8 = (1 / 256 : ℝ) := fun v hv => by
    rcases mem_e8HalfRoots_iff.1 hv with ⟨σ, _, rfl⟩
    have hin : inner ℝ u (WithLp.toLp 2 fun k => if σ k then (-1 / 2 : ℝ) else 1 / 2) =
        if σ 0 then (-1 / 2 : ℝ) else 1 / 2 := by
      simp [u, PiLp.inner_apply, RCLike.inner_apply, PiLp.single_apply]
    rw [hin]
    cases σ 0 <;> norm_num
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, card_e8HalfRoots, nsmul_eq_mul]
  norm_num

/-- The `240`-root minimal shell of `E_8` fails to be a spherical `8`-design
(first failing degree `t^* = 8`). -/
theorem not_isSphericalDesign_e8Roots_eight : ¬ IsSphericalDesign e8Roots 8 := by
  classical
  intro h8
  let u : EuclideanSpace ℝ (Fin 8) := PiLp.single 2 0 (1 : ℝ)
  have hmom := (isSphericalDesign_iff_zonalMoments h8.1 (Real.sqrt_pos.2 (by norm_num))
    (fun v hv => (mem_e8Shell_iff.1 (e8Roots_eq_e8Shell ▸ hv)).2)).1 h8 8 (le_refl 8) u
  have hlhs : (∑ v ∈ e8Roots, inner ℝ u v ^ 8) = 57 / 2 := by
    rw [e8Roots_eq_union, Finset.sum_union disjoint_e8IntRoots_e8HalfRoots,
      e8IntRoots_eq_dTypeRoots,
      sum_dTypeRoots_e0_pow_even (d := 8) (by decide : Even 8) (by omega),
      sum_e8HalfRoots_e0_pow_eight]
    norm_num
  have hrhs : sphericalZonalCoeff 8 8 (Real.sqrt 2) * e8Roots.card * ‖u‖ ^ 8 = 30 := by
    rw [card_e8Roots]
    simp only [u, PiLp.norm_single, norm_one, one_pow, mul_one, sphericalZonalCoeff,
      show Even 8 by decide, ↓reduceIte, Finset.prod_range_succ, Finset.prod_range_zero,
      show Real.sqrt 2 ^ 8 = (Real.sqrt 2 ^ 2) ^ 4 by ring,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  linarith

end E8Lattice

section Witnesses

private example : (PiLp.single 2 (0 : Fin 4) (1 : ℝ) : EuclideanSpace ℝ (Fin 4)) ∉ d4Lattice := by
  intro hmem
  rcases (mem_d4Lattice_iff.1 hmem).2 with ⟨s, hs⟩
  simp only [PiLp.single_apply, Fin.sum_univ_four, ↓reduceIte, Fin.isValue] at hs
  have h1 : ((1 : ℤ) : ℝ) = ((2 * s : ℤ) : ℝ) := by simpa using hs
  have h1' : (1 : ℤ) = 2 * s := Int.cast_injective h1
  omega

private theorem twoBasisZero_mem_d4Shell_two :
    (PiLp.single 2 (0 : Fin 4) (2 : ℝ) : EuclideanSpace ℝ (Fin 4)) ∈ d4Shell 2 := by
  rw [mem_d4Shell_iff, mem_d4Lattice_iff]
  refine ⟨⟨fun k => ⟨if k = 0 then 2 else 0, by simp [PiLp.single_apply]⟩,
      ⟨1, by simp [PiLp.single_apply]⟩⟩, ?_⟩
  simp [PiLp.norm_single]

private example : IsSphericalDesign (d4Shell 2) 5 :=
  isSphericalDesign_d4Shell two_pos ⟨_, twoBasisZero_mem_d4Shell_two⟩

private example :
    let S := e8Roots.image ((1 / Real.sqrt 2) • ·)
    (∑ v ∈ S, (v 0 + v 1) ^ 4) = 36 := by
  intro S
  have hc : (0 : ℝ) < 1 / Real.sqrt 2 := one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))
  have hS : IsSphericalDesign S 7 :=
    (isSphericalDesign_image_smul_iff hc.ne').mpr isSphericalDesign_e8Roots
  have hne : S.Nonempty := hS.1
  have hsph : ∀ v ∈ S, ‖v‖ = 1 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨w, hw, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg hc.le, (mem_e8Shell_iff.1 (e8Roots_eq_e8Shell ▸ hw)).2]
    exact one_div_mul_cancel (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hcard : S.card = 240 := by
    rw [Finset.card_image_of_injective _ (smul_right_injective _ hc.ne'), card_e8Roots]
  let u : EuclideanSpace ℝ (Fin 8) := dTypeVec (0 : Fin 8) 1 (signVal false * 1)
    (signVal false * 1)
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  have hmom := (isSphericalDesign_iff_zonalMoments hne one_pos hsph).1 hS 4 (by norm_num) u
  have hinner : ∀ v : EuclideanSpace ℝ (Fin 8), v 0 + v 1 = inner ℝ u v := fun v => by
    dsimp only [u]
    rw [real_inner_comm, inner_dTypeVec v]
    simp [signVal_false]
  have hu4 : ‖u‖ ^ 4 = 4 := by
    have hu : ‖u‖ = Real.sqrt 2 := by
      simpa only [u, abs_one, mul_one] using norm_dTypeVec h01 (c := (1 : ℝ)) false false
    rw [hu, show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [Finset.sum_congr rfl fun v _ => by rw [hinner v], hmom, hcard, hu4]
  simp only [sphericalZonalCoeff, show Even 4 by decide, ↓reduceIte, Finset.prod_range_succ,
    Finset.prod_range_zero]
  norm_num

end Witnesses

end Cslib.ForMathlib.ZLattice
