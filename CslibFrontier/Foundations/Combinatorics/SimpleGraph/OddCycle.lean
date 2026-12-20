/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/LovaszTheta.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.LovaszTheta
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# The Lovász theta function of odd cycles

For odd `n ≥ 3`, put `c = cos (π / n)`. Lovász computed the theta function of the cycle `Cₙ`
and of its complement [Lovasz1979Shannon]:
`ϑ(Cₙ) = n c / (1 + c)` and `ϑ(Cₙᶜ) = (1 + c) / c`. We follow the elementary proof in Knuth's notes
[Knuth1994, §22], which needs no semidefinite duality:

* an *umbrella* in `ℝ³` ([Knuth1994, §22, (22.2)–(22.5)]) is an orthonormal representation of `Cₙᶜ`
  with handle value `c / (1 + c)`, so `ϑ(Cₙᶜ) ≤ (1 + c) / c`;
* a *Fourier* representation of `Cₙ` with weights `β k = (1 + cos (2πk/n) / c) / n`
  ([Knuth1994, §22, (22.6)–(22.9)], with the frequencies reindexed) has handle value
  `β 0 = (1 + c) / (n c)`, so `ϑ(Cₙ) ≤ n c / (1 + c)`;
* the product of the two bounds is `n`, while `n ≤ ϑ(G) ϑ(Gᶜ)` holds for every finite graph
  (`SimpleGraph.natCard_le_lovaszTheta_mul_lovaszTheta_compl`, [Knuth1994, §23, (23.2)]), so both
  bounds are equalities.

Our Fourier vectors use the frequencies `2πk/n` and have `2n` real coordinates; Knuth uses the
angle `π(n - 1)/n` and `2n - 1` coordinates. The two choices differ by a permutation of the
frequencies (and one coordinate that is identically zero), so the Gram matrices agree.

For `n = 3` the formula gives `ϑ(K₃) = 1`, and for `n = 5` it gives `√5`, recovering
`Cslib.ForMathlib.SimpleGraph.lovaszTheta_cycleGraph_five`. For odd `n ≥ 7` it gives the upper
bound `Θ(Cₙ) ≤ ϑ(Cₙ)`, for instance `Θ(C₇) ≤ ϑ(C₇) ≈ 3.32`. The exact value of `Θ(C₇)` is open.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.oddCycleComplUmbrella`: the umbrella representation of `Cₙᶜ` in
  `ℝ³`.
* `Cslib.ForMathlib.SimpleGraph.oddCycleWeight`, `Cslib.ForMathlib.SimpleGraph.oddCycleFourier`:
  the Fourier representation of `Cₙ`.

## Main results

* `Cslib.ForMathlib.SimpleGraph.isOrthonormalRepresentation_oddCycleComplUmbrella`:
  `oddCycleComplUmbrella n` represents `Cₙᶜ`.
* `Cslib.ForMathlib.SimpleGraph.isOrthonormalRepresentation_oddCycleFourier`: `oddCycleFourier n`
  represents `Cₙ`.
* `Cslib.ForMathlib.SimpleGraph.lovaszTheta_cycleGraph_of_odd`:
  `ϑ(Cₙ) = n cos (π/n) / (1 + cos (π/n))`.
* `Cslib.ForMathlib.SimpleGraph.lovaszTheta_compl_cycleGraph_of_odd`:
  `ϑ(Cₙᶜ) = (1 + cos (π/n)) / cos (π/n)`.
* `Cslib.ForMathlib.SimpleGraph.lovaszTheta_cycleGraph_mul_compl_of_odd`: `ϑ(Cₙ) ϑ(Cₙᶜ) = n`.
* `Cslib.ForMathlib.SimpleGraph.shannonCapacity_cycleGraph_le_of_odd`:
  `Θ(Cₙ) ≤ n cos (π/n) / (1 + cos (π/n))`.

## References

* [D. E. Knuth, *The sandwich theorem*][Knuth1994]
* [L. Lovász, *On the Shannon capacity of a graph*][Lovasz1979Shannon]
-/

public section

open Finset Real SimpleGraph
open scoped RealInnerProductSpace

namespace Cslib.ForMathlib.SimpleGraph

private theorem not_dvd_of_abs_lt {n : ℕ} {x : ℤ} (h0 : x ≠ 0) (h1 : -(n : ℤ) < x)
    (h2 : x < n) : ¬(n : ℤ) ∣ x :=
  fun hd => h0 (Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨h1, h2⟩))

/-- Adjacency in `Cₙ` (`n ≥ 2`) in terms of divisibility of the integer difference `u - v`. -/
private theorem cycleGraph_adj_iff_dvd {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    (cycleGraph n).Adj u v ↔
      (n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) - 1 ∨ (n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) + 1 := by
  have key (a b : Fin n) : (a - b).val = 1 ↔ (n : ℤ) ∣ ((a : ℕ) : ℤ) - (b : ℕ) - 1 := by
    have hdiff : (n : ℤ) ∣ ((a - b).val : ℤ) - 1 - (((a : ℕ) : ℤ) - (b : ℕ) - 1) := by
      rcases le_or_gt b.val a.val with h | h
      · rw [Fin.coe_sub_iff_le.2 h]
        exact ⟨0, by omega⟩
      · rw [Fin.coe_sub_iff_lt.2 h]
        have := b.isLt
        exact ⟨1, by omega⟩
    rw [← dvd_iff_dvd_of_dvd_sub hdiff]
    refine ⟨fun h => ⟨0, by omega⟩, fun hd => ?_⟩
    have := (a - b).isLt
    have := Int.eq_zero_of_abs_lt_dvd hd (abs_lt.2 ⟨by omega, by omega⟩)
    omega
  rw [cycleGraph_adj', key, key, ← dvd_neg (b := ((v : ℕ) : ℤ) - (u : ℕ) - 1),
    show -(((v : ℕ) : ℤ) - (u : ℕ) - 1) = ((u : ℕ) : ℤ) - (v : ℕ) + 1 by ring]

private theorem cos_pi_div_pos {n : ℕ} (hn : 3 ≤ n) : 0 < cos (π / n) :=
  cos_pos_of_mem_Ioo ⟨by linarith [div_pos pi_pos (show (0 : ℝ) < n by positivity), pi_pos],
    div_lt_div_of_pos_left pi_pos two_pos (by exact_mod_cast (by omega : 2 < n))⟩

/-! ### The umbrella for the complement of an odd cycle -/

/-- The umbrella representation of `Cₙᶜ` in `ℝ³` [Knuth1994, §22, (22.2)]: unit vectors whose
azimuths around the handle `(1, 0, 0)` advance by `π - π/n`. -/
noncomputable def oddCycleComplUmbrella (n : ℕ) (v : Fin n) : EuclideanSpace ℝ (Fin 3) :=
  !₂[√(cos (π / n) / (1 + cos (π / n))),
    √(1 / (1 + cos (π / n))) * cos ((π - π / n) * (v : ℕ)),
    √(1 / (1 + cos (π / n))) * sin ((π - π / n) * (v : ℕ))]

/-- Inner product of two umbrella vectors for `Cₙᶜ` ([Knuth1994, §22, (22.3)]). -/
theorem inner_oddCycleComplUmbrella {n : ℕ} (hn : 3 ≤ n) (u v : Fin n) :
    ⟪oddCycleComplUmbrella n u, oddCycleComplUmbrella n v⟫ =
      cos (π / n) / (1 + cos (π / n)) +
        1 / (1 + cos (π / n)) * cos ((π - π / n) * (u : ℕ) - (π - π / n) * (v : ℕ)) := by
  have hc := cos_pi_div_pos hn
  rw [cos_sub]
  simp only [oddCycleComplUmbrella, PiLp.inner_apply, Fin.sum_univ_three, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, RCLike.inner_apply, conj_trivial]
  linear_combination
    Real.mul_self_sqrt (show 0 ≤ cos (π / n) / (1 + cos (π / n)) by positivity) +
      (cos ((π - π / n) * (u : ℕ)) * cos ((π - π / n) * (v : ℕ)) +
        sin ((π - π / n) * (u : ℕ)) * sin ((π - π / n) * (v : ℕ))) *
        Real.mul_self_sqrt (show 0 ≤ 1 / (1 + cos (π / n)) by positivity)

private theorem norm_oddCycleComplUmbrella {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ‖oddCycleComplUmbrella n v‖ = 1 := by
  have hc := cos_pi_div_pos hn
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_
  rw [← real_inner_self_eq_norm_sq, inner_oddCycleComplUmbrella hn, sub_self, cos_zero]
  field_simp
  ring

private theorem cos_oddCycle_step {m : ℕ} {j : ℤ}
    (h : ((2 * m + 1 : ℕ) : ℤ) ∣ j - 1 ∨ ((2 * m + 1 : ℕ) : ℤ) ∣ j + 1) :
    cos ((π - π / ((2 * m + 1 : ℕ) : ℝ)) * j) = -cos (π / ((2 * m + 1 : ℕ) : ℝ)) := by
  wlog hsub : ((2 * m + 1 : ℕ) : ℤ) ∣ j - 1 generalizing j
  · have hadd : ((2 * m + 1 : ℕ) : ℤ) ∣ (-j) - 1 := by
      simpa [sub_eq_add_neg, neg_add, add_comm] using dvd_neg.2 (h.resolve_left hsub)
    simpa [mul_neg, cos_neg] using this (Or.inl hadd) hadd
  obtain ⟨q, hq⟩ := hsub
  have hj : (j : ℝ) = (2 * m + 1) * q + 1 := by cast_linarith
  rw [← cos_pi_sub, ← cos_add_int_mul_two_pi (π - _) (m * q)]
  congr 1
  rw [hj]
  push_cast
  field_simp
  ring

private theorem inner_oddCycleComplUmbrella_eq_zero {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n)
    {u v : Fin n} (hne : u ≠ v) (hadj : ¬(cycleGraph n)ᶜ.Adj u v) :
    ⟪oddCycleComplUmbrella n u, oddCycleComplUmbrella n v⟫ = 0 := by
  obtain ⟨m, rfl⟩ := hodd
  have hc := cos_pi_div_pos hn
  have hA : (cycleGraph (2 * m + 1)).Adj u v := not_not.mp fun h => hadj ⟨hne, h⟩
  rw [inner_oddCycleComplUmbrella hn, ← mul_sub, ← Int.cast_natCast (u : ℕ),
    ← Int.cast_natCast (v : ℕ), ← Int.cast_sub,
    cos_oddCycle_step ((cycleGraph_adj_iff_dvd (by omega)).1 hA)]
  field_simp
  ring

/-- `oddCycleComplUmbrella n` is an orthonormal representation of `Cₙᶜ` for odd `n ≥ 3`
([Knuth1994, §22, (22.2)–(22.5)]). -/
theorem isOrthonormalRepresentation_oddCycleComplUmbrella {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    (cycleGraph n)ᶜ.IsOrthonormalRepresentation (oddCycleComplUmbrella n) :=
  ⟨norm_oddCycleComplUmbrella hn, fun _ _ => inner_oddCycleComplUmbrella_eq_zero hodd hn⟩

private theorem lovaszTheta_compl_cycleGraph_le {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    lovaszTheta (cycleGraph n)ᶜ ≤ (1 + cos (π / n)) / cos (π / n) := by
  have hc := cos_pi_div_pos hn
  refine lovaszTheta_le_of_rep (isOrthonormalRepresentation_oddCycleComplUmbrella hodd hn)
    (c := EuclideanSpace.single 0 1) (by simp) (by positivity) fun v => ?_
  simp only [EuclideanSpace.inner_single_left, oddCycleComplUmbrella, Fin.isValue,
    Matrix.cons_val_zero, map_one, one_mul,
    Real.sq_sqrt (show 0 ≤ cos (π / n) / (1 + cos (π / n)) by positivity)]
  field_simp
  rfl

/-! ### The Fourier representation of an odd cycle -/

/-- `∑_{k < n} cos (2π j k / n)` is `n` if `n ∣ j` and `0` otherwise. -/
private theorem sum_range_cos_two_pi_mul_div {n : ℕ} (hn : 0 < n) (j : ℤ) :
    ∑ k ∈ range n, cos (2 * π * j / n * k) = if (n : ℤ) ∣ j then (n : ℝ) else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  split_ifs with hd
  · obtain ⟨q, rfl⟩ := hd
    have h1 (k : ℕ) : cos (2 * π * ((n : ℝ) * q) / n * k) = 1 := by
      rw [show 2 * π * ((n : ℝ) * q) / n * k = ((q * k : ℤ) : ℝ) * (2 * π) by
        push_cast
        field_simp]
      exact cos_int_mul_two_pi _
    simp [h1]
  · have h := Real.sum_cos n (a := 2 * π * j / n) (fun k hk => hd ⟨k, by
      have : (j : ℝ) = n * k := by
        field_simp at hk
        exact hk
      exact_mod_cast this⟩) 0
    simp only [add_zero] at h
    rw [h, show (n : ℝ) * (2 * π * j / n) / 2 = (j : ℝ) * π by field_simp, sin_int_mul_pi,
      zero_mul, zero_div]

/-- The squared Fourier weights `β k = (1 + cos (2πk/n) / cos (π/n)) / n` of the representation
`Cslib.ForMathlib.SimpleGraph.oddCycleFourier`; they are nonnegative for odd `n ≥ 3`. -/
noncomputable def oddCycleWeight (n k : ℕ) : ℝ :=
  (1 + cos (2 * π * k / n) / cos (π / n)) / n

private theorem cos_two_pi_mul_div_ge {n k : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hk : k < n) :
    -cos (π / n) ≤ cos (2 * π * k / n) := by
  have hn' : (0 : ℝ) < n := by positivity
  wlog h : 2 * k + 1 ≤ n generalizing k
  · have h2 : 2 * (n - k) + 1 ≤ n := by
      obtain ⟨m, rfl⟩ := hodd
      omega
    have := this (by omega) h2
    rwa [Nat.cast_sub hk.le, show 2 * π * ((n : ℝ) - k) / n = 2 * π - 2 * π * k / n by field_simp,
      cos_two_pi_sub] at this
  rw [← cos_pi_sub]
  refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [div_pos pi_pos hn']) ?_
  rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hn']
  cast_nlinarith [pi_pos]

/-- The Fourier weights `oddCycleWeight n k` are nonnegative for odd `n ≥ 3` and `k < n`. -/
theorem oddCycleWeight_nonneg {n k : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (hk : k < n) :
    0 ≤ oddCycleWeight n k := by
  have hc := cos_pi_div_pos hn
  have h := cos_two_pi_mul_div_ge hodd hn hk
  refine div_nonneg ?_ (Nat.cast_nonneg _)
  rw [← neg_le_iff_add_nonneg', le_div_iff₀ hc]
  linarith

/-- The Fourier orthonormal representation of `Cₙ` ([Knuth1994, §22, (22.6)]): coordinates `(k, 0)`
and `(k, 1)` are `√(β k) cos (2πkv/n)` and `√(β k) sin (2πkv/n)`. -/
noncomputable def oddCycleFourier (n : ℕ) (v : Fin n) : EuclideanSpace ℝ (Fin n × Fin 2) :=
  WithLp.toLp 2 fun p => √(oddCycleWeight n p.1) *
    ![cos (2 * π * (p.1 : ℕ) / n * (v : ℕ)), sin (2 * π * (p.1 : ℕ) / n * (v : ℕ))] p.2

/-- Gram inner product of the Fourier representation as a cosine sum ([Knuth1994, §22, (22.7)]). -/
theorem inner_oddCycleFourier {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (u v : Fin n) :
    ⟪oddCycleFourier n u, oddCycleFourier n v⟫ =
      ∑ k ∈ range n, oddCycleWeight n k * cos (2 * π * (((u : ℕ) : ℤ) - (v : ℕ) : ℤ) / n * k) := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun k _ => ?_
  simp only [Int.cast_sub, Int.cast_natCast]
  rw [show 2 * π * ((u : ℝ) - v) / n * k =
        2 * π * (k : ℕ) / n * (u : ℕ) - 2 * π * (k : ℕ) / n * (v : ℕ) by ring, cos_sub]
  simp only [oddCycleFourier, Fin.sum_univ_two, PiLp.toLp_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  linear_combination (cos (2 * π * (k : ℕ) / n * (u : ℕ)) * cos (2 * π * (k : ℕ) / n * (v : ℕ)) +
    sin (2 * π * (k : ℕ) / n * (u : ℕ)) * sin (2 * π * (k : ℕ) / n * (v : ℕ))) *
    Real.mul_self_sqrt (oddCycleWeight_nonneg hodd hn k.isLt)

private theorem sum_oddCycleWeight_mul_cos {n : ℕ} (hn : 3 ≤ n) (j : ℤ) :
    ∑ k ∈ range n, oddCycleWeight n k * cos (2 * π * j / n * k) =
      ((if (n : ℤ) ∣ j then (n : ℝ) else 0) + ((if (n : ℤ) ∣ j + 1 then (n : ℝ) else 0) +
        (if (n : ℤ) ∣ j - 1 then (n : ℝ) else 0)) / (2 * cos (π / n))) / n := by
  have hc := cos_pi_div_pos hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [← sum_range_cos_two_pi_mul_div (by omega) j,
    ← sum_range_cos_two_pi_mul_div (by omega) (j + 1),
    ← sum_range_cos_two_pi_mul_div (by omega) (j - 1), ← sum_add_distrib, sum_div,
    ← sum_add_distrib, sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [Int.cast_add, Int.cast_sub, Int.cast_one]
  rw [show 2 * π * ((j : ℝ) + 1) / n * k = 2 * π * j / n * k + 2 * π * k / n by ring,
    show 2 * π * ((j : ℝ) - 1) / n * k = 2 * π * j / n * k - 2 * π * k / n by ring,
    cos_add, cos_sub, oddCycleWeight]
  field_simp
  ring

private theorem inner_oddCycleFourier_self {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (v : Fin n) :
    ⟪oddCycleFourier n v, oddCycleFourier n v⟫ = 1 := by
  have hc := cos_pi_div_pos hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [inner_oddCycleFourier hodd hn, sum_oddCycleWeight_mul_cos hn, sub_self, zero_add, zero_sub,
    ite_eq_left (dvd_zero _), ite_eq_right (not_dvd_of_abs_lt one_ne_zero (by omega) (by omega)),
    ite_eq_right (not_dvd_of_abs_lt (by omega) (by omega) (by omega))]
  field_simp
  ring

private theorem norm_oddCycleFourier {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) (v : Fin n) :
    ‖oddCycleFourier n v‖ = 1 :=
  (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    (real_inner_self_eq_norm_sq (oddCycleFourier n v) ▸ inner_oddCycleFourier_self hodd hn v)

private theorem inner_oddCycleFourier_eq_zero {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) {u v : Fin n}
    (hne : u ≠ v) (hadj : ¬(cycleGraph n).Adj u v) :
    ⟪oddCycleFourier n u, oddCycleFourier n v⟫ = 0 := by
  have h0 : ¬(n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) :=
    not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have ⟨hsub, hadd⟩ := not_or.1 ((cycleGraph_adj_iff_dvd (by omega)).not.1 hadj)
  rw [inner_oddCycleFourier hodd hn, sum_oddCycleWeight_mul_cos hn,
    ite_eq_right h0, ite_eq_right hadd, ite_eq_right hsub]
  simp

/-- Adjacent vertices in `Cₙ` have inner product `(2 cos (π/n))⁻¹` in `oddCycleFourier n`. -/
theorem inner_oddCycleFourier_of_adj {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) {u v : Fin n}
    (hadj : (cycleGraph n).Adj u v) :
    ⟪oddCycleFourier n u, oddCycleFourier n v⟫ = (2 * cos (π / n))⁻¹ := by
  have hc := cos_pi_div_pos hn
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have hne := hadj.ne
  have h0 : ¬(n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) :=
    not_dvd_of_abs_lt (by omega) (by omega) (by omega)
  have hnot (h1 : (n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) + 1)
      (h2 : (n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) - 1) : False :=
    absurd (Int.le_of_dvd (by norm_num)
      ((show (((u : ℕ) : ℤ) - (v : ℕ) + 1) - (((u : ℕ) : ℤ) - (v : ℕ) - 1) = 2 by ring) ▸
        dvd_sub h1 h2)) (by omega)
  have hsum : (if (n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) + 1 then (n : ℝ) else 0) +
      (if (n : ℤ) ∣ ((u : ℕ) : ℤ) - (v : ℕ) - 1 then (n : ℝ) else 0) = n := by
    rcases (cycleGraph_adj_iff_dvd (by omega)).1 hadj with h | h
    · rw [ite_eq_right fun h' => hnot h' h, ite_eq_left h, zero_add]
    · rw [ite_eq_left h, ite_eq_right fun h' => hnot h h', add_zero]
  rw [inner_oddCycleFourier hodd hn, sum_oddCycleWeight_mul_cos hn, ite_eq_right h0, hsum]
  field_simp
  ring

/-- `oddCycleFourier n` is an orthonormal representation of `Cₙ` for odd `n ≥ 3`
([Knuth1994, §22, (22.6)–(22.9)]). -/
theorem isOrthonormalRepresentation_oddCycleFourier {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    (cycleGraph n).IsOrthonormalRepresentation (oddCycleFourier n) :=
  ⟨norm_oddCycleFourier hodd hn, fun _ _ => inner_oddCycleFourier_eq_zero hodd hn⟩

private theorem lovaszTheta_cycleGraph_le {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    lovaszTheta (cycleGraph n) ≤ n * cos (π / n) / (1 + cos (π / n)) := by
  have hc := cos_pi_div_pos hn
  have : NeZero n := ⟨by omega⟩
  refine lovaszTheta_le_of_rep (isOrthonormalRepresentation_oddCycleFourier hodd hn)
    (c := EuclideanSpace.single (0, 0) 1) (by simp) (by positivity) fun v => ?_
  simp only [EuclideanSpace.inner_single_left, oddCycleFourier,
    Matrix.cons_val_zero, Fin.val_zero, Nat.cast_zero, mul_zero, zero_mul, zero_div, cos_zero,
    map_one, one_mul, mul_one, Real.sq_sqrt (oddCycleWeight_nonneg hodd hn (k := 0) (by omega))]
  rw [oddCycleWeight, Nat.cast_zero, mul_zero, zero_div, cos_zero]
  field_simp
  linarith

/-! ### Exact values for odd cycles and their complements -/

private theorem lovaszTheta_cycleGraph_aux {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    lovaszTheta (cycleGraph n) = n * cos (π / n) / (1 + cos (π / n)) ∧
      lovaszTheta (cycleGraph n)ᶜ = (1 + cos (π / n)) / cos (π / n) := by
  have hc := cos_pi_div_pos hn
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hprod : n * cos (π / n) / (1 + cos (π / n)) * ((1 + cos (π / n)) / cos (π / n)) ≤
      lovaszTheta (cycleGraph n) * lovaszTheta (cycleGraph n)ᶜ :=
    (by field_simp : _ = (n : ℝ)).trans_le <| by
      simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
        natCard_le_lovaszTheta_mul_lovaszTheta_compl (G := cycleGraph n)
  have hA := lovaszTheta_cycleGraph_le hodd hn
  have hB := lovaszTheta_compl_cycleGraph_le hodd hn
  exact ⟨le_antisymm hA (le_of_mul_le_mul_right
      (hprod.trans (mul_le_mul_of_nonneg_left hB lovaszTheta_pos.le)) (by positivity)),
    le_antisymm hB (le_of_mul_le_mul_left
      (hprod.trans (mul_le_mul_of_nonneg_right hA lovaszTheta_pos.le)) (by positivity))⟩

/-- **Lovász's theorem for odd cycles**: `ϑ(Cₙ) = n cos (π/n) / (1 + cos (π/n))` for odd
`n ≥ 3` [Knuth1994, §22, (22.11)]. -/
theorem lovaszTheta_cycleGraph_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    lovaszTheta (cycleGraph n) = n * cos (π / n) / (1 + cos (π / n)) :=
  (lovaszTheta_cycleGraph_aux hodd hn).1

/-- `ϑ(Cₙᶜ) = (1 + cos (π/n)) / cos (π/n)` for odd `n ≥ 3` [Knuth1994, §22, (22.12)]. -/
theorem lovaszTheta_compl_cycleGraph_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    lovaszTheta (cycleGraph n)ᶜ = (1 + cos (π / n)) / cos (π / n) :=
  (lovaszTheta_cycleGraph_aux hodd hn).2

/-- Odd cycles attain equality in `|V| ≤ ϑ(G) ϑ(Gᶜ)` [Knuth1994, §23]. -/
theorem lovaszTheta_cycleGraph_mul_compl_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    lovaszTheta (cycleGraph n) * lovaszTheta (cycleGraph n)ᶜ = n := by
  have hc := cos_pi_div_pos hn
  rw [lovaszTheta_cycleGraph_of_odd hodd hn, lovaszTheta_compl_cycleGraph_of_odd hodd hn]
  field_simp

/-- Lovász's upper bound on the Shannon capacity of an odd cycle [Lovasz1979Shannon]. -/
theorem shannonCapacity_cycleGraph_le_of_odd {n : ℕ} (hodd : Odd n) (hn : 3 ≤ n) :
    (cycleGraph n).shannonCapacity ≤ n * cos (π / n) / (1 + cos (π / n)) :=
  lovaszTheta_cycleGraph_of_odd hodd hn ▸ shannonCapacity_le_lovaszTheta

end Cslib.ForMathlib.SimpleGraph
