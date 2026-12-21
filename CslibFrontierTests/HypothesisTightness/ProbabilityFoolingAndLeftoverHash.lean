/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Probability.ApproximateCounting
public import CslibFrontier.Probability.Fooling.LowDegreeHSG.LargeFieldHSG
public import CslibFrontier.Probability.LampChart.Graph
public import CslibFrontier.Probability.MinEntropy
public import CslibFrontier.Probability.UniversalHash
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

/-!
# Hypothesis-Tightness: Low-Degree HSGs, Leftover Hashing, Lamp Chart, and Approximate Counting

Kernel-checked necessity counterexamples showing that dropping each individual structural
hypothesis of flagship theorems in `Fooling/LowDegreeHSG/LargeFieldHSG`,
`MinEntropy/LeftoverHash`, `LampChart/Separation`, and `ApproximateCounting/Relative` (while
keeping all remaining hypotheses intact) makes the conclusion strictly `False`.

## Mapping from flagship theorems to counterexamples

* `Cslib.Circuits.Arithmetic`:
  * `largeFieldLinearGen_density_ge`:
    * Drop `hτ : τ ≠ 0`: `largeFieldLinearGen_drop_tau_ne_zero`.
    * Drop `hK_ge : 2 * n ≤ Fintype.card K`: `largeFieldLinearGen_drop_card_K_ge`.
    * Drop `hP : P.totalDegree ≤ d`: `largeFieldLinearGen_drop_totalDegree_le`.
    * Drop `hP0 : P ≠ 0`: `largeFieldLinearGen_drop_P_ne_zero`.
  * `exists_largeField_density_le`:
    * Drop `hn : 1 ≤ n`: `largeField_density_barrier_drop_n_pos`.
    * Drop `hd : d ≤ Fintype.card F`: `largeField_density_barrier_drop_d_le_card`.
* `Cslib.Probability.IsTwoUniversal`:
  * `leftover_hash_of_isSource_of_logb_le`:
    * Drop `hhash : IsTwoUniversal seed hash`: `leftoverHash_logb_drop_isTwoUniversal`.
    * Drop `hsource : IsSource source k ε`: `leftoverHash_logb_drop_isSource`.
    * Drop `hk : Real.logb 2 |Output| + 2 * Real.logb 2 δ⁻¹ ≤ k`:
      `leftoverHash_logb_drop_entropy_loss`.
  * `leftover_hash_two_pow`:
    * Drop `hm : Fintype.card Output = 2 ^ m`: `leftoverHash_twoPow_drop_card_eq`.
    * Drop `hk : k ≤ minEntropy source`: `leftoverHash_twoPow_drop_minEntropy`.
* `Cslib.Probability.LampChart.separation_le`:
  * Drop `hcl : 0 ≤ cl`: `lampChart_separation_drop_cl_nonneg`.
  * Drop `hSame`: `lampChart_separation_drop_hSame`.
  * Drop `hLamp`: `lampChart_separation_drop_hLamp`.
  * Drop `hList`: `lampChart_separation_drop_hList`.
  * Drop `hτ`: `lampChart_separation_drop_hTau`.
* `Cslib.Probability.ApproximateCounting`:
  * `le_nthRoot_and_mul_nthRoot_le`:
    * Drop `hse : s ^ k ≤ e`: `nthRoot_relative_drop_lower`.
    * Drop `hes : e ≤ c * s ^ k`: `nthRoot_relative_drop_upper`.
    * Drop `hc : c * p ^ k ≤ (p + 1) ^ k`: `nthRoot_relative_drop_c_bound`.
  * `dens_filter_not_hashEstimate_le`:
    * Drop `hS : #S ≤ 2 ^ n`: `hashEstimate_drop_card_le_two_pow`.
    * Drop `hh : ∀ j, IsPairwiseIndependentHash (h j)`: `hashEstimate_drop_pairwise_indep`.
-/

set_option linter.privateModule false

public section

namespace CslibFrontierTests.HypothesisTightness

open Finset

/-! ### 1. Large-Field Low-Degree HSG (`Fooling/LowDegreeHSG/LargeFieldHSG.lean`) -/

section LargeFieldHSG

open Cslib.Circuits.Arithmetic

private lemma zmod_id_ne_zero (p : ℕ) [Fact p.Prime] :
    (LinearMap.id : ZMod p →ₗ[ZMod p] ZMod p) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun f : ZMod p →ₗ[ZMod p] ZMod p => f 1) h0
  simp at h1

private lemma mvPoly_X_ne_zero {F : Type*} [Field F] {n : ℕ} (i : Fin n) :
    (MvPolynomial.X i : MvPolynomial (Fin n) F) ≠ 0 := by
  intro h0
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin n => (1 : F))) h0
  simp at h1

private lemma zmod3_cube (u : ZMod 3) : u ^ 3 = u := by
  revert u; decide

private lemma zmod2_sq (u : ZMod 2) : u ^ 2 = u := by
  revert u; decide

private lemma largeField_filter_empty_lt {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Fintype K] [Algebra F K] {τ : K →ₗ[F] F} {n d t k : ℕ}
    {P : MvPolynomial (Fin n) F}
    (hzero : ∀ p : (Fin k → K × K) × (Fin k → F),
      MvPolynomial.eval (largeFieldLinearGen τ p) P = 0)
    (hlhs : 0 < (1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F)) :
    ¬ ((1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F) ≤
      (#{p : (Fin k → K × K) × (Fin k → F) |
          MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
        ((Fintype.card (K × K) : ℝ) ^ k * (Fintype.card F : ℝ) ^ k)) := by
  have hemp : (Finset.univ.filter fun p : (Fin k → K × K) × (Fin k → F) =>
        MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0) = ∅ := by
    ext p
    simp [hzero p]
  rw [hemp, card_empty, Nat.cast_zero, zero_div]
  linarith

/-- Necessity of `hτ : τ ≠ 0` in `largeFieldLinearGen_density_ge`: over `F = K = ZMod 5` with
`τ = 0`, `largeFieldLinearGen 0 p = 0` identically, so `P = X 0` vanishes on every output while the
promised lower bound is `(1 - 1 / 2) * (1 - 1 / 5) = 2 / 5 > 0`. -/
theorem largeFieldLinearGen_drop_tau_ne_zero :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (τ : F →ₗ[F] F) (n d t : ℕ) (P : MvPolynomial (Fin n) F),
      2 * n ≤ Fintype.card F ∧ d < Fintype.card F ∧ P.totalDegree ≤ d ∧ P ≠ 0 ∧ ¬ (τ ≠ 0) ∧
      ¬ ((1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F) ≤
        (#{p : (Fin (largeFieldNumDirs (Fintype.card F) d t) → F × F) ×
              (Fin (largeFieldNumDirs (Fintype.card F) d t) → F) |
            MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
          ((Fintype.card (F × F) : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t *
            (Fintype.card F : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨ZMod 5, inferInstance, inferInstance, inferInstance, 0, 1, 1, 1, MvPolynomial.X 0,
    by simp [ZMod.card], by simp [ZMod.card], by rw [MvPolynomial.totalDegree_X],
    mvPoly_X_ne_zero 0, not_not.mpr rfl, ?_⟩
  generalize largeFieldNumDirs (Fintype.card (ZMod 5)) 1 1 = k
  refine largeField_filter_empty_lt (k := k) (fun p => ?_) (by rw [ZMod.card]; norm_num)
  simp [largeFieldLinearGen]

/-- Necessity of `hK_ge : 2 * n ≤ Fintype.card K` in `largeFieldLinearGen_density_ge`: over
`F = K = ZMod 3` with `n = 4` (`2 * 4 = 8 > 3`), `d = 1`, `τ = id`, Fermat's identity `u ^ 3 = u`
forces coordinates `3` and `1` of every generator output to agree, so `P = X 3 - X 1` vanishes
identically. -/
theorem largeFieldLinearGen_drop_card_K_ge :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (τ : F →ₗ[F] F) (n d t : ℕ) (P : MvPolynomial (Fin n) F),
      τ ≠ 0 ∧ d < Fintype.card F ∧ P.totalDegree ≤ d ∧ P ≠ 0 ∧ ¬ (2 * n ≤ Fintype.card F) ∧
      ¬ ((1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F) ≤
        (#{p : (Fin (largeFieldNumDirs (Fintype.card F) d t) → F × F) ×
              (Fin (largeFieldNumDirs (Fintype.card F) d t) → F) |
            MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
          ((Fintype.card (F × F) : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t *
            (Fintype.card F : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t)) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let P : MvPolynomial (Fin 4) (ZMod 3) := MvPolynomial.X 3 - MvPolynomial.X 1
  have hdeg : P.totalDegree ≤ 1 := by
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · rw [MvPolynomial.totalDegree_X]
  have hne : P ≠ 0 := by
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun i : Fin 4 => if i = 3 then (1 : ZMod 3) else 0)) h0
    simp [P] at h1
  refine ⟨ZMod 3, inferInstance, inferInstance, inferInstance, LinearMap.id, 4, 1, 1, P,
    zmod_id_ne_zero 3, by simp [ZMod.card], hdeg, hne, by simp [ZMod.card], ?_⟩
  generalize largeFieldNumDirs (Fintype.card (ZMod 3)) 1 1 = k
  refine largeField_filter_empty_lt (k := k) (fun p => ?_) (by rw [ZMod.card]; norm_num)
  simp only [P, map_sub, MvPolynomial.eval_X, largeFieldLinearGen, LinearMap.id_apply]
  change (∑ j, p.2 j * ((p.1 j).2 * (p.1 j).1 ^ 3)) -
      (∑ j, p.2 j * ((p.1 j).2 * (p.1 j).1 ^ 1)) = 0
  simp only [pow_one, zmod3_cube, sub_self]

/-- Necessity of `hP : P.totalDegree ≤ d` in `largeFieldLinearGen_density_ge`: over `F = K = ZMod 2`
with `n = 1`, `d = 0`, `t = 1`, `τ = id`, the nonzero degree-2 polynomial `P = X 0 ^ 2 - X 0`
vanishes on every point of `ZMod 2`. -/
theorem largeFieldLinearGen_drop_totalDegree_le :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (τ : F →ₗ[F] F) (n d t : ℕ) (P : MvPolynomial (Fin n) F),
      τ ≠ 0 ∧ 2 * n ≤ Fintype.card F ∧ d < Fintype.card F ∧ P ≠ 0 ∧ ¬ (P.totalDegree ≤ d) ∧
      ¬ ((1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F) ≤
        (#{p : (Fin (largeFieldNumDirs (Fintype.card F) d t) → F × F) ×
              (Fin (largeFieldNumDirs (Fintype.card F) d t) → F) |
            MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
          ((Fintype.card (F × F) : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t *
            (Fintype.card F : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  let P : MvPolynomial (Fin 1) (ZMod 2) := MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0
  have hcoeff : P.coeff (Finsupp.single (0 : Fin 1) 2) = 1 := by
    have hne : Finsupp.single (0 : Fin 1) 2 ≠ Finsupp.single 0 1 := fun h => by
      have := congrArg (fun f : Fin 1 →₀ ℕ => f 0) h
      simp at this
    have hP : P = MvPolynomial.X (0 : Fin 1) ^ 2 - MvPolynomial.X 0 ^ 1 := by
      simp only [P, pow_one]
    rw [hP, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_X_pow, ite_eq_left rfl, ite_eq_right hne, sub_zero]
  have hne : P ≠ 0 := fun h0 => by
    rw [h0, AddMonoidAlgebra.coeff_zero] at hcoeff; exact zero_ne_one hcoeff
  have hnotdeg : ¬ P.totalDegree ≤ 0 := fun hle => by
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hle)
    have h0 : Finsupp.single (0 : Fin 1) 2 ≠ 0 := Finsupp.single_ne_zero.mpr (by decide)
    rw [hC, MvPolynomial.coeff_C, ite_eq_right h0] at hcoeff
    exact zero_ne_one hcoeff
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, LinearMap.id, 1, 0, 1, P,
    zmod_id_ne_zero 2, by simp [ZMod.card], by simp [ZMod.card], hne, hnotdeg, ?_⟩
  generalize largeFieldNumDirs (Fintype.card (ZMod 2)) 0 1 = k
  refine largeField_filter_empty_lt (k := k) (fun p => ?_) (by rw [ZMod.card]; norm_num)
  simp only [P, map_sub, map_pow, MvPolynomial.eval_X, zmod2_sq, sub_self]

/-- Necessity of `hP0 : P ≠ 0` in `largeFieldLinearGen_density_ge`: over `F = K = ZMod 2` with
`n = 1`, `d = 0`, `t = 1`, `τ = id`, the zero polynomial satisfies `totalDegree ≤ 0` yet vanishes
everywhere. -/
theorem largeFieldLinearGen_drop_P_ne_zero :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (τ : F →ₗ[F] F) (n d t : ℕ) (P : MvPolynomial (Fin n) F),
      τ ≠ 0 ∧ 2 * n ≤ Fintype.card F ∧ d < Fintype.card F ∧ P.totalDegree ≤ d ∧ ¬ (P ≠ 0) ∧
      ¬ ((1 - (1 / 2 : ℝ) ^ t) * (1 - (d : ℝ) / Fintype.card F) ≤
        (#{p : (Fin (largeFieldNumDirs (Fintype.card F) d t) → F × F) ×
              (Fin (largeFieldNumDirs (Fintype.card F) d t) → F) |
            MvPolynomial.eval (largeFieldLinearGen τ p) P ≠ 0} : ℝ) /
          ((Fintype.card (F × F) : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t *
            (Fintype.card F : ℝ) ^ largeFieldNumDirs (Fintype.card F) d t)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, LinearMap.id, 1, 0, 1, 0,
    zmod_id_ne_zero 2, by simp [ZMod.card], by simp [ZMod.card], by simp, not_not.mpr rfl, ?_⟩
  generalize largeFieldNumDirs (Fintype.card (ZMod 2)) 0 1 = k
  exact largeField_filter_empty_lt (k := k) (fun _ => map_zero _) (by rw [ZMod.card]; norm_num)

/-- Necessity of `hn : 1 ≤ n` in `exists_largeField_density_le`: at `n = 0`, `d = 1` over `ZMod 2`,
every nonzero 0-variable polynomial is a nonzero constant, giving nonvanishing probability
`1 > 1 / 2`. -/
theorem largeField_density_barrier_drop_n_pos :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (n d : ℕ) (D : PMF (Fin n → F)),
      d ≤ Fintype.card F ∧ ¬ (1 ≤ n) ∧
      ¬ ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ P ≠ 0 ∧
        (∑ x : Fin n → F, if MvPolynomial.eval x P ≠ 0 then (D x).toReal else 0) ≤
          1 - (d : ℝ) / Fintype.card F := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 0, 1, PMF.pure Fin.elim0,
    by simp [ZMod.card], by omega, ?_⟩
  rintro ⟨P, -, hP0, hle⟩
  have hdeg : P.totalDegree = 0 := by
    unfold MvPolynomial.totalDegree
    refine Nat.eq_zero_of_le_zero (Finset.sup_le fun s _ => ?_)
    rw [Subsingleton.elim s 0, Finsupp.sum_zero_index]
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg
  have hc0 : P.coeff 0 ≠ 0 := fun hc => hP0 (by rw [hC, hc, map_zero])
  have heval : MvPolynomial.eval Fin.elim0 P ≠ 0 := by
    rw [hC, MvPolynomial.eval_C]; exact hc0
  have hsum : (∑ x : Fin 0 → ZMod 2,
      if MvPolynomial.eval x P ≠ 0 then (PMF.pure Fin.elim0 x).toReal else 0) = 1 := by
    rw [Finset.sum_eq_single Fin.elim0]
    · rw [ite_eq_left heval, PMF.pure_apply_self, ENNReal.toReal_one]
    · intro x _ hx; exact absurd (Subsingleton.elim x Fin.elim0) hx
    · intro h; exact absurd (mem_univ Fin.elim0) h
  rw [hsum, ZMod.card] at hle
  norm_num at hle

/-- Necessity of `hd : d ≤ Fintype.card F` in `exists_largeField_density_le`: at
`d = 3 > 2 = |ZMod 2|`, the target bound `1 - 3 / 2 = -1 / 2` is negative while every nonvanishing
probability is `≥ 0`. -/
theorem largeField_density_barrier_drop_d_le_card :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F)
      (n d : ℕ) (D : PMF (Fin n → F)),
      1 ≤ n ∧ ¬ (d ≤ Fintype.card F) ∧
      ¬ ∃ P : MvPolynomial (Fin n) F, P.totalDegree ≤ d ∧ P ≠ 0 ∧
        (∑ x : Fin n → F, if MvPolynomial.eval x P ≠ 0 then (D x).toReal else 0) ≤
          1 - (d : ℝ) / Fintype.card F := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨ZMod 2, inferInstance, inferInstance, inferInstance, 1, 3, PMF.pure 0,
    le_rfl, by simp [ZMod.card], ?_⟩
  rintro ⟨P, -, -, hle⟩
  have hnn : 0 ≤ ∑ x : Fin 1 → ZMod 2,
      if MvPolynomial.eval x P ≠ 0 then (PMF.pure (0 : Fin 1 → ZMod 2) x).toReal else 0 :=
    Finset.sum_nonneg fun _ _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
  have hrhs : (1 : ℝ) - (3 : ℝ) / Fintype.card (ZMod 2) = -(1 / 2) := by
    rw [ZMod.card]; norm_num
  linarith

end LargeFieldHSG

/-! ### 2. Leftover Hash Lemma (`MinEntropy/LeftoverHash.lean`) -/

section LeftoverHash

open Cslib.Probability Cslib.Probability.PMF
open scoped NNReal

private lemma isTwoUniversal_pure_id {α : Type*} [Fintype α] [Nonempty α] :
    IsTwoUniversal (PMF.pure ()) (fun (_ : Unit) (x : α) => x) := by
  rw [isTwoUniversal_iff_sum_ite_le]
  intro x y hxy
  simp only [Fintype.sum_unique, hxy, ↓reduceIte]
  positivity

private lemma dist_seededHash_pure_const_bool {Input : Type*} (source : PMF Input) :
    dist (seededHash (PMF.pure ()) source (fun (_ : Unit) (_ : Input) => false))
      ((PMF.pure ()).bind (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) = 1 / 2 := by
  have hmap : ∀ s : Unit, source.map (fun _ => (s, false)) = (PMF.pure false).map (s, ·) := by
    intro s; ext ⟨s', b⟩
    cases s; cases s'; cases b <;> simp [PMF.map_apply, PMF.pure_apply, source.tsum_coe]
  rw [seededHash]
  simp_rw [hmap]
  rw [dist_bind_pair]
  simp only [Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    dist_uniformOfFintype_bool]
  norm_num [PMF.pure_apply]

private lemma dist_seededHash_pure_id_bool :
    dist (seededHash (PMF.pure ()) (PMF.pure false) (fun (_ : Unit) (x : Bool) => x))
      ((PMF.pure ()).bind (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) = 1 / 2 := by
  rw [seededHash, dist_bind_pair]
  simp only [Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    dist_uniformOfFintype_bool]
  norm_num [PMF.pure_apply]

private lemma logb_two_two : Real.logb 2 (2 : ℝ) = 1 :=
  Real.logb_self_eq_one (by norm_num)

/-- Necessity of `hhash : IsTwoUniversal seed hash` in
`IsTwoUniversal.leftover_hash_of_isSource_of_logb_le`: hashing the uniform `3`-bit source on `Fin 8`
with the constant hash `false` into `Bool` (`k = 3`, `ε = 0`, `δ = 1 / 2`) yields statistical
distance `1 / 2 > 1 / 4 = ε + δ / 2`. -/
theorem leftoverHash_logb_drop_isTwoUniversal :
    ∃ (seed : PMF Unit) (hash : Unit → Fin 8 → Bool) (source : PMF (Fin 8))
      (k : ℝ) (ε : ℝ≥0) (δ : ℝ),
      IsSource source k ε ∧ 0 < δ ∧
      Real.logb 2 (Fintype.card Bool) + 2 * Real.logb 2 δ⁻¹ ≤ k ∧
      ¬ IsTwoUniversal seed hash ∧
      ¬ (dist (seededHash seed source hash)
          (seed.bind (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) ≤ ε + δ / 2) := by
  have hlog8 : Real.logb 2 (8 : ℝ) = 3 := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.logb_pow, logb_two_two, mul_one]
    norm_num
  have hsrc : IsSource (PMF.uniformOfFintype (Fin 8)) 3 0 := by
    rw [isSource_zero_iff, minEntropy_uniformOfFintype, Fintype.card_fin]
    norm_num [hlog8]
  refine ⟨PMF.pure (), fun _ _ => false, PMF.uniformOfFintype (Fin 8), 3, 0, 1 / 2, hsrc,
    by norm_num, ?_, ?_, ?_⟩
  · simp only [Fintype.card_bool, Nat.cast_ofNat, one_div, inv_inv, logb_two_two]
    norm_num
  · intro hh
    have h01 := hh.sum_ite_le (show (0 : Fin 8) ≠ 1 by decide)
    simp only [Fintype.sum_unique, ↓reduceIte, PMF.pure_apply_self, ENNReal.toReal_one,
      Fintype.card_bool, Nat.cast_ofNat] at h01
    norm_num at h01
  · rw [dist_seededHash_pure_const_bool]
    norm_num

/-- Necessity of `hsource : IsSource source k ε` in
`IsTwoUniversal.leftover_hash_of_isSource_of_logb_le`: hashing the deterministic source
`PMF.pure false` with the two-universal identity map (`k = 3`, `ε = 0`, `δ = 1 / 2`) yields
distance `1 / 2 > 1 / 4`. -/
theorem leftoverHash_logb_drop_isSource :
    ∃ (seed : PMF Unit) (hash : Unit → Bool → Bool) (source : PMF Bool)
      (k : ℝ) (ε : ℝ≥0) (δ : ℝ),
      IsTwoUniversal seed hash ∧ 0 < δ ∧
      Real.logb 2 (Fintype.card Bool) + 2 * Real.logb 2 δ⁻¹ ≤ k ∧
      ¬ IsSource source k ε ∧
      ¬ (dist (seededHash seed source hash)
          (seed.bind (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) ≤ ε + δ / 2) := by
  refine ⟨PMF.pure (), fun _ x => x, PMF.pure false, 3, 0, 1 / 2, isTwoUniversal_pure_id,
    by norm_num, ?_, ?_, ?_⟩
  · simp only [Fintype.card_bool, Nat.cast_ofNat, one_div, inv_inv, logb_two_two]
    norm_num
  · rw [isSource_zero_iff, minEntropy_pure]
    norm_num
  · rw [dist_seededHash_pure_id_bool]
    norm_num

/-- Necessity of `hk : Real.logb 2 |Output| + 2 * Real.logb 2 δ⁻¹ ≤ k` in
`IsTwoUniversal.leftover_hash_of_isSource_of_logb_le`: for `source = PMF.pure false` (`k = 0`,
`ε = 0`, `δ = 1 / 2`) and the two-universal identity hash, `IsSource source 0 0` holds yet
`dist = 1 / 2 > 1 / 4`. -/
theorem leftoverHash_logb_drop_entropy_loss :
    ∃ (seed : PMF Unit) (hash : Unit → Bool → Bool) (source : PMF Bool)
      (k : ℝ) (ε : ℝ≥0) (δ : ℝ),
      IsTwoUniversal seed hash ∧ IsSource source k ε ∧ 0 < δ ∧
      ¬ (Real.logb 2 (Fintype.card Bool) + 2 * Real.logb 2 δ⁻¹ ≤ k) ∧
      ¬ (dist (seededHash seed source hash)
          (seed.bind (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) ≤ ε + δ / 2) := by
  refine ⟨PMF.pure (), fun _ x => x, PMF.pure false, 0, 0, 1 / 2, isTwoUniversal_pure_id,
    by rw [isSource_zero_iff, minEntropy_pure], by norm_num, ?_, ?_⟩
  · simp only [Fintype.card_bool, Nat.cast_ofNat, one_div, inv_inv, logb_two_two]
    norm_num
  · rw [dist_seededHash_pure_id_bool]
    norm_num

/-- Necessity of `hm : Fintype.card Output = 2 ^ m` in `IsTwoUniversal.leftover_hash_two_pow`: on
`Output = Fin 3` with `m = 0` (`2 ^ 0 = 1 ≠ 3`), hashing `PMF.pure 0` by the two-universal identity
gives `dist = 2 / 3 > 1 / 2 = √(2 ^ (0 - 0)) / 2`. -/
theorem leftoverHash_twoPow_drop_card_eq :
    ∃ (seed : PMF Unit) (hash : Unit → Fin 3 → Fin 3) (m : ℕ) (source : PMF (Fin 3)) (k : ℝ),
      IsTwoUniversal seed hash ∧ k ≤ minEntropy source ∧ ¬ (Fintype.card (Fin 3) = 2 ^ m) ∧
      ¬ (dist (seededHash seed source hash)
          (seed.bind (fun s => (PMF.uniformOfFintype (Fin 3)).map (s, ·))) ≤
        Real.sqrt (2 ^ ((m : ℝ) - k)) / 2) := by
  refine ⟨PMF.pure (), fun _ x => x, 0, PMF.pure 0, 0, isTwoUniversal_pure_id,
    by rw [minEntropy_pure], by simp, ?_⟩
  rw [seededHash, dist_bind_pair]
  simp only [Fintype.sum_unique, PMF.pure_apply_self, ENNReal.toReal_one, one_mul,
    dist_eq, Fin.sum_univ_three, PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_ofNat,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, PMF.pure_apply, ↓reduceIte,
    show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, ENNReal.toReal_zero,
    Nat.cast_zero, sub_self, Real.rpow_zero, Real.sqrt_one]
  norm_num

/-- Necessity of `hk : k ≤ minEntropy source` in `IsTwoUniversal.leftover_hash_two_pow`: hashing
`PMF.pure false` (`minEntropy = 0`) into `Bool` (`m = 1`) with claimed `k = 3` yields
`dist = 1 / 2 > 1 / 4 = √(2 ^ (1 - 3)) / 2`. -/
theorem leftoverHash_twoPow_drop_minEntropy :
    ∃ (seed : PMF Unit) (hash : Unit → Bool → Bool) (m : ℕ) (source : PMF Bool) (k : ℝ),
      IsTwoUniversal seed hash ∧ Fintype.card Bool = 2 ^ m ∧ ¬ (k ≤ minEntropy source) ∧
      ¬ (dist (seededHash seed source hash)
          (seed.bind (fun s => (PMF.uniformOfFintype Bool).map (s, ·))) ≤
        Real.sqrt (2 ^ ((m : ℝ) - k)) / 2) := by
  refine ⟨PMF.pure (), fun _ x => x, 1, PMF.pure false, 3, isTwoUniversal_pure_id,
    by simp, by rw [minEntropy_pure]; norm_num, ?_⟩
  rw [dist_seededHash_pure_id_bool]
  have hsq : Real.sqrt ((2 : ℝ) ^ (((1 : ℕ) : ℝ) - 3)) = 1 / 2 := by
    rw [show ((1 : ℕ) : ℝ) - 3 = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
      zpow_neg, zpow_two, Real.sqrt_inv, Real.sqrt_mul_self zero_le_two]
    norm_num
  rw [hsq]
  norm_num

end LeftoverHash

/-! ### 3. Lamp-Chart Separation (`LampChart/Separation.lean`) -/

section LampChart

open Cslib Cslib.Probability.LampChart
open scoped BigOperators

private def zeroSigma : ∀ a, Batch 2 (fun _ => 1) a → Batch 2 (fun _ => 1) (a + 1) :=
  fun _ _ _ => 0

private def sumLamps {M : ℕ} (g : Fin M → Batch 2 (fun _ => 1) 0) : ℝ :=
  ∑ j : Fin M, ((g j 0).val : ℝ)

private lemma expect_lamp_coord {M : ℕ} (j : Fin M) (f : Fin 2 → ℝ) :
    𝔼 g : Fin M → Batch 2 (fun _ => 1) 0, f (g j 0) = (f 0 + f 1) / 2 := by
  let e : Fin 2 × ({i : Fin M // i ≠ j} → Batch 2 (fun _ => 1) 0) ≃
      (Fin M → Batch 2 (fun _ => 1) 0) :=
    (Equiv.prodCongr (Equiv.funUnique (Fin 1) (Fin 2)).symm (Equiv.refl _)).trans
      (Equiv.piSplitAt j (fun _ => Batch 2 (fun _ => 1) 0)).symm
  rw [← Fintype.expect_equiv e (fun p => f p.1) (fun g => f (g j 0))
    (fun _ => by simp [e, Equiv.piSplitAt_symm_apply])]
  simp only [Fintype.expect_prod_type, Fintype.expect_const]
  simp only [Fintype.expect_eq_sum_div_card, Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat]

private lemma expect_cross_lamp_zero {M : ℕ} {j k : Fin M} (hjk : j ≠ k) :
    𝔼 g : Fin M → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin M → Batch 2 (fun _ => 1) 0,
      (((g j 0).val : ℝ) - ((g' j 0).val : ℝ)) *
        (((g k 0).val : ℝ) - ((g' k 0).val : ℝ)) = 0 := by
  let Ω := (Fin M → Batch 2 (fun _ => 1) 0) × (Fin M → Batch 2 (fun _ => 1) 0)
  let sw : Ω ≃ Ω :=
    { toFun := fun p => (Function.update p.1 k (p.2 k), Function.update p.2 k (p.1 k))
      invFun := fun p => (Function.update p.1 k (p.2 k), Function.update p.2 k (p.1 k))
      left_inv := fun ⟨g, g'⟩ => by ext i x <;> (by_cases hi : i = k <;> simp [hi])
      right_inv := fun ⟨g, g'⟩ => by ext i x <;> (by_cases hi : i = k <;> simp [hi]) }
  let F : Ω → ℝ := fun p =>
    (((p.1 j 0).val : ℝ) - ((p.2 j 0).val : ℝ)) * (((p.1 k 0).val : ℝ) - ((p.2 k 0).val : ℝ))
  have hneg : ∀ p : Ω, F (sw p) = -F p := fun ⟨g, g'⟩ => by
    simp only [F, sw, Equiv.coe_fn_mk, Function.update_self, Function.update_of_ne hjk]
    ring
  have hEq : 𝔼 p : Ω, F p = -(𝔼 p : Ω, F p) := by
    calc 𝔼 p : Ω, F p = 𝔼 p : Ω, F (sw p) :=
          (Fintype.expect_equiv sw (fun p => F (sw p)) F (fun _ => rfl)).symm
      _ = 𝔼 p : Ω, (-F p) := Finset.expect_congr rfl fun p _ => hneg p
      _ = -(𝔼 p : Ω, F p) := by simp only [Finset.expect, Finset.sum_neg_distrib, smul_neg]
  have hzero : 𝔼 p : Ω, F p = 0 := by linarith
  simpa only [Ω, F, Fintype.expect_prod_type] using hzero

private lemma expect_sumLamps_dist_sq (M : ℕ) :
    𝔼 g : Fin M → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin M → Batch 2 (fun _ => 1) 0,
      dist (sumLamps g) (sumLamps g') ^ 2 = (M : ℝ) / 2 := by
  have hsq : ∀ g g' : Fin M → Batch 2 (fun _ => 1) 0,
      dist (sumLamps g) (sumLamps g') ^ 2 =
        ∑ j : Fin M, ∑ k : Fin M,
          (((g j 0).val : ℝ) - ((g' j 0).val : ℝ)) *
            (((g k 0).val : ℝ) - ((g' k 0).val : ℝ)) := fun g g' => by
    rw [Real.dist_eq, sq_abs, sumLamps, sumLamps, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
  simp only [hsq, Finset.expect_sum_comm]
  have hinner : ∀ j : Fin M,
      ∑ k : Fin M,
        𝔼 g : Fin M → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin M → Batch 2 (fun _ => 1) 0,
          (((g j 0).val : ℝ) - ((g' j 0).val : ℝ)) *
            (((g k 0).val : ℝ) - ((g' k 0).val : ℝ)) = 1 / 2 := fun j => by
    rw [Finset.sum_eq_single j]
    · simp only [← sq]
      have h1 : ∀ g : Fin M → Batch 2 (fun _ => 1) 0,
          𝔼 g' : Fin M → Batch 2 (fun _ => 1) 0, (((g j 0).val : ℝ) - ((g' j 0).val : ℝ)) ^ 2 =
            ((((g j 0).val : ℝ) - 0) ^ 2 + (((g j 0).val : ℝ) - 1) ^ 2) / 2 := fun g => by
        simpa using expect_lamp_coord j (fun a : Fin 2 => (((g j 0).val : ℝ) - (a.val : ℝ)) ^ 2)
      simp only [h1]
      rw [expect_lamp_coord j (fun b : Fin 2 =>
        (((b.val : ℝ) - 0) ^ 2 + ((b.val : ℝ) - 1) ^ 2) / 2)]
      norm_num
    · intro k _ hkj
      exact expect_cross_lamp_zero hkj.symm
    · intro h
      exact absurd (mem_univ j) h
  simp only [hinner, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private lemma dist_sumLamps_sq_le_of_eq {M : ℕ} {g g' : Fin M → Batch 2 (fun _ => 1) 0} {c : ℝ}
    (h : g = g') (hc : 0 ≤ c) : dist (sumLamps g) (sumLamps g') ^ 2 ≤ c := by
  simpa [h] using hc

private lemma dist_sumLamps_sq_le_one {M : ℕ} {g g' : Fin M → Batch 2 (fun _ => 1) 0} {j : Fin M}
    (h1 : OneLamp j g g') : dist (sumLamps g) (sumLamps g') ^ 2 ≤ 1 := by
  have hdiff : sumLamps g - sumLamps g' = ((g j 0).val : ℝ) - ((g' j 0).val : ℝ) := by
    rw [sumLamps, sumLamps, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
    · intro i _ hij
      rw [h1 i hij, sub_self]
    · intro h
      exact absurd (mem_univ j) h
  rw [Real.dist_eq, hdiff, sq_abs]
  generalize g j 0 = a
  generalize g' j 0 = b
  fin_cases a <;> fin_cases b <;> norm_num

private lemma lampChart_hJ_const {c₀ : Bool} {cf cb : ℝ}
    (z : Unit → Bool → ℝ) (u : Fin 2 → ℝ)
    (_ : ∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf)
    (_ : ∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb)
    (hu : ∀ i : Fin 2, CAT0.IsBarycenter (fun _ : Unit => (1 : ℝ)) (fun ℓ => z ℓ c₀) (u i)) :
    𝔼 i : Fin 2, 𝔼 i' : Fin 2, dist (u i) (u i') ^ 2 ≤ cf * (0 : ℝ) ^ 2 := by
  have heq : ∀ i : Fin 2, u i = u 0 := fun i => (hu i).unique (by simp) (hu 0)
  simp only [heq, dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.expect_const_zero, mul_zero, le_rfl]

private lemma lampChart_hP1_one (c₀ : Bool) (cut : ℕ → Unit → ℕ)
    (σ : ∀ a, Batch 2 (fun _ => 1) a → Batch 2 (fun _ => 1) (a + 1))
    (a : Fin 1) (θ : Fin 1 → Unit) (Φ : Reports (fun _ => 1) 1 → Batch 2 (fun _ => 1) a → ℝ) (B : ℝ)
    (_ : ∀ H w, 0 ≤ Φ H w) (_ : ∀ H w, Φ H w ≤ B)
    (_ : ∀ H H' w, (∀ c : Fin 1, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) :
    𝔼 x : Batch 2 (fun _ => 1) 0,
        Φ (repOf (fun _ _ => c₀) cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
      𝔼 y' : Batches 2 (fun _ => 1) 1, Φ (repOf (fun _ _ => c₀) cut θ y') (y' a) + B * 0 := by
  obtain rfl : a = 0 := Subsingleton.elim a 0
  let repC : Reports (fun _ => 1) 1 := fun c k => decide ((k : ℕ) < cut c ()) && c₀
  have hrep : ∀ y : Batches 2 (fun _ => 1) 1, repOf (fun _ _ => c₀) cut θ y = repC := fun _ => rfl
  simp only [hrep, mul_zero, add_zero]
  let e : Batch 2 (fun _ => 1) 0 ≃ Batches 2 (fun _ => 1) 1 :=
    { toFun := fun x c => (Subsingleton.elim c (0 : Fin 1)).symm ▸ x
      invFun := fun y => y 0
      left_inv := fun _ => rfl
      right_inv := fun y => funext fun c => by obtain rfl : c = 0 := Subsingleton.elim c 0; rfl }
  exact (Fintype.expect_equiv e (fun x => Φ repC x) (fun y' => Φ repC (y' 0))
    (fun _ => rfl)).le

private lemma sqrt_nine_halves_gt_two : (2 : ℝ) < Real.sqrt ((9 : ℕ) / 2 : ℝ) := by
  rw [Real.lt_sqrt (by norm_num)]
  norm_num

open Classical in
/-- Necessity of `hcl : 0 ≤ cl` in `separation_le`: with `M = 9`, `P = 1`, `cS = 1`, `τ = 1`,
`typ = False` (making `hList` vacuous), and `cl = -1`, we have `cl + cS * τ = 0` so the RHS is `0`,
while `√D₀ - 2 √cS = √(9 / 2) - 2 > 0`. -/
theorem lampChart_separation_drop_cl_nonneg :
    ∃ (σ : ∀ a, Batch 2 (fun _ => 1) a → Batch 2 (fun _ => 1) (a + 1)) (b : Unit → Fin 2 → Bool)
      (cut : ℕ → Unit → ℕ) (q : Unit → ℝ) (_ : ∀ ℓ, 0 ≤ q ℓ)
      (p : State 2 (fun _ => 1) Unit 1 9 → ℝ) (cf cb cS cl J τ : ℝ) (tv : Fin 1 → ℝ)
      (θ₀ : Fin 1 → Unit) (typ : ∀ a, Unit → (Fin ((fun _ : ℕ => 1) a) → Bool) → Prop),
      ∑ ℓ, q ℓ = 1 ∧ 0 ≤ cf ∧ ¬ (0 ≤ cl) ∧
      (∀ u v, u.lamps = v.lamps → dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v, u.lamps = v.lamps → OneBit u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cf) ∧
      (∀ u v c, u.lamps = v.lamps → AgreeOff c u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cb) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → OneLamp j u.lamps v.lamps →
        dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → Typical typ u.chart u.reports →
        OneLamp j u.lamps v.lamps →
        v.lamps j - u.lamps j ∈ list σ (readRep b cut) u.chart u.reports →
        dist (p u) (p v) ^ 2 ≤ cl) ∧
      (∀ (z : Unit → Bool → ℝ) (u : Fin 2 → ℝ), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
        (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
        (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
        𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2) ∧
      (∀ (a : Fin 1) (θ : Fin 1 → Unit) (Φ : Reports (fun _ => 1) 1 → Batch 2 (fun _ => 1) a → ℝ)
        (B : ℝ),
        (∀ H w, 0 ≤ Φ H w) → (∀ H w, Φ H w ≤ B) →
        (∀ H H' w, (∀ c : Fin 1, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) →
        𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
          𝔼 y' : Batches 2 (fun _ => 1) 1, Φ (repOf b cut θ y') (y' a) + B * tv a) ∧
      (∀ θ : Fin 1 → Unit,
        𝔼 x : Batch 2 (fun _ => 1) 0,
          (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) ≤ τ) ∧
      ¬ (Real.sqrt (𝔼 g : Fin 9 → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin 9 → Batch 2 (fun _ => 1) 0,
            dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2) - 2 * Real.sqrt cS ≤
          Real.sqrt 9 * (2 * ∑ a : Fin 1,
            Real.sqrt (((fun _ : ℕ => 1) a : ℕ) * (cf * J ^ 2) + 4 * cS * tv a) +
            Real.sqrt (cl + cS * τ))) := by
  refine ⟨zeroSigma, fun _ _ => false, fun _ _ => 0, fun _ => 1, fun _ => zero_le_one,
    fun u => sumLamps u.lamps, 0, 0, 1, -1, 0, 1, fun _ => 0, fun _ => (), fun _ _ _ => False,
    by simp, le_rfl, by norm_num,
    fun _ _ h => dist_sumLamps_sq_le_of_eq h zero_le_one,
    fun _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ _ _ _ h1 => dist_sumLamps_sq_le_one h1,
    fun _ _ _ _ _ ht => False.elim (ht 0),
    lampChart_hJ_const,
    lampChart_hP1_one false (fun _ _ => 0) zeroSigma,
    fun _ => by
      have hnt : ∀ x, ¬ Typical (fun _ _ _ => False) (fun _ : Fin 1 => ())
          (repOf (fun _ _ => false) (fun _ _ => 0) (fun _ => ())
            (chainB zeroSigma x)) := fun _ ht => ht (0 : Fin 1)
      simp [hnt], ?_⟩
  simp only [ref, expect_sumLamps_dist_sq 9, Real.sqrt_one, Fin.sum_univ_one]
  have hlt := sqrt_nine_halves_gt_two
  norm_num at hlt ⊢
  linarith

open Classical in
/-- Necessity of `hSame` in `separation_le`: with `b = true`, `cut = 1`, `M = 9`, `P = 1`, setting
`p u = 0` when `u.reports 0 0 = true` and `p u = sumLamps u.lamps` when `u.reports 0 0 = false`
keeps `hList` (`cl = 0`) and `hLamp` (`cS = 1`) intact while violating `hSame` (`cS = 1`), yielding
`√(9 / 2) - 2 > 0 = RHS`. -/
theorem lampChart_separation_drop_hSame :
    ∃ (σ : ∀ a, Batch 2 (fun _ => 1) a → Batch 2 (fun _ => 1) (a + 1)) (b : Unit → Fin 2 → Bool)
      (cut : ℕ → Unit → ℕ) (q : Unit → ℝ) (_ : ∀ ℓ, 0 ≤ q ℓ)
      (p : State 2 (fun _ => 1) Unit 1 9 → ℝ) (cf cb cS cl J τ : ℝ) (tv : Fin 1 → ℝ)
      (θ₀ : Fin 1 → Unit) (typ : ∀ a, Unit → (Fin ((fun _ : ℕ => 1) a) → Bool) → Prop),
      ∑ ℓ, q ℓ = 1 ∧ 0 ≤ cf ∧ 0 ≤ cl ∧
      ¬ (∀ u v, u.lamps = v.lamps → dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v, u.lamps = v.lamps → OneBit u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cf) ∧
      (∀ u v c, u.lamps = v.lamps → AgreeOff c u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cb) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → OneLamp j u.lamps v.lamps →
        dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → Typical typ u.chart u.reports →
        OneLamp j u.lamps v.lamps →
        v.lamps j - u.lamps j ∈ list σ (readRep b cut) u.chart u.reports →
        dist (p u) (p v) ^ 2 ≤ cl) ∧
      (∀ (z : Unit → Bool → ℝ) (u : Fin 2 → ℝ), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
        (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
        (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
        𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2) ∧
      (∀ (a : Fin 1) (θ : Fin 1 → Unit) (Φ : Reports (fun _ => 1) 1 → Batch 2 (fun _ => 1) a → ℝ)
        (B : ℝ),
        (∀ H w, 0 ≤ Φ H w) → (∀ H w, Φ H w ≤ B) →
        (∀ H H' w, (∀ c : Fin 1, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) →
        𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
          𝔼 y' : Batches 2 (fun _ => 1) 1, Φ (repOf b cut θ y') (y' a) + B * tv a) ∧
      (∀ θ : Fin 1 → Unit,
        𝔼 x : Batch 2 (fun _ => 1) 0,
          (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) ≤ τ) ∧
      ¬ (Real.sqrt (𝔼 g : Fin 9 → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin 9 → Batch 2 (fun _ => 1) 0,
            dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2) - 2 * Real.sqrt cS ≤
          Real.sqrt 9 * (2 * ∑ a : Fin 1,
            Real.sqrt (((fun _ : ℕ => 1) a : ℕ) * (cf * J ^ 2) + 4 * cS * tv a) +
            Real.sqrt (cl + cS * τ))) := by
  let p : State 2 (fun _ => 1) Unit 1 9 → ℝ :=
    fun u => if u.reports 0 0 then 0 else sumLamps u.lamps
  have hp_bound : ∀ u : State 2 (fun _ => 1) Unit 1 9, 0 ≤ p u ∧ p u ≤ 9 := fun u => by
    dsimp only [p]
    split_ifs
    · exact ⟨le_rfl, by norm_num⟩
    · refine ⟨Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _, ?_⟩
      calc sumLamps u.lamps ≤ ∑ _ : Fin 9, (1 : ℝ) := Finset.sum_le_sum fun j _ => by
            exact_mod_cast Nat.lt_succ_iff.mp (u.lamps j 0).isLt
        _ = 9 := by simp
  have h81 : ∀ u v : State 2 (fun _ => 1) Unit 1 9, dist (p u) (p v) ^ 2 ≤ 81 := fun u v => by
    have hu := hp_bound u
    have hv := hp_bound v
    rw [Real.dist_eq, sq_abs]
    nlinarith
  refine ⟨fun _ _ _ => 0, fun _ _ => true, fun _ _ => 1, fun _ => 1, fun _ => zero_le_one,
    p, 81, 81, 1, 0, 0, 0, fun _ => 0, fun _ => (), fun _ _ _ => True,
    by simp, by norm_num, le_rfl, ?_,
    fun u v _ _ => h81 u v,
    fun u v _ _ _ => h81 u v,
    fun u v j _ hr h1 => by
      dsimp only [p]
      rw [hr]
      split_ifs
      · simp
      · exact dist_sumLamps_sq_le_one h1,
    fun u v j _ hr _ _ hmem => by
      have htr : u.reports 0 0 = true := by
        have hread := congrFun ((mem_filter.mp hmem).2 0) 0
        simpa [readRep, Report.read_apply] using hread.symm
      simp [p, ← hr, htr],
    lampChart_hJ_const,
    lampChart_hP1_one true (fun _ _ => 1) (fun _ _ _ => 0),
    fun _ => by simp only [Typical, implies_true, ↓reduceIte, Fintype.expect_const, le_rfl], ?_⟩
  · intro hsame
    have h := hsame ⟨fun _ _ => 1, fun _ => (), fun _ _ => false⟩
      ⟨fun _ _ => 1, fun _ => (), fun _ _ => true⟩ rfl
    have h9 : sumLamps (fun (_ : Fin 9) (_ : Fin 1) => (1 : Fin 2)) = 9 := by simp [sumLamps]
    simp only [p, Bool.false_eq_true, ↓reduceIte, h9, Real.dist_eq, sub_zero] at h
    norm_num at h
  · simp only [p, ref, Bool.false_eq_true, ↓reduceIte, expect_sumLamps_dist_sq 9,
      Real.sqrt_one, Fin.sum_univ_one]
    have hlt := sqrt_nine_halves_gt_two
    norm_num at hlt ⊢
    linarith

open Classical in
/-- Necessity of `hLamp` in `separation_le`: with `M = 1`, `P = 1`, `cS = 0`, `cl = 0`, `τ = 1`,
`typ = False` (making `hList` vacuous), `p u = (u.lamps 0 0).val` violates `hLamp` (`1 > 0 = cS`)
and gives `√(1 / 2) > 0 = RHS`. -/
theorem lampChart_separation_drop_hLamp :
    ∃ (σ : ∀ a, Batch 2 (fun _ => 1) a → Batch 2 (fun _ => 1) (a + 1)) (b : Unit → Fin 2 → Bool)
      (cut : ℕ → Unit → ℕ) (q : Unit → ℝ) (_ : ∀ ℓ, 0 ≤ q ℓ)
      (p : State 2 (fun _ => 1) Unit 1 1 → ℝ) (cf cb cS cl J τ : ℝ) (tv : Fin 1 → ℝ)
      (θ₀ : Fin 1 → Unit) (typ : ∀ a, Unit → (Fin ((fun _ : ℕ => 1) a) → Bool) → Prop),
      ∑ ℓ, q ℓ = 1 ∧ 0 ≤ cf ∧ 0 ≤ cl ∧
      (∀ u v, u.lamps = v.lamps → dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v, u.lamps = v.lamps → OneBit u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cf) ∧
      (∀ u v c, u.lamps = v.lamps → AgreeOff c u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cb) ∧
      ¬ (∀ u v j, u.chart = v.chart → u.reports = v.reports → OneLamp j u.lamps v.lamps →
        dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → Typical typ u.chart u.reports →
        OneLamp j u.lamps v.lamps →
        v.lamps j - u.lamps j ∈ list σ (readRep b cut) u.chart u.reports →
        dist (p u) (p v) ^ 2 ≤ cl) ∧
      (∀ (z : Unit → Bool → ℝ) (u : Fin 2 → ℝ), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
        (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
        (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
        𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2) ∧
      (∀ (a : Fin 1) (θ : Fin 1 → Unit) (Φ : Reports (fun _ => 1) 1 → Batch 2 (fun _ => 1) a → ℝ)
        (B : ℝ),
        (∀ H w, 0 ≤ Φ H w) → (∀ H w, Φ H w ≤ B) →
        (∀ H H' w, (∀ c : Fin 1, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) →
        𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
          𝔼 y' : Batches 2 (fun _ => 1) 1, Φ (repOf b cut θ y') (y' a) + B * tv a) ∧
      (∀ θ : Fin 1 → Unit,
        𝔼 x : Batch 2 (fun _ => 1) 0,
          (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) ≤ τ) ∧
      ¬ (Real.sqrt (𝔼 g : Fin 1 → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin 1 → Batch 2 (fun _ => 1) 0,
            dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2) - 2 * Real.sqrt cS ≤
          Real.sqrt 1 * (2 * ∑ a : Fin 1,
            Real.sqrt (((fun _ : ℕ => 1) a : ℕ) * (cf * J ^ 2) + 4 * cS * tv a) +
            Real.sqrt (cl + cS * τ))) := by
  refine ⟨zeroSigma, fun _ _ => false, fun _ _ => 0, fun _ => 1, fun _ => zero_le_one,
    fun u => sumLamps u.lamps, 0, 0, 0, 0, 0, 1, fun _ => 0, fun _ => (), fun _ _ _ => False,
    by simp, le_rfl, le_rfl,
    fun _ _ h => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl, ?_,
    fun _ _ _ _ _ ht => False.elim (ht 0),
    lampChart_hJ_const,
    lampChart_hP1_one false (fun _ _ => 0) zeroSigma,
    fun _ => by
      have hnt : ∀ x, ¬ Typical (fun _ _ _ => False) (fun _ : Fin 1 => ())
          (repOf (fun _ _ => false) (fun _ _ => 0) (fun _ => ())
            (chainB zeroSigma x)) := fun _ ht => ht (0 : Fin 1)
      simp [hnt], ?_⟩
  · intro hlamp
    have h := hlamp ⟨fun _ _ => 0, fun _ => (), fun _ _ => false⟩
      ⟨fun _ _ => 1, fun _ => (), fun _ _ => false⟩ 0 rfl rfl
      (fun i hi => absurd (Subsingleton.elim i 0) hi)
    simp only [sumLamps, Fin.sum_univ_one, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one,
      Real.dist_eq] at h
    norm_num at h
  · simp only [ref, expect_sumLamps_dist_sq 1, Real.sqrt_zero, Fin.sum_univ_one]
    have hpos : (0 : ℝ) < Real.sqrt ((1 : ℕ) / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    norm_num at hpos ⊢

open Classical in
/-- Necessity of `hList` in `separation_le`: with `M = 9`, `P = 1`, `cS = 1`, `cl = 0`, `τ = 0`,
`typ = True`, `p u = sumLamps u.lamps` satisfies `hLamp` (`cS = 1`) while violating `hList`
(`cl = 0`), yielding `√(9 / 2) - 2 > 0 = RHS`. -/
theorem lampChart_separation_drop_hList :
    ∃ (σ : ∀ a, Batch 2 (fun _ => 1) a → Batch 2 (fun _ => 1) (a + 1)) (b : Unit → Fin 2 → Bool)
      (cut : ℕ → Unit → ℕ) (q : Unit → ℝ) (_ : ∀ ℓ, 0 ≤ q ℓ)
      (p : State 2 (fun _ => 1) Unit 1 9 → ℝ) (cf cb cS cl J τ : ℝ) (tv : Fin 1 → ℝ)
      (θ₀ : Fin 1 → Unit) (typ : ∀ a, Unit → (Fin ((fun _ : ℕ => 1) a) → Bool) → Prop),
      ∑ ℓ, q ℓ = 1 ∧ 0 ≤ cf ∧ 0 ≤ cl ∧
      (∀ u v, u.lamps = v.lamps → dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v, u.lamps = v.lamps → OneBit u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cf) ∧
      (∀ u v c, u.lamps = v.lamps → AgreeOff c u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cb) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → OneLamp j u.lamps v.lamps →
        dist (p u) (p v) ^ 2 ≤ cS) ∧
      ¬ (∀ u v j, u.chart = v.chart → u.reports = v.reports → Typical typ u.chart u.reports →
        OneLamp j u.lamps v.lamps →
        v.lamps j - u.lamps j ∈ list σ (readRep b cut) u.chart u.reports →
        dist (p u) (p v) ^ 2 ≤ cl) ∧
      (∀ (z : Unit → Bool → ℝ) (u : Fin 2 → ℝ), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
        (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
        (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
        𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2) ∧
      (∀ (a : Fin 1) (θ : Fin 1 → Unit) (Φ : Reports (fun _ => 1) 1 → Batch 2 (fun _ => 1) a → ℝ)
        (B : ℝ),
        (∀ H w, 0 ≤ Φ H w) → (∀ H w, Φ H w ≤ B) →
        (∀ H H' w, (∀ c : Fin 1, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) →
        𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
          𝔼 y' : Batches 2 (fun _ => 1) 1, Φ (repOf b cut θ y') (y' a) + B * tv a) ∧
      (∀ θ : Fin 1 → Unit,
        𝔼 x : Batch 2 (fun _ => 1) 0,
          (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) ≤ τ) ∧
      ¬ (Real.sqrt (𝔼 g : Fin 9 → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin 9 → Batch 2 (fun _ => 1) 0,
            dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2) - 2 * Real.sqrt cS ≤
          Real.sqrt 9 * (2 * ∑ a : Fin 1,
            Real.sqrt (((fun _ : ℕ => 1) a : ℕ) * (cf * J ^ 2) + 4 * cS * tv a) +
            Real.sqrt (cl + cS * τ))) := by
  refine ⟨fun _ _ _ => 0, fun _ _ => false, fun _ _ => 0, fun _ => 1, fun _ => zero_le_one,
    fun u => sumLamps u.lamps, 0, 0, 1, 0, 0, 0, fun _ => 0, fun _ => (), fun _ _ _ => True,
    by simp, le_rfl, le_rfl,
    fun _ _ h => dist_sumLamps_sq_le_of_eq h zero_le_one,
    fun _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ _ _ _ h1 => dist_sumLamps_sq_le_one h1, ?_,
    lampChart_hJ_const,
    lampChart_hP1_one false (fun _ _ => 0) (fun _ _ _ => 0),
    fun _ => by simp only [Typical, implies_true, ↓reduceIte, Fintype.expect_const, le_rfl], ?_⟩
  · intro hlist
    let g0 : Fin 9 → Batch 2 (fun _ => 1) 0 := fun _ _ => 0
    let g1 : Fin 9 → Batch 2 (fun _ => 1) 0 := Function.update g0 0 (fun _ => 1)
    have h := hlist ⟨g0, fun _ => (), fun _ _ => false⟩ ⟨g1, fun _ => (), fun _ _ => false⟩ 0
      rfl rfl (fun _ => trivial) (fun i hi => (Function.update_of_ne hi _ _).symm)
      (by
        simp only [list, mem_filter, mem_univ, true_and]
        intro a
        funext k
        simp [readRep, Report.read_apply])
    have hs0 : sumLamps g0 = 0 := by simp [sumLamps, g0]
    have hs1 : sumLamps g1 = 1 := by
      rw [sumLamps, Finset.sum_eq_single (0 : Fin 9)]
      · simp [g1]
      · intro i _ hi
        simp [g1, g0, Function.update_of_ne hi]
      · intro hm
        exact absurd (mem_univ 0) hm
    dsimp only at h
    rw [hs0, hs1, Real.dist_eq] at h
    norm_num at h
  · simp only [ref, expect_sumLamps_dist_sq 9, Real.sqrt_one, Fin.sum_univ_one]
    have hlt := sqrt_nine_halves_gt_two
    norm_num at hlt ⊢
    linarith

open Classical in
/-- Necessity of `hτ` in `separation_le`: with `M = 9`, `P = 1`, `cS = 1`, `cl = 0`, `typ = False`
(so the true nontypical fraction is `1`), claiming `τ = 0` gives `√(9 / 2) - 2 > 0 = RHS`. -/
theorem lampChart_separation_drop_hTau :
    ∃ (σ : ∀ a, Batch 2 (fun _ => 1) a → Batch 2 (fun _ => 1) (a + 1)) (b : Unit → Fin 2 → Bool)
      (cut : ℕ → Unit → ℕ) (q : Unit → ℝ) (_ : ∀ ℓ, 0 ≤ q ℓ)
      (p : State 2 (fun _ => 1) Unit 1 9 → ℝ) (cf cb cS cl J τ : ℝ) (tv : Fin 1 → ℝ)
      (θ₀ : Fin 1 → Unit) (typ : ∀ a, Unit → (Fin ((fun _ : ℕ => 1) a) → Bool) → Prop),
      ∑ ℓ, q ℓ = 1 ∧ 0 ≤ cf ∧ 0 ≤ cl ∧
      (∀ u v, u.lamps = v.lamps → dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v, u.lamps = v.lamps → OneBit u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cf) ∧
      (∀ u v c, u.lamps = v.lamps → AgreeOff c u.chart v.chart u.reports v.reports →
        dist (p u) (p v) ^ 2 ≤ cb) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → OneLamp j u.lamps v.lamps →
        dist (p u) (p v) ^ 2 ≤ cS) ∧
      (∀ u v j, u.chart = v.chart → u.reports = v.reports → Typical typ u.chart u.reports →
        OneLamp j u.lamps v.lamps →
        v.lamps j - u.lamps j ∈ list σ (readRep b cut) u.chart u.reports →
        dist (p u) (p v) ^ 2 ≤ cl) ∧
      (∀ (z : Unit → Bool → ℝ) (u : Fin 2 → ℝ), (∀ ℓ, dist (z ℓ false) (z ℓ true) ^ 2 ≤ cf) →
        (∀ ℓ β ℓ' β', dist (z ℓ β) (z ℓ' β') ^ 2 ≤ cb) →
        (∀ i, CAT0.IsBarycenter q (fun ℓ => z ℓ (b ℓ i)) (u i)) →
        𝔼 i, 𝔼 i', dist (u i) (u i') ^ 2 ≤ cf * J ^ 2) ∧
      (∀ (a : Fin 1) (θ : Fin 1 → Unit) (Φ : Reports (fun _ => 1) 1 → Batch 2 (fun _ => 1) a → ℝ)
        (B : ℝ),
        (∀ H w, 0 ≤ Φ H w) → (∀ H w, Φ H w ≤ B) →
        (∀ H H' w, (∀ c : Fin 1, (c : ℕ) < a → H c = H' c) → Φ H w = Φ H' w) →
        𝔼 x, Φ (repOf b cut θ (chainB σ x)) (HashChain.chain σ x a) ≤
          𝔼 y' : Batches 2 (fun _ => 1) 1, Φ (repOf b cut θ y') (y' a) + B * tv a) ∧
      ¬ (∀ θ : Fin 1 → Unit,
        𝔼 x : Batch 2 (fun _ => 1) 0,
          (if Typical typ θ (repOf b cut θ (chainB σ x)) then (0 : ℝ) else 1) ≤ τ) ∧
      ¬ (Real.sqrt (𝔼 g : Fin 9 → Batch 2 (fun _ => 1) 0, 𝔼 g' : Fin 9 → Batch 2 (fun _ => 1) 0,
            dist (p (ref θ₀ g)) (p (ref θ₀ g')) ^ 2) - 2 * Real.sqrt cS ≤
          Real.sqrt 9 * (2 * ∑ a : Fin 1,
            Real.sqrt (((fun _ : ℕ => 1) a : ℕ) * (cf * J ^ 2) + 4 * cS * tv a) +
            Real.sqrt (cl + cS * τ))) := by
  refine ⟨zeroSigma, fun _ _ => false, fun _ _ => 0, fun _ => 1, fun _ => zero_le_one,
    fun u => sumLamps u.lamps, 0, 0, 1, 0, 0, 0, fun _ => 0, fun _ => (), fun _ _ _ => False,
    by simp, le_rfl, le_rfl,
    fun _ _ h => dist_sumLamps_sq_le_of_eq h zero_le_one,
    fun _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ _ h _ => dist_sumLamps_sq_le_of_eq h le_rfl,
    fun _ _ _ _ _ h1 => dist_sumLamps_sq_le_one h1,
    fun _ _ _ _ _ ht => False.elim (ht 0),
    lampChart_hJ_const,
    lampChart_hP1_one false (fun _ _ => 0) zeroSigma, ?_, ?_⟩
  · intro htau
    have h0 := htau (fun _ => ())
    have hnt : ∀ x, ¬ Typical (fun _ _ _ => False) (fun _ : Fin 1 => ())
        (repOf (fun _ _ => false) (fun _ _ => 0) (fun _ => ())
          (chainB zeroSigma x)) := fun _ ht => ht (0 : Fin 1)
    simp only [hnt, ↓reduceIte, Fintype.expect_const] at h0
    norm_num at h0
  · simp only [ref, expect_sumLamps_dist_sq 9, Real.sqrt_one, Fin.sum_univ_one]
    have hlt := sqrt_nine_halves_gt_two
    norm_num at hlt ⊢
    linarith

end LampChart

/-! ### 4. Relative Approximate Counting (`ApproximateCounting/Relative.lean`) -/

section ApproximateCounting

open Cslib.Probability Cslib.Probability.ApproximateCounting

/-- Necessity of `hse : s ^ k ≤ e` in `le_nthRoot_and_mul_nthRoot_le`: at `k = 1`, `s = 2`, `e = 1`,
`c = 1`, `p = 1`, `e ≤ c * s ^ k` and `c * p ^ k ≤ (p + 1) ^ k` hold, yet `2 ≤ Nat.nthRoot 1 1 = 1`
fails. -/
theorem nthRoot_relative_drop_lower :
    ∃ k s e c p : ℕ,
      k ≠ 0 ∧ e ≤ c * s ^ k ∧ c * p ^ k ≤ (p + 1) ^ k ∧ ¬ (s ^ k ≤ e) ∧
      ¬ (s ≤ Nat.nthRoot k e ∧ p * Nat.nthRoot k e ≤ (p + 1) * s) := by
  refine ⟨1, 2, 1, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
  rintro ⟨hle, -⟩
  have h1 : Nat.nthRoot 1 1 ≤ 1 := by
    have := Nat.pow_nthRoot_le (a := 1) (n := 1) (Or.inl (by omega))
    simpa only [pow_one] using this
  omega

/-- Necessity of `hes : e ≤ c * s ^ k` in `le_nthRoot_and_mul_nthRoot_le`: at `k = 1`, `s = 1`,
`e = 3`, `c = 1`, `p = 1`, `s ^ k ≤ e` and `c * p ^ k ≤ (p + 1) ^ k` hold, yet
`1 * Nat.nthRoot 1 3 = 3 ≤ 2 = (1 + 1) * 1` fails. -/
theorem nthRoot_relative_drop_upper :
    ∃ k s e c p : ℕ,
      k ≠ 0 ∧ s ^ k ≤ e ∧ c * p ^ k ≤ (p + 1) ^ k ∧ ¬ (e ≤ c * s ^ k) ∧
      ¬ (s ≤ Nat.nthRoot k e ∧ p * Nat.nthRoot k e ≤ (p + 1) * s) := by
  refine ⟨1, 1, 3, 1, 1, by omega, by omega, by omega, by omega, ?_⟩
  rintro ⟨-, hle⟩
  have h3 : 3 ≤ Nat.nthRoot 1 3 := (Nat.le_nthRoot_iff (by omega)).2 (by omega)
  omega

/-- Necessity of `hc : c * p ^ k ≤ (p + 1) ^ k` in `le_nthRoot_and_mul_nthRoot_le`: at `k = 1`,
`s = 1`, `e = 3`, `c = 3`, `p = 1`, `s ^ k ≤ e ≤ c * s ^ k` holds, yet `1 * 3 ≤ 2 * 1` fails. -/
theorem nthRoot_relative_drop_c_bound :
    ∃ k s e c p : ℕ,
      k ≠ 0 ∧ s ^ k ≤ e ∧ e ≤ c * s ^ k ∧ ¬ (c * p ^ k ≤ (p + 1) ^ k) ∧
      ¬ (s ≤ Nat.nthRoot k e ∧ p * Nat.nthRoot k e ≤ (p + 1) * s) := by
  refine ⟨1, 1, 3, 3, 1, by omega, by omega, by omega, by omega, ?_⟩
  rintro ⟨-, hle⟩
  have h3 : 3 ≤ Nat.nthRoot 1 3 := (Nat.le_nthRoot_iff (by omega)).2 (by omega)
  omega

/-- Necessity of `hS : #S ≤ 2 ^ n` in `dens_filter_not_hashEstimate_le`: at `n = 0`, `r = 1`,
hashing `S = Finset.univ` on `Fin 5 → ZMod 2` (`#S = 32 > 1 = 2 ^ 0`) with the pairwise-independent
affine hash family yields `hashEstimate ≤ 1`, so `32 ≤ 16 * hashEstimate` fails for every seed,
giving failure probability `1 > 8 / 9`. -/
theorem hashEstimate_drop_card_le_two_pow :
    ∃ (n r : ℕ) (S : Finset (Fin 5 → ZMod 2)),
      let ι := fun j => Matrix (Fin j) (Fin 5) (ZMod 2) × (Fin j → ZMod 2)
      let Y := fun j => Fin j → ZMod 2
      let h : ∀ j, ι j → (Fin 5 → ZMod 2) → Y j := fun _ => affineHash
      let y : ∀ j, Y j := fun _ => 0
      (∀ j, IsPairwiseIndependentHash (h j)) ∧ (∀ j, Fintype.card (Y j) = 2 ^ j) ∧
      ¬ (#S ≤ 2 ^ n) ∧
      ¬ (dens {ω : ∀ j : Fin (n + 1), Fin (2 * r) → ι j |
          ¬ (hashEstimate h y S ω ≤ 8 * #S ∧ #S ≤ 16 * hashEstimate h y S ω)} ≤
        ((n : ℚ≥0) + 1) * (8 / 9) ^ r) := by
  refine ⟨0, 1, Finset.univ, ?_⟩
  intro ι Y h y
  refine ⟨fun _ => isPairwiseIndependentHash_affineHash,
    fun j => by rw [Fintype.card_fun, ZMod.card, Fintype.card_fin], ?_, ?_⟩
  · rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    norm_num
  · have hall : ({ω : ∀ j : Fin (0 + 1), Fin (2 * 1) → ι j |
        ¬ (hashEstimate h y Finset.univ ω ≤ 8 * #(Finset.univ : Finset (Fin 5 → ZMod 2)) ∧
          #(Finset.univ : Finset (Fin 5 → ZMod 2)) ≤
            16 * hashEstimate h y Finset.univ ω)} : Finset _) = Finset.univ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rintro ⟨-, hge⟩
      have hest : hashEstimate h y Finset.univ ω ≤ 1 := by
        unfold hashEstimate estimate
        split_ifs
        · have h0 : Nat.findGreatest (hashAnswer h y Finset.univ ω) 0 = 0 :=
            Nat.eq_zero_of_le_zero (Nat.findGreatest_le 0)
          rw [h0, pow_zero]
        · exact Nat.zero_le 1
      have hcard : #(Finset.univ : Finset (Fin 5 → ZMod 2)) = 32 := by
        rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
        norm_num
      omega
    rw [hall, dens_univ]
    norm_num

/-- Necessity of `hh : ∀ j, IsPairwiseIndependentHash (h j)` in `dens_filter_not_hashEstimate_le`:
at `n = 4`, `r = 15`, `S = {false} ⊆ Bool`, the constant zero hash family into `Fin (2 ^ j)` answers
yes at every level `j ≤ 4`, producing `hashEstimate = 16 > 8 = 8 * #S` on every seed, so the
failure probability is `1 > 5 * (8 / 9) ^ 15`. -/
theorem hashEstimate_drop_pairwise_indep :
    ∃ (n r : ℕ) (h : ∀ j, Unit → Bool → Fin (2 ^ j)) (y : ∀ j, Fin (2 ^ j)) (S : Finset Bool),
      (∀ j, Fintype.card (Fin (2 ^ j)) = 2 ^ j) ∧ #S ≤ 2 ^ n ∧
      ¬ (∀ j, IsPairwiseIndependentHash (h j)) ∧
      ¬ (dens {ω : Fin (n + 1) → Fin (2 * r) → Unit |
          ¬ (hashEstimate h y S ω ≤ 8 * #S ∧ #S ≤ 16 * hashEstimate h y S ω)} ≤
        ((n : ℚ≥0) + 1) * (8 / 9) ^ r) := by
  let h : ∀ j, Unit → Bool → Fin (2 ^ j) := fun _ _ _ => ⟨0, by positivity⟩
  let y : ∀ j, Fin (2 ^ j) := fun _ => ⟨0, by positivity⟩
  refine ⟨4, 15, h, y, {false}, fun _ => Fintype.card_fin _, by simp, ?_, ?_⟩
  · intro hh
    have h1 := (hh 1).dens_filter_apply_eq false (⟨1, by decide⟩ : Fin (2 ^ 1))
    have hemp : ({s : Unit | h 1 s false = (⟨1, by decide⟩ : Fin (2 ^ 1))} : Finset _) = ∅ := by
      ext s; simp [h]
    rw [hemp, dens_empty, Fintype.card_fin] at h1
    norm_num at h1
  · have hall : ({ω : Fin (4 + 1) → Fin (2 * 15) → Unit |
        ¬ (hashEstimate h y {false} ω ≤ 8 * #({false} : Finset Bool) ∧
          #({false} : Finset Bool) ≤ 16 * hashEstimate h y {false} ω)} : Finset _) =
        Finset.univ := by
      ext ω
      simp only [mem_filter, mem_univ, true_and, iff_true]
      rintro ⟨hle, -⟩
      have hans : ∀ j ≤ 4, hashAnswer h y {false} ω j := fun j hj => by
        refine ⟨Nat.lt_succ_of_le hj, ?_⟩
        have hallk : (Finset.univ.filter fun k : Fin (2 * 15) =>
            y j ∈ Finset.image (h j (ω ⟨j, Nat.lt_succ_of_le hj⟩ k)) {false}) =
            Finset.univ := by
          ext k; simp [h, y]
        rw [hallk, card_univ, Fintype.card_fin]
        omega
      have hest : hashEstimate h y {false} ω = 16 := by
        unfold hashEstimate estimate
        rw [ite_eq_left (hans 0 (Nat.zero_le 4))]
        have hfg : Nat.findGreatest (hashAnswer h y {false} ω) 4 = 4 :=
          le_antisymm (Nat.findGreatest_le 4) (Nat.le_findGreatest le_rfl (hans 4 le_rfl))
        rw [hfg]
        norm_num
      simp only [hest, card_singleton] at hle
      omega
    rw [hall, dens_univ]
    norm_num

end ApproximateCounting

end CslibFrontierTests.HypothesisTightness
