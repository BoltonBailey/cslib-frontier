/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card

import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.U3Inverse
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic Regularisation and Exponential-Complexity Local Koopman–von Neumann over `𝔽₂ⁿ`

This module provides the regularity and density-increment infrastructure for the Quadratic
Bogolyubov Theorem over `𝔽₂ⁿ` from Castro-Silva, Golovnev, Gur, and Wolf (*A Quadratic Bogolyubov
Theorem and Quantum Worst-Case to Average-Case Reductions*, ECCC TR26-360 / arXiv:2612.09000):

* Relative density `relDensity` (`δ_W(A)`) and quadratic bias `quadBias` (`β_W(A)`),
* **Lemma 4.5 (`lem:density`)**: `density_increment_of_quad_corr` (quadratic correlation yields a
  level-set density increment),
* **Lemma 4.6 (`lem:regularisation`)**: `regularisation_step` for `QuadraticVariety`, and
* **Appendix F / Theorem F.2 (`thm:GT`) over `𝔽₂ⁿ` with exponential complexity**:
  `PureQuadraticFactor` and `PureQuadraticFactor.local_koopman_von_neumann_f2_exp`. Because the
  underlying `U³` inverse theorem (`u3_inverse_affineSubspace`) uses Ruzsa's torsion Freiman bound
  (`u3InverseBound η = 2 ^ (-Ω(η ^ (-640)))`), the step bound `kvNExpMaxSteps ε η` is exponential
  in `η ^ (-640)` rather than the `poly((ε η)⁻¹)` bound of TR26-360 Theorem F.2 (which uses
  Tulsiani–Wolf); the polynomial upgrade is tracked in `#18399`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### Relative Density, Quadratic Bias, and Partition Jensen Inequality -/

/-- Relative density `δ_W(A) = |A ∩ W| / |W|` of `A` inside a finite set `W ⊆ 𝔽₂ⁿ`. -/
noncomputable def relDensity {n : ℕ} (W A : Finset (Fin n → ZMod 2)) : ℝ :=
  ((A ∩ W).card : ℝ) / (W.card : ℝ)

/-- Defining equation for `relDensity`. -/
theorem relDensity_eq {n : ℕ} (W A : Finset (Fin n → ZMod 2)) :
    relDensity W A = ((A ∩ W).card : ℝ) / (W.card : ℝ) := by
  rfl

/-- Nonnegativity of `relDensity`. -/
@[simp]
theorem relDensity_nonneg {n : ℕ} (W A : Finset (Fin n → ZMod 2)) :
    0 ≤ relDensity W A := by
  unfold relDensity
  positivity

scoped grind_pattern relDensity_nonneg => relDensity W A

/-- Upper bound `relDensity W A ≤ 1`. -/
theorem relDensity_le_one {n : ℕ} (W A : Finset (Fin n → ZMod 2)) :
    relDensity W A ≤ 1 := by
  unfold relDensity
  by_cases hW : W.card = 0
  · simp [hW]
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW))]
    exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- Relative density on `univ` equals `|A| / 2^n`. -/
@[simp, scoped grind =]
theorem relDensity_univ {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    relDensity univ A = (A.card : ℝ) / (2 : ℝ) ^ n := by
  unfold relDensity
  simp [Fintype.card_fin, ZMod.card]

/-- Quadratic bias `β_W(A) = ‖1_{A ∩ W} - δ_W(A) 1_W‖_{U³(W)}` of Section 4.1 of TR26-360. -/
noncomputable def quadBias {n : ℕ} (W : QuadraticVariety n)
    (A : Finset (Fin n → ZMod 2)) : ℝ :=
  localGowersU3 W (fun x => indicatorC A x - (relDensity W.carrier A : ℂ))

/-- Defining equation for `quadBias`. -/
theorem quadBias_eq {n : ℕ} (W : QuadraticVariety n) (A : Finset (Fin n → ZMod 2)) :
    quadBias W A = localGowersU3 W (fun x => indicatorC A x - (relDensity W.carrier A : ℂ)) := by
  rfl

/-- Averaging over a finite partition into disjoint pieces: some nonempty piece has relative
density at least that of the union. -/
private theorem exists_piece_relDensity_ge {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Finset (Fin n → ZMod 2)) (S A : Finset (Fin n → ZMod 2))
    (hS : S.Nonempty) (hdisj : (I : Set ι).PairwiseDisjoint P)
    (hcov : I.biUnion P = S) :
    ∃ i ∈ I, (P i).Nonempty ∧ relDensity S A ≤ relDensity (P i) A := by
  classical
  by_contra hnone
  push Not at hnone
  have hsum_card : (S.card : ℝ) = ∑ i ∈ I, ((P i).card : ℝ) := by
    rw [← hcov, Finset.card_biUnion hdisj, Nat.cast_sum]
  have hsum_inter : ((A ∩ S).card : ℝ) = ∑ i ∈ I, ((A ∩ P i).card : ℝ) := by
    have hcovA : I.biUnion (fun i => A ∩ P i) = A ∩ S := by
      ext x
      simp only [← hcov, mem_biUnion, mem_inter]
      exact ⟨fun ⟨a, ha, hxA, hxP⟩ => ⟨hxA, a, ha, hxP⟩,
        fun ⟨hxA, a, ha, hxP⟩ => ⟨a, ha, hxA, hxP⟩⟩
    have hdisjA : (I : Set ι).PairwiseDisjoint (fun i => A ∩ P i) := fun i hi j hj hij =>
      (hdisj hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← hcovA, Finset.card_biUnion hdisjA, Nat.cast_sum]
  have hstrict : ∑ i ∈ I, ((A ∩ P i).card : ℝ) < ∑ i ∈ I, relDensity S A * ((P i).card : ℝ) := by
    obtain ⟨i₀, hi₀, hPi₀⟩ : ∃ i₀ ∈ I, (P i₀).Nonempty := by
      obtain ⟨x, hx⟩ := hS
      rw [← hcov, mem_biUnion] at hx
      obtain ⟨i₀, hi₀, hxi₀⟩ := hx
      exact ⟨i₀, hi₀, ⟨x, hxi₀⟩⟩
    refine Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩
    · by_cases hne : (P i).Nonempty
      · have hlt := hnone i hi hne
        have hpos : (0 : ℝ) < ((P i).card : ℝ) := Nat.cast_pos.mpr hne.card_pos
        exact ((div_lt_iff₀ hpos).mp hlt).le
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    · have hlt := hnone i₀ hi₀ hPi₀
      have hpos : (0 : ℝ) < ((P i₀).card : ℝ) := Nat.cast_pos.mpr hPi₀.card_pos
      exact (div_lt_iff₀ hpos).mp hlt
  rw [← Finset.mul_sum, ← hsum_card, ← hsum_inter] at hstrict
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have heq : relDensity S A * (S.card : ℝ) = ((A ∩ S).card : ℝ) := by
    unfold relDensity
    exact div_mul_cancel₀ _ hSpos.ne'
  linarith

/-- Partition Jensen / Cauchy–Schwarz inequality for `L²` density energy: refining a finite set `S`
into disjoint pieces `P i` never decreases `|S| · δ_S(A)²`. -/
private theorem card_mul_relDensity_sq_le_sum_partition {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Finset (Fin n → ZMod 2)) (S A : Finset (Fin n → ZMod 2))
    (hdisj : (I : Set ι).PairwiseDisjoint P) (hcov : I.biUnion P = S) :
    (S.card : ℝ) * relDensity S A ^ 2 ≤
      ∑ i ∈ I, ((P i).card : ℝ) * relDensity (P i) A ^ 2 := by
  classical
  by_cases hS : S.card = 0
  · simp only [hS, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hS)
    let J := I.filter fun i => (P i).Nonempty
    have hsum_card : (S.card : ℝ) = ∑ i ∈ J, ((P i).card : ℝ) := by
      have h1 : (S.card : ℝ) = ∑ i ∈ I, ((P i).card : ℝ) := by
        rw [← hcov, Finset.card_biUnion hdisj, Nat.cast_sum]
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hne : (P i).Nonempty
      · simp [hne]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hsum_inter : ((A ∩ S).card : ℝ) = ∑ i ∈ J, ((A ∩ P i).card : ℝ) := by
      have hcovA : I.biUnion (fun i => A ∩ P i) = A ∩ S := by
        ext x
        simp only [mem_biUnion, mem_inter, ← hcov]
        exact ⟨fun ⟨i, hi, hxA, hxP⟩ => ⟨hxA, i, hi, hxP⟩,
          fun ⟨hxA, i, hi, hxP⟩ => ⟨i, hi, hxA, hxP⟩⟩
      have hdisjA : (I : Set ι).PairwiseDisjoint (fun i => A ∩ P i) := fun i hi j hj hij =>
        (hdisj hi hj hij).mono Finset.inter_subset_right Finset.inter_subset_right
      have h1 : ((A ∩ S).card : ℝ) = ∑ i ∈ I, ((A ∩ P i).card : ℝ) := by
        rw [← hcovA, Finset.card_biUnion hdisjA, Nat.cast_sum]
      rw [h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hne : (P i).Nonempty
      · simp [hne]
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        simp [hne]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq J
      (fun i => Real.sqrt ((P i).card : ℝ))
      (fun i => ((A ∩ P i).card : ℝ) / Real.sqrt ((P i).card : ℝ))
    have hL : (∑ i ∈ J, Real.sqrt ((P i).card : ℝ) *
        (((A ∩ P i).card : ℝ) / Real.sqrt ((P i).card : ℝ))) = ((A ∩ S).card : ℝ) := by
      rw [hsum_inter]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : (0 : ℝ) < ((P i).card : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hi).right.card_pos
      exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne'
    have hR1 : (∑ i ∈ J, Real.sqrt ((P i).card : ℝ) ^ 2) = (S.card : ℝ) := by
      rw [hsum_card]
      exact Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Nat.cast_nonneg _)
    have hR2 : (∑ i ∈ J, (((A ∩ P i).card : ℝ) / Real.sqrt ((P i).card : ℝ)) ^ 2) =
        ∑ i ∈ J, ((P i).card : ℝ) * relDensity (P i) A ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hpos : (0 : ℝ) < ((P i).card : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hi).right.card_pos
      rw [div_pow, Real.sq_sqrt hpos.le, relDensity, div_pow]
      field_simp
    rw [hL, hR1, hR2] at hcs
    have hleJ : (S.card : ℝ) * relDensity S A ^ 2 ≤
        ∑ i ∈ J, ((P i).card : ℝ) * relDensity (P i) A ^ 2 := by
      have hrew : (S.card : ℝ) * relDensity S A ^ 2 = ((A ∩ S).card : ℝ) ^ 2 / (S.card : ℝ) := by
        unfold relDensity
        rw [div_pow]
        field_simp
      rw [hrew, div_le_iff₀ hSpos, mul_comm]
      exact hcs
    exact hleJ.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun i _ _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

/-! ### Lemma 4.5 (`lem:density`): Density Increment from Quadratic Correlation -/

/-- Adding a single quadratic constraint `q x = b` to a `QuadraticVariety`. -/
@[expose] def QuadraticVariety.addQuad {n : ℕ} (W : QuadraticVariety n)
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) (b : ZMod 2) :
    QuadraticVariety n where
  origin := W.origin
  dir := W.dir
  quadCount := W.quadCount + 1
  quads := Fin.snoc W.quads q
  quads_deg := fun j =>
    Fin.lastCases (by simpa [Fin.snoc_last] using hq)
      (fun i => by simpa [Fin.snoc_castSucc] using W.quads_deg i) j
  rhs := Fin.snoc W.rhs b

/-- Linear codimension is unchanged by `QuadraticVariety.addQuad`. -/
@[scoped grind =]
theorem QuadraticVariety.addQuad_linCodim {n : ℕ} (W : QuadraticVariety n)
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) (b : ZMod 2) :
    (W.addQuad q hq b).linCodim = W.linCodim := by
  simp [addQuad, linCodim_eq]

/-- Carrier of `W.addQuad q hq b` is `W.carrier.filter (fun x => q x = b)`. -/
@[simp, scoped grind =]
theorem QuadraticVariety.carrier_addQuad {n : ℕ} (W : QuadraticVariety n)
    (q : (Fin n → ZMod 2) → ZMod 2) (hq : boolAlgDeg q ≤ 2) (b : ZMod 2) :
    (W.addQuad q hq b).carrier = W.carrier.filter (fun x => q x = b) := by
  classical
  ext x
  simp only [QuadraticVariety.mem_carrier, QuadraticVariety.addQuad, mem_filter]
  constructor
  · rintro ⟨hdir, hall⟩
    refine ⟨⟨hdir, fun j => ?_⟩, ?_⟩
    · simpa [Fin.snoc_castSucc] using hall j.castSucc
    · simpa [Fin.snoc_last] using hall (Fin.last W.quadCount)
  · rintro ⟨⟨hdir, hall⟩, hqb⟩
    refine ⟨hdir, fun j => Fin.lastCases ?_ (fun i => ?_) j⟩
    · simpa [Fin.snoc_last] using hqb
    · simpa [Fin.snoc_castSucc] using hall i

/-- Pointwise signed-sum identity on a finite set `W` partitioned by `q : 𝔽₂ⁿ → 𝔽₂`. -/
private theorem density_increment_level_sums {n : ℕ} (W A : Finset (Fin n → ZMod 2))
    (hW : W.Nonempty) (q : (Fin n → ZMod 2) → ZMod 2) (δ : ℝ) :
    let s : ZMod 2 → ℝ := fun b =>
      (∑ x ∈ W.filter (fun x => q x = b), ((if x ∈ A then (1 : ℝ) else 0) - δ)) / (W.card : ℝ)
    (∀ b : ZMod 2, s b = (((W.filter fun x => q x = b).card : ℝ) / (W.card : ℝ)) *
      (relDensity (W.filter fun x => q x = b) A - δ)) ∧
    s 0 + s 1 = relDensity W A - δ ∧
    ‖𝔼 x : W, (indicatorC A x.val - (δ : ℂ)) * zmod2SignC (q x.val)‖ = |s 0 - s 1| := by
  classical
  intro s
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  have hcard_inter : ∀ S : Finset (Fin n → ZMod 2), (S.filter (· ∈ A)).card = (A ∩ S).card :=
    fun S => by
      congr 1
      ext x
      simp [and_comm]
  refine ⟨fun b => ?_, ?_, ?_⟩
  · dsimp only [s, relDensity]
    have hsum : (∑ x ∈ W.filter (fun x => q x = b), ((if x ∈ A then (1 : ℝ) else 0) - δ)) =
        ((A ∩ W.filter (fun x => q x = b)).card : ℝ) -
          ((W.filter (fun x => q x = b)).card : ℝ) * δ := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_boole, hcard_inter]
    rw [hsum]
    by_cases hcard : (W.filter fun x => q x = b).card = 0
    · have hA0 : (A ∩ W.filter fun x => q x = b).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans hcard.le)
      simp [hcard, hA0]
    · have hcpos : ((W.filter fun x => q x = b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard
      field_simp
  · dsimp only [s]
    rw [← add_div]
    have hdisj : Disjoint (W.filter fun x => q x = 0) (W.filter fun x => q x = 1) := by
      rw [Finset.disjoint_left]
      intro x h0 h1
      exact absurd ((mem_filter.mp h0).right.symm.trans (mem_filter.mp h1).right) (by decide)
    have hunion : (W.filter fun x => q x = 0) ∪ (W.filter fun x => q x = 1) = W := by
      ext x
      simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hx => by
        rcases ZMod.eq_zero_or_one (q x) with h | h <;> simp [hx, h]⟩
    rw [← Finset.sum_union hdisj, hunion, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.sum_boole, sub_div, mul_div_cancel_left₀ _ hWpos.ne', hcard_inter]
    rfl
  · have hreal : (𝔼 x : W, (indicatorC A x.val - (δ : ℂ)) * zmod2SignC (q x.val)) =
        ((s 0 - s 1 : ℝ) : ℂ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe]
      dsimp only [s]
      rw [← sub_div, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sub]
      congr 1
      rw [Finset.sum_coe_sort W (fun x => (indicatorC A x - (δ : ℂ)) * zmod2SignC (q x))]
      have h01 : (0 : ZMod 2) ≠ 1 := by decide
      have h10 : (1 : ZMod 2) ≠ 0 := by decide
      have hsplit : ∀ x : Fin n → ZMod 2,
          (indicatorC A x - (δ : ℂ)) * zmod2SignC (q x) =
          (if q x = 0 then (((if x ∈ A then (1 : ℝ) else 0) - δ : ℝ) : ℂ) else 0) -
          (if q x = 1 then (((if x ∈ A then (1 : ℝ) else 0) - δ : ℝ) : ℂ) else 0) := fun x => by
        rcases ZMod.eq_zero_or_one (q x) with h | h <;>
          by_cases hxA : x ∈ A <;>
          simp [indicatorC, zmod2SignC, zmod2Sign, h, hxA, h01, h10]
      rw [Finset.sum_congr rfl fun x _ => hsplit x, Finset.sum_sub_distrib,
        ← Finset.sum_filter, ← Finset.sum_filter, Complex.ofReal_sum, Complex.ofReal_sum]
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]

/-- **Lemma 4.5 (`lem:density`) of TR26-360 — Density increment**:
if `W ⊆ 𝔽₂ⁿ` is nonempty with `δ ≤ δ_W(A)` and `‖𝔼_{x ∈ W} (1_A(x) - δ) (-1)^{q(x)}‖ ≥ γ > 0`,
then some level set `W_b = {x ∈ W : q(x) = b}` (`b ∈ 𝔽₂`) is nonempty and satisfies
`δ_{W_b}(A) ≥ δ + (γ / 4) * (|W| / |W_b|)` (and in particular `≥ δ + γ / 4`). -/
theorem density_increment_of_quad_corr {n : ℕ} (W A : Finset (Fin n → ZMod 2))
    (hW : W.Nonempty) {q : (Fin n → ZMod 2) → ZMod 2} {δ γ : ℝ} (hγ : 0 < γ)
    (hδ : δ ≤ relDensity W A)
    (hcorr : γ ≤ ‖𝔼 x : W, (indicatorC A x.val - (δ : ℂ)) * zmod2SignC (q x.val)‖) :
    ∃ b : ZMod 2,
      let Wb := W.filter fun x => q x = b
      Wb.Nonempty ∧
      δ + (γ / 4) * ((W.card : ℝ) / (Wb.card : ℝ)) ≤ relDensity Wb A ∧
      δ + γ / 4 ≤ relDensity Wb A := by
  classical
  have hWpos : (0 : ℝ) < (W.card : ℝ) := Nat.cast_pos.mpr hW.card_pos
  obtain ⟨hs_rel, hsum01, hdiff01⟩ := density_increment_level_sums W A hW q δ
  set s : ZMod 2 → ℝ := fun b =>
    (∑ x ∈ W.filter (fun x => q x = b), ((if x ∈ A then (1 : ℝ) else 0) - δ)) / (W.card : ℝ)
  have hge_half : ∃ b : ZMod 2, γ / 2 ≤ s b := by
    rw [hdiff01] at hcorr
    rcases le_or_gt 0 (s 0 - s 1) with hpos | hneg
    · rw [abs_of_nonneg hpos] at hcorr
      exact ⟨0, by linarith⟩
    · rw [abs_of_neg hneg] at hcorr
      exact ⟨1, by linarith⟩
  obtain ⟨b, hsb⟩ := hge_half
  have hne : (W.filter fun x => q x = b).Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have h0 : s b = 0 := by simp [s, hne]
    linarith
  have hWb_pos : (0 : ℝ) < ((W.filter fun x => q x = b).card : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  have h1 : (γ / 2) * ((W.card : ℝ) / ((W.filter fun x => q x = b).card : ℝ)) ≤
      relDensity (W.filter fun x => q x = b) A - δ := by
    rw [hs_rel b] at hsb
    have hmul := mul_le_mul_of_nonneg_right hsb
      (show 0 ≤ (W.card : ℝ) / ((W.filter fun x => q x = b).card : ℝ) by positivity)
    have hcancel : (((W.filter fun x => q x = b).card : ℝ) / (W.card : ℝ)) *
        (relDensity (W.filter fun x => q x = b) A - δ) *
        ((W.card : ℝ) / ((W.filter fun x => q x = b).card : ℝ)) =
        relDensity (W.filter fun x => q x = b) A - δ := by field_simp
    linarith
  have hle_card : ((W.filter fun x => q x = b).card : ℝ) ≤ (W.card : ℝ) := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hratio : 1 ≤ (W.card : ℝ) / ((W.filter fun x => q x = b).card : ℝ) :=
    (one_le_div hWb_pos).mpr hle_card
  exact ⟨b, hne, by nlinarith, by nlinarith⟩

/-! ### Core Subspace Rank-Reduction Lemma & Lemma 4.6 (`lem:regularisation`) -/

/-- **Low-rank linear-combination elimination lemma**:
if a nonzero linear combination `Q = ∑ j, c j * Φ j` of `d + 1` quadratics has rank `< R` on `V`,
then there exist an index `j₀` with `c j₀ = 1` and a subspace `K ≤ V` of codimension `≤ R` in `V`
such that `Q` is constant on every coset of `K` inside `t + V`. -/
private theorem exists_subspace_red_of_low_rank {n d R : ℕ}
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (t : Fin n → ZMod 2)
    (Φ : Fin (d + 1) → (Fin n → ZMod 2) → ZMod 2)
    (hΦ : ∀ j, boolAlgDeg (Φ j) ≤ 2) (c : Fin (d + 1) → ZMod 2) (hc : c ≠ 0)
    (hr : quadRankOn V (fun x => ∑ j, c j * Φ j x) (boolAlgDeg_linComb_le_two Φ hΦ c) < R) :
    ∃ (j₀ : Fin (d + 1)) (K : Submodule (ZMod 2) (Fin n → ZMod 2)),
      c j₀ = 1 ∧ K ≤ V ∧
      Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) K + R ∧
      ∀ x : Fin n → ZMod 2, x + t ∈ V → ∀ k ∈ K,
        (∑ j, c j * Φ j (x + k)) = ∑ j, c j * Φ j x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (d + 1), c j₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hc (funext h)
  have hcj₀ : c j₀ = 1 := by
    rcases ZMod.eq_zero_or_one (c j₀) with h | h
    · exact absurd h hj₀
    · exact h
  let Q : (Fin n → ZMod 2) → ZMod 2 := fun x => ∑ j, c j * Φ j x
  have hQ : boolAlgDeg Q ≤ 2 := boolAlgDeg_linComb_le_two Φ hΦ c
  let K₀ : Submodule (ZMod 2) (Fin n → ZMod 2) := quadRadicalOn V Q hQ
  have hK₀V : K₀ ≤ V := fun _ hu => (mem_quadRadicalOn.mp hu).left
  let ℓ : K₀ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun k => Q (t + k.val) + Q t
      map_add' := fun k₁ k₂ => by
        have hsd := quad_second_deriv_eq_polar hQ t k₁.val k₂.val
        have hpol : quadPolarForm Q k₁.val k₂.val = 0 :=
          (mem_quadRadicalOn.mp k₁.property).right k₂.val (hK₀V k₂.property)
        rw [Submodule.coe_add, ← add_assoc]
        linear_combination hsd + hpol - CharTwo.add_self_eq_zero (Q (t + k₁.val)) -
          CharTwo.add_self_eq_zero (Q (t + k₂.val)) - CharTwo.add_self_eq_zero (Q t)
      map_smul' := fun a k => by
        rcases ZMod.eq_zero_or_one a with rfl | rfl
        · simp [CharTwo.add_self_eq_zero]
        · simp }
  let K : Submodule (ZMod 2) (Fin n → ZMod 2) := (LinearMap.ker ℓ).map K₀.subtype
  have hKK₀ : K ≤ K₀ := by
    rintro _ ⟨k, _, rfl⟩
    exact k.property
  have hKV : K ≤ V := hKK₀.trans hK₀V
  have hdim_K : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (LinearMap.ker ℓ) :=
    (Submodule.equivMapOfInjective K₀.subtype K₀.injective_subtype _).finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
  have hrng_le : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ℓ)
  have hK₀_le_V : Module.finrank (ZMod 2) K₀ ≤ Module.finrank (ZMod 2) V :=
    Submodule.finrank_mono hK₀V
  have hdim_bound : Module.finrank (ZMod 2) V ≤ Module.finrank (ZMod 2) K + R := by
    rw [quadRankOn_eq_sub] at hr
    change Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) K₀ < R at hr
    omega
  refine ⟨j₀, K, hcj₀, hKV, hdim_bound, fun x hxV k hk => ?_⟩
  rcases hk with ⟨⟨kv, hkv₀⟩, hker, rfl⟩
  have hℓ0 : Q (t + kv) + Q t = 0 := LinearMap.mem_ker.mp hker
  let u : Fin n → ZMod 2 := x + t
  have htu : t + u = x := by
    ext i
    simp only [u, Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (t i)
  have hsd := quad_second_deriv_eq_polar hQ t u kv
  have hpol : quadPolarForm Q u kv = 0 := by
    rw [quadPolarForm_symm]
    exact (mem_quadRadicalOn.mp hkv₀).right u hxV
  rw [htu] at hsd
  change Q (x + kv) = Q x
  exact CharTwo.add_eq_zero.mp (by linear_combination hsd + hpol - hℓ0)

/-- Pairwise disjointness of the cosets `orig + u + K` as `u` ranges over a complement `Usub`
of `K.comap V.subtype` inside `V`. -/
private theorem coset_partition_disjoint {n : ℕ} {V K : Submodule (ZMod 2) (Fin n → ZMod 2)}
    [DecidablePred (· ∈ K)] (orig : Fin n → ZMod 2) {Usub : Submodule (ZMod 2) V} [Fintype Usub]
    (hUcomp : IsCompl (K.comap V.subtype) Usub) :
    ((univ : Finset Usub) : Set Usub).PairwiseDisjoint
      (fun u => univ.filter fun x : Fin n → ZMod 2 => x + (orig + u.val.val) ∈ K) := by
  intro u₁ _ u₂ _ hne
  change Disjoint _ _
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  have h1 : x + (orig + u₁.val.val) ∈ K := (mem_filter.mp hx1).right
  have h2 : x + (orig + u₂.val.val) ∈ K := (mem_filter.mp hx2).right
  have hdiff : u₁.val.val + u₂.val.val ∈ K := by
    have hadd := K.add_mem h1 h2
    have heq : x + (orig + u₁.val.val) + (x + (orig + u₂.val.val)) = u₁.val.val + u₂.val.val := by
      ext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (x i) + CharTwo.add_self_eq_zero (orig i)
    rwa [heq] at hadd
  have h0 : u₁.val + u₂.val = 0 := by
    have hinf : u₁.val + u₂.val ∈ Usub ⊓ K.comap V.subtype :=
      ⟨Usub.add_mem u₁.property u₂.property, hdiff⟩
    rw [hUcomp.symm.inf_eq_bot] at hinf
    exact hinf
  apply hne
  apply Subtype.ext
  apply Subtype.ext
  ext i
  have hi := congrFun (congrArg Subtype.val h0) i
  simp only [Submodule.coe_add, Pi.add_apply, Submodule.coe_zero, Pi.zero_apply] at hi
  exact CharTwo.add_eq_zero.mp hi

/-- The cosets `orig + u + K` cover the ambient affine subspace `orig + V`. -/
private theorem coset_partition_biUnion {n : ℕ} {V K : Submodule (ZMod 2) (Fin n → ZMod 2)}
    [DecidablePred (· ∈ V)] [DecidablePred (· ∈ K)] (hKV : K ≤ V)
    (orig : Fin n → ZMod 2) {Usub : Submodule (ZMod 2) V} [Fintype Usub]
    (hUcomp : IsCompl (K.comap V.subtype) Usub) :
    (univ : Finset Usub).biUnion
      (fun u => univ.filter fun x : Fin n → ZMod 2 => x + (orig + u.val.val) ∈ K) =
    univ.filter fun x : Fin n → ZMod 2 => x + orig ∈ V := by
  ext x
  simp only [mem_biUnion, mem_univ, true_and, mem_filter]
  constructor
  · rintro ⟨u, hxK⟩
    have hadd := V.add_mem (hKV hxK) u.val.property
    have heq : x + (orig + u.val.val) + u.val.val = x + orig := by
      ext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (u.val.val i)
    rwa [heq] at hadd
  · intro hxV
    have hmem_sup : (⟨x + orig, hxV⟩ : V) ∈ Usub ⊔ K.comap V.subtype := by
      rw [hUcomp.symm.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hmem_sup with ⟨u, hu, k, hk, huk⟩
    refine ⟨⟨u, hu⟩, ?_⟩
    have heq : x + (orig + u.val) = k.val := by
      have hk' := congrArg Subtype.val huk
      simp only [Submodule.coe_add] at hk'
      ext i
      have hi := congrFun hk' i
      simp only [Pi.add_apply] at hi ⊢
      linear_combination -hi + CharTwo.add_self_eq_zero (u.val i)
    rw [heq]
    exact hk

/-- Single regularisation step for `QuadraticVariety`: if `W.carrier.Nonempty` and
`¬ W.RankAtLeast R`, then some sub-variety `W'` has `W'.quadCount + 1 = W.quadCount`,
`W'.linCodim ≤ W.linCodim + R`, `W'.carrier.Nonempty`, and `δ_W(A) ≤ δ_{W'}(A)`. -/
private theorem regularisation_single_step {n R : ℕ} (W : QuadraticVariety n)
    (A : Finset (Fin n → ZMod 2)) (hW : W.carrier.Nonempty) (hlow : ¬ W.RankAtLeast R) :
    ∃ W' : QuadraticVariety n,
      W'.carrier.Nonempty ∧
      W'.quadCount + 1 = W.quadCount ∧
      W'.linCodim ≤ W.linCodim + R ∧
      relDensity W.carrier A ≤ relDensity W'.carrier A := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases W with ⟨orig, V, qcnt, Φ, hΦ, rhs⟩
  cases qcnt with
  | zero => exact absurd (QuadraticVariety.rankAtLeast_of_quadCount_zero rfl R) hlow
  | succ d =>
    unfold QuadraticVariety.RankAtLeast at hlow
    push Not at hlow
    obtain ⟨c, hc, hr⟩ := hlow
    obtain ⟨j₀, K, hcj₀, hKV, hdim_bound, hQ_const⟩ :=
      exists_subspace_red_of_low_rank V orig Φ hΦ c hc hr
    obtain ⟨Usub, hUcomp⟩ := Submodule.exists_isCompl (K.comap V.subtype)
    let W0 : QuadraticVariety n := QuadraticVariety.mk orig V (d + 1) Φ hΦ rhs
    let P : Usub → Finset (Fin n → ZMod 2) := fun u =>
      W0.carrier ∩ (univ.filter fun x => x + (orig + u.val.val) ∈ K)
    have hdisj : ((univ : Finset Usub) : Set Usub).PairwiseDisjoint P := fun u₁ hu₁ u₂ hu₂ hne =>
      (coset_partition_disjoint orig hUcomp hu₁ hu₂ hne).mono
        Finset.inter_subset_right Finset.inter_subset_right
    have hcov : (univ : Finset Usub).biUnion P = W0.carrier := by
      have hbi := coset_partition_biUnion hKV orig hUcomp
      ext x
      simp only [mem_biUnion, mem_univ, true_and, P, mem_inter]
      constructor
      · rintro ⟨_, hx, _⟩
        exact hx
      · intro hx
        have hxamb : x ∈ univ.filter fun y : Fin n → ZMod 2 => y + orig ∈ V :=
          mem_filter.mpr ⟨mem_univ _, ((QuadraticVariety.mem_carrier W0 x).mp hx).left⟩
        rw [← hbi, mem_biUnion] at hxamb
        rcases hxamb with ⟨u, _, hxu⟩
        exact ⟨u, hx, hxu⟩
    obtain ⟨u, _, hPu_ne, hdens⟩ :=
      exists_piece_relDensity_ge univ P _ A hW hdisj hcov
    obtain ⟨x₀, hx₀⟩ := hPu_ne
    have hx₀W := (mem_inter.mp hx₀).left
    have hx₀K := (mem_filter.mp (mem_inter.mp hx₀).right).right
    let W' : QuadraticVariety n :=
      { origin := orig + u.val.val, dir := K, quadCount := d
        quads := fun i => Φ (j₀.succAbove i), quads_deg := fun i => hΦ (j₀.succAbove i)
        rhs := fun i => rhs (j₀.succAbove i) }
    have hcar_eq : W'.carrier = P u := by
      ext x
      simp only [W', P, QuadraticVariety.mem_carrier, mem_inter, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨hxK, hrest⟩
        have hxV : x + orig ∈ V := by
          have hadd := V.add_mem (hKV hxK) u.val.property
          have heq : x + (orig + u.val.val) + u.val.val = x + orig := by
            ext i
            simp only [Pi.add_apply]
            linear_combination CharTwo.add_self_eq_zero (u.val.val i)
          rwa [heq] at hadd
        have hkx : x + x₀ ∈ K := by
          have hadd := K.add_mem hxK hx₀K
          have heq : x + (orig + u.val.val) + (x₀ + (orig + u.val.val)) = x + x₀ := by
            ext i
            simp only [Pi.add_apply]
            linear_combination CharTwo.add_self_eq_zero (orig i + u.val.val i)
          rwa [heq] at hadd
        have hQeq : (∑ j, c j * Φ j x) = ∑ j, c j * Φ j x₀ := by
          have hxx0 : x₀ + (x + x₀) = x := by
            ext i
            simp only [Pi.add_apply]
            linear_combination CharTwo.add_self_eq_zero (x₀ i)
          simpa [hxx0] using hQ_const x₀
            ((QuadraticVariety.mem_carrier _ x₀).mp hx₀W).left (x + x₀) hkx
        have hother : ∀ j : Fin (d + 1), j ≠ j₀ → Φ j x = rhs j := fun j hj => by
          obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
          exact hrest i
        have hj₀_eq : Φ j₀ x = rhs j₀ := by
          have hsplit : ∀ y, (∑ j : Fin (d + 1), c j * Φ j y) =
              Φ j₀ y + ∑ j ∈ univ.erase j₀, c j * Φ j y := fun y => by
            rw [← Finset.add_sum_erase _ _ (mem_univ j₀), hcj₀, one_mul]
          rw [hsplit x, hsplit x₀] at hQeq
          have hsum_eq : (∑ j ∈ univ.erase j₀, c j * Φ j x) =
              ∑ j ∈ univ.erase j₀, c j * Φ j x₀ :=
            Finset.sum_congr rfl fun j hj => by
              have hx₀j : Φ j x₀ = rhs j := ((QuadraticVariety.mem_carrier W0 x₀).mp hx₀W).right j
              rw [hother j (mem_erase.mp hj).left, hx₀j]
          rw [hsum_eq] at hQeq
          have hx₀j₀ : Φ j₀ x₀ = rhs j₀ :=
            ((QuadraticVariety.mem_carrier W0 x₀).mp hx₀W).right j₀
          exact (add_right_cancel hQeq).trans hx₀j₀
        refine ⟨⟨hxV, fun j => ?_⟩, hxK⟩
        by_cases hj : j = j₀
        · subst hj
          exact hj₀_eq
        · exact hother j hj
      · rintro ⟨⟨_, hall⟩, hxK⟩
        exact ⟨hxK, fun i => hall (j₀.succAbove i)⟩
    refine ⟨W', hcar_eq ▸ ⟨x₀, hx₀⟩, rfl, ?_, hcar_eq ▸ hdens⟩
    have hcod1 := W0.linCodim_add_finrank
    have hcod2 := W'.linCodim_add_finrank
    dsimp only [W0, W'] at hcod1 hcod2 ⊢
    omega

/-- **Lemma 4.6 (`lem:regularisation`) of TR26-360**:
for every nonempty `QuadraticVariety` `W` of complexity `(d₁, d₂)` and every target rank `R : ℕ`,
there exists a nonempty sub-variety `W'` with `W'.quadCount ≤ d₂`,
`W'.linCodim ≤ d₁ + (d₂ - W'.quadCount) * R`, `W'.RankAtLeast R`, and `δ_W(A) ≤ δ_{W'}(A)`. -/
theorem regularisation_step {n R : ℕ} (W : QuadraticVariety n) (A : Finset (Fin n → ZMod 2))
    (hW : W.carrier.Nonempty) :
    ∃ W' : QuadraticVariety n,
      W'.carrier.Nonempty ∧
      W'.quadCount ≤ W.quadCount ∧
      W'.linCodim ≤ W.linCodim + (W.quadCount - W'.quadCount) * R ∧
      W'.RankAtLeast R ∧
      relDensity W.carrier A ≤ relDensity W'.carrier A := by
  suffices h : ∀ m : ℕ, ∀ U : QuadraticVariety n, U.quadCount = m → U.carrier.Nonempty →
      ∃ W' : QuadraticVariety n,
        W'.carrier.Nonempty ∧ W'.quadCount ≤ U.quadCount ∧
        W'.linCodim ≤ U.linCodim + (U.quadCount - W'.quadCount) * R ∧
        W'.RankAtLeast R ∧ relDensity U.carrier A ≤ relDensity W'.carrier A from
    h W.quadCount W rfl hW
  intro m
  induction m with
  | zero =>
    intro U hm hU
    exact ⟨U, hU, le_rfl, by simp, QuadraticVariety.rankAtLeast_of_quadCount_zero hm R, le_rfl⟩
  | succ m ih =>
    intro U hm hU
    by_cases hr : U.RankAtLeast R
    · exact ⟨U, hU, le_rfl, by simp, hr, le_rfl⟩
    · obtain ⟨U₁, hU₁_ne, hq1, hl1, hd1⟩ := regularisation_single_step U A hU hr
      have hm1 : U₁.quadCount = m := by omega
      obtain ⟨W', hW'_ne, hq2, hl2, hr2, hd2⟩ := ih U₁ hm1 hU₁_ne
      refine ⟨W', hW'_ne, by omega, ?_, hr2, hd1.trans hd2⟩
      have hmul : (U.quadCount - W'.quadCount) * R =
          R + (U₁.quadCount - W'.quadCount) * R := by
        rw [show U.quadCount - W'.quadCount = 1 + (U₁.quadCount - W'.quadCount) by omega,
          add_mul, one_mul]
      omega

/-! ### Pure Quadratic Factors and Local Koopman–von Neumann Theorem over `𝔽₂ⁿ` (Appendix F) -/

/-- A pure quadratic factor `ℬ` on an affine subspace `origin + dir ⊆ 𝔽₂ⁿ` defined by `quadCount`
polynomials of algebraic degree `≤ 2` (Appendix F of TR26-360). -/
structure PureQuadraticFactor (n : ℕ) where
  /-- Basepoint `t` of the ambient affine subspace `t + dir`. -/
  origin : Fin n → ZMod 2
  /-- Linear direction subspace `V ≤ 𝔽₂ⁿ`. -/
  dir : Submodule (ZMod 2) (Fin n → ZMod 2)
  /-- Number `q` of defining quadratic polynomials. -/
  quadCount : ℕ
  /-- Defining quadratic polynomials `Φ : Fin q → (𝔽₂ⁿ → 𝔽₂)`. -/
  quads : Fin quadCount → (Fin n → ZMod 2) → ZMod 2
  /-- Algebraic degree bound `≤ 2` on each defining polynomial. -/
  quads_deg : ∀ j, boolAlgDeg (quads j) ≤ 2

namespace PureQuadraticFactor

variable {n : ℕ}

/-- Linear codimension `n - dim(B.dir)` of the ambient affine subspace of `B`. -/
noncomputable def linCodim (B : PureQuadraticFactor n) : ℕ :=
  n - Module.finrank (ZMod 2) B.dir

/-- Defining equation for `B.linCodim`. -/
@[simp, scoped grind =]
theorem linCodim_eq (B : PureQuadraticFactor n) :
    B.linCodim = n - Module.finrank (ZMod 2) B.dir := by
  rfl

/-- `B.linCodim + finrank B.dir = n`. -/
theorem linCodim_add_finrank (B : PureQuadraticFactor n) :
    B.linCodim + Module.finrank (ZMod 2) B.dir = n := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : Module.finrank (ZMod 2) B.dir ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using Submodule.finrank_le B.dir
  unfold linCodim
  omega

/-- Ambient affine subspace `B.origin + B.dir` as a `Finset`. -/
noncomputable def ambient (B : PureQuadraticFactor n) : Finset (Fin n → ZMod 2) :=
  open Classical in
  univ.filter fun x => x + B.origin ∈ B.dir

/-- Membership in `B.ambient`. -/
@[simp, scoped grind =]
theorem mem_ambient (B : PureQuadraticFactor n) (x : Fin n → ZMod 2) :
    x ∈ B.ambient ↔ x + B.origin ∈ B.dir := by
  classical
  simp [ambient]

/-- The quadratic variety corresponding to atom `b : Fin B.quadCount → ZMod 2`. -/
@[expose] def atomVariety (B : PureQuadraticFactor n) (b : Fin B.quadCount → ZMod 2) :
    QuadraticVariety n where
  origin := B.origin
  dir := B.dir
  quadCount := B.quadCount
  quads := B.quads
  quads_deg := B.quads_deg
  rhs := b

/-- Linear codimension of `B.atomVariety b` equals `B.linCodim`. -/
@[scoped grind =]
theorem atomVariety_linCodim (B : PureQuadraticFactor n) (b : Fin B.quadCount → ZMod 2) :
    (B.atomVariety b).linCodim = B.linCodim := by
  simp [linCodim_eq, QuadraticVariety.linCodim_eq, atomVariety]

/-- Carrier of atom `b` of `B`. -/
noncomputable def atom (B : PureQuadraticFactor n) (b : Fin B.quadCount → ZMod 2) :
    Finset (Fin n → ZMod 2) :=
  (B.atomVariety b).carrier

/-- Membership in `B.atom b`. -/
@[simp, scoped grind =]
theorem mem_atom (B : PureQuadraticFactor n) (b : Fin B.quadCount → ZMod 2) (x : Fin n → ZMod 2) :
    x ∈ B.atom b ↔ x + B.origin ∈ B.dir ∧ ∀ j, B.quads j x = b j := by
  exact QuadraticVariety.mem_carrier (B.atomVariety b) x

/-- Atom-level density function `F : 𝔽₂^q → [0, 1]` giving the conditional expectation
`𝔼[1_A | ℬ] = F ∘ Φ`. -/
noncomputable def atomDensity (B : PureQuadraticFactor n)
    (A : Finset (Fin n → ZMod 2)) (b : Fin B.quadCount → ZMod 2) : ℝ :=
  relDensity (B.atom b) A

/-- Defining equation for `B.atomDensity`. -/
theorem atomDensity_eq (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2))
    (b : Fin B.quadCount → ZMod 2) :
    B.atomDensity A b = relDensity (B.atom b) A := by
  rfl

/-- Conditional expectation `𝔼[1_A | ℬ](x) = atomDensity B A (Φ(x))`. -/
noncomputable def condExpect (B : PureQuadraticFactor n)
    (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) : ℝ :=
  B.atomDensity A (fun j => B.quads j x)

/-- Defining equation for `B.condExpect`. -/
@[simp, scoped grind =]
theorem condExpect_eq (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2))
    (x : Fin n → ZMod 2) :
    B.condExpect A x = B.atomDensity A (fun j => B.quads j x) := by
  rfl

/-- Bounds `0 ≤ B.atomDensity A b ≤ 1`. -/
theorem atomDensity_bounds (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2))
    (b : Fin B.quadCount → ZMod 2) :
    0 ≤ B.atomDensity A b ∧ B.atomDensity A b ≤ 1 := by
  exact ⟨relDensity_nonneg _ _, relDensity_le_one _ _⟩

/-- Ambient density `δ_{t + V}(A) = 𝔼_{v ∈ V} 1_A(t + v)`. -/
noncomputable def affineDensity (B : PureQuadraticFactor n)
    (A : Finset (Fin n → ZMod 2)) : ℝ :=
  relDensity B.ambient A

/-- Defining equation for `B.affineDensity`. -/
theorem affineDensity_eq (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2)) :
    B.affineDensity A = relDensity B.ambient A := by
  rfl

/-- `L²` energy `E(ℬ) = 𝔼_{x ∈ t + V} (𝔼[1_A | ℬ](x))²`. -/
private noncomputable def energy (B : PureQuadraticFactor n)
    (A : Finset (Fin n → ZMod 2)) : ℝ :=
  (∑ b : Fin B.quadCount → ZMod 2, ((B.atom b).card : ℝ) * B.atomDensity A b ^ 2) /
    (B.ambient.card : ℝ)

/-- Rank condition `rk(ℬ) ≥ r`: every nonzero linear combination of `B.quads` has rank `≥ r` on
`B.dir`. -/
@[expose] def RankAtLeast (B : PureQuadraticFactor n) (r : ℕ) : Prop :=
  ∀ c : Fin B.quadCount → ZMod 2, c ≠ 0 →
    r ≤ quadRankOn B.dir (fun x => ∑ j, c j * B.quads j x)
      (boolAlgDeg_linComb_le_two B.quads B.quads_deg c)

/-- Trivial factor (`dir = ⊤`, `quadCount = 0`) on all of `𝔽₂ⁿ`. -/
private def trivial (n : ℕ) : PureQuadraticFactor n where
  origin := 0
  dir := ⊤
  quadCount := 0
  quads := Fin.elim0
  quads_deg := fun j => Fin.elim0 j

/-- Extending `B` by one quadratic polynomial `q`. -/
private def addQuad (B : PureQuadraticFactor n) (q : (Fin n → ZMod 2) → ZMod 2)
    (hq : boolAlgDeg q ≤ 2) : PureQuadraticFactor n where
  origin := B.origin
  dir := B.dir
  quadCount := B.quadCount + 1
  quads := Fin.snoc B.quads q
  quads_deg := fun j =>
    Fin.lastCases (by simpa [Fin.snoc_last] using hq)
      (fun i => by simpa [Fin.snoc_castSucc] using B.quads_deg i) j

/-- `B.ambient` is nonempty (`B.origin ∈ B.ambient`) and has cardinality `2 ^ dim(B.dir)`. -/
theorem card_ambient (B : PureQuadraticFactor n) :
    B.ambient.card = 2 ^ Module.finrank (ZMod 2) B.dir := by
  have heq : B.ambient = (B.atomVariety (fun _ => 0)).ambient := by
    ext x
    simp [mem_ambient, QuadraticVariety.mem_ambient, atomVariety]
  rw [heq]
  exact (B.atomVariety (fun _ => 0)).card_ambient

/-- Exact expectation formula for `B.energy A`:
`B.energy A = 𝔼_{v ∈ B.dir} (B.condExpect A (B.origin + v))²`. -/
private theorem energy_eq_expect (B : PureQuadraticFactor n) [Fintype B.dir]
    (A : Finset (Fin n → ZMod 2)) :
    B.energy A = 𝔼 v : B.dir, B.condExpect A (B.origin + v.val) ^ 2 := by
  classical
  unfold energy condExpect
  rw [Fintype.expect_eq_sum_div_card, card_submodule_zmod2, B.card_ambient]
  congr 1
  have hfib : (∑ v : B.dir, B.atomDensity A (fun j => B.quads j (B.origin + v.val)) ^ 2) =
      ∑ b : Fin B.quadCount → ZMod 2,
        ∑ v ∈ univ.filter (fun v : B.dir => (fun j => B.quads j (B.origin + v.val)) = b),
          B.atomDensity A (fun j => B.quads j (B.origin + v.val)) ^ 2 := by
    rw [Finset.sum_fiberwise_of_maps_to
      (g := fun v : B.dir => fun j => B.quads j (B.origin + v.val))
      (t := univ) (fun _ _ => mem_univ _)]
  rw [hfib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).right],
    Finset.sum_const, nsmul_eq_mul]
  congr 1
  congr 1
  refine Finset.card_bij (fun x _ => ⟨x + B.origin, ((B.mem_atom b x).mp (by assumption)).left⟩)
    (fun x hx => by
      rcases (B.mem_atom b x).mp hx with ⟨hdir, hq⟩
      refine mem_filter.mpr ⟨mem_univ _, funext fun j => ?_⟩
      have heq : B.origin + (x + B.origin) = x := by
        ext i
        simp only [Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (B.origin i)
      rw [heq]
      exact hq j)
    (fun x₁ _ x₂ _ h => add_right_cancel (congrArg Subtype.val h))
    (fun v hv => ⟨B.origin + v.val, (B.mem_atom b _).mpr ⟨by
      have heq : B.origin + v.val + B.origin = v.val := by
        ext i
        simp only [Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (B.origin i)
      rw [heq]
      exact v.property, fun j => congrFun (mem_filter.mp hv).right j⟩,
      Subtype.ext (by
        ext i
        simp only [Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (B.origin i))⟩)

/-- `0 ≤ B.energy A ≤ 1`. -/
private theorem energy_bounds (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2)) :
    0 ≤ B.energy A ∧ B.energy A ≤ 1 := by
  classical
  rw [B.energy_eq_expect A]
  refine ⟨Finset.expect_nonneg fun _ _ => sq_nonneg _, ?_⟩
  calc 𝔼 v : B.dir, B.condExpect A (B.origin + v.val) ^ 2
      ≤ 𝔼 _v : B.dir, (1 : ℝ) := Finset.expect_le_expect fun v _ => by
        have hb := B.atomDensity_bounds A (fun j => B.quads j (B.origin + v.val))
        unfold condExpect
        nlinarith
    _ = 1 := Finset.expect_const Finset.univ_nonempty (1 : ℝ)

/-- Conditional expectation is orthogonal to every `ℬ`-measurable function:
`𝔼_{v ∈ V} (1_A(t + v) - 𝔼[1_A | ℬ](t + v)) * G(Φ(t + v)) = 0`. -/
private theorem expect_sub_condExpect_mul_measurable_eq_zero (B : PureQuadraticFactor n)
    [Fintype B.dir] (A : Finset (Fin n → ZMod 2)) (G : (Fin B.quadCount → ZMod 2) → ℂ) :
    (𝔼 v : B.dir,
      (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
        G (fun j => B.quads j (B.origin + v.val))) = 0 := by
  classical
  have hcancel_l : ∀ x : Fin n → ZMod 2, B.origin + (x + B.origin) = x := fun x => by
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (B.origin i)
  have hcancel_r : ∀ v : Fin n → ZMod 2, B.origin + v + B.origin = v := fun v => by
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (B.origin i)
  rw [Fintype.expect_eq_sum_div_card]
  have hsum0 : (∑ v : B.dir,
      (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
        G (fun j => B.quads j (B.origin + v.val))) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to
      (g := fun v : B.dir => fun j => B.quads j (B.origin + v.val)) (t := univ)
      (fun _ _ => mem_univ _)]
    refine Finset.sum_eq_zero fun b _ => ?_
    let S := univ.filter fun v : B.dir => (fun j => B.quads j (B.origin + v.val)) = b
    have hrew : (∑ v ∈ S,
        (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
          G (fun j => B.quads j (B.origin + v.val))) =
        (∑ v ∈ S, (indicatorC A (B.origin + v.val) - (B.atomDensity A b : ℂ))) * G b := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun v hv => by
        unfold condExpect
        rw [(mem_filter.mp hv).right]
    rw [hrew]
    have hinner : (∑ v ∈ S, (indicatorC A (B.origin + v.val) - (B.atomDensity A b : ℂ))) = 0 := by
      have hcardS : S.card = (B.atom b).card :=
        Finset.card_bij (fun v _ => B.origin + v.val)
          (fun v hv => (B.mem_atom b _).mpr
            ⟨by rw [hcancel_r]; exact v.property, fun j => congrFun (mem_filter.mp hv).right j⟩)
          (fun _ _ _ _ h => Subtype.ext (add_left_cancel h))
          (fun x hx => ⟨⟨x + B.origin, ((B.mem_atom b x).mp hx).left⟩,
            mem_filter.mpr ⟨mem_univ _, funext fun j => by
              rw [hcancel_l]
              exact ((B.mem_atom b x).mp hx).right j⟩, hcancel_l x⟩)
      have hcardA : (S.filter fun v => B.origin + v.val ∈ A).card = (A ∩ B.atom b).card :=
        Finset.card_bij (fun v _ => B.origin + v.val)
          (fun v hv => by
            rcases mem_filter.mp hv with ⟨hvS, hvA⟩
            exact mem_inter.mpr ⟨hvA, (B.mem_atom b _).mpr
              ⟨by rw [hcancel_r]; exact v.property,
               fun j => congrFun (mem_filter.mp hvS).right j⟩⟩)
          (fun _ _ _ _ h => Subtype.ext (add_left_cancel h))
          (fun x hx => by
            rcases mem_inter.mp hx with ⟨hxA, hxB⟩
            exact ⟨⟨x + B.origin, ((B.mem_atom b x).mp hxB).left⟩,
              mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, funext fun j => by
                rw [hcancel_l]
                exact ((B.mem_atom b x).mp hxB).right j⟩, by rwa [hcancel_l]⟩, hcancel_l x⟩)
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hind : (∑ v ∈ S, indicatorC A (B.origin + v.val)) =
          (((A ∩ B.atom b).card : ℝ) : ℂ) := by
        unfold indicatorC
        rw [← hcardA]
        convert Finset.sum_boole (R := ℂ) _ S
      rw [hind, hcardS, atomDensity, relDensity]
      by_cases h0 : (B.atom b).card = 0
      · have hA0 : (A ∩ B.atom b).card = 0 :=
          Nat.eq_zero_of_le_zero ((Finset.card_le_card Finset.inter_subset_right).trans h0.le)
        simp [h0, hA0]
      · have hne : ((B.atom b).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hR : ((A ∩ B.atom b).card : ℝ) -
            ((B.atom b).card : ℝ) * (((A ∩ B.atom b).card : ℝ) / ((B.atom b).card : ℝ)) = 0 := by
          field_simp
          ring
        exact_mod_cast hR
    rw [hinner, zero_mul]
  rw [hsum0, zero_div]

/-- Pythagorean identity for refining a `PureQuadraticFactor` by one quadratic `q`:
`E(ℬ ∨ q) - E(ℬ) = 𝔼_{v ∈ V} (𝔼[1_A | ℬ ∨ q](t + v) - 𝔼[1_A | ℬ](t + v))²`. -/
private theorem energy_addQuad_sub_eq_expect_sq (B : PureQuadraticFactor n) [Fintype B.dir]
    (A : Finset (Fin n → ZMod 2)) {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2) :
    (B.addQuad q hq).energy A - B.energy A =
      𝔼 v : B.dir,
        ((B.addQuad q hq).condExpect A (B.origin + v.val) -
          B.condExpect A (B.origin + v.val)) ^ 2 := by
  classical
  let B' := B.addQuad q hq
  have hB'_orig : B'.origin = B.origin := rfl
  have horth_diff : (𝔼 v : B.dir,
      (B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)) *
        B.condExpect A (B.origin + v.val)) = 0 := by
    have h1 : (𝔼 v : B.dir,
        (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
          (B.condExpect A (B.origin + v.val) : ℂ)) = 0 :=
      @expect_sub_condExpect_mul_measurable_eq_zero _ B ‹Fintype B.dir› A
        (fun b => (B.atomDensity A b : ℂ))
    have h2 := @expect_sub_condExpect_mul_measurable_eq_zero _ B' ‹Fintype B.dir› A
      (fun b => (B.atomDensity A (fun i => b i.castSucc) : ℂ))
    have h2' : (𝔼 v : B.dir,
        (indicatorC A (B.origin + v.val) - (B'.condExpect A (B.origin + v.val) : ℂ)) *
          (B.condExpect A (B.origin + v.val) : ℂ)) = 0 := by
      have hq_cast : ∀ x, (fun i : Fin B.quadCount => B'.quads i.castSucc x) =
          fun i => B.quads i x := fun x => funext fun i => by
        dsimp only [B', addQuad]
        rw [Fin.snoc_castSucc]
      rw [hB'_orig] at h2
      simp_rw [hq_cast] at h2
      exact h2
    have hsub : (𝔼 v : B.dir,
        ((B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val) : ℝ) : ℂ) *
          (B.condExpect A (B.origin + v.val) : ℂ)) = 0 := by
      have heq : (fun v : B.dir =>
          ((B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val) : ℝ) : ℂ) *
            (B.condExpect A (B.origin + v.val) : ℂ)) =
          fun v : B.dir =>
            (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
              (B.condExpect A (B.origin + v.val) : ℂ) -
            (indicatorC A (B.origin + v.val) - (B'.condExpect A (B.origin + v.val) : ℂ)) *
              (B.condExpect A (B.origin + v.val) : ℂ) := funext fun v => by
        push_cast
        ring
      rw [heq, Finset.expect_sub_distrib, h1, h2', sub_zero]
    have hcast : ((𝔼 v : B.dir,
        (B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)) *
          B.condExpect A (B.origin + v.val) : ℝ) : ℂ) = 0 := by
      simpa [Fintype.expect_eq_sum_div_card] using hsub
    exact_mod_cast hcast
  have hE' : B'.energy A = 𝔼 v : B.dir, B'.condExpect A (B.origin + v.val) ^ 2 := by
    have h := @energy_eq_expect _ B' ‹Fintype B.dir› A
    rw [hB'_orig] at h
    exact h
  rw [hE', @energy_eq_expect _ B ‹Fintype B.dir› A, ← Finset.expect_sub_distrib]
  have hdiff : ∀ v : B.dir,
      B'.condExpect A (B.origin + v.val) ^ 2 - B.condExpect A (B.origin + v.val) ^ 2 =
      (B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)) ^ 2 +
      2 * ((B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)) *
        B.condExpect A (B.origin + v.val)) := fun v => by ring
  simp_rw [hdiff, Finset.expect_add_distrib, ← Finset.mul_expect, horth_diff, mul_zero, add_zero]
  rfl

/-- **Energy increment under adding a correlating quadratic `q`**:
if `‖𝔼_{v ∈ V} (1_A(t + v) - 𝔼[1_A | ℬ](t + v)) (-1)^{q(t + v)}‖ ≥ c`, then
`E(ℬ ∨ q) ≥ E(ℬ) + c²`. -/
private theorem energy_addQuad_ge (B : PureQuadraticFactor n) [Fintype B.dir]
    (A : Finset (Fin n → ZMod 2)) {q : (Fin n → ZMod 2) → ZMod 2} (hq : boolAlgDeg q ≤ 2)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hcorr : c ≤ ‖𝔼 v : B.dir,
      (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
        zmod2SignC (q (B.origin + v.val))‖) :
    B.energy A + c ^ 2 ≤ (B.addQuad q hq).energy A := by
  classical
  let B' := B.addQuad q hq
  have hB'_orig : B'.origin = B.origin := rfl
  have hpyth := energy_addQuad_sub_eq_expect_sq B A hq
  have hproj : (𝔼 v : B.dir,
      (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
        zmod2SignC (q (B.origin + v.val))) =
      𝔼 v : B.dir,
        ((B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val) : ℝ) : ℂ) *
          zmod2SignC (q (B.origin + v.val)) := by
    have h2 := @expect_sub_condExpect_mul_measurable_eq_zero _ B' ‹Fintype B.dir› A
      (fun b => zmod2SignC (b (Fin.last B.quadCount)))
    have h2' : (𝔼 v : B.dir,
        (indicatorC A (B.origin + v.val) - (B'.condExpect A (B.origin + v.val) : ℂ)) *
          zmod2SignC (q (B.origin + v.val))) = 0 := by
      have hq_last : ∀ x, B'.quads (Fin.last B.quadCount) x = q x := fun x => by
        dsimp only [B', addQuad]
        rw [Fin.snoc_last]
      rw [hB'_orig] at h2
      simp_rw [hq_last] at h2
      exact h2
    have hsub : (𝔼 v : B.dir,
        ((indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
          zmod2SignC (q (B.origin + v.val)) -
         ((B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val) : ℝ) : ℂ) *
          zmod2SignC (q (B.origin + v.val)))) = 0 := by
      convert h2' using 1
      exact Finset.expect_congr rfl fun v _ => by
        push_cast
        ring
    rw [Finset.expect_sub_distrib, sub_eq_zero] at hsub
    exact hsub
  have hle_L1 : c ≤ 𝔼 v : B.dir,
      |B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)| := by
    rw [hproj] at hcorr
    refine hcorr.trans
      ((RCLike.norm_expect_le (K := ℝ)).trans (Finset.expect_le_expect fun v _ => ?_))
    rw [norm_mul, norm_zmod2SignC, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hcs_sq : (𝔼 v : B.dir,
      |B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)|) ^ 2 ≤
      𝔼 v : B.dir,
        (B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)) ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset B.dir) (fun _ => (1 : ℝ))
      (fun v => |B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      sq_abs] at hcs
    have hcard_pos : (0 : ℝ) < (Fintype.card B.dir : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith
  have hsq : c ^ 2 ≤ B'.energy A - B.energy A := by
    rw [hpyth]
    exact (pow_le_pow_left₀ hc0 hle_L1 2).trans hcs_sq
  linarith

/-- When a linear combination `∑ j, c j * Φ j` (with `c j₀ = 1`) is constant along `K ≤ V`, the
dropped coordinate `Φ j₀` is constant on every nonempty atom of the reduced factor `Bu`, so each
`B0.atom (j₀.insertNth y b') ∩ Bu.ambient` equals `Bu.atom b'` for a unique `y` and `∅`
otherwise. -/
private theorem regularise_coset_atom_match {n d : ℕ} (orig u : Fin n → ZMod 2)
    (V K : Submodule (ZMod 2) (Fin n → ZMod 2)) (hKV : K ≤ V) (huV : u ∈ V)
    (Φ : Fin (d + 1) → (Fin n → ZMod 2) → ZMod 2) (hΦ : ∀ j, boolAlgDeg (Φ j) ≤ 2)
    (c : Fin (d + 1) → ZMod 2) (j₀ : Fin (d + 1)) (hcj₀ : c j₀ = 1)
    (hQ_const : ∀ x : Fin n → ZMod 2, x + orig ∈ V → ∀ k ∈ K,
      (∑ j, c j * Φ j (x + k)) = ∑ j, c j * Φ j x)
    (b' : Fin d → ZMod 2) {x₀ : Fin n → ZMod 2}
    (hx₀ : x₀ ∈ (⟨orig + u, K, d, fun i => Φ (j₀.succAbove i),
      fun i => hΦ (j₀.succAbove i)⟩ : PureQuadraticFactor n).atom b')
    (y : ZMod 2) :
    let B0 : PureQuadraticFactor n := ⟨orig, V, d + 1, Φ, hΦ⟩
    let Bu : PureQuadraticFactor n :=
      ⟨orig + u, K, d, fun i => Φ (j₀.succAbove i), fun i => hΦ (j₀.succAbove i)⟩
    B0.atom (j₀.insertNth y b') ∩ Bu.ambient = if y = Φ j₀ x₀ then Bu.atom b' else ∅ := by
  classical
  intro B0 Bu
  have hK_to_V : ∀ z : Fin n → ZMod 2, z + (orig + u) ∈ K → z + orig ∈ V := fun z hzK => by
    have hadd := V.add_mem (hKV hzK) huV
    have heq : z + (orig + u) + u = z + orig := by
      ext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (u i)
    rwa [heq] at hadd
  have hx₀K : x₀ + (orig + u) ∈ K := (Bu.mem_atom b' x₀).mp hx₀ |>.left
  have hx₀V : x₀ + orig ∈ V := hK_to_V x₀ hx₀K
  have hconst : ∀ x ∈ Bu.atom b', Φ j₀ x = Φ j₀ x₀ := fun x hx => by
    have hxK : x + (orig + u) ∈ K := (Bu.mem_atom b' x).mp hx |>.left
    have hkx : x + x₀ ∈ K := by
      have hadd := K.add_mem hxK hx₀K
      have heq : x + (orig + u) + (x₀ + (orig + u)) = x + x₀ := by
        ext i
        simp only [Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (orig i + u i)
      rwa [heq] at hadd
    have hxx0 : x₀ + (x + x₀) = x := by
      ext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (x₀ i)
    have hQeq : (∑ j, c j * Φ j x) = ∑ j, c j * Φ j x₀ := by
      simpa [hxx0] using hQ_const x₀ hx₀V (x + x₀) hkx
    have hsplit : ∀ z, (∑ j : Fin (d + 1), c j * Φ j z) =
        Φ j₀ z + ∑ j ∈ univ.erase j₀, c j * Φ j z := fun z => by
      rw [← Finset.add_sum_erase _ _ (mem_univ j₀), hcj₀, one_mul]
    rw [hsplit x, hsplit x₀] at hQeq
    have hother : (∑ j ∈ univ.erase j₀, c j * Φ j x) =
        ∑ j ∈ univ.erase j₀, c j * Φ j x₀ :=
      Finset.sum_congr rfl fun j hj => by
        obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).left
        have hx_i : Φ (j₀.succAbove i) x = b' i := ((Bu.mem_atom b' x).mp hx).right i
        have hx₀_i : Φ (j₀.succAbove i) x₀ = b' i := ((Bu.mem_atom b' x₀).mp hx₀).right i
        rw [hx_i, hx₀_i]
    rw [hother] at hQeq
    exact add_right_cancel hQeq
  ext x
  simp only [mem_inter, B0.mem_atom, Bu.mem_ambient]
  by_cases hy : y = Φ j₀ x₀
  · subst hy
    simp only [ite_true, mem_atom]
    constructor
    · rintro ⟨⟨_, hall⟩, hxK⟩
      exact ⟨hxK, fun i => by simpa [Fin.insertNth_apply_succAbove] using hall (j₀.succAbove i)⟩
    · rintro ⟨hxK, hrest⟩
      refine ⟨⟨hK_to_V x hxK, fun j => ?_⟩, hxK⟩
      by_cases hj : j = j₀
      · subst hj
        simpa [Fin.insertNth_apply_same] using
          hconst x ((Bu.mem_atom b' x).mpr ⟨hxK, hrest⟩)
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        simpa [Fin.insertNth_apply_succAbove] using hrest i
  · simp only [hy, ite_false, notMem_empty, iff_false]
    rintro ⟨⟨_, hall⟩, hxK⟩
    have hxmem : x ∈ Bu.atom b' := (Bu.mem_atom b' x).mpr
      ⟨hxK, fun i => by simpa [Fin.insertNth_apply_succAbove] using hall (j₀.succAbove i)⟩
    have h1 : Φ j₀ x = y := by simpa [Fin.insertNth_apply_same] using hall j₀
    exact hy (h1.symm.trans (hconst x hxmem))

/-- On a single coset `orig + u + K` where a linear combination `∑ j, c j * Φ j` (with `c j₀ = 1`)
is constant along `K`, each atom of the dropped-polynomial factor `Bu` coincides with a unique
intersection `B0.atom b ∩ Bu.ambient`, preserving the squared-density atom sum. -/
private theorem regularise_coset_atom_energy_sum {n d : ℕ} (orig u : Fin n → ZMod 2)
    (V K : Submodule (ZMod 2) (Fin n → ZMod 2)) (hKV : K ≤ V) (huV : u ∈ V)
    (Φ : Fin (d + 1) → (Fin n → ZMod 2) → ZMod 2) (hΦ : ∀ j, boolAlgDeg (Φ j) ≤ 2)
    (c : Fin (d + 1) → ZMod 2) (j₀ : Fin (d + 1)) (hcj₀ : c j₀ = 1)
    (hQ_const : ∀ x : Fin n → ZMod 2, x + orig ∈ V → ∀ k ∈ K,
      (∑ j, c j * Φ j (x + k)) = ∑ j, c j * Φ j x)
    (A : Finset (Fin n → ZMod 2)) :
    let B0 : PureQuadraticFactor n := ⟨orig, V, d + 1, Φ, hΦ⟩
    let Bu : PureQuadraticFactor n :=
      ⟨orig + u, K, d, fun i => Φ (j₀.succAbove i), fun i => hΦ (j₀.succAbove i)⟩
    (∑ b' : Fin d → ZMod 2, ((Bu.atom b').card : ℝ) * Bu.atomDensity A b' ^ 2) =
      ∑ b : Fin (d + 1) → ZMod 2,
        ((B0.atom b ∩ Bu.ambient).card : ℝ) * relDensity (B0.atom b ∩ Bu.ambient) A ^ 2 := by
  classical
  intro B0 Bu
  have hpart_u : ∀ b' : Fin d → ZMod 2,
      ((Bu.atom b').card : ℝ) * Bu.atomDensity A b' ^ 2 =
      ∑ y : ZMod 2, ((B0.atom (j₀.insertNth y b') ∩ Bu.ambient).card : ℝ) *
        relDensity (B0.atom (j₀.insertNth y b') ∩ Bu.ambient) A ^ 2 := fun b' => by
    by_cases hne : (Bu.atom b').Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hmatch : ∀ y : ZMod 2,
          B0.atom (j₀.insertNth y b') ∩ Bu.ambient = if y = Φ j₀ x₀ then Bu.atom b' else ∅ :=
        regularise_coset_atom_match orig u V K hKV huV Φ hΦ c j₀ hcj₀ hQ_const b' hx₀
      simp_rw [hmatch]
      rw [Finset.sum_eq_single (Φ j₀ x₀) (fun y _ hy => by simp [hy])
        (fun h => absurd (mem_univ _) h)]
      simp [atomDensity]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      have hempty : ∀ y : ZMod 2, B0.atom (j₀.insertNth y b') ∩ Bu.ambient = ∅ := fun y => by
        ext x
        simp only [mem_inter, B0.mem_atom, Bu.mem_ambient, notMem_empty, iff_false]
        rintro ⟨⟨_, hall⟩, hxK⟩
        have hxmem : x ∈ Bu.atom b' := (Bu.mem_atom b' x).mpr
          ⟨hxK, fun i => by simpa [Fin.insertNth_apply_succAbove] using hall (j₀.succAbove i)⟩
        rw [hne] at hxmem
        exact notMem_empty x hxmem
      simp [hne, hempty]
  simp_rw [hpart_u]
  let e : ((Fin d → ZMod 2) × ZMod 2) ≃ (Fin (d + 1) → ZMod 2) :=
    { toFun := fun p => j₀.insertNth p.snd p.fst
      invFun := fun b => (fun i => b (j₀.succAbove i), b j₀)
      left_inv := fun p => Prod.ext (funext fun i => by simp [Fin.insertNth_apply_succAbove])
        (by simp [Fin.insertNth_apply_same])
      right_inv := fun b => funext fun j => by
        by_cases hj : j = j₀
        · subst hj
          simp [Fin.insertNth_apply_same]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
          simp [Fin.insertNth_apply_succAbove] }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Single regularisation step for a `PureQuadraticFactor`: if `¬ B.RankAtLeast r`, some coset
restriction `B'` decreases `quadCount` by `1`, increases `linCodim` by at most `r`, and does not
decrease the combined potential `(1 / ε) * affineDensity + energy`. -/
private theorem regularise_single_step (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2))
    {r : ℕ} (hlow : ¬ B.RankAtLeast r) (ε : ℝ) :
    ∃ B' : PureQuadraticFactor n,
      B'.quadCount + 1 = B.quadCount ∧
      B'.linCodim ≤ B.linCodim + r ∧
      (1 / ε) * B.affineDensity A + B.energy A ≤
        (1 / ε) * B'.affineDensity A + B'.energy A := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases B with ⟨orig, V, qcnt, Φ, hΦ⟩
  cases qcnt with
  | zero => exact absurd (fun c hc => absurd (funext fun j => Fin.elim0 j) hc) hlow
  | succ d =>
    let B0 : PureQuadraticFactor n := ⟨orig, V, d + 1, Φ, hΦ⟩
    unfold RankAtLeast at hlow
    push Not at hlow
    obtain ⟨c, hc, hr⟩ := hlow
    obtain ⟨j₀, K, hcj₀, hKV, hdim_bound, hQ_const⟩ :=
      exists_subspace_red_of_low_rank V orig Φ hΦ c hc hr
    obtain ⟨Usub, hUcomp⟩ := Submodule.exists_isCompl (K.comap V.subtype)
    let Bu : Usub → PureQuadraticFactor n := fun u =>
      ⟨orig + u.val.val, K, d, fun i => Φ (j₀.succAbove i), fun i => hΦ (j₀.succAbove i)⟩
    have hamb_disj : ((univ : Finset Usub) : Set Usub).PairwiseDisjoint (fun u => (Bu u).ambient) :=
      coset_partition_disjoint orig hUcomp
    have hamb_cov : (univ : Finset Usub).biUnion (fun u => (Bu u).ambient) = B0.ambient :=
      coset_partition_biUnion hKV orig hUcomp
    have hcard_u : ∀ u : Usub, (Bu u).ambient.card = (Bu 0).ambient.card := fun u => by
      rw [(Bu u).card_ambient, (Bu 0).card_ambient]
    have hcard_eq : (B0.ambient.card : ℝ) =
        (Fintype.card Usub : ℝ) * ((Bu 0).ambient.card : ℝ) := by
      have hcard_nat : B0.ambient.card = Fintype.card Usub * (Bu 0).ambient.card := by
        rw [← hamb_cov, Finset.card_biUnion hamb_disj]
        rw [Finset.sum_congr rfl fun u _ => hcard_u u, Finset.sum_const, Finset.card_univ,
          smul_eq_mul]
      exact_mod_cast hcard_nat
    have hdens_avg : B0.affineDensity A = 𝔼 u : Usub, (Bu u).affineDensity A := by
      unfold affineDensity relDensity
      rw [Fintype.expect_eq_sum_div_card]
      have hcovA : (univ : Finset Usub).biUnion (fun u => A ∩ (Bu u).ambient) = A ∩ B0.ambient := by
        ext x
        simp only [mem_biUnion, mem_univ, true_and, mem_inter, ← hamb_cov]
        exact ⟨fun ⟨u, hxA, hxu⟩ => ⟨hxA, u, hxu⟩, fun ⟨hxA, u, hxu⟩ => ⟨u, hxA, hxu⟩⟩
      have hdisjA :
          ((univ : Finset Usub) : Set Usub).PairwiseDisjoint (fun u => A ∩ (Bu u).ambient) :=
        fun u₁ hu₁ u₂ hu₂ hne =>
          (hamb_disj hu₁ hu₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← hcovA, Finset.card_biUnion hdisjA, Nat.cast_sum, hcard_eq]
      simp_rw [hcard_u]
      rw [← Finset.sum_div, div_div, mul_comm ((Bu 0).ambient.card : ℝ)]
    have henergy_avg : B0.energy A ≤ 𝔼 u : Usub, (Bu u).energy A := by
      unfold energy
      rw [Fintype.expect_eq_sum_div_card, hcard_eq]
      simp_rw [hcard_u]
      rw [← Finset.sum_div, div_div, mul_comm ((Bu 0).ambient.card : ℝ)]
      have hpos : (0 : ℝ) < (Fintype.card Usub : ℝ) * ((Bu 0).ambient.card : ℝ) := by
        have h1 : 0 < (Bu 0).ambient.card := by
          rw [(Bu 0).card_ambient]
          positivity
        positivity
      rw [div_le_div_iff_of_pos_right hpos]
      have hswap : (∑ u : Usub, ∑ b' : Fin d → ZMod 2,
          (((Bu u).atom b').card : ℝ) * (Bu u).atomDensity A b' ^ 2) =
          ∑ b : Fin (d + 1) → ZMod 2, ∑ u : Usub,
            ((B0.atom b ∩ (Bu u).ambient).card : ℝ) *
              relDensity (B0.atom b ∩ (Bu u).ambient) A ^ 2 :=
        (Finset.sum_congr rfl fun u _ =>
          regularise_coset_atom_energy_sum orig u.val.val V K hKV u.val.property Φ hΦ c j₀ hcj₀
            hQ_const A).trans Finset.sum_comm
      rw [hswap]
      refine Finset.sum_le_sum fun b _ =>
        card_mul_relDensity_sq_le_sum_partition univ (fun u => B0.atom b ∩ (Bu u).ambient)
          (B0.atom b) A (fun u₁ hu₁ u₂ hu₂ hne =>
            (hamb_disj hu₁ hu₂ hne).mono Finset.inter_subset_right Finset.inter_subset_right) ?_
      ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_inter, B0.mem_atom]
      constructor
      · rintro ⟨_, hx, _⟩
        exact hx
      · intro hx
        have hxamb : x ∈ B0.ambient := (B0.mem_ambient x).mpr hx.left
        rw [← hamb_cov, mem_biUnion] at hxamb
        rcases hxamb with ⟨u, _, hxu⟩
        exact ⟨u, hx, hxu⟩
    have hpot_avg : (1 / ε) * B0.affineDensity A + B0.energy A ≤
        𝔼 u : Usub, ((1 / ε) * (Bu u).affineDensity A + (Bu u).energy A) := by
      rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← hdens_avg]
      linarith
    have hex_u : ∃ u : Usub, (1 / ε) * B0.affineDensity A + B0.energy A ≤
        (1 / ε) * (Bu u).affineDensity A + (Bu u).energy A := by
      by_contra hnone
      push Not at hnone
      have hlt : (𝔼 u : Usub, ((1 / ε) * (Bu u).affineDensity A + (Bu u).energy A)) <
          (1 / ε) * B0.affineDensity A + B0.energy A := by
        rw [Fintype.expect_eq_sum_div_card, div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
        have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun u _ => hnone u
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] at hsum
        exact hsum
      linarith
    obtain ⟨u, hu⟩ := hex_u
    refine ⟨Bu u, rfl, ?_, hu⟩
    have hcod1 := B0.linCodim_add_finrank
    have hcod2 := (Bu u).linCodim_add_finrank
    dsimp only [B0, Bu] at hcod1 hcod2 ⊢
    omega

/-- Iterated regularisation of a `PureQuadraticFactor` to rank `≥ r`, decreasing `quadCount` while
preserving the combined potential `(1 / ε) * affineDensity + energy` and keeping
`linCodim + quadCount * r` non-increasing. -/
private theorem regularise (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2))
    (r : ℕ) (ε : ℝ) :
    ∃ B' : PureQuadraticFactor n,
      B'.RankAtLeast r ∧
      B'.quadCount ≤ B.quadCount ∧
      B'.linCodim + B'.quadCount * r ≤ B.linCodim + B.quadCount * r ∧
      (1 / ε) * B.affineDensity A + B.energy A ≤
        (1 / ε) * B'.affineDensity A + B'.energy A := by
  suffices h : ∀ m : ℕ, ∀ U : PureQuadraticFactor n, U.quadCount = m →
      ∃ B' : PureQuadraticFactor n,
        B'.RankAtLeast r ∧ B'.quadCount ≤ U.quadCount ∧
        B'.linCodim + B'.quadCount * r ≤ U.linCodim + U.quadCount * r ∧
        (1 / ε) * U.affineDensity A + U.energy A ≤
          (1 / ε) * B'.affineDensity A + B'.energy A from
    h B.quadCount B rfl
  intro m
  induction m with
  | zero =>
    intro U hm
    exact ⟨U, fun c hc => absurd (funext fun j => Fin.elim0 (hm ▸ j)) hc, le_rfl, le_rfl, le_rfl⟩
  | succ m ih =>
    intro U hm
    by_cases hr : U.RankAtLeast r
    · exact ⟨U, hr, le_rfl, le_rfl, le_rfl⟩
    · obtain ⟨U₁, hq1, hl1, hp1⟩ := regularise_single_step U A hr ε
      have hm1 : U₁.quadCount = m := by omega
      obtain ⟨B', hr', hq2, hl2, hp2⟩ := ih U₁ hm1
      refine ⟨B', hr', by omega, ?_, hp1.trans hp2⟩
      have hstep : U₁.linCodim + U₁.quadCount * r ≤ U.linCodim + U.quadCount * r := by
        rw [← hq1, add_mul, one_mul]
        omega
      exact hl2.trans hstep

/-- Explicit exponential upper bound on the number of energy-increment steps in
`local_koopman_von_neumann_f2_exp` (`2 ^ (Ω(η ^ (-640)))` via `u3InverseBound η`, independent of
both `n` and `r`). Upgrading this to `poly((ε η)⁻¹)` via Tulsiani–Wolf is tracked in `#18399`. -/
noncomputable def kvNExpMaxSteps (ε η : ℝ) : ℕ :=
  Nat.floor ((1 / ε + 1) / u3InverseBound η ^ 2) + 1

/-- Pointwise `1`-boundedness of the centered indicator `1_A(x) - 𝔼[1_A | B](x)`. -/
private theorem norm_indicatorC_sub_condExpect_le_one (B : PureQuadraticFactor n)
    (A : Finset (Fin n → ZMod 2)) (x : Fin n → ZMod 2) :
    ‖indicatorC A x - (B.condExpect A x : ℂ)‖ ≤ 1 := by
  have hb := B.atomDensity_bounds A (fun j => B.quads j x)
  unfold indicatorC condExpect
  split_ifs
  · rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by linarith)]
    linarith
  · rw [zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.left]
    exact hb.right

/-- **Exponential-complexity `𝔽₂ⁿ` Local Koopman–von Neumann Theorem** (weakening of TR26-360
Theorem F.2 / `thm:GT`): restricted to `p = 2` (`𝔽₂ⁿ`) with exponential complexity bound
`kvNExpMaxSteps ε η = O(ε⁻¹ · 2 ^ (Ω(η ^ (-640))))` (arising from Ruzsa's torsion Freiman bound in
`u3_inverse_affineSubspace`), rather than TR26-360 Theorem F.2's `poly((ε η)⁻¹)` bound over general
`𝔽_pⁿ` via Tulsiani–Wolf (tracked in `#18399`). For every `A ⊆ 𝔽₂ⁿ`, `0 < ε`, `0 < η`, and
`r : ℕ`, there exists a pure quadratic factor `B` on an affine subspace `t + V ⊆ 𝔽₂ⁿ` with:
1. `B.affineDensity A ≥ |A| / 2^n - ε`,
2. `B.quadCount ≤ kvNExpMaxSteps ε η` (independent of `n` and `r`),
3. `B.linCodim ≤ kvNExpMaxSteps ε η * r`,
4. `B.RankAtLeast r`, and
5. `‖(1_A - 𝔼[1_A | B])|_{t + V}‖_{U³(V)} ≤ η`. -/
theorem local_koopman_von_neumann_f2_exp {n : ℕ} (A : Finset (Fin n → ZMod 2))
    {ε η : ℝ} (hε0 : 0 < ε) (hη0 : 0 < η) (r : ℕ) :
    ∃ B : PureQuadraticFactor n,
      (A.card : ℝ) / (2 : ℝ) ^ n - ε ≤ B.affineDensity A ∧
      B.quadCount ≤ kvNExpMaxSteps ε η ∧
      B.linCodim ≤ kvNExpMaxSteps ε η * r ∧
      B.RankAtLeast r ∧
      ∀ [Fintype B.dir],
        gowersNorm 3 (fun v : B.dir =>
          indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) ≤ η := by
  classical
  set δ : ℝ := u3InverseBound η ^ 2
  have hu3_pos : 0 < u3InverseBound η := u3InverseBound_pos hη0
  have hδ_pos : 0 < δ := sq_pos_of_pos hu3_pos
  have hstep : ∀ k : ℕ, ∀ U : PureQuadraticFactor n,
      U.RankAtLeast r →
      (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n) ≤ (1 / ε) * U.affineDensity A + U.energy A →
      1 / ε + 1 < (1 / ε) * U.affineDensity A + U.energy A + (k : ℝ) * δ →
      ∃ B : PureQuadraticFactor n,
        (A.card : ℝ) / (2 : ℝ) ^ n - ε ≤ B.affineDensity A ∧
        B.quadCount ≤ U.quadCount + k ∧
        B.linCodim + B.quadCount * r ≤ U.linCodim + U.quadCount * r + k * r ∧
        B.RankAtLeast r ∧
        ∀ [Fintype B.dir],
          gowersNorm 3 (fun v : B.dir =>
            indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) ≤ η := by
    intro k
    induction k with
    | zero =>
      intro U _ _ hgt
      have h1 : U.affineDensity A ≤ 1 := relDensity_le_one _ _
      have h2 : U.energy A ≤ 1 := (U.energy_bounds A).right
      have h3 : (1 / ε) * U.affineDensity A ≤ 1 / ε :=
        (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (mul_one _)
      simp only [Nat.cast_zero, zero_mul, add_zero] at hgt
      linarith
    | succ k ih =>
      intro U hUr hpot hgt
      by_cases hu3 : ∀ [Fintype U.dir],
          gowersNorm 3 (fun v : U.dir =>
            indicatorC A (U.origin + v.val) - (U.condExpect A (U.origin + v.val) : ℂ)) ≤ η
      · refine ⟨U, ?_, Nat.le_add_right _ _, Nat.le_add_right _ _, hUr, hu3⟩
        have hE : U.energy A ≤ 1 := (U.energy_bounds A).right
        have hmul : (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n - ε) ≤ (1 / ε) * U.affineDensity A := by
          have h1 : (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n - ε) =
              (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n) - 1 := by field_simp
          linarith
        exact le_of_mul_le_mul_left hmul (by positivity : (0 : ℝ) < 1 / ε)
      · push Not at hu3
        obtain ⟨instF, hlt⟩ := hu3
        obtain ⟨q, hq_deg, hq_corr⟩ := @u3_inverse_affineSubspace _ U.dir instF U.origin
          (fun x => indicatorC A x - (U.condExpect A x : ℂ))
          (fun v => U.norm_indicatorC_sub_condExpect_le_one A _) η hη0 hlt.le
        let U₁ := U.addQuad q hq_deg
        have hE1 : U.energy A + δ ≤ U₁.energy A :=
          @energy_addQuad_ge _ U instF A q hq_deg _ hu3_pos.le hq_corr
        have hpot1 : (1 / ε) * U.affineDensity A + U.energy A + δ ≤
            (1 / ε) * U₁.affineDensity A + U₁.energy A := by
          change (1 / ε) * U.affineDensity A + U.energy A + δ ≤
            (1 / ε) * U.affineDensity A + U₁.energy A
          linarith
        obtain ⟨U₂, hU₂r, hq2, hl2, hpot2⟩ := U₁.regularise A r ε
        have hgt2 : 1 / ε + 1 < (1 / ε) * U₂.affineDensity A + U₂.energy A + (k : ℝ) * δ := by
          cast_linarith
        obtain ⟨B, hBd, hBq, hBl, hBr, hBu3⟩ := ih U₂ hU₂r (by linarith) hgt2
        refine ⟨B, hBd, ?_, ?_, hBr, hBu3⟩
        · have hqU₁ : U₁.quadCount = U.quadCount + 1 := rfl
          omega
        · have h1 : U₁.linCodim = U.linCodim := rfl
          have h2 : U₁.quadCount = U.quadCount + 1 := rfl
          have h3 : U₁.linCodim + U₁.quadCount * r = U.linCodim + U.quadCount * r + r := by
            rw [h1, h2, add_mul, one_mul]
            ring
          have h4 : U.linCodim + U.quadCount * r + (k + 1) * r =
              U.linCodim + U.quadCount * r + r + k * r := by ring
          omega
  let B₀ := PureQuadraticFactor.trivial n
  have hB₀_amb : B₀.ambient = univ := by
    ext x
    simp [B₀, trivial]
  have hB₀_dens : B₀.affineDensity A = (A.card : ℝ) / (2 : ℝ) ^ n := by
    simp [affineDensity, hB₀_amb]
  have hB₀_codim : B₀.linCodim = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    change n - Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (Fin n → ZMod 2)) = 0
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Nat.sub_self]
  have hB₀_rank : B₀.RankAtLeast r := fun c hc => absurd (funext fun j => Fin.elim0 j) hc
  have hB₀_pot : (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n) ≤
      (1 / ε) * B₀.affineDensity A + B₀.energy A := by
    rw [hB₀_dens]
    linarith [(B₀.energy_bounds A).left]
  have hB₀_gt : 1 / ε + 1 <
      (1 / ε) * B₀.affineDensity A + B₀.energy A + (kvNExpMaxSteps ε η : ℝ) * δ := by
    have hfl : (1 / ε + 1) / δ < (kvNExpMaxSteps ε η : ℝ) := by
      unfold kvNExpMaxSteps
      push_cast
      exact Nat.lt_floor_add_one _
    have hmul : 1 / ε + 1 < (kvNExpMaxSteps ε η : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hfl
    have hnn : 0 ≤ (1 / ε) * B₀.affineDensity A + B₀.energy A :=
      add_nonneg (mul_nonneg (by positivity) (relDensity_nonneg _ _)) (B₀.energy_bounds A).left
    linarith
  obtain ⟨B, hBd, hBq, hBl, hBr, hBu3⟩ := hstep (kvNExpMaxSteps ε η) B₀ hB₀_rank hB₀_pot hB₀_gt
  refine ⟨B, hBd, by simpa [B₀, trivial] using hBq, ?_, hBr, hBu3⟩
  have hle : B.linCodim ≤ B.linCodim + B.quadCount * r := Nat.le_add_right _ _
  have h0 : B₀.linCodim + B₀.quadCount * r = 0 := by
    have hq0 : B₀.quadCount = 0 := rfl
    rw [hB₀_codim, hq0]
    simp
  omega

end PureQuadraticFactor

end Cslib.BooleanAnalysis.QuadraticBogolyubov
