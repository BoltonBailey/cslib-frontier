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
Theorem and Quantum Worst-Case to Average-Case Reductions*, `arXiv:2612.09000v1` / ECCC TR26-360,
[CastroSilvaGolovnevGurWolf2026]):

* Relative density `relDensity` (`δ_W(A)`) and quadratic bias `quadBias` (`β_W(A)`, §4.1),
* **Lemma 4.7 (`lem:density`, §4.1)**: `density_increment_of_quad_corr` (quadratic correlation
  yields a level-set density increment),
* **Lemma 4.8 (`lem:regularisation`, §4.1, p. 13) library variant**: `regularisation_step` for
  `QuadraticVariety`, used in the proof of quadratic uniformity (**Theorem 4.6**). Whereas
  Lemma 4.8 of `arXiv:2612.09000v1` (§4.1, p. 13) states the rank threshold as `C(d₂ + K)`, this
  library variant uses an absolute natural-number rank threshold `R`, requires
  `W.carrier.Nonempty` explicitly, and exposes both carrier inclusion `W'.carrier ⊆ W.carrier`
  and linear direction inclusion `W'.dir ≤ W.dir`, and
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
    0 ≤ relDensity W A :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

scoped grind_pattern relDensity_nonneg => relDensity W A

/-- Upper bound `relDensity W A ≤ 1`. -/
theorem relDensity_le_one {n : ℕ} (W A : Finset (Fin n → ZMod 2)) :
    relDensity W A ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (card_le_card inter_subset_right)) (Nat.cast_nonneg _)

/-- Relative density on `univ` equals `|A| / 2^n`. -/
@[simp, scoped grind =]
theorem relDensity_univ {n : ℕ} (A : Finset (Fin n → ZMod 2)) :
    relDensity univ A = (A.card : ℝ) / (2 : ℝ) ^ n := by
  unfold relDensity
  simp [Fintype.card_fin, ZMod.card]

/-- Quadratic bias `β_W(A) = ‖1_{A ∩ W} - δ_W(A) 1_W‖_{U³(W)}` (`arXiv:2612.09000v1`, §4.1). -/
noncomputable def quadBias {n : ℕ} (W : QuadraticVariety n)
    (A : Finset (Fin n → ZMod 2)) : ℝ :=
  localGowersU3 W (fun x => indicatorC A x - (relDensity W.carrier A : ℂ))

/-- Defining equation for `quadBias`. -/
theorem quadBias_eq {n : ℕ} (W : QuadraticVariety n) (A : Finset (Fin n → ZMod 2)) :
    quadBias W A = localGowersU3 W (fun x => indicatorC A x - (relDensity W.carrier A : ℂ)) := by
  rfl

/-- `|W| · δ_W(A) = |A ∩ W|` (including when `W = ∅`). -/
private theorem card_mul_relDensity {n : ℕ} (W A : Finset (Fin n → ZMod 2)) :
    (W.card : ℝ) * relDensity W A = ((A ∩ W).card : ℝ) := by
  by_cases hW : W.card = 0
  · simp [hW, Nat.eq_zero_of_le_zero ((card_le_card inter_subset_right).trans hW.le)]
  · exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hW)

/-- Cardinality of `A ∩ S` splits additively over any disjoint partition `P` of `S`. -/
private theorem card_inter_partition {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Finset (Fin n → ZMod 2)) {S : Finset (Fin n → ZMod 2)} (A : Finset (Fin n → ZMod 2))
    (hdisj : (I : Set ι).PairwiseDisjoint P) (hcov : I.biUnion P = S) :
    ((A ∩ S).card : ℝ) = ∑ i ∈ I, ((A ∩ P i).card : ℝ) := by
  have hdisjA : (I : Set ι).PairwiseDisjoint (fun i => A ∩ P i) := fun _ hi _ hj h =>
    (hdisj hi hj h).mono inter_subset_right inter_subset_right
  rw [← hcov, inter_biUnion, card_biUnion hdisjA, Nat.cast_sum]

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
  have hlt {i} (hi : i ∈ I) (hne : (P i).Nonempty) :
      ((A ∩ P i).card : ℝ) < relDensity S A * ((P i).card : ℝ) :=
    (div_lt_iff₀ (Nat.cast_pos.mpr hne.card_pos)).mp (hnone i hi hne)
  obtain ⟨x, hx⟩ := hS
  obtain ⟨i₀, hi₀, hxi₀⟩ := mem_biUnion.mp (hcov.symm ▸ hx)
  have hstrict : ∑ i ∈ I, ((A ∩ P i).card : ℝ) < ∑ i ∈ I, relDensity S A * ((P i).card : ℝ) :=
    sum_lt_sum (fun i hi => by
      by_cases hne : (P i).Nonempty
      · exact (hlt hi hne).le
      · simp [not_nonempty_iff_eq_empty.mp hne]) ⟨i₀, hi₀, hlt hi₀ ⟨x, hxi₀⟩⟩
  rw [← card_inter_partition I P A hdisj hcov, ← mul_sum, ← Nat.cast_sum, ← card_biUnion hdisj,
    hcov, mul_comm, card_mul_relDensity] at hstrict
  exact lt_irrefl _ hstrict

/-- Partition Jensen / Cauchy–Schwarz inequality for `L²` density energy: refining a finite set `S`
into disjoint pieces `P i` never decreases `|S| · δ_S(A)²`. -/
private theorem card_mul_relDensity_sq_le_sum_partition {n : ℕ} {ι : Type*} (I : Finset ι)
    (P : ι → Finset (Fin n → ZMod 2)) (S A : Finset (Fin n → ZMod 2))
    (hdisj : (I : Set ι).PairwiseDisjoint P) (hcov : I.biUnion P = S) :
    (S.card : ℝ) * relDensity S A ^ 2 ≤
      ∑ i ∈ I, ((P i).card : ℝ) * relDensity (P i) A ^ 2 := by
  classical
  have hnn : 0 ≤ ∑ i ∈ I, ((P i).card : ℝ) * (relDensity (P i) A - relDensity S A) ^ 2 :=
    sum_nonneg fun i _ => by positivity
  have hexp : (∑ i ∈ I, ((P i).card : ℝ) * (relDensity (P i) A - relDensity S A) ^ 2) =
      (∑ i ∈ I, ((P i).card : ℝ) * relDensity (P i) A ^ 2) -
        2 * relDensity S A * (∑ i ∈ I, ((P i).card : ℝ) * relDensity (P i) A) +
        relDensity S A ^ 2 * (∑ i ∈ I, ((P i).card : ℝ)) := by
    simp_rw [show ∀ i, ((P i).card : ℝ) * (relDensity (P i) A - relDensity S A) ^ 2 =
        ((P i).card : ℝ) * relDensity (P i) A ^ 2 -
          2 * relDensity S A * (((P i).card : ℝ) * relDensity (P i) A) +
          relDensity S A ^ 2 * ((P i).card : ℝ) from fun _ => by ring,
      sum_add_distrib, sum_sub_distrib, ← mul_sum]
  simp_rw [card_mul_relDensity] at hexp
  rw [← card_inter_partition I P A hdisj hcov, ← Nat.cast_sum, ← card_biUnion hdisj, hcov,
    ← card_mul_relDensity S A] at hexp
  linarith

/-! ### Lemma 4.7 (`lem:density`, `arXiv:2612.09000v1` §4.1): Density Increment -/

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
  simp [QuadraticVariety.addQuad, Fin.forall_fin_succ', and_assoc]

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
  have hsum (S : Finset (Fin n → ZMod 2)) :
      (∑ x ∈ S, ((if x ∈ A then (1 : ℝ) else 0) - δ)) =
        (S.card : ℝ) * (relDensity S A - δ) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, sum_boole, filter_mem_eq_inter, inter_comm,
      ← card_mul_relDensity]
    ring
  have hfilt1 : W.filter (fun x => q x = 1) = W.filter (fun x => ¬ q x = 0) :=
    filter_congr fun x _ => Cslib.ForMathlib.ZMod.ne_zero_iff_eq_one.symm
  refine ⟨fun b => ?_, ?_, ?_⟩
  · dsimp only [s]
    rw [hsum, mul_div_right_comm]
  · dsimp only [s]
    rw [← add_div, hfilt1, sum_filter_add_sum_filter_not, hsum, mul_div_cancel_left₀ _ hWpos.ne']
  · have hreal : (𝔼 x : W, (indicatorC A x.val - (δ : ℂ)) * zmod2SignC (q x.val)) =
        ((s 0 - s 1 : ℝ) : ℂ) := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe,
        sum_coe_sort W (fun x => (indicatorC A x - (δ : ℂ)) * zmod2SignC (q x))]
      dsimp only [s]
      rw [← sub_div, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_sub,
        Complex.ofReal_sum, Complex.ofReal_sum]
      congr 1
      rw [← sum_filter_add_sum_filter_not W (fun x => q x = 0), ← hfilt1, sub_eq_add_neg,
        ← sum_neg_distrib]
      congr 1 <;> refine sum_congr rfl fun x hx => ?_
      · rw [(mem_filter.mp hx).2, zmod2SignC_zero, mul_one, indicatorC]
        split_ifs <;> simp
      · rw [(mem_filter.mp hx).2, zmod2SignC_one, mul_neg_one, indicatorC]
        split_ifs <;> simp
    rw [hreal, Complex.norm_real, Real.norm_eq_abs]

/-- **Lemma 4.7 (`lem:density`) of `arXiv:2612.09000v1` (§4.1): Density increment**:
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
  obtain ⟨b, hsb⟩ : ∃ b : ZMod 2, γ / 2 ≤ s b := by
    rcases le_abs.mp (hdiff01 ▸ hcorr) with h | h
    · exact ⟨0, by linarith⟩
    · exact ⟨1, by linarith⟩
  have hne : (W.filter fun x => q x = b).Nonempty := by
    by_contra h
    have h0 : s b = 0 := by simp [s, not_nonempty_iff_eq_empty.mp h]
    linarith
  have hWb_pos : (0 : ℝ) < ((W.filter fun x => q x = b).card : ℝ) :=
    Nat.cast_pos.mpr hne.card_pos
  rw [hs_rel b, div_mul_eq_mul_div, le_div_iff₀ hWpos] at hsb
  have h1 : (γ / 2) * ((W.card : ℝ) / ((W.filter fun x => q x = b).card : ℝ)) ≤
      relDensity (W.filter fun x => q x = b) A - δ := by
    rw [mul_div_assoc', div_le_iff₀ hWb_pos]
    linarith
  have hratio : 1 ≤ (W.card : ℝ) / ((W.filter fun x => q x = b).card : ℝ) :=
    (one_le_div hWb_pos).mpr (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  exact ⟨b, hne, by nlinarith, by nlinarith⟩

/-! ### Core Subspace Rank-Reduction Lemma & Lemma 4.8 (`lem:regularisation`, §4.1, p. 13) -/

/-- Subtraction equals addition in `𝔽₂ⁿ`. -/
private theorem vec_sub_eq_add {n : ℕ} (a b : Fin n → ZMod 2) : a - b = a + b :=
  funext fun i => CharTwo.sub_eq_add (a i) (b i)

/-- Left cancellation `a + (b + a) = b` in `𝔽₂ⁿ`. -/
private theorem vec_add_cancel_left {n : ℕ} (a b : Fin n → ZMod 2) : a + (b + a) = b := by
  rw [add_comm a, ← vec_sub_eq_add, add_sub_cancel_right]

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
  obtain ⟨j₀, hj₀⟩ : ∃ j₀, c j₀ ≠ 0 := Function.ne_iff.mp hc
  let Q : (Fin n → ZMod 2) → ZMod 2 := fun x => ∑ j, c j * Φ j x
  have hQ : boolAlgDeg Q ≤ 2 := boolAlgDeg_linComb_le_two Φ hΦ c
  let K₀ : Submodule (ZMod 2) (Fin n → ZMod 2) := quadRadicalOn V Q hQ
  have hK₀V : K₀ ≤ V := quadRadicalOn_le V Q hQ
  let ℓ : K₀ →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun k => Q (t + k.val) + Q t
      map_add' := fun k₁ k₂ => by
        rw [Submodule.coe_add, ← add_assoc]
        linear_combination quad_second_deriv_eq_polar hQ t k₁.val k₂.val +
          (mem_quadRadicalOn.mp k₁.property).2 k₂.val (hK₀V k₂.property) -
          CharTwo.add_self_eq_zero (Q (t + k₁.val)) -
          CharTwo.add_self_eq_zero (Q (t + k₂.val)) - CharTwo.add_self_eq_zero (Q t)
      map_smul' := fun a k => by
        rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp [CharTwo.add_self_eq_zero] }
  let K : Submodule (ZMod 2) (Fin n → ZMod 2) := (LinearMap.ker ℓ).map K₀.subtype
  have hKK₀ : K ≤ K₀ := fun _ ⟨k, _, hk⟩ => hk ▸ k.property
  have hdim_K : Module.finrank (ZMod 2) K = Module.finrank (ZMod 2) (LinearMap.ker ℓ) :=
    (Submodule.equivMapOfInjective K₀.subtype K₀.injective_subtype _).finrank_eq.symm
  have hrn := LinearMap.finrank_range_add_finrank_ker ℓ
  have hrng_le : Module.finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ℓ)
  have hK₀_le_V := Submodule.finrank_mono hK₀V
  rw [quadRankOn_eq_sub] at hr
  change Module.finrank (ZMod 2) V - Module.finrank (ZMod 2) K₀ < R at hr
  refine ⟨j₀, K, ZMod.eq_one_of_ne_zero hj₀, hKK₀.trans hK₀V, by omega, fun x hxV k hk => ?_⟩
  rcases hk with ⟨⟨kv, hkv₀⟩, hker, rfl⟩
  have hℓ0 : Q (t + kv) + Q t = 0 := LinearMap.mem_ker.mp hker
  have hsd := quad_second_deriv_eq_polar hQ t (x + t) kv
  rw [vec_add_cancel_left] at hsd
  have hpol : quadPolarForm Q (x + t) kv = 0 :=
    (quadPolarForm_symm Q _ _).trans ((mem_quadRadicalOn.mp hkv₀).2 (x + t) hxV)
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
  refine disjoint_left.mpr fun x hx1 hx2 => hne (Subtype.ext (sub_eq_zero.mp ?_))
  have hdiff : u₁.val.val - u₂.val.val ∈ K := by
    simpa [add_sub_add_left_eq_sub] using K.sub_mem (mem_filter.mp hx1).2 (mem_filter.mp hx2).2
  have h0 : u₁.val - u₂.val ∈ Usub ⊓ K.comap V.subtype :=
    ⟨Usub.sub_mem u₁.property u₂.property, hdiff⟩
  rwa [hUcomp.symm.inf_eq_bot, Submodule.mem_bot] at h0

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
    simpa [← add_assoc] using V.sub_mem (hKV hxK) u.val.property
  · intro hxV
    have hmem : (⟨x + orig, hxV⟩ : V) ∈ Usub ⊔ K.comap V.subtype := by
      rw [hUcomp.symm.sup_eq_top]
      trivial
    rcases Submodule.mem_sup.mp hmem with ⟨u, hu, k, hk, huk⟩
    have h : u.val + k.val = x + orig := by simpa using congrArg Subtype.val huk
    refine ⟨⟨u, hu⟩, ?_⟩
    rwa [← add_assoc, ← vec_sub_eq_add, ← h, add_sub_cancel_left]

/-- If `∑ j, c j * Φ j` (with `c j₀ = 1`) is constant along `K ≤ V`, and `x, x₀` lie in the same
`K`-coset inside `orig + V` and agree on all `Φ (j₀.succAbove i)`, then `Φ j₀ x = Φ j₀ x₀`. -/
private theorem eq_dropped_coord_of_coset_const {n d : ℕ} {orig u x x₀ : Fin n → ZMod 2}
    {V K : Submodule (ZMod 2) (Fin n → ZMod 2)} (hKV : K ≤ V) (huV : u ∈ V)
    {Φ : Fin (d + 1) → (Fin n → ZMod 2) → ZMod 2} {c : Fin (d + 1) → ZMod 2}
    {j₀ : Fin (d + 1)} (hcj₀ : c j₀ = 1)
    (hQ_const : ∀ z : Fin n → ZMod 2, z + orig ∈ V → ∀ k ∈ K,
      (∑ j, c j * Φ j (z + k)) = ∑ j, c j * Φ j z)
    (hxK : x + (orig + u) ∈ K) (hx₀K : x₀ + (orig + u) ∈ K)
    (hagree : ∀ i : Fin d, Φ (j₀.succAbove i) x = Φ (j₀.succAbove i) x₀) :
    Φ j₀ x = Φ j₀ x₀ := by
  have hx₀V : x₀ + orig ∈ V := by simpa [← add_assoc] using V.sub_mem (hKV hx₀K) huV
  have hkx : x + x₀ ∈ K := by simpa [vec_sub_eq_add] using K.sub_mem hxK hx₀K
  have hQeq : (∑ j, c j * Φ j x) = ∑ j, c j * Φ j x₀ := by
    simpa [vec_add_cancel_left] using hQ_const x₀ hx₀V (x + x₀) hkx
  rw [← add_sum_erase _ _ (mem_univ j₀), ← add_sum_erase _ _ (mem_univ j₀), hcj₀, one_mul,
    one_mul] at hQeq
  refine add_right_cancel (hQeq.trans ?_)
  congr 1
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (mem_erase.mp hj).1
  rw [hagree i]

/-- Single rank-reduction step for `QuadraticVariety` (building block for the library's
absolute-rank variant of Lemma 4.8, `arXiv:2612.09000v1`, §4.1, p. 13): if `W.carrier.Nonempty`
and `¬ W.RankAtLeast R`, then some sub-variety `W'` has `W'.carrier.Nonempty`,
`W'.carrier ⊆ W.carrier`, `W'.dir ≤ W.dir`, `W'.quadCount + 1 = W.quadCount`,
`W'.linCodim ≤ W.linCodim + R`, and `δ_W(A) ≤ δ_{W'}(A)`. -/
private theorem regularisation_single_step {n R : ℕ} (W : QuadraticVariety n)
    (A : Finset (Fin n → ZMod 2)) (hW : W.carrier.Nonempty) (hlow : ¬ W.RankAtLeast R) :
    ∃ W' : QuadraticVariety n,
      W'.carrier.Nonempty ∧
      W'.carrier ⊆ W.carrier ∧
      W'.dir ≤ W.dir ∧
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
    let W0 : QuadraticVariety n := ⟨orig, V, d + 1, Φ, hΦ, rhs⟩
    let P : Usub → Finset (Fin n → ZMod 2) := fun u =>
      W0.carrier ∩ (univ.filter fun x => x + (orig + u.val.val) ∈ K)
    have hdisj : ((univ : Finset Usub) : Set Usub).PairwiseDisjoint P := fun _ hu₁ _ hu₂ hne =>
      (coset_partition_disjoint orig hUcomp hu₁ hu₂ hne).mono inter_subset_right inter_subset_right
    have hcov : (univ : Finset Usub).biUnion P = W0.carrier := by
      rw [← inter_biUnion, coset_partition_biUnion hKV orig hUcomp, inter_eq_left]
      exact fun x hx => mem_filter.mpr ⟨mem_univ _, ((QuadraticVariety.mem_carrier W0 x).mp hx).1⟩
    obtain ⟨u, _, ⟨x₀, hx₀⟩, hdens⟩ := exists_piece_relDensity_ge univ P _ A hW hdisj hcov
    let W' : QuadraticVariety n :=
      ⟨orig + u.val.val, K, d, fun i => Φ (j₀.succAbove i), fun i => hΦ (j₀.succAbove i),
        fun i => rhs (j₀.succAbove i)⟩
    have hcar_eq : W'.carrier = P u := by
      rcases mem_inter.mp hx₀ with ⟨hx₀W, hx₀K⟩
      have hx₀W' := (QuadraticVariety.mem_carrier W0 x₀).mp hx₀W
      ext x
      simp only [W', P, QuadraticVariety.mem_carrier, mem_inter, mem_filter, mem_univ, true_and]
      refine ⟨fun ⟨hxK, hrest⟩ =>
          ⟨⟨show x + orig ∈ V from by simpa [← add_assoc] using V.sub_mem (hKV hxK) u.val.property,
            fun j => ?_⟩, hxK⟩,
        fun ⟨⟨_, hall⟩, hxK⟩ => ⟨hxK, fun i => hall (j₀.succAbove i)⟩⟩
      by_cases hj : j = j₀
      · rw [hj]
        exact (eq_dropped_coord_of_coset_const hKV u.val.property hcj₀ hQ_const hxK
          (mem_filter.mp hx₀K).2 fun i => (hrest i).trans (hx₀W'.2 _).symm).trans (hx₀W'.2 j₀)
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        exact hrest i
    refine ⟨W', hcar_eq ▸ ⟨x₀, hx₀⟩, hcar_eq ▸ inter_subset_left, hKV, rfl, ?_, hcar_eq ▸ hdens⟩
    have hcod1 := W0.linCodim_add_finrank
    have hcod2 := W'.linCodim_add_finrank
    dsimp only [W0, W'] at hcod1 hcod2 ⊢
    omega

/-- Library variant of the regularisation lemma (**Lemma 4.8**, `lem:regularisation`,
`arXiv:2612.09000v1`, §4.1, p. 13), used in the proof of quadratic uniformity (**Theorem 4.6**):
for every nonempty `QuadraticVariety` `W` of complexity `(d₁, d₂)` and every target rank `R : ℕ`,
there exists a nonempty sub-variety `W'` with `W'.carrier ⊆ W.carrier`, `W'.dir ≤ W.dir`,
`W'.quadCount ≤ d₂`, `W'.linCodim ≤ d₁ + (d₂ - W'.quadCount) * R`, `W'.RankAtLeast R`, and
`δ_W(A) ≤ δ_{W'}(A)`.

Whereas Lemma 4.8 of `arXiv:2612.09000v1` (§4.1, p. 13) states the rank threshold as `C(d₂ + K)`,
this library variant uses an absolute natural-number rank threshold `R`, takes
`W.carrier.Nonempty` explicitly, and additionally exposes the linear direction inclusion
`W'.dir ≤ W.dir`. -/
theorem regularisation_step {n R : ℕ} (W : QuadraticVariety n) (A : Finset (Fin n → ZMod 2))
    (hW : W.carrier.Nonempty) :
    ∃ W' : QuadraticVariety n,
      W'.carrier.Nonempty ∧
      W'.carrier ⊆ W.carrier ∧
      W'.dir ≤ W.dir ∧
      W'.quadCount ≤ W.quadCount ∧
      W'.linCodim ≤ W.linCodim + (W.quadCount - W'.quadCount) * R ∧
      W'.RankAtLeast R ∧
      relDensity W.carrier A ≤ relDensity W'.carrier A := by
  induction hm : W.quadCount generalizing W with
  | zero =>
    exact ⟨W, hW, Subset.rfl, le_rfl, hm.le, by simp [hm],
      QuadraticVariety.rankAtLeast_of_quadCount_zero hm R, le_rfl⟩
  | succ m ih =>
    by_cases hr : W.RankAtLeast R
    · exact ⟨W, hW, Subset.rfl, le_rfl, hm.le, by simp [hm], hr, le_rfl⟩
    · obtain ⟨U₁, hU₁_ne, hU₁_sub, hU₁_dir, hq1, hl1, hd1⟩ :=
        regularisation_single_step W A hW hr
      obtain ⟨W', hW'_ne, hW'_sub, hW'_dir, hq2, hl2, hr2, hd2⟩ := ih U₁ hU₁_ne (by omega)
      refine ⟨W', hW'_ne, hW'_sub.trans hU₁_sub, hW'_dir.trans hU₁_dir, by omega, ?_, hr2,
        hd1.trans hd2⟩
      have hmul : (m + 1 - W'.quadCount) * R = R + (m - W'.quadCount) * R := by
        rw [show m + 1 - W'.quadCount = 1 + (m - W'.quadCount) by omega, add_mul, one_mul]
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
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le B.dir
  exact Nat.sub_add_cancel hle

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
  have heq : B.ambient = (B.atomVariety 0).ambient := by
    ext x
    simp [atomVariety]
  exact heq ▸ (B.atomVariety 0).card_ambient

/-- Summing `f (B.origin + v)` over `v : B.dir` splits over the atoms `B.atom b`. -/
private theorem sum_dir_eq_sum_atoms {α : Type*} [AddCommMonoid α]
    (B : PureQuadraticFactor n) [Fintype B.dir] (f : (Fin n → ZMod 2) → α) :
    (∑ v : B.dir, f (B.origin + v.val)) =
      ∑ b : Fin B.quadCount → ZMod 2, ∑ x ∈ B.atom b, f x := by
  classical
  have hbij : (∑ v : B.dir, f (B.origin + v.val)) = ∑ x ∈ B.ambient, f x :=
    sum_bij (fun v _ => B.origin + v.val)
      (fun v _ => (B.mem_ambient _).mpr (by
        rw [add_comm B.origin v.val, ← vec_sub_eq_add, add_sub_cancel_right]
        exact v.property))
      (fun _ _ _ _ h => Subtype.ext (add_left_cancel h))
      (fun x hx => ⟨⟨x + B.origin, (B.mem_ambient x).mp hx⟩, mem_univ _, vec_add_cancel_left _ _⟩)
      (fun _ _ => rfl)
  rw [hbij, ← sum_fiberwise_of_maps_to (g := fun x j => B.quads j x) (t := univ)
    (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun b _ => sum_congr ?_ fun _ _ => rfl
  ext x
  simp [funext_iff]

/-- Exact expectation formula for `B.energy A`:
`B.energy A = 𝔼_{v ∈ B.dir} (B.condExpect A (B.origin + v))²`. -/
private theorem energy_eq_expect (B : PureQuadraticFactor n) [Fintype B.dir]
    (A : Finset (Fin n → ZMod 2)) :
    B.energy A = 𝔼 v : B.dir, B.condExpect A (B.origin + v.val) ^ 2 := by
  rw [energy, Fintype.expect_eq_sum_div_card, card_submodule_zmod2, B.card_ambient,
    sum_dir_eq_sum_atoms B (fun x => B.condExpect A x ^ 2)]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [sum_congr rfl fun x hx => (by
      simp only [condExpect,
        show (fun j => B.quads j x) = b from funext ((B.mem_atom b x).mp hx).2] :
      B.condExpect A x ^ 2 = B.atomDensity A b ^ 2),
    sum_const, nsmul_eq_mul]

/-- `0 ≤ B.energy A ≤ 1`. -/
private theorem energy_bounds (B : PureQuadraticFactor n) (A : Finset (Fin n → ZMod 2)) :
    0 ≤ B.energy A ∧ B.energy A ≤ 1 := by
  classical
  rw [B.energy_eq_expect A]
  refine ⟨expect_nonneg fun _ _ => sq_nonneg _,
    (expect_le_expect fun v _ => ?_).trans_eq (expect_const univ_nonempty (1 : ℝ))⟩
  have hb := B.atomDensity_bounds A (fun j => B.quads j (B.origin + v.val))
  nlinarith [B.condExpect_eq A (B.origin + v.val)]

/-- Conditional expectation is orthogonal to every `ℬ`-measurable function:
`𝔼_{v ∈ V} (1_A(t + v) - 𝔼[1_A | ℬ](t + v)) * G(Φ(t + v)) = 0`. -/
private theorem expect_sub_condExpect_mul_measurable_eq_zero (B : PureQuadraticFactor n)
    [Fintype B.dir] (A : Finset (Fin n → ZMod 2)) (G : (Fin B.quadCount → ZMod 2) → ℂ) :
    (𝔼 v : B.dir,
      (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
        G (fun j => B.quads j (B.origin + v.val))) = 0 := by
  classical
  rw [Fintype.expect_eq_sum_div_card,
    sum_dir_eq_sum_atoms B (fun x =>
      (indicatorC A x - (B.condExpect A x : ℂ)) * G (fun j => B.quads j x)), div_eq_zero_iff]
  left
  refine sum_eq_zero fun b _ => ?_
  have hrew : (∑ x ∈ B.atom b,
      (indicatorC A x - (B.condExpect A x : ℂ)) * G (fun j => B.quads j x)) =
      (∑ x ∈ B.atom b, (indicatorC A x - (B.atomDensity A b : ℂ))) * G b := by
    rw [sum_mul]
    exact sum_congr rfl fun x hx => by
      simp only [condExpect, show (fun j => B.quads j x) = b from funext ((B.mem_atom b x).mp hx).2]
  rw [hrew, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hind : (∑ x ∈ B.atom b, indicatorC A x) = (((A ∩ B.atom b).card : ℝ) : ℂ) := by
    simp only [indicatorC, sum_boole, filter_mem_eq_inter, inter_comm, Complex.ofReal_natCast]
  rw [hind, atomDensity, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, card_mul_relDensity,
    sub_self, zero_mul]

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
  let f (v : B.dir) : ℝ := B.condExpect A (B.origin + v.val)
  let f' (v : B.dir) : ℝ := B'.condExpect A (B.origin + v.val)
  have h1 : (𝔼 v : B.dir, (indicatorC A (B.origin + v.val) - (f v : ℂ)) * (f v : ℂ)) = 0 :=
    @expect_sub_condExpect_mul_measurable_eq_zero _ B ‹Fintype B.dir› A
      (fun b => (B.atomDensity A b : ℂ))
  have h2 : (𝔼 v : B.dir, (indicatorC A (B.origin + v.val) - (f' v : ℂ)) * (f v : ℂ)) = 0 := by
    simpa [B', addQuad, f, f', condExpect, Fin.snoc_castSucc] using
      @expect_sub_condExpect_mul_measurable_eq_zero _ B' ‹Fintype B.dir› A
        (fun b => (B.atomDensity A (fun i => b i.castSucc) : ℂ))
  have horth : (𝔼 v : B.dir, (f' v - f v) * f v) = 0 := by
    have h0 := congrArg₂ (· - ·) h1 h2
    rw [← expect_sub_distrib, sub_zero] at h0
    have hcast : ((𝔼 v : B.dir, (f' v - f v) * f v : ℝ) : ℂ) = 0 := by
      rw [← h0, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card,
        Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast]
      congr 1
      refine sum_congr rfl fun v _ => ?_
      push_cast
      ring
    exact_mod_cast hcast
  rw [@energy_eq_expect _ B' ‹Fintype B.dir› A, @energy_eq_expect _ B ‹Fintype B.dir› A]
  change (𝔼 v : B.dir, f' v ^ 2) - (𝔼 v : B.dir, f v ^ 2) = 𝔼 v : B.dir, (f' v - f v) ^ 2
  rw [← expect_sub_distrib]
  have hdiff (v : B.dir) : f' v ^ 2 - f v ^ 2 = (f' v - f v) ^ 2 + 2 * ((f' v - f v) * f v) := by
    ring
  simp_rw [hdiff, expect_add_distrib, ← mul_expect, horth, mul_zero, add_zero]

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
  let d (v : B.dir) : ℝ := B'.condExpect A (B.origin + v.val) - B.condExpect A (B.origin + v.val)
  have h2 : (𝔼 v : B.dir,
      (indicatorC A (B.origin + v.val) - (B'.condExpect A (B.origin + v.val) : ℂ)) *
        zmod2SignC (q (B.origin + v.val))) = 0 := by
    simpa [B', addQuad, Fin.snoc_last] using
      @expect_sub_condExpect_mul_measurable_eq_zero _ B' ‹Fintype B.dir› A
        (fun b => zmod2SignC (b (Fin.last B.quadCount)))
  have hproj : (𝔼 v : B.dir,
      (indicatorC A (B.origin + v.val) - (B.condExpect A (B.origin + v.val) : ℂ)) *
        zmod2SignC (q (B.origin + v.val))) =
      𝔼 v : B.dir, (d v : ℂ) * zmod2SignC (q (B.origin + v.val)) := by
    rw [← sub_eq_zero, ← expect_sub_distrib, ← h2]
    refine expect_congr rfl fun v _ => ?_
    dsimp only [d]
    push_cast
    ring
  have hle_L1 : c ≤ 𝔼 v : B.dir, |d v| := by
    rw [hproj] at hcorr
    refine hcorr.trans ((RCLike.norm_expect_le (K := ℝ)).trans (expect_le_expect fun v _ => ?_))
    rw [norm_mul, norm_zmod2SignC, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hcs_sq : (𝔼 v : B.dir, |d v|) ^ 2 ≤ 𝔼 v : B.dir, d v ^ 2 := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset B.dir) (fun _ => (1 : ℝ)) (fun v => |d v|)
    simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at hcs
    nlinarith [(Nat.cast_pos (α := ℝ)).mpr (Fintype.card_pos (α := B.dir))]
  linarith [(pow_le_pow_left₀ hc0 hle_L1 2).trans hcs_sq, energy_addQuad_sub_eq_expect_sq B A hq]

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
  have hmem (b' : Fin d → ZMod 2) (y : ZMod 2) (x : Fin n → ZMod 2) :
      x ∈ B0.atom (j₀.insertNth y b') ∩ Bu.ambient ↔ x ∈ Bu.atom b' ∧ Φ j₀ x = y := by
    simp only [B0, Bu, mem_inter, mem_atom, mem_ambient, j₀.forall_iff_succAbove,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨fun ⟨⟨_, h0, hr⟩, hxK⟩ => ⟨⟨hxK, hr⟩, h0⟩,
      fun ⟨⟨hxK, hr⟩, h0⟩ =>
        ⟨⟨show x + orig ∈ V from by simpa [← add_assoc] using V.sub_mem (hKV hxK) huV, h0, hr⟩,
          hxK⟩⟩
  rw [← (Fin.insertNthEquiv (fun _ : Fin (d + 1) => ZMod 2) j₀).sum_comp
    (fun b => ((B0.atom b ∩ Bu.ambient).card : ℝ) * relDensity (B0.atom b ∩ Bu.ambient) A ^ 2),
    Fintype.sum_prod_type_right]
  refine sum_congr rfl fun b' _ => ?_
  by_cases hne : (Bu.atom b').Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hconst {x} (hx : x ∈ Bu.atom b') : Φ j₀ x = Φ j₀ x₀ :=
      eq_dropped_coord_of_coset_const hKV huV hcj₀ hQ_const
        ((Bu.mem_atom b' x).mp hx).1 ((Bu.mem_atom b' x₀).mp hx₀).1
        fun i => (((Bu.mem_atom b' x).mp hx).2 i).trans (((Bu.mem_atom b' x₀).mp hx₀).2 i).symm
    have hmatch (y : ZMod 2) :
        B0.atom (j₀.insertNth y b') ∩ Bu.ambient = if y = Φ j₀ x₀ then Bu.atom b' else ∅ := by
      ext x
      rw [hmem]
      split_ifs with hy
      · exact ⟨And.left, fun hx => ⟨hx, (hconst hx).trans hy.symm⟩⟩
      · exact ⟨fun ⟨hx, hfx⟩ => absurd (hfx.symm.trans (hconst hx)) hy,
          False.elim ∘ notMem_empty x⟩
    rw [sum_eq_single (Φ j₀ x₀) (fun y _ hy => by simp [hmatch y, hy])
      (fun h => absurd (mem_univ _) h)]
    simp [hmatch, atomDensity]
  · have hne' := not_nonempty_iff_eq_empty.mp hne
    have hempty (y : ZMod 2) : B0.atom (j₀.insertNth y b') ∩ Bu.ambient = ∅ := by
      ext x
      simp [hmem, hne']
    simp [hne', hempty]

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
    have hcard_u (u : Usub) : (Bu u).ambient.card = (Bu 0).ambient.card :=
      (Bu u).card_ambient.trans (Bu 0).card_ambient.symm
    have hcard_eq : (B0.ambient.card : ℝ) =
        (Fintype.card Usub : ℝ) * ((Bu 0).ambient.card : ℝ) := by
      exact_mod_cast (by
        rw [← hamb_cov, card_biUnion hamb_disj, sum_congr rfl fun u _ => hcard_u u, sum_const,
          card_univ, smul_eq_mul] : B0.ambient.card = Fintype.card Usub * (Bu 0).ambient.card)
    have hdens_avg : B0.affineDensity A = 𝔼 u : Usub, (Bu u).affineDensity A := by
      rw [affineDensity, relDensity, card_inter_partition univ _ A hamb_disj hamb_cov, hcard_eq,
        Fintype.expect_eq_sum_div_card]
      simp_rw [affineDensity, relDensity, hcard_u]
      rw [← sum_div, div_div, mul_comm ((Bu 0).ambient.card : ℝ)]
    have henergy_avg : B0.energy A ≤ 𝔼 u : Usub, (Bu u).energy A := by
      rw [energy, Fintype.expect_eq_sum_div_card, hcard_eq]
      simp_rw [energy, hcard_u]
      have hpos : (0 : ℝ) < (Fintype.card Usub : ℝ) * ((Bu 0).ambient.card : ℝ) := by
        rw [(Bu 0).card_ambient]
        positivity
      rw [← sum_div, div_div, mul_comm ((Bu 0).ambient.card : ℝ), div_le_div_iff_of_pos_right hpos]
      conv_rhs =>
        rw [sum_congr rfl fun u _ =>
          regularise_coset_atom_energy_sum orig u.val.val V K hKV u.val.property Φ hΦ c j₀ hcj₀
            hQ_const A, sum_comm]
      refine sum_le_sum fun b _ =>
        card_mul_relDensity_sq_le_sum_partition univ (fun u => B0.atom b ∩ (Bu u).ambient)
          (B0.atom b) A (fun _ hu₁ _ hu₂ hne =>
            (hamb_disj hu₁ hu₂ hne).mono inter_subset_right inter_subset_right) ?_
      rw [← inter_biUnion, hamb_cov, inter_eq_left]
      exact fun x hx => (B0.mem_ambient x).mpr ((B0.mem_atom b x).mp hx).1
    obtain ⟨u, _, hu⟩ := exists_le_of_sum_le (s := (univ : Finset Usub))
      (f := fun _ => (1 / ε) * B0.affineDensity A + B0.energy A)
      (g := fun u => (1 / ε) * (Bu u).affineDensity A + (Bu u).energy A) univ_nonempty (by
        rw [sum_const, card_univ, nsmul_eq_mul, ← le_div_iff₀' (Nat.cast_pos.mpr Fintype.card_pos),
          ← Fintype.expect_eq_sum_div_card, expect_add_distrib, ← mul_expect, ← hdens_avg]
        linarith)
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
  induction hm : B.quadCount generalizing B with
  | zero =>
    exact ⟨B, fun c hc => absurd (funext fun j => Fin.elim0 (hm ▸ j)) hc,
      hm.le, by simp [hm], le_rfl⟩
  | succ m ih =>
    by_cases hr : B.RankAtLeast r
    · exact ⟨B, hr, hm.le, by simp [hm], le_rfl⟩
    · obtain ⟨U₁, hq1, hl1, hp1⟩ := regularise_single_step B A hr ε
      obtain ⟨B', hr', hq2, hl2, hp2⟩ := ih U₁ (by omega)
      refine ⟨B', hr', by omega, hl2.trans ?_, hp1.trans hp2⟩
      rw [add_mul, one_mul]
      omega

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
  have h1 : indicatorC A x - (B.condExpect A x : ℂ) =
      (((if x ∈ A then (1 : ℝ) else 0) - B.condExpect A x : ℝ) : ℂ) := by
    unfold indicatorC
    split_ifs <;> simp
  rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_le, condExpect]
  split_ifs <;> constructor <;> linarith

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
  let pot (U : PureQuadraticFactor n) : ℝ := (1 / ε) * U.affineDensity A + U.energy A
  let u3ok (U : PureQuadraticFactor n) : Prop := ∀ [Fintype U.dir],
    gowersNorm 3 (fun v : U.dir =>
      indicatorC A (U.origin + v.val) - (U.condExpect A (U.origin + v.val) : ℂ)) ≤ η
  have hstep : ∀ k : ℕ, ∀ U : PureQuadraticFactor n,
      U.RankAtLeast r → (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n) ≤ pot U →
      1 / ε + 1 < pot U + (k : ℝ) * δ →
      ∃ B : PureQuadraticFactor n,
        (A.card : ℝ) / (2 : ℝ) ^ n - ε ≤ B.affineDensity A ∧ B.quadCount ≤ U.quadCount + k ∧
        B.linCodim + B.quadCount * r ≤ U.linCodim + U.quadCount * r + k * r ∧
        B.RankAtLeast r ∧ u3ok B := by
    intro k
    induction k with
    | zero =>
      intro U _ _ hgt
      have h1 : (1 / ε) * U.affineDensity A ≤ 1 / ε :=
        mul_le_of_le_one_right (by positivity) (relDensity_le_one _ _)
      simp only [pot, Nat.cast_zero, zero_mul, add_zero] at hgt
      linarith [(U.energy_bounds A).2]
    | succ k ih =>
      intro U hUr hpot hgt
      by_cases hu3 : u3ok U
      · refine ⟨U, ?_, Nat.le_add_right _ _, Nat.le_add_right _ _, hUr, hu3⟩
        have hmul : (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n - ε) ≤ (1 / ε) * U.affineDensity A := by
          rw [mul_sub, one_div_mul_cancel hε0.ne']
          linarith [(U.energy_bounds A).2]
        exact le_of_mul_le_mul_left hmul (by positivity)
      · simp only [u3ok, not_forall, not_le] at hu3
        obtain ⟨instF, hlt⟩ := hu3
        obtain ⟨q, hq_deg, hq_corr⟩ := @u3_inverse_affineSubspace _ U.dir instF U.origin
          (fun x => indicatorC A x - (U.condExpect A x : ℂ))
          (fun v => U.norm_indicatorC_sub_condExpect_le_one A _) η hη0 hlt.le
        let U₁ := U.addQuad q hq_deg
        have hE1 : U.energy A + δ ≤ U₁.energy A :=
          @energy_addQuad_ge _ U instF A q hq_deg _ hu3_pos.le hq_corr
        obtain ⟨U₂, hU₂r, hq2, hl2, hpot2⟩ := U₁.regularise A r ε
        have hpot1 : pot U + δ ≤ pot U₂ := by
          change (1 / ε) * U.affineDensity A + U.energy A + δ ≤
            (1 / ε) * U₂.affineDensity A + U₂.energy A
          change (1 / ε) * U.affineDensity A + U₁.energy A ≤ _ at hpot2
          linarith
        have hgt2 : 1 / ε + 1 < pot U₂ + (k : ℝ) * δ := by
          change 1 / ε + 1 < (1 / ε) * U₂.affineDensity A + U₂.energy A + (k : ℝ) * δ
          cast_linarith
        obtain ⟨B, hBd, hBq, hBl, hBr, hBu3⟩ := ih U₂ hU₂r (by linarith) hgt2
        change U₂.quadCount ≤ U.quadCount + 1 at hq2
        change U₂.linCodim + U₂.quadCount * r ≤ U.linCodim + (U.quadCount + 1) * r at hl2
        refine ⟨B, hBd, by omega, ?_, hBr, hBu3⟩
        rw [add_mul, one_mul] at hl2 ⊢
        omega
  let B₀ := PureQuadraticFactor.trivial n
  have hB₀_dens : B₀.affineDensity A = (A.card : ℝ) / (2 : ℝ) ^ n := by
    have : B₀.ambient = univ := eq_univ_of_forall fun _ => (B₀.mem_ambient _).mpr Submodule.mem_top
    simp [affineDensity, this]
  have hB₀_codim : B₀.linCodim = 0 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    simp [B₀, trivial, Module.finrank_fintype_fun_eq_card]
  have hB₀_pot : (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n) ≤ pot B₀ := by
    simp only [pot, hB₀_dens]
    linarith [(B₀.energy_bounds A).1]
  have hB₀_gt : 1 / ε + 1 < pot B₀ + (kvNExpMaxSteps ε η : ℝ) * δ := by
    have hmul : 1 / ε + 1 < (kvNExpMaxSteps ε η : ℝ) * δ :=
      (div_lt_iff₀ hδ_pos).mp
        (by simpa [kvNExpMaxSteps] using Nat.lt_floor_add_one ((1 / ε + 1) / δ))
    linarith [hB₀_pot, show (0 : ℝ) ≤ (1 / ε) * ((A.card : ℝ) / (2 : ℝ) ^ n) by positivity]
  obtain ⟨B, hBd, hBq, hBl, hBr, hBu3⟩ := hstep (kvNExpMaxSteps ε η) B₀
    (fun c hc => absurd (funext fun j => Fin.elim0 j) hc) hB₀_pot hB₀_gt
  refine ⟨B, hBd, by simpa [B₀, trivial] using hBq, ?_, hBr, hBu3⟩
  change B.linCodim + B.quadCount * r ≤ B₀.linCodim + 0 * r + kvNExpMaxSteps ε η * r at hBl
  omega

end PureQuadraticFactor

end Cslib.BooleanAnalysis.QuadraticBogolyubov
