/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
public import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Dimension.Finrank

import CslibFrontier.Foundations.Analysis.Fourier.GowersProperties
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variety Cardinality, Bilinear Counts, Cube Counts, and Lemma 4.4 over `𝔽₂ⁿ`

This module derives the uniform cardinality and counting estimates for high-rank quadratic
varieties `W` over `𝔽₂ⁿ` from the block exponential-sum bound (`norm_expect_block_quad_phase_le`)
in `QuadraticVariety`, formalizing Facts D.3–D.4, Lemma D.8, and Lemma 4.4 of Castro-Silva,
Golovnev, Gur, and Wolf (Dec 2026), *A Quadratic Bogolyubov Theorem and Quantum Worst-Case to
Average-Case Reductions* (ECCC TR26-360 / arXiv:2612.09000).

## Main results

* `QuadraticVariety.expect_zmod2SignC_block_system`, `norm_expect_block_system_sub_le`: generic
  exponential-sum error bound for systems of `s` block quadratic/bilinear constraints on `V₀^m`.
* `QuadraticVariety.card_carrier_sub_le` (Fact D.3 / `fct:sizeofvariety`):
  `|(|W| / |V₀|) - 2 ^ (-d₂)| ≤ 2 ^ (-r / 2)`.
* `QuadraticVariety.card_bilinVariety_sub_le`, `card_bilinVariety_inter_carrier_sub_le`
  (Fact D.4 / `fct:sizeofbilsets`): sizes of `B(W)` and `B(W) ∩ (W × W)`.
* `QuadraticVariety.card_cubes_sub_le` (Lemma D.8 / `lem:omega-size`):
  `|(|Ω(W)| / |V₀|⁴) - 2 ^ (-7 d₂)| ≤ 2 ^ (-r / 2)`.
* `gowersNorm_three_indicator_pow_eight`, `localGowersU3_translate`: cube-count identity for
  `‖1_W‖_{U³}⁸` and translation invariance of `localGowersU3`.
* `puncturedCubeExpect_indicator_eq_zero_of_not_mem`, `puncturedCubeExpect_indicator_sub_le`
  (Lemma 4.4 / `lem:counting_bound`): sharp estimates for `Λ(1_{x₀ + W})`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

namespace QuadraticVariety

variable {n : ℕ}

/-- Character orthogonality for an `s × d` block of `ZMod 2`-valued constraints `v`. -/
theorem expect_zmod2SignC_block_system {s d : ℕ} (v : Fin s → Fin d → ZMod 2) :
    (𝔼 c : Fin s → Fin d → ZMod 2, zmod2SignC (∑ a : Fin s, ∑ k : Fin d, c a k * v a k)) =
      if ∀ a k, v a k = 0 then (1 : ℂ) else 0 := by
  have heq1 :
      (𝔼 c : Fin s → Fin d → ZMod 2, zmod2SignC (∑ a : Fin s, ∑ k : Fin d, c a k * v a k)) =
      𝔼 c : Fin s × Fin d → ZMod 2,
        zmod2SignC (∑ p : Fin s × Fin d, c p * v p.fst p.snd) := by
    refine Fintype.expect_equiv (Equiv.curry (Fin s) (Fin d) (ZMod 2)).symm _ _ fun c => ?_
    congr 1
    exact (Fintype.sum_prod_type (fun p : Fin s × Fin d => c p.fst p.snd * v p.fst p.snd)).symm
  have heq2 :
      (𝔼 c : Fin s × Fin d → ZMod 2,
        zmod2SignC (∑ p : Fin s × Fin d, c p * v p.fst p.snd)) =
      𝔼 c : Fin (s * d) → ZMod 2,
        zmod2SignC (∑ i : Fin (s * d),
          c i * v (finProdFinEquiv.symm i).fst (finProdFinEquiv.symm i).snd) := by
    refine Fintype.expect_equiv (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 2))) _ _ ?_
    intro c; congr 1; exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by simp
  rw [heq1, heq2, expect_zmod2SignC_linComb]
  congr 1
  rw [propext_iff]
  exact ⟨fun hall a k => by simpa using hall (finProdFinEquiv (a, k)),
    fun hall i => hall (finProdFinEquiv.symm i).fst (finProdFinEquiv.symm i).snd⟩

/-- Generic exponential-sum error bound for a system of `s` block quadratic/bilinear constraints
on `Fin m → W.dir` (powering Facts D.3–D.4, Lemma 4.4, Lemma D.8, and Appendix D.2 moments). -/
theorem norm_expect_block_system_sub_le {s m r : ℕ} (W : QuadraticVariety n) [Fintype W.dir]
    (hr : W.RankAtLeast r)
    (P : (Fin s → Fin W.quadCount → ZMod 2) → (Fin m → W.dir) → ZMod 2)
    (hP0 : ∀ x, P 0 x = 0)
    (hP_block : ∀ c : Fin s → Fin W.quadCount → ZMod 2, c ≠ 0 →
      ∃ (cDiag : Fin m → Fin W.quadCount → ZMod 2)
        (cOff : Fin m → Fin m → Fin W.quadCount → ZMod 2)
        (L : (Fin m → W.dir) →ₗ[ZMod 2] ZMod 2) (c0 : ZMod 2),
        ((∃ i, cDiag i ≠ 0) ∨ (∃ i j, i < j ∧ cOff i j ≠ 0)) ∧
        ∀ x : Fin m → W.dir, P c x = blockQuadPoly W.dir W.quads cDiag cOff x + L x + c0) :
    ‖(𝔼 c : Fin s → Fin W.quadCount → ZMod 2, 𝔼 x : Fin m → W.dir, zmod2SignC (P c x)) -
      (((2 : ℝ) ^ (-(s * W.quadCount : ℝ)) : ℝ) : ℂ)‖ ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  have hzero_term : (𝔼 x : Fin m → W.dir, zmod2SignC (P 0 x)) = 1 := by simp [hP0]
  have hcard : ((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℂ))⁻¹ =
      (((2 : ℝ) ^ (-(s * W.quadCount : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, mul_comm W.quadCount s, Real.rpow_neg (by positivity),
      show (s * W.quadCount : ℝ) = ((s * W.quadCount : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    push_cast; rfl
  have hdiff :
      (𝔼 c : Fin s → Fin W.quadCount → ZMod 2, 𝔼 x : Fin m → W.dir, zmod2SignC (P c x)) -
        (((2 : ℝ) ^ (-(s * W.quadCount : ℝ)) : ℝ) : ℂ) =
      (Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℂ)⁻¹ *
        ∑ c ∈ univ.erase 0, 𝔼 x : Fin m → W.dir, zmod2SignC (P c x) := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      ← Finset.add_sum_erase _ _ (mem_univ 0), hzero_term, mul_add, mul_one, ← hcard]
    ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  have hterm : ∀ c ∈ univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2),
      ‖𝔼 x : Fin m → W.dir, zmod2SignC (P c x)‖ ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := fun c hc => by
    obtain ⟨cDiag, cOff, L, c0, hnz, hPeq⟩ := hP_block c (mem_erase.mp hc).left
    simpa only [hPeq] using norm_expect_block_quad_phase_le W.dir W.quads W.quads_deg hr
      cDiag cOff hnz L c0
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hle1 : ((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
      ((univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2)).card : ℝ) ≤ 1 := by
    rw [inv_mul_le_one₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast (Finset.card_erase_le (s := (univ : Finset (Fin s → Fin W.quadCount → ZMod 2))))
  calc ((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
        (((univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2)).card : ℝ) *
          (2 : ℝ) ^ (-(r : ℝ) / 2))
      = (((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
          ((univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2)).card : ℝ)) *
          (2 : ℝ) ^ (-(r : ℝ) / 2) := by ring
    _ ≤ 1 * (2 : ℝ) ^ (-(r : ℝ) / 2) := mul_le_mul_of_nonneg_right hle1 (by positivity)
    _ = (2 : ℝ) ^ (-(r : ℝ) / 2) := one_mul _

/-- Expectation of a `{0, 1}`-valued predicate on `Fin m → W.dir` equals the filtered
cardinality divided by `|W.dir| ^ m`. -/
private theorem expect_ite_fin_dir_eq_card_div {m : ℕ} (W : QuadraticVariety n) [Fintype W.dir]
    (P : (Fin m → W.dir) → Prop) [DecidablePred P] :
    (𝔼 x : Fin m → W.dir, if P x then (1 : ℂ) else 0) =
      (((univ.filter P).card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ m) : ℂ) := by
  rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, Fintype.card_fun, Fintype.card_fin, card_submodule_zmod2]
  push_cast
  rfl

/-- **Fact D.3 (`fct:sizeofvariety`) of TR26-360 — Size of a high-rank quadratic variety**:
`|(|W| / |V₀|) - 2 ^ (-d₂)| ≤ 2 ^ (-r / 2)` whenever `W.RankAtLeast r`. -/
theorem card_carrier_sub_le (W : QuadraticVariety n) {r : ℕ} (hr : W.RankAtLeast r) :
    |(W.carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ) -
      (2 : ℝ) ^ (-(W.quadCount : ℝ))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let U := W.translate W.origin
  have hrU : U.RankAtLeast r := (rankAtLeast_translate_iff W W.origin r).mpr hr
  have hcancel : ∀ v : Fin n → ZMod 2, v + W.origin + W.origin = v := fun v => funext fun i => by
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (W.origin i)
  let P : (Fin 1 → Fin U.quadCount → ZMod 2) → (Fin 1 → U.dir) → ZMod 2 := fun c x =>
    ∑ k : Fin U.quadCount, c 0 k * (U.quads k (x 0).val + U.rhs k)
  have hchar : (((W.carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ)) : ℂ) =
      𝔼 c : Fin 1 → Fin U.quadCount → ZMod 2, 𝔼 x : Fin 1 → U.dir, zmod2SignC (P c x) := by
    rw [Finset.expect_comm]
    have hpt : ∀ x : Fin 1 → U.dir,
        (𝔼 c : Fin 1 → Fin U.quadCount → ZMod 2, zmod2SignC (P c x)) =
          if (x 0).val + W.origin ∈ W.carrier then (1 : ℂ) else 0 := fun x => by
      have hP := expect_zmod2SignC_block_system (s := 1) (d := U.quadCount)
        (fun _ k => U.quads k (x 0).val + U.rhs k)
      simp only [Fin.sum_univ_one] at hP
      rw [show (𝔼 c : Fin 1 → Fin U.quadCount → ZMod 2, zmod2SignC (P c x)) =
        𝔼 c : Fin 1 → Fin U.quadCount → ZMod 2,
          zmod2SignC (∑ k, c 0 k * (U.quads k (x 0).val + U.rhs k)) from rfl, hP]
      refine if_congr ?_ rfl rfl
      rw [mem_carrier, hcancel]
      simp only [U, translate, CharTwo.add_eq_zero, Fin.forall_fin_one]
      exact ⟨fun h => ⟨(x 0).property, h⟩, fun h => h.right⟩
    simp_rw [hpt]
    rw [expect_ite_fin_dir_eq_card_div U, pow_one]
    refine congrArg (fun k : ℕ => ((k : ℝ) : ℂ) / _) ?_
    refine Finset.card_bij (fun y hy => fun _ => ⟨y + W.origin, ((mem_carrier W y).mp hy).left⟩)
      (fun y hy => mem_filter.mpr ⟨mem_univ _, (hcancel y).symm ▸ hy⟩)
      (fun y₁ _ y₂ _ h => add_right_cancel (congrArg Subtype.val (congrFun h 0)))
      (fun x hx => ⟨(x 0).val + W.origin, (mem_filter.mp hx).right, funext fun i => by
        rw [Fin.eq_zero i]
        exact Subtype.ext (hcancel (x 0).val)⟩)
  have hsys := norm_expect_block_system_sub_le (s := 1) (m := 1) U hrU P (fun _ => by simp [P])
    (fun c hc => by
      refine ⟨![c 0], fun _ _ => 0, 0, ∑ k, c 0 k * U.rhs k,
        Or.inl ⟨0, fun h0 => hc (funext fun i => by rw [Fin.eq_zero i]; exact h0)⟩, fun x => ?_⟩
      have hlt : (univ.filter fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by decide
      simp only [P, blockQuadPoly, Fin.sum_univ_one, hlt, Finset.sum_empty, add_zero,
        LinearMap.zero_apply, Matrix.cons_val_zero, mul_add, Finset.sum_add_distrib])
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have hcast :
      (((W.carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ) -
        (2 : ℝ) ^ (-(W.quadCount : ℝ)) : ℝ) : ℂ) =
      (𝔼 c : Fin 1 → Fin U.quadCount → ZMod 2, 𝔼 x : Fin 1 → U.dir, zmod2SignC (P c x)) -
        (((2 : ℝ) ^ (-((1 : ℕ) * (U.quadCount : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, hchar]
    simp [U]
  rw [hcast]
  exact hsys

/-- **Fact D.4 (`fct:sizeofbilsets`, part 1) of TR26-360 — Size of the bilinear variety `B(W)`**:
`|(|B(W)| / |V₀|²) - 2 ^ (-d₂)| ≤ 2 ^ (-r / 2)` whenever `W.RankAtLeast r`. -/
theorem card_bilinVariety_sub_le (W : QuadraticVariety n) {r : ℕ} (hr : W.RankAtLeast r) :
    |(W.bilinVariety.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) -
      (2 : ℝ) ^ (-(W.quadCount : ℝ))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let P : (Fin 1 → Fin W.quadCount → ZMod 2) → (Fin 2 → W.dir) → ZMod 2 := fun c x =>
    ∑ k : Fin W.quadCount, c 0 k * quadPolarForm (W.quads k) (x 0).val (x 1).val
  have hchar : (((W.bilinVariety.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2)) : ℂ) =
      𝔼 c : Fin 1 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 2 → W.dir, zmod2SignC (P c x) := by
    rw [Finset.expect_comm]
    have hpt : ∀ x : Fin 2 → W.dir,
        (𝔼 c : Fin 1 → Fin W.quadCount → ZMod 2, zmod2SignC (P c x)) =
          if ((x 0).val, (x 1).val) ∈ W.bilinVariety then (1 : ℂ) else 0 := fun x => by
      have hP := expect_zmod2SignC_block_system (s := 1) (d := W.quadCount)
        (fun _ k => quadPolarForm (W.quads k) (x 0).val (x 1).val)
      simp only [Fin.sum_univ_one] at hP
      rw [show (𝔼 c : Fin 1 → Fin W.quadCount → ZMod 2, zmod2SignC (P c x)) =
        𝔼 c : Fin 1 → Fin W.quadCount → ZMod 2,
          zmod2SignC (∑ k, c 0 k * quadPolarForm (W.quads k) (x 0).val (x 1).val) from rfl, hP]
      refine if_congr ?_ rfl rfl
      rw [mem_bilinVariety]
      simp [(x 0).property, (x 1).property]
    simp_rw [hpt]
    rw [expect_ite_fin_dir_eq_card_div W]
    refine congrArg (fun k : ℕ => ((k : ℝ) : ℂ) / _) ?_
    refine Finset.card_bij
      (fun p hp => ![⟨p.fst, ((mem_bilinVariety W p.fst p.snd).mp hp).left⟩,
                     ⟨p.snd, ((mem_bilinVariety W p.fst p.snd).mp hp).right.left⟩])
      (fun p hp => mem_filter.mpr ⟨mem_univ _, by simpa using hp⟩)
      (fun _ _ _ _ h => Prod.ext
        (congrArg Subtype.val (congrFun h 0)) (congrArg Subtype.val (congrFun h 1)))
      (fun x hx => ⟨((x 0).val, (x 1).val), (mem_filter.mp hx).right,
        funext fun i => by fin_cases i <;> rfl⟩)
  have hsys := norm_expect_block_system_sub_le (s := 1) (m := 2) W hr P (fun _ => by simp [P])
    (fun c hc => by
      let cOff : Fin 2 → Fin 2 → Fin W.quadCount → ZMod 2 :=
        fun i j => if i = 0 ∧ j = 1 then c 0 else 0
      have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun i => by rw [Fin.eq_zero i]; exact h0)
      refine ⟨fun _ => 0, cOff, 0, 0,
        Or.inr ⟨0, 1, by decide, by simpa [cOff] using hc0⟩, fun x => ?_⟩
      have hlt0 : (univ.filter fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
      have hlt1 : (univ.filter fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
      simp [P, blockQuadPoly, cOff, Fin.sum_univ_two, hlt0, hlt1])
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have hcast :
      (((W.bilinVariety.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) -
        (2 : ℝ) ^ (-(W.quadCount : ℝ)) : ℝ) : ℂ) =
      (𝔼 c : Fin 1 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 2 → W.dir, zmod2SignC (P c x)) -
        (((2 : ℝ) ^ (-((1 : ℕ) * (W.quadCount : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, hchar]
    simp
  rw [hcast]
  exact hsys

/-- **Fact D.4 (`fct:sizeofbilsets`, part 2) of TR26-360**: for `0 ∈ W` of rank `≥ r`,
`|(|B(W) ∩ (W × W)| / |V₀|²) - 2 ^ (-3 d₂)| ≤ 2 ^ (-r / 2)`. -/
theorem card_bilinVariety_inter_carrier_sub_le (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {r : ℕ} (hr : W.RankAtLeast r) :
    |((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) /
        ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) -
      (2 : ℝ) ^ (-(3 * W.quadCount : ℝ))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  have horig : W.origin ∈ W.dir := by simpa using ((mem_carrier W 0).mp h0).left
  have hmemW : ∀ x : W.dir, x.val ∈ W.carrier ↔ ∀ k, W.quads k x.val + W.rhs k = 0 := fun x => by
    rw [mem_carrier]
    simp only [W.dir.add_mem x.property horig, true_and, CharTwo.add_eq_zero]
  let v : (Fin 2 → W.dir) → Fin 3 → Fin W.quadCount → ZMod 2 := fun x =>
    ![fun k => W.quads k (x 0).val + W.rhs k,
      fun k => W.quads k (x 1).val + W.rhs k,
      fun k => quadPolarForm (W.quads k) (x 0).val (x 1).val]
  let P : (Fin 3 → Fin W.quadCount → ZMod 2) → (Fin 2 → W.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin 3, ∑ k : Fin W.quadCount, c a k * v x a k
  have hchar :
      (((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) /
          ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) : ℂ) =
      𝔼 c : Fin 3 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 2 → W.dir, zmod2SignC (P c x) := by
    rw [Finset.expect_comm]
    have hpt : ∀ x : Fin 2 → W.dir,
        (𝔼 c : Fin 3 → Fin W.quadCount → ZMod 2, zmod2SignC (P c x)) =
          if ((x 0).val, (x 1).val) ∈ W.bilinVariety ∧ (x 0).val ∈ W.carrier ∧ (x 1).val ∈ W.carrier
            then (1 : ℂ) else 0 := fun x => by
      rw [show (𝔼 c : Fin 3 → Fin W.quadCount → ZMod 2, zmod2SignC (P c x)) = _ from
        expect_zmod2SignC_block_system (v x)]
      refine if_congr ?_ rfl rfl
      rw [mem_bilinVariety, hmemW (x 0), hmemW (x 1)]
      simp only [(x 0).property, (x 1).property, true_and]
      exact ⟨fun h => ⟨h 2, h 0, h 1⟩, fun ⟨hB, h1, h2⟩ a => by fin_cases a <;> assumption⟩
    simp_rw [hpt]
    rw [expect_ite_fin_dir_eq_card_div W]
    refine congrArg (fun k : ℕ => ((k : ℝ) : ℂ) / _) ?_
    refine Finset.card_bij
      (fun p hp =>
        ![⟨p.fst, ((mem_bilinVariety W p.fst p.snd).mp (mem_filter.mp hp).left).left⟩,
          ⟨p.snd, ((mem_bilinVariety W p.fst p.snd).mp (mem_filter.mp hp).left).right.left⟩])
      (fun p hp => by
        rcases mem_filter.mp hp with ⟨hb, hc1, hc2⟩
        exact mem_filter.mpr
          ⟨mem_univ _, by simpa using hb, by simpa using hc1, by simpa using hc2⟩)
      (fun _ _ _ _ h => Prod.ext
        (congrArg Subtype.val (congrFun h 0)) (congrArg Subtype.val (congrFun h 1)))
      (fun x hx => ⟨((x 0).val, (x 1).val), by
        rcases (mem_filter.mp hx).right with ⟨hb, hc1, hc2⟩
        exact mem_filter.mpr ⟨hb, hc1, hc2⟩,
        funext fun i => by fin_cases i <;> rfl⟩)
  have hsys := norm_expect_block_system_sub_le (s := 3) (m := 2) W hr P (fun _ => by simp [P])
    (fun c hc => by
      let cOff : Fin 2 → Fin 2 → Fin W.quadCount → ZMod 2 :=
        fun i j => if i = 0 ∧ j = 1 then c 2 else 0
      refine ⟨![c 0, c 1], cOff, 0,
        (∑ k, c 0 k * W.rhs k) + (∑ k, c 1 k * W.rhs k), ?_, fun x => ?_⟩
      · by_cases h0c : c 0 ≠ 0
        · exact Or.inl ⟨0, h0c⟩
        · by_cases h1c : c 1 ≠ 0
          · exact Or.inl ⟨1, h1c⟩
          · push Not at h0c h1c
            have h2c : c 2 ≠ 0 := fun h2 => hc (funext fun i => by
              fin_cases i
              · exact h0c
              · exact h1c
              · exact h2)
            exact Or.inr ⟨0, 1, by decide, by simpa [cOff] using h2c⟩
      · have hlt0 : (univ.filter fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
        have hlt1 : (univ.filter fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
        have hv0 : v x 0 = fun k => W.quads k (x 0).val + W.rhs k := rfl
        have hv1 : v x 1 = fun k => W.quads k (x 1).val + W.rhs k := rfl
        have hv2 : v x 2 = fun k => quadPolarForm (W.quads k) (x 0).val (x 1).val := rfl
        simp only [P, blockQuadPoly, Fin.sum_univ_three, Fin.sum_univ_two, hv0, hv1, hv2,
          hlt0, hlt1, LinearMap.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Finset.sum_singleton, Finset.sum_empty, cOff, and_self, ite_true, mul_add,
          Finset.sum_add_distrib]
        ring)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have hcast :
      ((((W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card : ℝ) /
          ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) -
        (2 : ℝ) ^ (-(3 * W.quadCount : ℝ)) : ℝ) : ℂ) =
      (𝔼 c : Fin 3 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 2 → W.dir, zmod2SignC (P c x)) -
        (((2 : ℝ) ^ (-((3 : ℕ) * (W.quadCount : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow, hchar]
    simp
  rw [hcast]
  exact hsys

/-- Equivalence characterizing Gowers 3-cubes in `W` (when `0 ∈ W`) by 7 quadratic/bilinear
equations (Eqs. (18)–(20) of TR26-360). -/
theorem mem_cubes_iff_seven_eqs (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (x : Fin 4 → W.dir) :
    (⟨(x 0).val, (x 1).val, (x 2).val, (x 3).val⟩ : GowersCube3 n) ∈ W.cubes ↔
      (∀ k, W.quads k (x 0).val + W.rhs k = 0) ∧
      (∀ k, W.quads k (x 1).val + quadPolarForm (W.quads k) (x 0).val (x 1).val + W.rhs k = 0) ∧
      (∀ k, W.quads k (x 2).val + quadPolarForm (W.quads k) (x 0).val (x 2).val + W.rhs k = 0) ∧
      (∀ k, W.quads k (x 3).val + quadPolarForm (W.quads k) (x 0).val (x 3).val + W.rhs k = 0) ∧
      (∀ k, quadPolarForm (W.quads k) (x 1).val (x 2).val = 0) ∧
      (∀ k, quadPolarForm (W.quads k) (x 1).val (x 3).val = 0) ∧
      (∀ k, quadPolarForm (W.quads k) (x 2).val (x 3).val = 0) := by
  have h2z : (2 : ZMod 2) = 0 := by decide
  have h0' := (mem_carrier W 0).mp h0
  have horig : W.origin ∈ W.dir := by simpa using h0'.left
  have hmemW : ∀ y : Fin n → ZMod 2, y ∈ W.dir →
      (y ∈ W.carrier ↔ ∀ k, W.quads k y + W.rhs k = 0) := fun y hyd => by
    rw [mem_carrier]
    simp only [W.dir.add_mem hyd horig, true_and, CharTwo.add_eq_zero]
  have hadd_q : ∀ (a b : W.dir) (k : Fin W.quadCount),
      W.quads k (a.val + b.val) =
        W.quads k a.val + W.quads k b.val + W.rhs k + quadPolarForm (W.quads k) a.val b.val :=
    fun a b k => by rw [quad_add_eq (W.quads k) a.val b.val, h0'.right k]
  have hadd2 : ∀ (u a b : W.dir) (k : Fin W.quadCount),
      W.quads k (u.val + a.val + b.val) =
        W.quads k (u.val + a.val) + W.quads k (u.val + b.val) + W.quads k u.val +
          quadPolarForm (W.quads k) a.val b.val := fun u a b k => by
    have hp := quad_second_deriv_eq_polar (W.quads_deg k) u.val a.val b.val
    linear_combination hp -
      (W.quads k (u.val + a.val) + W.quads k (u.val + b.val) + W.quads k u.val) * h2z
  have hstep1_fwd : ∀ (a : W.dir),
      (∀ k, W.quads k (x 0).val + W.rhs k = 0) →
      (x 0).val + a.val ∈ W.carrier →
      ∀ k, W.quads k a.val + quadPolarForm (W.quads k) (x 0).val a.val + W.rhs k = 0 := by
    intro a h0k ha k
    have h := (hmemW _ (W.dir.add_mem (x 0).property a.property)).mp ha k
    rw [hadd_q (x 0) a k] at h
    linear_combination h + h0k k - (W.quads k (x 0).val + W.rhs k) * h2z
  have hstep2_fwd : ∀ (a b : W.dir),
      (∀ k, W.quads k (x 0).val + W.rhs k = 0) →
      (x 0).val + a.val ∈ W.carrier → (x 0).val + b.val ∈ W.carrier →
      (x 0).val + a.val + b.val ∈ W.carrier →
      ∀ k, quadPolarForm (W.quads k) a.val b.val = 0 := by
    intro a b h0k ha hb hab k
    have h :=
      (hmemW _ (W.dir.add_mem (W.dir.add_mem (x 0).property a.property) b.property)).mp hab k
    have h1 := (hmemW _ (W.dir.add_mem (x 0).property a.property)).mp ha k
    have h2 := (hmemW _ (W.dir.add_mem (x 0).property b.property)).mp hb k
    rw [hadd2 (x 0) a b k] at h
    linear_combination h + h1 + h2 + h0k k -
      (W.quads k ((x 0).val + a.val) + W.quads k ((x 0).val + b.val) +
        W.quads k (x 0).val + 2 * W.rhs k) * h2z
  have hstep1_bwd : ∀ (a : W.dir),
      (∀ k, W.quads k (x 0).val + W.rhs k = 0) →
      (∀ k, W.quads k a.val + quadPolarForm (W.quads k) (x 0).val a.val + W.rhs k = 0) →
      (x 0).val + a.val ∈ W.carrier := fun a h0k hak =>
    (hmemW _ (W.dir.add_mem (x 0).property a.property)).mpr fun k => by
      rw [hadd_q (x 0) a k]
      linear_combination h0k k + hak k
  have hstep2_bwd : ∀ (a b : W.dir),
      (∀ k, W.quads k (x 0).val + W.rhs k = 0) →
      (x 0).val + a.val ∈ W.carrier → (x 0).val + b.val ∈ W.carrier →
      (∀ k, quadPolarForm (W.quads k) a.val b.val = 0) →
      (x 0).val + a.val + b.val ∈ W.carrier := fun a b h0k ha hb hab =>
    (hmemW _ (W.dir.add_mem (W.dir.add_mem (x 0).property a.property) b.property)).mpr fun k => by
      rw [hadd2 (x 0) a b k]
      linear_combination (hmemW _ (W.dir.add_mem (x 0).property a.property)).mp ha k +
        (hmemW _ (W.dir.add_mem (x 0).property b.property)).mp hb k + h0k k + hab k -
        W.rhs k * h2z
  rw [mem_cubes]
  constructor
  · rintro ⟨hu, hu1, hu2, hu3, hu12, hu13, hu23, _⟩
    have h0k := (hmemW _ (x 0).property).mp hu
    exact ⟨h0k, hstep1_fwd (x 1) h0k hu1, hstep1_fwd (x 2) h0k hu2, hstep1_fwd (x 3) h0k hu3,
      hstep2_fwd (x 1) (x 2) h0k hu1 hu2 hu12, hstep2_fwd (x 1) (x 3) h0k hu1 hu3 hu13,
      hstep2_fwd (x 2) (x 3) h0k hu2 hu3 hu23⟩
  · rintro ⟨h0k, h1k, h2k, h3k, b12, b13, b23⟩
    have hu : (x 0).val ∈ W.carrier := (hmemW _ (x 0).property).mpr h0k
    have hu1 := hstep1_bwd (x 1) h0k h1k
    have hu2 := hstep1_bwd (x 2) h0k h2k
    have hu3 := hstep1_bwd (x 3) h0k h3k
    have hu12 := hstep2_bwd (x 1) (x 2) h0k hu1 hu2 b12
    have hu13 := hstep2_bwd (x 1) (x 3) h0k hu1 hu3 b13
    have hu23 := hstep2_bwd (x 2) (x 3) h0k hu2 hu3 b23
    exact ⟨hu, hu1, hu2, hu3, hu12, hu13, hu23,
      mem_carrier_eighth_corner W hu hu1 hu2 hu3 hu12 hu13 hu23⟩

/-- Character-sum representation of `|Ω(W)| / |V₀|⁴` using the 7-equation system of
`mem_cubes_iff_seven_eqs`. -/
private theorem card_cubes_div_eq_expect_block (W : QuadraticVariety n) [Fintype W.dir]
    (h0 : 0 ∈ W.carrier) :
    (((W.cubes.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4)) : ℂ) =
      𝔼 c : Fin 7 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 4 → W.dir,
        zmod2SignC (∑ a : Fin 7, ∑ k : Fin W.quadCount, c a k *
          (![fun k => W.quads k (x 0).val + W.rhs k,
             fun k => W.quads k (x 1).val + quadPolarForm (W.quads k) (x 0).val (x 1).val + W.rhs k,
             fun k => W.quads k (x 2).val + quadPolarForm (W.quads k) (x 0).val (x 2).val + W.rhs k,
             fun k => W.quads k (x 3).val + quadPolarForm (W.quads k) (x 0).val (x 3).val + W.rhs k,
             fun k => quadPolarForm (W.quads k) (x 1).val (x 2).val,
             fun k => quadPolarForm (W.quads k) (x 1).val (x 3).val,
             fun k => quadPolarForm (W.quads k) (x 2).val (x 3).val] a k)) := by
  classical
  have horig : W.origin ∈ W.dir := by simpa using ((mem_carrier W 0).mp h0).left
  rw [Finset.expect_comm]
  have hpt : ∀ x : Fin 4 → W.dir,
      (𝔼 c : Fin 7 → Fin W.quadCount → ZMod 2,
        zmod2SignC (∑ a : Fin 7, ∑ k : Fin W.quadCount, c a k *
          (![fun k => W.quads k (x 0).val + W.rhs k,
             fun k => W.quads k (x 1).val + quadPolarForm (W.quads k) (x 0).val (x 1).val + W.rhs k,
             fun k => W.quads k (x 2).val + quadPolarForm (W.quads k) (x 0).val (x 2).val + W.rhs k,
             fun k => W.quads k (x 3).val + quadPolarForm (W.quads k) (x 0).val (x 3).val + W.rhs k,
             fun k => quadPolarForm (W.quads k) (x 1).val (x 2).val,
             fun k => quadPolarForm (W.quads k) (x 1).val (x 3).val,
             fun k => quadPolarForm (W.quads k) (x 2).val (x 3).val] a k))) =
      if (⟨(x 0).val, (x 1).val, (x 2).val, (x 3).val⟩ : GowersCube3 n) ∈ W.cubes
        then (1 : ℂ) else 0 := fun x => by
    rw [expect_zmod2SignC_block_system]
    refine if_congr ?_ rfl rfl
    rw [mem_cubes_iff_seven_eqs W h0 x]
    exact ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩,
      fun ⟨h0k, h1k, h2k, h3k, b12, b13, b23⟩ a => by fin_cases a <;> assumption⟩
  simp_rw [hpt]
  rw [expect_ite_fin_dir_eq_card_div W]
  refine congrArg (fun k : ℕ => ((k : ℝ) : ℂ) / _) ?_
  have hmem_dir : ∀ y, y ∈ W.carrier → y ∈ W.dir := fun y hy => by
    have h := W.dir.add_mem ((mem_carrier W y).mp hy).left horig
    have heq : y + W.origin + W.origin = y := funext fun i => by
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (W.origin i)
    rwa [heq] at h
  have hstep_dir : ∀ y s, y ∈ W.carrier → y + s ∈ W.carrier → s ∈ W.dir := fun y s hy hys => by
    have h := W.dir.add_mem (hmem_dir (y + s) hys) (hmem_dir y hy)
    have heq : y + s + y = s := funext fun i => by
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (y i)
    rwa [heq] at h
  refine Finset.card_bij
    (fun g hg => by
      rcases (mem_cubes W g).mp hg with ⟨hu, hu1, hu2, hu3, _⟩
      exact ![⟨g.root, hmem_dir _ hu⟩, ⟨g.step1, hstep_dir _ _ hu hu1⟩,
              ⟨g.step2, hstep_dir _ _ hu hu2⟩, ⟨g.step3, hstep_dir _ _ hu hu3⟩])
    (fun g hg => by
      rcases (mem_cubes W g).mp hg with ⟨hu, hu1, hu2, hu3, _⟩
      exact mem_filter.mpr ⟨mem_univ _, by simpa using hg⟩)
    (fun g₁ _ g₂ _ h => by
      cases g₁
      cases g₂
      congr <;> [exact congrArg Subtype.val (congrFun h 0);
        exact congrArg Subtype.val (congrFun h 1);
        exact congrArg Subtype.val (congrFun h 2);
        exact congrArg Subtype.val (congrFun h 3)])
    (fun x hx => ⟨⟨(x 0).val, (x 1).val, (x 2).val, (x 3).val⟩, (mem_filter.mp hx).right,
      funext fun i => by fin_cases i <;> rfl⟩)

/-- **Lemma D.8 (`lem:omega-size`) of TR26-360 — Number of Gowers 3-cubes in `W`**:
`|(|Ω(W)| / |V₀|⁴) - 2 ^ (-7 d₂)| ≤ 2 ^ (-r / 2)` whenever `0 ∈ W` and `W.RankAtLeast r`. -/
theorem card_cubes_sub_le (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {r : ℕ} (hr : W.RankAtLeast r) :
    |(W.cubes.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) -
      (2 : ℝ) ^ (-(7 * W.quadCount : ℝ))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let v : (Fin 4 → W.dir) → Fin 7 → Fin W.quadCount → ZMod 2 := fun x =>
    ![fun k => W.quads k (x 0).val + W.rhs k,
      fun k => W.quads k (x 1).val + quadPolarForm (W.quads k) (x 0).val (x 1).val + W.rhs k,
      fun k => W.quads k (x 2).val + quadPolarForm (W.quads k) (x 0).val (x 2).val + W.rhs k,
      fun k => W.quads k (x 3).val + quadPolarForm (W.quads k) (x 0).val (x 3).val + W.rhs k,
      fun k => quadPolarForm (W.quads k) (x 1).val (x 2).val,
      fun k => quadPolarForm (W.quads k) (x 1).val (x 3).val,
      fun k => quadPolarForm (W.quads k) (x 2).val (x 3).val]
  let P : (Fin 7 → Fin W.quadCount → ZMod 2) → (Fin 4 → W.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin 7, ∑ k : Fin W.quadCount, c a k * v x a k
  have hsys := norm_expect_block_system_sub_le (s := 7) (m := 4) W hr P (fun _ => by simp [P])
    (fun c hc => by
      let cOff : Fin 4 → Fin 4 → Fin W.quadCount → ZMod 2 := fun i j =>
        if i = 0 ∧ j = 1 then c 1 else if i = 0 ∧ j = 2 then c 2 else if i = 0 ∧ j = 3 then c 3
        else if i = 1 ∧ j = 2 then c 4 else if i = 1 ∧ j = 3 then c 5
        else if i = 2 ∧ j = 3 then c 6 else 0
      refine ⟨![c 0, c 1, c 2, c 3], cOff, 0,
        (∑ k, c 0 k * W.rhs k) + (∑ k, c 1 k * W.rhs k) +
        (∑ k, c 2 k * W.rhs k) + (∑ k, c 3 k * W.rhs k), ?_, fun x => ?_⟩
      · by_cases h0c : c 0 ≠ 0
        · exact Or.inl ⟨0, h0c⟩
        · by_cases h1c : c 1 ≠ 0
          · exact Or.inl ⟨1, h1c⟩
          · by_cases h2c : c 2 ≠ 0
            · exact Or.inl ⟨2, h2c⟩
            · by_cases h3c : c 3 ≠ 0
              · exact Or.inl ⟨3, h3c⟩
              · by_cases h4c : c 4 ≠ 0
                · exact Or.inr ⟨1, 2, by decide, by simp [cOff, h4c]⟩
                · by_cases h5c : c 5 ≠ 0
                  · exact Or.inr ⟨1, 3, by decide, by simp [cOff, h5c]⟩
                  · push Not at h0c h1c h2c h3c h4c h5c
                    have h6c : c 6 ≠ 0 := fun h6 => hc (funext fun i => by
                      fin_cases i
                      · exact h0c
                      · exact h1c
                      · exact h2c
                      · exact h3c
                      · exact h4c
                      · exact h5c
                      · exact h6)
                    exact Or.inr ⟨2, 3, by decide, by simpa [cOff] using h6c⟩
      · have hf0 : (univ.filter fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
        have hf1 : (univ.filter fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
        have hf2 : (univ.filter fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
        have hf3 : (univ.filter fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
        have hsum7 : ∀ f : Fin 7 → ZMod 2, (∑ a : Fin 7, f a) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := fun f => by
          rw [Fin.sum_univ_seven]
        have hv0 : v x 0 = fun k => W.quads k (x 0).val + W.rhs k := rfl
        have hv1 : v x 1 = fun k =>
            W.quads k (x 1).val + quadPolarForm (W.quads k) (x 0).val (x 1).val + W.rhs k := rfl
        have hv2 : v x 2 = fun k =>
            W.quads k (x 2).val + quadPolarForm (W.quads k) (x 0).val (x 2).val + W.rhs k := rfl
        have hv3 : v x 3 = fun k =>
            W.quads k (x 3).val + quadPolarForm (W.quads k) (x 0).val (x 3).val + W.rhs k := rfl
        have hv4 : v x 4 = fun k => quadPolarForm (W.quads k) (x 1).val (x 2).val := rfl
        have hv5 : v x 5 = fun k => quadPolarForm (W.quads k) (x 1).val (x 3).val := rfl
        have hv6 : v x 6 = fun k => quadPolarForm (W.quads k) (x 2).val (x 3).val := rfl
        have hc0 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 0 = c 0 := rfl
        have hc1 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 1 = c 1 := rfl
        have hc2 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 2 = c 2 := rfl
        have hc3 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 3 = c 3 := rfl
        simp only [P, hsum7, blockQuadPoly, Fin.sum_univ_four, hv0, hv1, hv2, hv3, hv4, hv5, hv6,
          hc0, hc1, hc2, hc3, hf0, hf1, hf2, hf3, LinearMap.zero_apply, add_zero,
          Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.sum_singleton, Finset.sum_empty, cOff,
          true_and, false_and, ite_true, ite_false, mul_add, Finset.sum_add_distrib]
        ring)
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  have hcast :
      (((W.cubes.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) -
        (2 : ℝ) ^ (-(7 * W.quadCount : ℝ)) : ℝ) : ℂ) =
      (𝔼 c : Fin 7 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 4 → W.dir, zmod2SignC (P c x)) -
        (((2 : ℝ) ^ (-((7 : ℕ) * (W.quadCount : ℝ))) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_pow,
      card_cubes_div_eq_expect_block W h0]
    refine congrArg₂ (· - ·) rfl (by simp)
  rw [hcast]; exact hsys

end QuadraticVariety

/-- Exact cube-counting formula for `‖1_W‖_{U³} ^ 8`: it equals `|Ω(W)| / 2 ^ (4 n)`. -/
theorem gowersNorm_three_indicator_pow_eight {n : ℕ} (W : QuadraticVariety n) :
    gowersNorm 3 (indicatorC W.carrier) ^ 8 =
      (W.cubes.card : ℝ) / ((2 : ℝ) ^ (4 * n)) := by
  classical
  have hpow := gowersNorm_pow_two_pow 3 (indicatorC W.carrier)
  rw [show (2 : ℕ) ^ 3 = 8 by decide] at hpow
  rw [hpow, ← gowersInner_const 3 (indicatorC W.carrier)]
  have hinner_eq :
      gowersInner 3 (fun _ => indicatorC W.carrier) =
        (((W.cubes.card : ℝ) / ((2 : ℝ) ^ (4 * n)) : ℝ) : ℂ) := by
    rw [gowersInner_eq]
    have hprod_eq : ∀ (h : Fin 3 → (Fin n → ZMod 2)) (u : Fin n → ZMod 2),
        (∏ ω : Fin 3 → Bool,
          if Odd (univ.filter fun i : Fin 3 => ω i = true).card then
            conj (indicatorC W.carrier (u + ∑ i : Fin 3, if ω i then h i else 0))
          else
            indicatorC W.carrier (u + ∑ i : Fin 3, if ω i then h i else 0)) =
        if (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes
          then (1 : ℂ) else 0 := by
      intro h u
      have hconj_ind : ∀ z : Fin n → ZMod 2, conj (indicatorC W.carrier z) =
          indicatorC W.carrier z := fun z => by unfold indicatorC; split_ifs <;> simp
      simp_rw [hconj_ind, ite_self]
      by_cases hc : (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes
      · rw [ite_eq_left hc]
        rcases (QuadraticVariety.mem_cubes W _).mp hc with
          ⟨h000, h100, h010, h001, h110, h101, h011, h111⟩
        refine Finset.prod_eq_one fun ω _ => ?_
        have hmem : u + (∑ i : Fin 3, if ω i then h i else 0) ∈ W.carrier := by
          rw [Fin.sum_univ_three]
          cases ω 0 <;> cases ω 1 <;> cases ω 2 <;>
            simp [← add_assoc, h000, h100, h010, h001, h110, h101, h011, h111]
        simp [indicatorC, hmem]
      · rw [ite_eq_right hc]
        rw [QuadraticVariety.mem_cubes] at hc
        have hex : ∃ ω : Fin 3 → Bool,
            u + (∑ i : Fin 3, if ω i then h i else 0) ∉ W.carrier := by
          by_contra hall
          push Not at hall
          apply hc
          have h000 := hall ![false, false, false]
          have h100 := hall ![true, false, false]
          have h010 := hall ![false, true, false]
          have h001 := hall ![false, false, true]
          have h110 := hall ![true, true, false]
          have h101 := hall ![true, false, true]
          have h011 := hall ![false, true, true]
          have h111 := hall ![true, true, true]
          simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Bool.false_eq_true,
            ite_false, ite_true, add_zero, zero_add, ← add_assoc]
            at h000 h100 h010 h001 h110 h101 h011 h111
          exact ⟨h000, h100, h010, h001, h110, h101, h011, h111⟩
        obtain ⟨ω₀, hω₀⟩ := hex
        exact Finset.prod_eq_zero (mem_univ ω₀) (by simp [indicatorC, hω₀])
    simp_rw [hprod_eq, Fintype.expect_eq_sum_div_card]
    rw [← Finset.sum_div, div_div]
    have hdenom :
        (Fintype.card (Fin n → ZMod 2) : ℂ) * (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℂ) =
          (((2 : ℝ) ^ (4 * n) : ℝ) : ℂ) := by
      simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul, ← pow_add, show n + n * 3 = 4 * n by omega]
      norm_cast
    rw [hdenom]
    push_cast
    refine congrArg (· / _) ?_
    have hsum :
        (∑ h : Fin 3 → (Fin n → ZMod 2), ∑ u : Fin n → ZMod 2,
          if (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes
            then (1 : ℂ) else 0) =
        ((univ.filter fun p : (Fin 3 → (Fin n → ZMod 2)) × (Fin n → ZMod 2) =>
          (⟨p.snd, p.fst 0, p.fst 1, p.fst 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes).card :
          ℂ) := by
      rw [← Fintype.sum_prod_type', Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
    rw [hsum]
    refine congrArg (Nat.cast (R := ℂ)) ?_
    refine Finset.card_bij
      (fun p _ => ⟨p.snd, p.fst 0, p.fst 1, p.fst 2⟩)
      (fun p hp => (mem_filter.mp hp).right)
      (fun p₁ _ p₂ _ h => by
        cases p₁
        cases p₂
        have hr := congrArg QuadraticVariety.GowersCube3.root h
        have hs1 := congrArg QuadraticVariety.GowersCube3.step1 h
        have hs2 := congrArg QuadraticVariety.GowersCube3.step2 h
        have hs3 := congrArg QuadraticVariety.GowersCube3.step3 h
        refine Prod.ext (funext fun i => by fin_cases i <;> assumption) hr)
      (fun c hc => ⟨(![c.step1, c.step2, c.step3], c.root),
        mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, rfl⟩)
  rw [hinner_eq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

/-- Translation invariance of `localGowersU3`: translating both the variety and the function by
`x₀` preserves the relative `U³` norm. -/
theorem localGowersU3_translate {n : ℕ} (W : QuadraticVariety n) (x₀ : Fin n → ZMod 2)
    (f : (Fin n → ZMod 2) → ℂ) :
    localGowersU3 (W.translate x₀) (fun x => f (x + x₀)) = localGowersU3 W f := by
  unfold localGowersU3
  have hf : (fun x => f (x + x₀) * indicatorC (W.translate x₀).carrier x) =
      fun x => (fun z => f z * indicatorC W.carrier z) (x + x₀) := funext fun x => by
    simp only [indicatorC, QuadraticVariety.mem_carrier_translate]
  have hind : indicatorC (W.translate x₀).carrier = fun x => indicatorC W.carrier (x + x₀) :=
    funext fun x => by simp only [indicatorC, QuadraticVariety.mem_carrier_translate]
  rw [hf, hind, gowersNorm_translate 3 (fun z => f z * indicatorC W.carrier z) x₀,
    gowersNorm_translate 3 (indicatorC W.carrier) x₀]

/-- **Lemma 4.4 (`lem:counting_bound`) of TR26-360 (case `x₀ ∉ W`)**:
if `x₀ ∉ W`, then `Λ(1_{x₀ + W}) = 0`. -/
theorem puncturedCubeExpect_indicator_eq_zero_of_not_mem {n : ℕ} (W : QuadraticVariety n)
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∉ W.carrier) :
    puncturedCubeExpectDiag (indicatorC (W.translate x₀).carrier) = 0 := by
  unfold puncturedCubeExpectDiag puncturedCubeExpect
  refine Finset.expect_eq_zero fun x _ => ?_
  by_contra hne
  have hmem : ∀ y, indicatorC (W.translate x₀).carrier y ≠ 0 → y ∈ (W.translate x₀).carrier :=
    fun y hy => by
      unfold indicatorC at hy
      split_ifs at hy with h <;> simp_all
  have h1 := hmem _ (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))))))
  have h2 := hmem _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne))))))
  have h3 := hmem _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul (left_ne_zero_of_mul hne)))))
  have h4 := hmem _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul
    (left_ne_zero_of_mul hne))))
  have h5 := hmem _ (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hne)))
  have h6 := hmem _ (right_ne_zero_of_mul (left_ne_zero_of_mul hne))
  have h7 := hmem _ (right_ne_zero_of_mul hne)
  rw [QuadraticVariety.mem_carrier_translate] at h1 h2 h3 h4 h5 h6 h7
  have hself : ∀ v : Fin n → ZMod 2, v + v = 0 := fun v =>
    funext fun i => CharTwo.add_self_eq_zero (v i)
  have hcancel : ∀ a b : Fin n → ZMod 2, a + b + b = a := fun a b => by
    rw [add_assoc, hself, add_zero]
  have e6 : x 0 + x 1 + x 2 + x₀ + x 0 = x 1 + x 2 + x₀ := by
    rw [show x 0 + x 1 + x 2 + x₀ + x 0 = x 1 + x 2 + x₀ + x 0 + x 0 by abel, hcancel]
  have e5 : x 0 + x 1 + x 2 + x₀ + x 1 = x 0 + x 2 + x₀ := by
    rw [show x 0 + x 1 + x 2 + x₀ + x 1 = x 0 + x 2 + x₀ + x 1 + x 1 by abel, hcancel]
  have e4 : x 0 + x 1 + x 2 + x₀ + x 2 = x 0 + x 1 + x₀ := by
    rw [show x 0 + x 1 + x 2 + x₀ + x 2 = x 0 + x 1 + x₀ + x 2 + x 2 by abel, hcancel]
  have e3 : x 0 + x 1 + x 2 + x₀ + x 0 + x 1 = x 2 + x₀ := by
    rw [e6, show x 1 + x 2 + x₀ + x 1 = x 2 + x₀ + x 1 + x 1 by abel, hcancel]
  have e2 : x 0 + x 1 + x 2 + x₀ + x 0 + x 2 = x 1 + x₀ := by
    rw [e6, show x 1 + x 2 + x₀ + x 2 = x 1 + x₀ + x 2 + x 2 by abel, hcancel]
  have e1 : x 0 + x 1 + x 2 + x₀ + x 1 + x 2 = x 0 + x₀ := by
    rw [e5, show x 0 + x 2 + x₀ + x 2 = x 0 + x₀ + x 2 + x 2 by abel, hcancel]
  have hx0_eq : x 0 + x 1 + x 2 + x₀ + x 0 + x 1 + x 2 = x₀ := by
    rw [e3, show x 2 + x₀ + x 2 = x₀ + x 2 + x 2 by abel, hcancel]
  have h8 := QuadraticVariety.mem_carrier_eighth_corner W
    (u := x 0 + x 1 + x 2 + x₀) (x₁ := x 0) (x₂ := x 1) (x₃ := x 2)
    h7 (e6 ▸ h6) (e5 ▸ h5) (e4 ▸ h4) (e3 ▸ h3) (e2 ▸ h2) (e1 ▸ h1)
  exact hx₀ (hx0_eq ▸ h8)

/-- Restricting `Λ(1_U)` (when `0 ∈ U`) from `(𝔽₂ⁿ)³` to `(U.dir)³` pulls out `2 ^ (-3 d₁)`. -/
private theorem puncturedCubeExpect_indicator_restrict {n : ℕ} (U : QuadraticVariety n)
    [Fintype U.dir] (h0U : 0 ∈ U.carrier) :
    puncturedCubeExpectDiag (indicatorC U.carrier) =
      (((2 : ℝ) ^ (-(3 * (U.linCodim : ℝ))) : ℝ) : ℂ) *
        𝔼 x : Fin 3 → U.dir,
          if (x 0).val ∈ U.carrier ∧ (x 1).val ∈ U.carrier ∧ (x 2).val ∈ U.carrier ∧
            ((x 0).val, (x 1).val) ∈ U.bilinVariety ∧ ((x 0).val, (x 2).val) ∈ U.bilinVariety ∧
            ((x 1).val, (x 2).val) ∈ U.bilinVariety then (1 : ℂ) else 0 := by
  classical
  unfold puncturedCubeExpectDiag puncturedCubeExpect
  have hpt : ∀ x : Fin 3 → (Fin n → ZMod 2),
      indicatorC U.carrier (x 0) * indicatorC U.carrier (x 1) * indicatorC U.carrier (x 2) *
        indicatorC U.carrier (x 0 + x 1) * indicatorC U.carrier (x 0 + x 2) *
        indicatorC U.carrier (x 1 + x 2) * indicatorC U.carrier (x 0 + x 1 + x 2) =
      if x 0 ∈ U.carrier ∧ x 1 ∈ U.carrier ∧ x 2 ∈ U.carrier ∧
        (x 0, x 1) ∈ U.bilinVariety ∧ (x 0, x 2) ∈ U.bilinVariety ∧
        (x 1, x 2) ∈ U.bilinVariety then (1 : ℂ) else 0 := fun x => by
    by_cases h : x 0 ∈ U.carrier ∧ x 1 ∈ U.carrier ∧ x 2 ∈ U.carrier ∧
        (x 0, x 1) ∈ U.bilinVariety ∧ (x 0, x 2) ∈ U.bilinVariety ∧
        (x 1, x 2) ∈ U.bilinVariety
    · rw [ite_eq_left h]
      rcases h with ⟨h1, h2, h3, b12, b13, b23⟩
      rcases (QuadraticVariety.mem_carrier_cube_iff_bilin U h0U (x 0) (x 1) (x 2)).mpr
        ⟨h1, h2, h3, b12, b13, b23⟩ with ⟨_, _, _, h12, h13, h23⟩
      have h123 := QuadraticVariety.mem_carrier_sum_three_of_bilin U h0U h1 h2 h3 b12 b13 b23
      simp [indicatorC, h1, h2, h3, h12, h13, h23, h123]
    · rw [ite_eq_right h]
      have hnot : ¬ (x 0 ∈ U.carrier ∧ x 1 ∈ U.carrier ∧ x 2 ∈ U.carrier ∧
          x 0 + x 1 ∈ U.carrier ∧ x 0 + x 2 ∈ U.carrier ∧ x 1 + x 2 ∈ U.carrier) := fun hc =>
        h ((QuadraticVariety.mem_carrier_cube_iff_bilin U h0U (x 0) (x 1) (x 2)).mp hc)
      simp only [indicatorC]
      split_ifs with h1 h2 h3 h12 h13 h23
      · exfalso
        exact hnot ⟨h1, h2, h3, h12, h13, h23⟩
      all_goals ring
  simp_rw [hpt, Fintype.expect_eq_sum_div_card]
  have hsum_eq :
      (∑ x : Fin 3 → (Fin n → ZMod 2),
        if x 0 ∈ U.carrier ∧ x 1 ∈ U.carrier ∧ x 2 ∈ U.carrier ∧
          (x 0, x 1) ∈ U.bilinVariety ∧ (x 0, x 2) ∈ U.bilinVariety ∧
          (x 1, x 2) ∈ U.bilinVariety then (1 : ℂ) else 0) =
      ∑ x : Fin 3 → U.dir,
        if (x 0).val ∈ U.carrier ∧ (x 1).val ∈ U.carrier ∧ (x 2).val ∈ U.carrier ∧
          ((x 0).val, (x 1).val) ∈ U.bilinVariety ∧ ((x 0).val, (x 2).val) ∈ U.bilinVariety ∧
          ((x 1).val, (x 2).val) ∈ U.bilinVariety then (1 : ℂ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
      nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one]
    refine congrArg (Nat.cast (R := ℂ)) ?_
    refine Finset.card_bij
      (fun x hx => fun i => ⟨x i, by
        rcases (mem_filter.mp hx).right with ⟨_, _, _, b12, b13, _⟩
        have hb1 := (QuadraticVariety.mem_bilinVariety U _ _).mp b12
        have hb2 := (QuadraticVariety.mem_bilinVariety U _ _).mp b13
        fin_cases i
        · exact hb1.left
        · exact hb1.right.left
        · exact hb2.right.left⟩)
      (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).right⟩)
      (fun _ _ _ _ h => funext fun i => congrArg Subtype.val (congrFun h i))
      (fun x hx => ⟨fun i => (x i).val, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).right⟩, rfl⟩)
  rw [hsum_eq, div_eq_mul_inv, ← mul_div_assoc, mul_comm _ (∑ _ : Fin 3 → U.dir, _), mul_div_assoc]
  refine congrArg (_ * ·) ?_
  have hcod := U.linCodim_add_finrank
  have hcard_full : (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ) = (2 : ℝ) ^ (3 * n) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    rw [← pow_mul, mul_comm n 3]
  have hcard_dir : (Fintype.card (Fin 3 → U.dir) : ℝ) =
      (2 : ℝ) ^ (3 * Module.finrank (ZMod 2) U.dir) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_submodule_zmod2, Nat.cast_pow, Nat.cast_pow,
      Nat.cast_ofNat, ← pow_mul, mul_comm _ 3]
  have hratio : ((2 : ℝ) ^ (-(3 * (U.linCodim : ℝ)))) / (Fintype.card (Fin 3 → U.dir) : ℝ) =
      (1 : ℝ) / (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ) := by
    rw [hcard_dir, hcard_full, Real.rpow_neg (by positivity),
      show (3 * (U.linCodim : ℝ)) = ((3 * U.linCodim : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast, div_eq_mul_inv, ← mul_inv, ← pow_add, one_div,
      show 3 * U.linCodim + 3 * Module.finrank (ZMod 2) U.dir = 3 * n by omega]
  have hratioC := congrArg (fun t : ℝ => (t : ℂ)) hratio
  push_cast at hratioC
  rw [one_div] at hratioC
  exact hratioC.symm

/-- **Lemma 4.4 (`lem:counting_bound`) of TR26-360 (case `x₀ ∈ W`)**:
if `x₀ ∈ W` and `W.RankAtLeast r`, then
`‖Λ(1_{x₀ + W}) - 2 ^ (-3 d₁ - 6 d₂)‖ ≤ 2 ^ (-3 d₁ - r / 2)`. -/
theorem puncturedCubeExpect_indicator_sub_le {n r : ℕ} (W : QuadraticVariety n)
    {x₀ : Fin n → ZMod 2} (hx₀ : x₀ ∈ W.carrier) (hr : W.RankAtLeast r) :
    ‖puncturedCubeExpectDiag (indicatorC (W.translate x₀).carrier) -
      (((2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) : ℝ) : ℂ)‖ ≤
      (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - (r : ℝ) / 2) := by
  classical
  let U := W.translate x₀
  have h0U : 0 ∈ U.carrier := by rw [QuadraticVariety.mem_carrier_translate, zero_add]; exact hx₀
  have horigU : U.origin ∈ U.dir := by simpa using ((QuadraticVariety.mem_carrier U 0).mp h0U).left
  have hrU : U.RankAtLeast r := (QuadraticVariety.rankAtLeast_translate_iff W x₀ r).mpr hr
  have hmemU : ∀ y : U.dir, y.val ∈ U.carrier ↔ ∀ k, U.quads k y.val + U.rhs k = 0 := fun y => by
    rw [QuadraticVariety.mem_carrier]
    simp only [U.dir.add_mem y.property horigU, true_and, CharTwo.add_eq_zero]
  let v : (Fin 3 → U.dir) → Fin 6 → Fin U.quadCount → ZMod 2 := fun x =>
    ![fun k => U.quads k (x 0).val + U.rhs k,
      fun k => U.quads k (x 1).val + U.rhs k,
      fun k => U.quads k (x 2).val + U.rhs k,
      fun k => quadPolarForm (U.quads k) (x 0).val (x 1).val,
      fun k => quadPolarForm (U.quads k) (x 0).val (x 2).val,
      fun k => quadPolarForm (U.quads k) (x 1).val (x 2).val]
  let P : (Fin 6 → Fin U.quadCount → ZMod 2) → (Fin 3 → U.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin 6, ∑ k : Fin U.quadCount, c a k * v x a k
  have hinner :
      (𝔼 x : Fin 3 → U.dir,
        if (x 0).val ∈ U.carrier ∧ (x 1).val ∈ U.carrier ∧ (x 2).val ∈ U.carrier ∧
          ((x 0).val, (x 1).val) ∈ U.bilinVariety ∧ ((x 0).val, (x 2).val) ∈ U.bilinVariety ∧
          ((x 1).val, (x 2).val) ∈ U.bilinVariety then (1 : ℂ) else 0) =
      𝔼 c : Fin 6 → Fin U.quadCount → ZMod 2, 𝔼 x : Fin 3 → U.dir, zmod2SignC (P c x) := by
    rw [Finset.expect_comm]
    refine Finset.expect_congr rfl fun x _ => ?_
    rw [show (𝔼 c : Fin 6 → Fin U.quadCount → ZMod 2, zmod2SignC (P c x)) = _ from
      QuadraticVariety.expect_zmod2SignC_block_system (v x)]
    congr 1
    rw [propext_iff, hmemU (x 0), hmemU (x 1), hmemU (x 2),
      QuadraticVariety.mem_bilinVariety, QuadraticVariety.mem_bilinVariety,
      QuadraticVariety.mem_bilinVariety]
    simp only [(x 0).property, (x 1).property, (x 2).property, true_and]
    exact ⟨fun ⟨h1, h2, h3, b12, b13, b23⟩ a => by fin_cases a <;> assumption,
      fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩⟩
  have hsys := QuadraticVariety.norm_expect_block_system_sub_le (s := 6) (m := 3) U hrU P
    (fun _ => by simp [P]) (fun c hc => by
      let cOff : Fin 3 → Fin 3 → Fin U.quadCount → ZMod 2 := fun i j =>
        if i = 0 ∧ j = 1 then c 3 else if i = 0 ∧ j = 2 then c 4
        else if i = 1 ∧ j = 2 then c 5 else 0
      refine ⟨![c 0, c 1, c 2], cOff, 0,
        (∑ k, c 0 k * U.rhs k) + (∑ k, c 1 k * U.rhs k) + (∑ k, c 2 k * U.rhs k), ?_, fun x => ?_⟩
      · by_cases h0c : c 0 ≠ 0
        · exact Or.inl ⟨0, h0c⟩
        · by_cases h1c : c 1 ≠ 0
          · exact Or.inl ⟨1, h1c⟩
          · by_cases h2c : c 2 ≠ 0
            · exact Or.inl ⟨2, h2c⟩
            · by_cases h3c : c 3 ≠ 0
              · exact Or.inr ⟨0, 1, by decide, by simp [cOff, h3c]⟩
              · by_cases h4c : c 4 ≠ 0
                · exact Or.inr ⟨0, 2, by decide, by simp [cOff, h4c]⟩
                · push Not at h0c h1c h2c h3c h4c
                  have h5c : c 5 ≠ 0 := fun h5 => hc (funext fun i => by
                    fin_cases i
                    · exact h0c
                    · exact h1c
                    · exact h2c
                    · exact h3c
                    · exact h4c
                    · exact h5)
                  exact Or.inr ⟨1, 2, by decide, by simpa [cOff] using h5c⟩
      · have hf0 : (univ.filter fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
        have hf1 : (univ.filter fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
        have hf2 : (univ.filter fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
        have hsum6 : ∀ f : Fin 6 → ZMod 2, (∑ a : Fin 6, f a) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := fun f => by rw [Fin.sum_univ_six]
        have hv0 : v x 0 = fun k => U.quads k (x 0).val + U.rhs k := rfl
        have hv1 : v x 1 = fun k => U.quads k (x 1).val + U.rhs k := rfl
        have hv2 : v x 2 = fun k => U.quads k (x 2).val + U.rhs k := rfl
        have hv3 : v x 3 = fun k => quadPolarForm (U.quads k) (x 0).val (x 1).val := rfl
        have hv4 : v x 4 = fun k => quadPolarForm (U.quads k) (x 0).val (x 2).val := rfl
        have hv5 : v x 5 = fun k => quadPolarForm (U.quads k) (x 1).val (x 2).val := rfl
        have hc0 : (![c 0, c 1, c 2] : Fin 3 → Fin U.quadCount → ZMod 2) 0 = c 0 := rfl
        have hc1 : (![c 0, c 1, c 2] : Fin 3 → Fin U.quadCount → ZMod 2) 1 = c 1 := rfl
        have hc2 : (![c 0, c 1, c 2] : Fin 3 → Fin U.quadCount → ZMod 2) 2 = c 2 := rfl
        simp only [P, hsum6, blockQuadPoly, Fin.sum_univ_three, hv0, hv1, hv2, hv3, hv4, hv5,
          hc0, hc1, hc2, hf0, hf1, hf2, LinearMap.zero_apply, add_zero, Finset.sum_insert,
          Finset.mem_singleton, Fin.reduceEq, not_false_eq_true, Finset.sum_singleton,
          Finset.sum_empty, cOff, true_and, false_and, ite_true, ite_false,
          mul_add, Finset.sum_add_distrib]
        ring)
  rw [puncturedCubeExpect_indicator_restrict U h0U, hinner]
  have hfactor :
      (((2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) : ℝ) : ℂ) =
        (((2 : ℝ) ^ (-(3 * (W.linCodim : ℝ))) : ℝ) : ℂ) *
          (((2 : ℝ) ^ (-(6 * (W.quadCount : ℝ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (by positivity), sub_eq_add_neg]
  have hfactor_r :
      (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - (r : ℝ) / 2) =
        (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ))) * (2 : ℝ) ^ (-(r : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity)]
    congr 1
    ring
  rw [hfactor, show U.linCodim = W.linCodim by simp [U, QuadraticVariety.translate],
    ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hfactor_r]
  exact mul_le_mul_of_nonneg_left (by simpa [U] using hsys) (by positivity)

end Cslib.BooleanAnalysis.QuadraticBogolyubov
