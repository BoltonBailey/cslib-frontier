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
  let e : (Fin s → Fin d → ZMod 2) ≃ (Fin (s * d) → ZMod 2) :=
    (Equiv.curry (Fin s) (Fin d) (ZMod 2)).symm.trans
      (Equiv.arrowCongr finProdFinEquiv (Equiv.refl (ZMod 2)))
  have heq :
      (𝔼 c : Fin s → Fin d → ZMod 2, zmod2SignC (∑ a : Fin s, ∑ k : Fin d, c a k * v a k)) =
      𝔼 c : Fin (s * d) → ZMod 2,
        zmod2SignC (∑ i : Fin (s * d),
          c i * v (finProdFinEquiv.symm i).fst (finProdFinEquiv.symm i).snd) := by
    refine Fintype.expect_equiv e _ _ fun c => congrArg zmod2SignC ?_
    rw [← Fintype.sum_prod_type (f := fun p : Fin s × Fin d => c p.fst p.snd * v p.fst p.snd)]
    exact Fintype.sum_equiv finProdFinEquiv _ _ fun p => by simp [e, Function.uncurry]
  rw [heq, expect_zmod2SignC_linComb]
  refine if_congr ⟨fun hall a k => by simpa using hall (finProdFinEquiv (a, k)),
    fun hall i => hall _ _⟩ rfl rfl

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
  have hcard : ((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℂ))⁻¹ =
      (((2 : ℝ) ^ (-(s * W.quadCount : ℝ)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, mul_comm W.quadCount s, Real.rpow_neg (by positivity), ← Nat.cast_mul,
      Real.rpow_natCast]
    push_cast
    rfl
  have hdiff :
      (𝔼 c : Fin s → Fin W.quadCount → ZMod 2, 𝔼 x : Fin m → W.dir, zmod2SignC (P c x)) -
        (((2 : ℝ) ^ (-(s * W.quadCount : ℝ)) : ℝ) : ℂ) =
      (Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℂ)⁻¹ *
        ∑ c ∈ univ.erase 0, 𝔼 x : Fin m → W.dir, zmod2SignC (P c x) := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      ← Finset.add_sum_erase _ _ (mem_univ 0), show (𝔼 x, zmod2SignC (P 0 x)) = 1 by simp [hP0],
      mul_add, mul_one, ← hcard]
    ring
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  have hterm : ∀ c ∈ univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2),
      ‖𝔼 x : Fin m → W.dir, zmod2SignC (P c x)‖ ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := fun c hc => by
    obtain ⟨cDiag, cOff, L, c0, hnz, hPeq⟩ := hP_block c (mem_erase.mp hc).left
    simpa only [hPeq] using norm_expect_block_quad_phase_le W.dir W.quads W.quads_deg hr
      cDiag cOff hnz L c0
  have hsum_le : ‖∑ c ∈ univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2),
      𝔼 x : Fin m → W.dir, zmod2SignC (P c x)‖ ≤
      ((univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2)).card : ℝ) * (2 : ℝ) ^ (-(r : ℝ) / 2) :=
    (norm_sum_le _ _).trans <|
      (Finset.sum_le_sum hterm).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
  have hle1 : ((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
      ((univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2)).card : ℝ) ≤ 1 := by
    rw [inv_mul_le_one₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast (Finset.card_erase_le (s := (univ : Finset (Fin s → Fin W.quadCount → ZMod 2))))
  calc ((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
        ‖∑ c ∈ univ.erase 0, 𝔼 x : Fin m → W.dir, zmod2SignC (P c x)‖
      ≤ ((Fintype.card (Fin s → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
          (((univ.erase (0 : Fin s → Fin W.quadCount → ZMod 2)).card : ℝ) *
            (2 : ℝ) ^ (-(r : ℝ) / 2)) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ ≤ 1 * (2 : ℝ) ^ (-(r : ℝ) / 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hle1 (by positivity)
    _ = (2 : ℝ) ^ (-(r : ℝ) / 2) := one_mul _

/-- Shared block-system counting bound on `Fin m → W.dir` via character orthogonality. -/
private theorem card_filter_dir_div_sub_le {s m r : ℕ} (W : QuadraticVariety n) [Fintype W.dir]
    (hr : W.RankAtLeast r)
    (v : (Fin m → W.dir) → Fin s → Fin W.quadCount → ZMod 2)
    (hblock : ∀ c : Fin s → Fin W.quadCount → ZMod 2, c ≠ 0 →
      ∃ (cDiag : Fin m → Fin W.quadCount → ZMod 2)
        (cOff : Fin m → Fin m → Fin W.quadCount → ZMod 2)
        (L : (Fin m → W.dir) →ₗ[ZMod 2] ZMod 2) (c0 : ZMod 2),
        ((∃ i, cDiag i ≠ 0) ∨ (∃ i j, i < j ∧ cOff i j ≠ 0)) ∧
        ∀ x : Fin m → W.dir,
          (∑ a : Fin s, ∑ k : Fin W.quadCount, c a k * v x a k) =
            blockQuadPoly W.dir W.quads cDiag cOff x + L x + c0)
    (K : ℕ) (hK : K = (univ.filter fun x : Fin m → W.dir => ∀ a k, v x a k = 0).card) :
    |(K : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ m) -
      (2 : ℝ) ^ (-((s : ℝ) * (W.quadCount : ℝ)))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let P : (Fin s → Fin W.quadCount → ZMod 2) → (Fin m → W.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin s, ∑ k : Fin W.quadCount, c a k * v x a k
  have hchar : (((K : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ m)) : ℂ) =
      𝔼 c : Fin s → Fin W.quadCount → ZMod 2, 𝔼 x : Fin m → W.dir, zmod2SignC (P c x) := by
    rw [Finset.expect_comm]
    simp_rw [show ∀ x, (𝔼 c : Fin s → Fin W.quadCount → ZMod 2, zmod2SignC (P c x)) =
      if ∀ a k, v x a k = 0 then (1 : ℂ) else 0 from fun x => expect_zmod2SignC_block_system (v x)]
    rw [Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Fintype.card_fun, Fintype.card_fin, card_submodule_zmod2, ← hK]
    push_cast
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_pow, hchar]
  exact norm_expect_block_system_sub_le W hr P (fun _ => by simp [P]) hblock

/-- **Fact D.3 (`fct:sizeofvariety`) of TR26-360 — Size of a high-rank quadratic variety**:
`|(|W| / |V₀|) - 2 ^ (-d₂)| ≤ 2 ^ (-r / 2)` whenever `W.RankAtLeast r`. -/
theorem card_carrier_sub_le (W : QuadraticVariety n) {r : ℕ} (hr : W.RankAtLeast r) :
    |(W.carrier.card : ℝ) / (2 ^ Module.finrank (ZMod 2) W.dir : ℝ) -
      (2 : ℝ) ^ (-(W.quadCount : ℝ))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let U := W.translate W.origin
  have hcancel : ∀ v : Fin n → ZMod 2, v + W.origin + W.origin = v :=
    fun v => funext fun i => CharTwo.add_cancel_right (v i) (W.origin i)
  have hmain := card_filter_dir_div_sub_le (s := 1) (m := 1) U
    ((rankAtLeast_translate_iff W W.origin r).mpr hr)
    (fun x _ k => U.quads k (x 0).val + U.rhs k)
    (fun c hc => by
      refine ⟨![c 0], fun _ _ => 0, 0, ∑ k, c 0 k * U.rhs k,
        Or.inl ⟨0, fun h0 => hc (funext fun i => Fin.eq_zero i ▸ h0)⟩, fun x => ?_⟩
      have hlt : (univ.filter fun j : Fin 1 => (0 : Fin 1) < j) = ∅ := by decide
      simp only [blockQuadPoly, Fin.sum_univ_one, hlt, Finset.sum_empty, add_zero,
        LinearMap.zero_apply, Matrix.cons_val_zero, mul_add, Finset.sum_add_distrib])
    W.carrier.card
    (Finset.card_bij' (fun y hy _ => ⟨y + W.origin, ((mem_carrier W y).mp hy).left⟩)
      (fun x _ => (x 0).val + W.origin)
      (fun y hy => mem_filter.mpr ⟨mem_univ _, fun _ k => by
        simp [U, translate, hcancel, ((mem_carrier W y).mp hy).right k, CharTwo.add_self_eq_zero]⟩)
      (fun x hx => (mem_carrier W _).mpr ⟨(hcancel (x 0).val).symm ▸ (x 0).property, fun k =>
        CharTwo.add_eq_zero.mp ((mem_filter.mp hx).right 0 k)⟩)
      (fun y _ => hcancel y)
      (fun x _ => funext fun i => by
        rw [Fin.eq_zero i]
        exact Subtype.ext (hcancel (x 0).val)))
  rw [pow_one, Nat.cast_one, one_mul] at hmain
  exact hmain

/-- **Fact D.4 (`fct:sizeofbilsets`, part 1) of TR26-360 — Size of the bilinear variety `B(W)`**:
`|(|B(W)| / |V₀|²) - 2 ^ (-d₂)| ≤ 2 ^ (-r / 2)` whenever `W.RankAtLeast r`. -/
theorem card_bilinVariety_sub_le (W : QuadraticVariety n) {r : ℕ} (hr : W.RankAtLeast r) :
    |(W.bilinVariety.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) -
      (2 : ℝ) ^ (-(W.quadCount : ℝ))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  have hmain := card_filter_dir_div_sub_le (s := 1) (m := 2) W hr
    (fun x _ k => quadPolarForm (W.quads k) (x 0).val (x 1).val)
    (fun c hc => by
      let cOff : Fin 2 → Fin 2 → Fin W.quadCount → ZMod 2 :=
        fun i j => if i = 0 ∧ j = 1 then c 0 else 0
      have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun i => Fin.eq_zero i ▸ h0)
      refine ⟨fun _ => 0, cOff, 0, 0,
        Or.inr ⟨0, 1, by decide, by simpa [cOff] using hc0⟩, fun x => ?_⟩
      have hlt0 : (univ.filter fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
      have hlt1 : (univ.filter fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
      simp [blockQuadPoly, cOff, Fin.sum_univ_two, hlt0, hlt1])
    W.bilinVariety.card
    (Finset.card_bij'
      (fun p hp => ![⟨p.fst, ((mem_bilinVariety W p.fst p.snd).mp hp).1⟩,
                     ⟨p.snd, ((mem_bilinVariety W p.fst p.snd).mp hp).2.1⟩])
      (fun x _ => ((x 0).val, (x 1).val))
      (fun p hp => mem_filter.mpr ⟨mem_univ _, fun _ k => ((mem_bilinVariety W _ _).mp hp).2.2 k⟩)
      (fun x hx => (mem_bilinVariety W _ _).mpr
        ⟨(x 0).property, (x 1).property, (mem_filter.mp hx).2 0⟩)
      (fun _ _ => rfl) (fun _ _ => funext fun i => by fin_cases i <;> rfl))
  simpa using hmain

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
  have hmain := card_filter_dir_div_sub_le (s := 3) (m := 2) W hr v
    (fun c hc => by
      let cOff : Fin 2 → Fin 2 → Fin W.quadCount → ZMod 2 :=
        fun i j => if i = 0 ∧ j = 1 then c 2 else 0
      refine ⟨![c 0, c 1], cOff, 0,
        (∑ k, c 0 k * W.rhs k) + (∑ k, c 1 k * W.rhs k), ?_, fun x => ?_⟩
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
        fin_cases a
        · exact Or.inl ⟨0, ha⟩
        · exact Or.inl ⟨1, ha⟩
        · exact Or.inr ⟨0, 1, by decide, by simpa [cOff] using ha⟩
      · have hlt0 : (univ.filter fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
        have hlt1 : (univ.filter fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
        simp only [v, blockQuadPoly, Fin.sum_univ_three, Fin.sum_univ_two, hlt0, hlt1,
          LinearMap.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Finset.sum_singleton,
          Finset.sum_empty, cOff, and_self, ite_true, mul_add, Finset.sum_add_distrib]
        ring)
    (W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card
    (Finset.card_bij'
      (fun p hp =>
        ![⟨p.fst, ((mem_bilinVariety W p.fst p.snd).mp (mem_filter.mp hp).1).1⟩,
          ⟨p.snd, ((mem_bilinVariety W p.fst p.snd).mp (mem_filter.mp hp).1).2.1⟩])
      (fun x _ => ((x 0).val, (x 1).val))
      (fun p hp => by
        rcases mem_filter.mp hp with ⟨hb, hc1, hc2⟩
        refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
        fin_cases a
        · exact (hmemW ⟨p.fst, ((mem_bilinVariety W _ _).mp hb).1⟩).mp hc1
        · exact (hmemW ⟨p.snd, ((mem_bilinVariety W _ _).mp hb).2.1⟩).mp hc2
        · exact ((mem_bilinVariety W _ _).mp hb).2.2)
      (fun x hx => mem_filter.mpr ⟨(mem_bilinVariety W _ _).mpr
          ⟨(x 0).property, (x 1).property, (mem_filter.mp hx).2 2⟩,
        (hmemW (x 0)).mpr ((mem_filter.mp hx).2 0), (hmemW (x 1)).mpr ((mem_filter.mp hx).2 1)⟩)
      (fun _ _ => rfl) (fun _ _ => funext fun i => by fin_cases i <;> rfl))
  simpa using hmain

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
  have hstep1 : ∀ (a : W.dir), (∀ k, W.quads k (x 0).val + W.rhs k = 0) →
      ((x 0).val + a.val ∈ W.carrier ↔
        ∀ k, W.quads k a.val + quadPolarForm (W.quads k) (x 0).val a.val + W.rhs k = 0) :=
    fun a h0k => (hmemW _ (W.dir.add_mem (x 0).property a.property)).trans <|
      forall_congr' fun k => by
        rw [quad_add_eq (W.quads k) (x 0).val a.val, h0'.right k]
        exact ⟨fun h => by linear_combination h + h0k k - (W.quads k (x 0).val + W.rhs k) * h2z,
          fun h => by linear_combination h0k k + h⟩
  have hstep2 : ∀ (a b : W.dir), (∀ k, W.quads k (x 0).val + W.rhs k = 0) →
      (x 0).val + a.val ∈ W.carrier → (x 0).val + b.val ∈ W.carrier →
      ((x 0).val + a.val + b.val ∈ W.carrier ↔ ∀ k, quadPolarForm (W.quads k) a.val b.val = 0) :=
    fun a b h0k ha hb =>
      (hmemW _ (W.dir.add_mem (W.dir.add_mem (x 0).property a.property) b.property)).trans <|
        forall_congr' fun k => by
          have hp := quad_second_deriv_eq_polar (W.quads_deg k) (x 0).val a.val b.val
          have h1 := (hmemW _ (W.dir.add_mem (x 0).property a.property)).mp ha k
          have h2 := (hmemW _ (W.dir.add_mem (x 0).property b.property)).mp hb k
          exact ⟨fun h => by linear_combination h + h1 + h2 + h0k k - hp - 2 * W.rhs k * h2z,
            fun h => by linear_combination hp + h1 + h2 + h0k k + h -
              (W.quads k ((x 0).val + a.val) + W.quads k ((x 0).val + b.val) +
                W.quads k (x 0).val + W.rhs k) * h2z⟩
  rw [mem_cubes]
  constructor
  · rintro ⟨hu, hu1, hu2, hu3, hu12, hu13, hu23, _⟩
    have h0k := (hmemW _ (x 0).property).mp hu
    exact ⟨h0k, (hstep1 (x 1) h0k).mp hu1, (hstep1 (x 2) h0k).mp hu2, (hstep1 (x 3) h0k).mp hu3,
      (hstep2 (x 1) (x 2) h0k hu1 hu2).mp hu12, (hstep2 (x 1) (x 3) h0k hu1 hu3).mp hu13,
      (hstep2 (x 2) (x 3) h0k hu2 hu3).mp hu23⟩
  · rintro ⟨h0k, h1k, h2k, h3k, b12, b13, b23⟩
    have hu := (hmemW _ (x 0).property).mpr h0k
    have hu1 := (hstep1 (x 1) h0k).mpr h1k
    have hu2 := (hstep1 (x 2) h0k).mpr h2k
    have hu3 := (hstep1 (x 3) h0k).mpr h3k
    have hu12 := (hstep2 (x 1) (x 2) h0k hu1 hu2).mpr b12
    have hu13 := (hstep2 (x 1) (x 3) h0k hu1 hu3).mpr b13
    have hu23 := (hstep2 (x 2) (x 3) h0k hu2 hu3).mpr b23
    exact ⟨hu, hu1, hu2, hu3, hu12, hu13, hu23,
      mem_carrier_eighth_corner W hu hu1 hu2 hu3 hu12 hu13 hu23⟩

/-- **Lemma D.8 (`lem:omega-size`) of TR26-360 — Number of Gowers 3-cubes in `W`**:
`|(|Ω(W)| / |V₀|⁴) - 2 ^ (-7 d₂)| ≤ 2 ^ (-r / 2)` whenever `0 ∈ W` and `W.RankAtLeast r`. -/
theorem card_cubes_sub_le (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {r : ℕ} (hr : W.RankAtLeast r) :
    |(W.cubes.card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) -
      (2 : ℝ) ^ (-(7 * W.quadCount : ℝ))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  have horig : W.origin ∈ W.dir := by simpa using ((mem_carrier W 0).mp h0).left
  have hmem_dir : ∀ y, y ∈ W.carrier → y ∈ W.dir := fun y hy =>
    (funext fun i => CharTwo.add_cancel_right (y i) (W.origin i)) ▸
      W.dir.add_mem ((mem_carrier W y).mp hy).left horig
  have hstep_dir : ∀ y s, y ∈ W.carrier → y + s ∈ W.carrier → s ∈ W.dir := fun y s hy hys =>
    (funext fun i => CharTwo.add_cancel_left (y i) (s i)) ▸
      W.dir.add_mem (hmem_dir y hy) (hmem_dir (y + s) hys)
  let v : (Fin 4 → W.dir) → Fin 7 → Fin W.quadCount → ZMod 2 := fun x =>
    ![fun k => W.quads k (x 0).val + W.rhs k,
      fun k => W.quads k (x 1).val + quadPolarForm (W.quads k) (x 0).val (x 1).val + W.rhs k,
      fun k => W.quads k (x 2).val + quadPolarForm (W.quads k) (x 0).val (x 2).val + W.rhs k,
      fun k => W.quads k (x 3).val + quadPolarForm (W.quads k) (x 0).val (x 3).val + W.rhs k,
      fun k => quadPolarForm (W.quads k) (x 1).val (x 2).val,
      fun k => quadPolarForm (W.quads k) (x 1).val (x 3).val,
      fun k => quadPolarForm (W.quads k) (x 2).val (x 3).val]
  have hmain := card_filter_dir_div_sub_le (s := 7) (m := 4) W hr v
    (fun c hc => by
      let cOff : Fin 4 → Fin 4 → Fin W.quadCount → ZMod 2 := fun i j =>
        if i = 0 ∧ j = 1 then c 1 else if i = 0 ∧ j = 2 then c 2 else if i = 0 ∧ j = 3 then c 3
        else if i = 1 ∧ j = 2 then c 4 else if i = 1 ∧ j = 3 then c 5
        else if i = 2 ∧ j = 3 then c 6 else 0
      refine ⟨![c 0, c 1, c 2, c 3], cOff, 0,
        (∑ k, c 0 k * W.rhs k) + (∑ k, c 1 k * W.rhs k) +
        (∑ k, c 2 k * W.rhs k) + (∑ k, c 3 k * W.rhs k), ?_, fun x => ?_⟩
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
        fin_cases a
        · exact Or.inl ⟨0, ha⟩
        · exact Or.inl ⟨1, ha⟩
        · exact Or.inl ⟨2, ha⟩
        · exact Or.inl ⟨3, ha⟩
        · exact Or.inr ⟨1, 2, by decide, by simpa [cOff] using ha⟩
        · exact Or.inr ⟨1, 3, by decide, by simpa [cOff] using ha⟩
        · exact Or.inr ⟨2, 3, by decide, by simpa [cOff] using ha⟩
      · have hf0 : (univ.filter fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
        have hf1 : (univ.filter fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
        have hf2 : (univ.filter fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
        have hf3 : (univ.filter fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
        simp only [v, blockQuadPoly, Fin.sum_univ_seven, Fin.sum_univ_four, hf0, hf1, hf2, hf3,
          LinearMap.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
          Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
          not_false_eq_true, Finset.sum_singleton, Finset.sum_empty, cOff, true_and, false_and,
          ite_true, ite_false, mul_add, Finset.sum_add_distrib]
        ring)
    W.cubes.card
    (Finset.card_bij'
      (fun g hg =>
        let h := (mem_cubes W g).mp hg
        ![⟨g.root, hmem_dir _ h.1⟩, ⟨g.step1, hstep_dir _ _ h.1 h.2.1⟩,
          ⟨g.step2, hstep_dir _ _ h.1 h.2.2.1⟩, ⟨g.step3, hstep_dir _ _ h.1 h.2.2.2.1⟩])
      (fun x _ => ⟨(x 0).val, (x 1).val, (x 2).val, (x 3).val⟩)
      (fun g hg => by
        let h := (mem_cubes W g).mp hg
        have h7 := (mem_cubes_iff_seven_eqs W h0 ![⟨g.root, hmem_dir _ h.1⟩,
          ⟨g.step1, hstep_dir _ _ h.1 h.2.1⟩, ⟨g.step2, hstep_dir _ _ h.1 h.2.2.1⟩,
          ⟨g.step3, hstep_dir _ _ h.1 h.2.2.2.1⟩]).mp (by simpa using hg)
        refine mem_filter.mpr ⟨mem_univ _, fun a => ?_⟩
        rcases h7 with ⟨_, _, _, _, _, _, _⟩
        fin_cases a <;> assumption)
      (fun x hx => (mem_cubes_iff_seven_eqs W h0 x).mpr (have h := (mem_filter.mp hx).2
        ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6⟩))
      (fun _ _ => rfl) (fun _ _ => funext fun i => by fin_cases i <;> rfl))
  simpa using hmain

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
          then (1 : ℂ) else 0 := fun h u => by
      have hconj_ind : ∀ z : Fin n → ZMod 2, conj (indicatorC W.carrier z) =
          indicatorC W.carrier z := fun z => by
        unfold indicatorC
        split_ifs <;> simp
      simp_rw [hconj_ind, ite_self]
      have hall_iff : (∀ ω : Fin 3 → Bool,
          u + (∑ i : Fin 3, if ω i then h i else 0) ∈ W.carrier) ↔
          (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes := by
        rw [QuadraticVariety.mem_cubes]
        have h3 : (∀ ω : Fin 3 → Bool, u + (∑ i : Fin 3, if ω i then h i else 0) ∈ W.carrier) ↔
            ∀ a b c : Bool,
              u + ((if a then h 0 else 0) + (if b then h 1 else 0) + (if c then h 2 else 0)) ∈
                W.carrier :=
          ⟨fun H a b c => by
              have h0 := H ![a, b, c]
              cases a <;> cases b <;> cases c <;>
                simpa [Fin.sum_univ_three, ← add_assoc] using h0,
            fun H ω => by
              have h0 := H (ω 0) (ω 1) (ω 2)
              cases h00 : ω 0 <;> cases h01 : ω 1 <;> cases h02 : ω 2 <;>
                simpa [Fin.sum_univ_three, h00, h01, h02, ← add_assoc] using h0⟩
        rw [h3]
        simp only [Bool.forall_bool, Bool.false_eq_true, ↓reduceIte, add_zero, ← add_assoc]
        tauto
      by_cases hc : (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes
      · rw [ite_eq_left hc]
        exact Finset.prod_eq_one fun ω _ => by simp [indicatorC, hall_iff.mpr hc ω]
      · rw [ite_eq_right hc]
        obtain ⟨ω₀, hω₀⟩ := not_forall.mp (mt hall_iff.mp hc)
        exact Finset.prod_eq_zero (mem_univ ω₀) (by simp [indicatorC, hω₀])
    simp_rw [hprod_eq, Fintype.expect_eq_sum_div_card]
    rw [← Finset.sum_div, div_div,
      show (Fintype.card (Fin n → ZMod 2) : ℂ) * (Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℂ) =
          (((2 : ℝ) ^ (4 * n) : ℝ) : ℂ) by
        simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
        rw [← pow_mul, ← pow_add, show n + n * 3 = 4 * n by omega]
        norm_cast]
    push_cast
    refine congrArg (· / _) ?_
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact congrArg (Nat.cast (R := ℂ)) <| Finset.card_bij'
      (fun p _ => ⟨p.2, p.1 0, p.1 1, p.1 2⟩) (fun c _ => (![c.step1, c.step2, c.step3], c.root))
      (fun _ hp => (mem_filter.mp hp).2)
      (fun _ hc => mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩)
      (fun ⟨_, _⟩ _ => Prod.ext (funext fun i => by fin_cases i <;> rfl) rfl) (fun _ _ => rfl)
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
  simp only [mul_eq_zero, not_or] at hne
  rcases hne with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  have hmem : ∀ y, indicatorC (W.translate x₀).carrier y ≠ 0 → y ∈ (W.translate x₀).carrier :=
    fun y hy => by
      unfold indicatorC at hy
      split_ifs at hy with h <;> simp_all
  have h2z : ∀ a b : Fin n → ZMod 2, a + b + b = a :=
    fun a b => funext fun i => CharTwo.add_cancel_right (a i) (b i)
  have h0U : 0 ∈ (W.translate x₀).carrier :=
    (show x 0 + x 1 + x 2 + x 0 + x 1 + x 2 = 0 by
      rw [show x 0 + x 1 + x 2 + x 0 + x 1 + x 2 = (x 0 + x 1 + x 2) + (x 0 + x 1 + x 2) by abel]
      exact funext fun i => CharTwo.add_self_eq_zero ((x 0 + x 1 + x 2) i)) ▸
    QuadraticVariety.mem_carrier_eighth_corner (W.translate x₀)
      (u := x 0 + x 1 + x 2) (x₁ := x 0) (x₂ := x 1) (x₃ := x 2)
      (hmem _ h7)
      ((show x 1 + x 2 = x 0 + x 1 + x 2 + x 0 by
        rw [show x 0 + x 1 + x 2 + x 0 = x 1 + x 2 + x 0 + x 0 by abel, h2z]) ▸ hmem _ h6)
      ((show x 0 + x 2 = x 0 + x 1 + x 2 + x 1 by
        rw [show x 0 + x 1 + x 2 + x 1 = x 0 + x 2 + x 1 + x 1 by abel, h2z]) ▸ hmem _ h5)
      ((show x 0 + x 1 = x 0 + x 1 + x 2 + x 2 by rw [h2z]) ▸ hmem _ h4)
      ((show x 2 = x 0 + x 1 + x 2 + x 0 + x 1 by
        rw [show x 0 + x 1 + x 2 + x 0 + x 1 = x 2 + (x 0 + x 1) + (x 0 + x 1) by abel, h2z]) ▸
        hmem _ h3)
      ((show x 1 = x 0 + x 1 + x 2 + x 0 + x 2 by
        rw [show x 0 + x 1 + x 2 + x 0 + x 2 = x 1 + (x 0 + x 2) + (x 0 + x 2) by abel, h2z]) ▸
        hmem _ h2)
      ((show x 0 = x 0 + x 1 + x 2 + x 1 + x 2 by
        rw [show x 0 + x 1 + x 2 + x 1 + x 2 = x 0 + (x 1 + x 2) + (x 1 + x 2) by abel, h2z]) ▸
        hmem _ h1)
  rw [QuadraticVariety.mem_carrier_translate, zero_add] at h0U
  exact hx₀ h0U

/-- Restricting `Λ(1_U)` (when `0 ∈ U`) from `(𝔽₂ⁿ)³` to `(U.dir)³` pulls out `2 ^ (-3 d₁)`. -/
private theorem puncturedCubeExpect_indicator_restrict {n : ℕ} (U : QuadraticVariety n)
    [Fintype U.dir] (h0U : 0 ∈ U.carrier) :
    puncturedCubeExpectDiag (indicatorC U.carrier) =
      (((2 : ℝ) ^ (-(3 * (U.linCodim : ℝ))) *
        (((univ.filter fun x : Fin 3 → U.dir =>
          (x 0).val ∈ U.carrier ∧ (x 1).val ∈ U.carrier ∧ (x 2).val ∈ U.carrier ∧
          ((x 0).val, (x 1).val) ∈ U.bilinVariety ∧ ((x 0).val, (x 2).val) ∈ U.bilinVariety ∧
          ((x 1).val, (x 2).val) ∈ U.bilinVariety).card : ℝ) /
          ((2 ^ Module.finrank (ZMod 2) U.dir : ℝ) ^ 3)) : ℝ) : ℂ) := by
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
    · rcases h with ⟨h1, h2, h3, b12, b13, b23⟩
      rcases (QuadraticVariety.mem_carrier_cube_iff_bilin U h0U (x 0) (x 1) (x 2)).mpr
        ⟨h1, h2, h3, b12, b13, b23⟩ with ⟨_, _, _, h12, h13, h23⟩
      have h123 := QuadraticVariety.mem_carrier_sum_three_of_bilin U h0U h1 h2 h3 b12 b13 b23
      simp [indicatorC, h1, h2, h3, h12, h13, h23, h123, b12, b13, b23]
    · rw [ite_eq_right h]
      simp only [indicatorC]
      split_ifs with h1 h2 h3 h12 h13 h23
      · exact (h ((QuadraticVariety.mem_carrier_cube_iff_bilin U h0U (x 0) (x 1) (x 2)).mp
          ⟨h1, h2, h3, h12, h13, h23⟩)).elim
      all_goals ring
  simp_rw [hpt, Fintype.expect_eq_sum_div_card, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one]
  have hcard_eq :
      (univ.filter fun x : Fin 3 → (Fin n → ZMod 2) =>
        x 0 ∈ U.carrier ∧ x 1 ∈ U.carrier ∧ x 2 ∈ U.carrier ∧
        (x 0, x 1) ∈ U.bilinVariety ∧ (x 0, x 2) ∈ U.bilinVariety ∧
        (x 1, x 2) ∈ U.bilinVariety).card =
      (univ.filter fun x : Fin 3 → U.dir =>
        (x 0).val ∈ U.carrier ∧ (x 1).val ∈ U.carrier ∧ (x 2).val ∈ U.carrier ∧
        ((x 0).val, (x 1).val) ∈ U.bilinVariety ∧ ((x 0).val, (x 2).val) ∈ U.bilinVariety ∧
        ((x 1).val, (x 2).val) ∈ U.bilinVariety).card :=
    Finset.card_bij'
      (fun x hx i => ⟨x i, by
        rcases (mem_filter.mp hx).2 with ⟨_, _, _, b12, b13, _⟩
        fin_cases i
        · exact ((QuadraticVariety.mem_bilinVariety U _ _).mp b12).1
        · exact ((QuadraticVariety.mem_bilinVariety U _ _).mp b12).2.1
        · exact ((QuadraticVariety.mem_bilinVariety U _ _).mp b13).2.1⟩)
      (fun x _ i => (x i).val)
      (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      (fun _ hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
      (fun _ _ => rfl) (fun _ _ => rfl)
  rw [hcard_eq, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv,
    div_eq_mul_inv, ← mul_assoc,
    mul_comm (((2 : ℝ) ^ (-(3 * (U.linCodim : ℝ))) : ℝ) : ℂ), mul_assoc]
  refine congrArg (_ * ·) ?_
  have hcod := U.linCodim_add_finrank
  have hratio : ((2 : ℝ) ^ (-(3 * (U.linCodim : ℝ)))) *
        ((2 ^ Module.finrank (ZMod 2) U.dir : ℝ) ^ 3)⁻¹ =
      ((Fintype.card (Fin 3 → (Fin n → ZMod 2)) : ℝ))⁻¹ := by
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      Real.rpow_neg (by positivity),
      show (3 * (U.linCodim : ℝ)) = ((3 * U.linCodim : ℕ) : ℝ) by norm_cast,
      Real.rpow_natCast, ← mul_inv]
    push_cast
    rw [← pow_mul, ← pow_mul, ← pow_add,
      show 3 * U.linCodim + Module.finrank (ZMod 2) U.dir * 3 = n * 3 by omega]
  simpa [Complex.ofReal_mul, Complex.ofReal_inv] using (congrArg (fun t : ℝ => (t : ℂ)) hratio).symm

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
  have h0U : 0 ∈ U.carrier :=
    (QuadraticVariety.mem_carrier_translate W x₀ 0).mpr (by rwa [zero_add])
  have horigU : U.origin ∈ U.dir := by simpa using ((QuadraticVariety.mem_carrier U 0).mp h0U).left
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
  have hK :
      (univ.filter fun x : Fin 3 → U.dir =>
        (x 0).val ∈ U.carrier ∧ (x 1).val ∈ U.carrier ∧ (x 2).val ∈ U.carrier ∧
        ((x 0).val, (x 1).val) ∈ U.bilinVariety ∧ ((x 0).val, (x 2).val) ∈ U.bilinVariety ∧
        ((x 1).val, (x 2).val) ∈ U.bilinVariety).card =
      (univ.filter fun x : Fin 3 → U.dir => ∀ a k, v x a k = 0).card :=
    congrArg Finset.card <| Finset.filter_congr fun x _ => by
      rw [hmemU (x 0), hmemU (x 1), hmemU (x 2), QuadraticVariety.mem_bilinVariety,
        QuadraticVariety.mem_bilinVariety, QuadraticVariety.mem_bilinVariety]
      simp only [(x 0).property, (x 1).property, (x 2).property, true_and]
      exact ⟨fun ⟨_, _, _, _, _, _⟩ a => by fin_cases a <;> assumption,
        fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5⟩⟩
  have hsys := QuadraticVariety.card_filter_dir_div_sub_le (s := 6) (m := 3) U
    ((QuadraticVariety.rankAtLeast_translate_iff W x₀ r).mpr hr) v
    (fun c hc => by
      let cOff : Fin 3 → Fin 3 → Fin U.quadCount → ZMod 2 := fun i j =>
        if i = 0 ∧ j = 1 then c 3 else if i = 0 ∧ j = 2 then c 4
        else if i = 1 ∧ j = 2 then c 5 else 0
      refine ⟨![c 0, c 1, c 2], cOff, 0,
        (∑ k, c 0 k * U.rhs k) + (∑ k, c 1 k * U.rhs k) + (∑ k, c 2 k * U.rhs k), ?_, fun x => ?_⟩
      · obtain ⟨a, ha⟩ := Function.ne_iff.mp hc
        fin_cases a
        · exact Or.inl ⟨0, ha⟩
        · exact Or.inl ⟨1, ha⟩
        · exact Or.inl ⟨2, ha⟩
        · exact Or.inr ⟨0, 1, by decide, by simpa [cOff] using ha⟩
        · exact Or.inr ⟨0, 2, by decide, by simpa [cOff] using ha⟩
        · exact Or.inr ⟨1, 2, by decide, by simpa [cOff] using ha⟩
      · have hf0 : (univ.filter fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
        have hf1 : (univ.filter fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
        have hf2 : (univ.filter fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
        simp only [v, blockQuadPoly, Fin.sum_univ_six, Fin.sum_univ_three, hf0, hf1, hf2,
          LinearMap.zero_apply, add_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons,
          Finset.sum_insert, Finset.mem_singleton, Fin.reduceEq, not_false_eq_true,
          Finset.sum_singleton, Finset.sum_empty, cOff, true_and, false_and, ite_true, ite_false,
          mul_add, Finset.sum_add_distrib]
        ring)
    _ hK
  rw [puncturedCubeExpect_indicator_restrict U h0U, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, show U.linCodim = W.linCodim by simp [U, QuadraticVariety.translate],
    show (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - 6 * (W.quadCount : ℝ)) =
      (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ))) * (2 : ℝ) ^ (-(6 * (W.quadCount : ℝ))) by
      rw [← Real.rpow_add (by positivity), sub_eq_add_neg],
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity),
    show (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ)) - (r : ℝ) / 2) =
      (2 : ℝ) ^ (-(3 * (W.linCodim : ℝ))) * (2 : ℝ) ^ (-(r : ℝ) / 2) by
      rw [← Real.rpow_add (by positivity), sub_eq_add_neg, neg_div]]
  exact mul_le_mul_of_nonneg_left (by simpa [U] using hsys) (by positivity)

end Cslib.BooleanAnalysis.QuadraticBogolyubov
