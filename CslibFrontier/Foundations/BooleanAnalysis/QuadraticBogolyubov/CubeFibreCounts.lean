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

import CslibFrontier.Foundations.Analysis.Fourier.GowersProperties
import CslibFrontier.Foundations.BooleanAnalysis.QuadraticBogolyubov.VarietyCounts
import CslibFrontier.Foundations.Data.ZMod.Two
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cube Fibre Counts, Moment Estimates, and Local `U³(W)` Norm over Quadratic Varieties

This module proves the uniform-fibre disintegration theorem (Lemma D.11 / `lem:fibre-count`),
the exponential-sum moment bounds `M₁₃` and `M₂₃`, and the exact cube-average representation of
the relative Gowers `U³(W)` norm from Appendix D.2 of Castro-Silva, Golovnev, Gur, and Wolf
(Dec 2026), *A Quadratic Bogolyubov Theorem and Quantum Worst-Case to Average-Case Reductions*
(ECCC TR26-360 / arXiv:2612.09000).

## Main definitions

* `Cslib.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety.sextupleSet`: doubled sextuple set
  `K(W) ⊆ W⁶` (Eqs. `eq:Kdef`–`eq:Kconstraints`).
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety.cubeParamMap`: disintegration map
  `Ψ : G⁶ → Ω` sending `(x₀, x₁, y₀, y₁, z₀, z₁)` to
  `(x₀ + y₀ + z₀, x₁ + x₀, y₁ + y₀, z₁ + z₀)`.
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.QuadraticVariety.badCubes`: degenerate cube subset
  `Ω_bad ⊆ Ω(W)` (Eq. `eq:bad-linear-forms`).
* `Cslib.BooleanAnalysis.QuadraticBogolyubov.bilinWeight`, `rootedVarietyExpect`: normalized
  bilinear weight `μ_B` and rooted expectation `Φ_W` (Eq. `eq:defPhiW`).

## Main results

* `QuadraticVariety.card_badCubes_le`, `QuadraticVariety.card_fibre_good_sub_le`,
  `QuadraticVariety.card_fibre_le_bilinVariety_inter` (Lemma D.11 / `lem:fibre-count`).
* `card_moment13_sub_le`, `card_moment23_sub_le` (Eq. `eq:moment-estimates`).
* `localGowersU3_pow_eight_mul_cubes`, `localGowersU3_le_one` (Eq. `eq:relative-as-cubes`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Cslib.BooleanAnalysis.QuadraticBogolyubov

open Finset Module
open Cslib.BooleanAnalysis.DicksonBent
open Cslib.Fourier
open scoped BigOperators ComplexConjugate

/-! ### Doubled Sextuples `K(W)`, Disintegration Map `Ψ`, and Bad Cubes `Ω_bad` -/

namespace QuadraticVariety

variable {n : ℕ}

/-- Doubled sextuple set `K(W) ⊆ W⁶` of Eqs. `eq:Kdef`–`eq:Kconstraints` (Appendix D.2). -/
noncomputable def sextupleSet (W : QuadraticVariety n) :
    Finset ((Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2)) :=
  open Classical in
  univ.filter fun (x, y, z) =>
    (∀ i, x i ∈ W.carrier) ∧ (∀ j, y j ∈ W.carrier) ∧ (∀ k, z k ∈ W.carrier) ∧
    (∀ i j, (x i, y j) ∈ W.bilinVariety) ∧ (∀ i k, (x i, z k) ∈ W.bilinVariety) ∧
    (∀ j k, (y j, z k) ∈ W.bilinVariety)

/-- Membership characterization for `W.sextupleSet`. -/
@[simp, scoped grind =]
theorem mem_sextupleSet (W : QuadraticVariety n)
    (x y z : Fin 2 → Fin n → ZMod 2) :
    (x, y, z) ∈ W.sextupleSet ↔
      (∀ i, x i ∈ W.carrier) ∧ (∀ j, y j ∈ W.carrier) ∧ (∀ k, z k ∈ W.carrier) ∧
      (∀ i j, (x i, y j) ∈ W.bilinVariety) ∧ (∀ i k, (x i, z k) ∈ W.bilinVariety) ∧
      (∀ j k, (y j, z k) ∈ W.bilinVariety) := by
  classical
  simp [sextupleSet]

/-- The disintegration map `Ψ(x₀, x₁, y₀, y₁, z₀, z₁) = (x₀ + y₀ + z₀, x₁ + x₀, y₁ + y₀, z₁ + z₀)`
from Appendix D.2 of TR26-360. -/
@[expose] def cubeParamMap :
    ((Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2)) →
      GowersCube3 n
  | (x, y, z) => ⟨x 0 + y 0 + z 0, x 1 + x 0, y 1 + y 0, z 1 + z 0⟩

/-- `Ψ` maps `K(W)` into `Ω(W)` whenever `0 ∈ W` (using Lemma D.7). -/
theorem cubeParamMap_mem_cubes (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {t : (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2)}
    (ht : t ∈ W.sextupleSet) :
    cubeParamMap t ∈ W.cubes := by
  rcases t with ⟨x, y, z⟩
  rcases (mem_sextupleSet W x y z).mp ht with ⟨hx, hy, hz, hxy, hxz, hyz⟩
  have hcor : ∀ i j k : Fin 2, x i + y j + z k ∈ W.carrier := fun i j k =>
    mem_carrier_sum_three_of_bilin W h0 (hx i) (hy j) (hz k) (hxy i j) (hxz i k) (hyz j k)
  rw [mem_cubes]
  have e1 : x 0 + y 0 + z 0 + (x 1 + x 0) = x 1 + y 0 + z 0 := by
    ext l
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (x 0 l)
  have e2 : x 0 + y 0 + z 0 + (y 1 + y 0) = x 0 + y 1 + z 0 := by
    ext l
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (y 0 l)
  have e3 : x 0 + y 0 + z 0 + (z 1 + z 0) = x 0 + y 0 + z 1 := by
    ext l
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (z 0 l)
  have e12 : x 0 + y 0 + z 0 + (x 1 + x 0) + (y 1 + y 0) = x 1 + y 1 + z 0 := by
    rw [e1]
    ext l
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (y 0 l)
  have e13 : x 0 + y 0 + z 0 + (x 1 + x 0) + (z 1 + z 0) = x 1 + y 0 + z 1 := by
    rw [e1]
    ext l
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (z 0 l)
  have e23 : x 0 + y 0 + z 0 + (y 1 + y 0) + (z 1 + z 0) = x 0 + y 1 + z 1 := by
    rw [e2]
    ext l
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (z 0 l)
  have e123 : x 0 + y 0 + z 0 + (x 1 + x 0) + (y 1 + y 0) + (z 1 + z 0) = x 1 + y 1 + z 1 := by
    rw [e12]
    ext l
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (z 0 l)
  dsimp only [cubeParamMap]
  rw [e123, e12, e13, e23, e1, e2, e3]
  exact ⟨hcor 0 0 0, hcor 1 0 0, hcor 0 1 0, hcor 0 0 1,
    hcor 1 1 0, hcor 1 0 1, hcor 0 1 1, hcor 1 1 1⟩

/-- Degenerate cube subset `Ω_bad ⊆ Ω(W)` of Eq. `eq:bad-linear-forms`: cubes `(u, h₁, h₂, h₃)`
where the `4 d₂` linear forms `{T_{q_j} u, T_{q_j} h₁, T_{q_j} h₂, T_{q_j} h₃}` on `W.dir` are
linearly dependent. -/
noncomputable def badCubes (W : QuadraticVariety n) : Finset (GowersCube3 n) :=
  open Classical in
  W.cubes.filter fun c =>
    ∃ μ : Fin 4 → Fin W.quadCount → ZMod 2, μ ≠ 0 ∧
      ∀ v ∈ W.dir,
        (∑ k, μ 0 k * quadPolarForm (W.quads k) c.root v) +
        (∑ k, μ 1 k * quadPolarForm (W.quads k) c.step1 v) +
        (∑ k, μ 2 k * quadPolarForm (W.quads k) c.step2 v) +
        (∑ k, μ 3 k * quadPolarForm (W.quads k) c.step3 v) = 0

/-- Every bad cube lies in `W.cubes`. -/
theorem badCubes_subset (W : QuadraticVariety n) : W.badCubes ⊆ W.cubes := by
  classical
  exact Finset.filter_subset _ _

/-- When `0 ∈ W`, every point of `W.carrier` lies in the linear direction subspace `W.dir`. -/
private theorem mem_dir_of_mem_carrier (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {y : Fin n → ZMod 2} (hy : y ∈ W.carrier) : y ∈ W.dir := by
  have horig : W.origin ∈ W.dir := by simpa using ((mem_carrier W 0).mp h0).left
  have h := W.dir.add_mem ((mem_carrier W y).mp hy).left horig
  have heq : y + W.origin + W.origin = y := by
    ext i
    simp only [Pi.add_apply]
    linear_combination CharTwo.add_self_eq_zero (W.origin i)
  rwa [heq] at h

/-- When `0 ∈ W`, membership of `w ∈ W.dir` in `W.carrier` reduces to `W.quads k w + W.rhs k = 0`.
-/
private theorem mem_carrier_iff_quads (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {w : Fin n → ZMod 2} (hw : w ∈ W.dir) :
    w ∈ W.carrier ↔ ∀ k, W.quads k w + W.rhs k = 0 := by
  have horig : W.origin ∈ W.dir := by simpa using ((mem_carrier W 0).mp h0).left
  rw [mem_carrier]
  simp only [W.dir.add_mem hw horig, true_and, CharTwo.add_eq_zero]

/-- On any fibre of `cubeParamMap`, a sextuple is uniquely determined by `(x 0, y 0)`. -/
private theorem eq_of_cubeParamMap_eq
    {t₁ t₂ : (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2) × (Fin 2 → Fin n → ZMod 2)}
    (hx : t₁.fst 0 = t₂.fst 0) (hy : t₁.snd.fst 0 = t₂.snd.fst 0)
    (hΨ : cubeParamMap t₁ = cubeParamMap t₂) : t₁ = t₂ := by
  rcases t₁ with ⟨x₁, y₁, z₁⟩
  rcases t₂ with ⟨x₂, y₂, z₂⟩
  dsimp only at hx hy
  have hr := congrArg GowersCube3.root hΨ
  have hs1 := congrArg GowersCube3.step1 hΨ
  have hs2 := congrArg GowersCube3.step2 hΨ
  have hs3 := congrArg GowersCube3.step3 hΨ
  simp only [cubeParamMap] at hr hs1 hs2 hs3
  have ez : z₁ 0 = z₂ 0 := by
    rw [hx, hy] at hr
    exact add_left_cancel hr
  have ex1 : x₁ 1 = x₂ 1 := by
    rw [hx] at hs1
    exact add_right_cancel hs1
  have ey1 : y₁ 1 = y₂ 1 := by
    rw [hy] at hs2
    exact add_right_cancel hs2
  have ez1 : z₁ 1 = z₂ 1 := by
    rw [ez] at hs3
    exact add_right_cancel hs3
  refine Prod.ext (funext fun i => by fin_cases i <;> assumption)
    (Prod.ext (funext fun i => by fin_cases i <;> assumption)
      (funext fun i => by fin_cases i <;> assumption))

/-- Shared character-sum identity converting the normalized count of solutions to an
`s`-block residual system on `(W.dir)^m` into a double expectation of `zmod2SignC`. -/
private theorem card_filter_dir_div_eq_expect {s m : ℕ} (W : QuadraticVariety n) [Fintype W.dir]
    (eqs : (Fin m → W.dir) → Fin s → Fin W.quadCount → ZMod 2)
    (P : (Fin m → W.dir) → Prop) [DecidablePred P]
    (hP : ∀ x, (∀ a k, eqs x a k = 0) ↔ P x) :
    (((univ.filter P).card : ℝ) / ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ m) : ℂ) =
      𝔼 c : Fin s → Fin W.quadCount → ZMod 2, 𝔼 x : Fin m → W.dir,
        zmod2SignC (∑ a : Fin s, ∑ k : Fin W.quadCount, c a k * eqs x a k) := by
  classical
  rw [Finset.expect_comm]
  have hpt : ∀ x : Fin m → W.dir,
      (𝔼 c : Fin s → Fin W.quadCount → ZMod 2,
        zmod2SignC (∑ a : Fin s, ∑ k : Fin W.quadCount, c a k * eqs x a k)) =
      if P x then (1 : ℂ) else 0 := fun x => by
    rw [show _ = _ from expect_zmod2SignC_block_system (eqs x)]
    exact if_congr (hP x) rfl rfl
  simp_rw [hpt, Fintype.expect_eq_sum_div_card]
  have hcardVm : (Fintype.card (Fin m → W.dir) : ℂ) =
      (((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ m : ℝ) : ℂ) := by
    rw [Fintype.card_fun, Fintype.card_fin, card_submodule_zmod2]
    norm_cast
  rw [hcardVm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast
  rfl

/-- Polar linear-form map on `(W.dir)⁴` induced by a coefficient matrix
`μ : Fin 4 → Fin W.quadCount → ZMod 2`. -/
private def polarQuadMap (W : QuadraticVariety n) (μ : Fin 4 → Fin W.quadCount → ZMod 2) :
    (Fin 4 → W.dir) →ₗ[ZMod 2] (W.dir →ₗ[ZMod 2] ZMod 2) where
  toFun x :=
    { toFun := fun v =>
        ∑ i : Fin 4, ∑ k : Fin W.quadCount, μ i k * quadPolarForm (W.quads k) (x i).val v.val
      map_add' := fun v₁ v₂ => by
        simp only [Submodule.coe_add, quadPolarForm_add_right (W.quads_deg _), mul_add,
          Finset.sum_add_distrib]
      map_smul' := fun c v => by
        rcases ZMod.eq_zero_or_one c with rfl | rfl
        · have hz0 : ∀ k u, quadPolarForm (W.quads k) u 0 = 0 := fun k u => by
            rw [quadPolarForm_symm]
            exact isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg k)) u
          simp [hz0]
        · simp }
  map_add' x₁ x₂ := LinearMap.ext fun v => by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      Submodule.coe_add, quadPolarForm_add_left (W.quads_deg _), mul_add,
      Finset.sum_add_distrib]
  map_smul' c x := LinearMap.ext fun v => by
    rcases ZMod.eq_zero_or_one c with rfl | rfl
    · simp [isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg _))]
    · simp

/-- For any nonzero coefficient matrix `μ : Fin 4 → Fin d₂ → ZMod 2`, the kernel of the induced
polar linear-form map on `(W.dir)⁴` has cardinality at most `|W.dir|⁴ * 2 ^ (-r)`. -/
private theorem card_polarQuadKer_le (W : QuadraticVariety n) [Fintype W.dir] {r : ℕ}
    (hr : W.RankAtLeast r) (μ : Fin 4 → Fin W.quadCount → ZMod 2) (hμ : μ ≠ 0) :
    ((univ.filter fun x : Fin 4 → W.dir => ∀ v : W.dir,
        ∑ i : Fin 4, ∑ k : Fin W.quadCount,
          μ i k * quadPolarForm (W.quads k) (x i).val v.val = 0).card : ℝ) ≤
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) * (2 : ℝ) ^ (-(r : ℝ)) := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let φ := W.polarQuadMap μ
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 4, μ i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hμ (funext h)
  let ψ : W.dir →ₗ[ZMod 2] (W.dir →ₗ[ZMod 2] ZMod 2) :=
    φ.comp (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin 4 => W.dir) i₀)
  have hψ_ker : Module.finrank (ZMod 2) (LinearMap.ker ψ) =
      Module.finrank (ZMod 2) (quadRadicalOn W.dir (fun z => ∑ k, μ i₀ k * W.quads k z)
        (boolAlgDeg_linComb_le_two W.quads W.quads_deg (μ i₀))) := by
    have hz0 : ∀ k (w : Fin n → ZMod 2), quadPolarForm (W.quads k) 0 w = 0 := fun k w =>
      isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg k)) w
    let e : LinearMap.ker ψ ≃ₗ[ZMod 2] quadRadicalOn W.dir (fun z => ∑ k, μ i₀ k * W.quads k z)
        (boolAlgDeg_linComb_le_two W.quads W.quads_deg (μ i₀)) :=
      { toFun := fun u => ⟨u.val.val, mem_quadRadicalOn.mpr ⟨u.val.property, fun v hv => by
          have h0 := DFunLike.congr_fun (LinearMap.mem_ker.mp u.property) ⟨v, hv⟩
          rw [quadPolarForm_linComb]
          have hsum : (∑ i : Fin 4, ∑ k, μ i k * quadPolarForm (W.quads k)
              ((Pi.single i₀ u.val : Fin 4 → W.dir) i).val v) =
              ∑ k, μ i₀ k * quadPolarForm (W.quads k) u.val.val v := by
            rw [Finset.sum_eq_single i₀]
            · simp
            · intro i _ hne
              simp [hne, hz0]
            · intro h
              exact absurd (mem_univ i₀) h
          simpa only [ψ, φ, polarQuadMap, LinearMap.comp_apply, LinearMap.single_apply,
            LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, hsum] using h0⟩⟩
        invFun := fun u => ⟨⟨u.val, (mem_quadRadicalOn.mp u.property).left⟩,
          LinearMap.mem_ker.mpr (LinearMap.ext fun v => by
            have hu := (mem_quadRadicalOn.mp u.property).right v.val v.property
            rw [quadPolarForm_linComb] at hu
            have hsum : (∑ i : Fin 4, ∑ k, μ i k * quadPolarForm (W.quads k)
                ((Pi.single i₀ (⟨u.val, (mem_quadRadicalOn.mp u.property).left⟩ : W.dir) :
                  Fin 4 → W.dir) i).val v.val) =
                ∑ k, μ i₀ k * quadPolarForm (W.quads k) u.val v.val := by
              rw [Finset.sum_eq_single i₀]
              · simp
              · intro i _ hne
                simp [hne, hz0]
              · intro h
                exact absurd (mem_univ i₀) h
            simpa only [ψ, φ, polarQuadMap, LinearMap.comp_apply, LinearMap.single_apply,
              LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, hsum] using hu)⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact e.finrank_eq
  have hrn_φ := LinearMap.finrank_range_add_finrank_ker φ
  have hrn_ψ := LinearMap.finrank_range_add_finrank_ker ψ
  have hrange_le := Submodule.finrank_mono (LinearMap.range_comp_le_range
    (LinearMap.single (R := ZMod 2) (φ := fun _ : Fin 4 => W.dir) i₀) φ)
  have hrank := hr (μ i₀) hi₀
  rw [quadRankOn_eq_sub] at hrank
  dsimp only [ψ] at hrn_ψ hψ_ker
  have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker φ) + r ≤
      4 * Module.finrank (ZMod 2) W.dir := by
    have hdim4 : Module.finrank (ZMod 2) (Fin 4 → W.dir) = 4 * Module.finrank (ZMod 2) W.dir := by
      simp [Module.finrank_pi_fintype, Fintype.card_fin]
    omega
  have hker_eq : (univ.filter fun x : Fin 4 → W.dir => ∀ v : W.dir,
      ∑ i : Fin 4, ∑ k : Fin W.quadCount,
        μ i k * quadPolarForm (W.quads k) (x i).val v.val = 0).card =
      2 ^ Module.finrank (ZMod 2) (LinearMap.ker φ) := by
    have hbij : (univ.filter fun x : Fin 4 → W.dir => ∀ v : W.dir,
        ∑ i : Fin 4, ∑ k : Fin W.quadCount,
          μ i k * quadPolarForm (W.quads k) (x i).val v.val = 0).card =
        Fintype.card (LinearMap.ker φ) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr
        { toFun := fun x => ⟨x.val, LinearMap.mem_ker.mpr (LinearMap.ext x.property)⟩
          invFun := fun x =>
            ⟨x.val, fun v => DFunLike.congr_fun (LinearMap.mem_ker.mp x.property) v⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hbij]
    exact card_submodule_zmod2 (V := LinearMap.ker φ)
  rw [hker_eq, Real.rpow_neg (by positivity), Real.rpow_natCast]
  push_cast
  rw [← pow_mul, mul_comm (Module.finrank (ZMod 2) W.dir) 4]
  calc (2 : ℝ) ^ Module.finrank (ZMod 2) (LinearMap.ker φ)
      = (2 : ℝ) ^ (Module.finrank (ZMod 2) (LinearMap.ker φ) + r) * ((2 : ℝ) ^ r)⁻¹ := by
        rw [pow_add, mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
    _ ≤ (2 : ℝ) ^ (4 * Module.finrank (ZMod 2) W.dir) * ((2 : ℝ) ^ r)⁻¹ := by
        gcongr
        norm_num

/-- Bound on `|Ω_bad|` (Eq. (2829) of Lemma D.11):
`|Ω_bad| ≤ 2 ^ (4 d₂) * |W.dir|⁴ * 2 ^ (-r)` whenever `0 ∈ W` and `W.RankAtLeast r`. -/
theorem card_badCubes_le (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier) {r : ℕ}
    (hr : W.RankAtLeast r) :
    (W.badCubes.card : ℝ) ≤
      (2 : ℝ) ^ (4 * W.quadCount) * ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) *
        (2 : ℝ) ^ (-(r : ℝ)) := by
  classical
  have hstep_dir : ∀ y s, y ∈ W.carrier → y + s ∈ W.carrier → s ∈ W.dir := fun y s hy hys => by
    have h := W.dir.add_mem (W.mem_dir_of_mem_carrier h0 hys) (W.mem_dir_of_mem_carrier h0 hy)
    have heq : y + s + y = s := by
      ext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (y i)
    rwa [heq] at h
  let kerSet : (Fin 4 → Fin W.quadCount → ZMod 2) → Finset (Fin 4 → W.dir) := fun μ =>
    univ.filter fun x => ∀ v : W.dir,
      ∑ i : Fin 4, ∑ k : Fin W.quadCount, μ i k * quadPolarForm (W.quads k) (x i).val v.val = 0
  have hbad_le : W.badCubes.card ≤
      ((univ.erase (0 : Fin 4 → Fin W.quadCount → ZMod 2)).biUnion kerSet).card := by
    refine Finset.card_le_card_of_injOn
      (fun c => fun i : Fin 4 =>
        if hc : c ∈ W.cubes then
          have hc' := (mem_cubes W c).mp hc
          match i with
          | 0 => ⟨c.root, W.mem_dir_of_mem_carrier h0 hc'.left⟩
          | 1 => ⟨c.step1, hstep_dir _ _ hc'.left hc'.right.left⟩
          | 2 => ⟨c.step2, hstep_dir _ _ hc'.left hc'.right.right.left⟩
          | 3 => ⟨c.step3, hstep_dir _ _ hc'.left hc'.right.right.right.left⟩
        else 0)
      (fun c hc => by
        rcases mem_filter.mp hc with ⟨hc_cubes, μ, hμ, hdep⟩
        refine mem_biUnion.mpr ⟨μ, mem_erase.mpr ⟨hμ, mem_univ _⟩,
          mem_filter.mpr ⟨mem_univ _, fun v => ?_⟩⟩
        rw [Fin.sum_univ_four]
        simpa [hc_cubes] using hdep v.val v.property)
      (fun c₁ hc₁ c₂ hc₂ heq => by
        have h1 := (mem_filter.mp hc₁).left
        have h2 := (mem_filter.mp hc₂).left
        have e0 := congrArg Subtype.val (congrFun heq 0)
        have e1 := congrArg Subtype.val (congrFun heq 1)
        have e2 := congrArg Subtype.val (congrFun heq 2)
        have e3 := congrArg Subtype.val (congrFun heq 3)
        simp only [h1, h2, dite_true] at e0 e1 e2 e3
        cases c₁
        cases c₂
        congr)
  calc (W.badCubes.card : ℝ)
      ≤ (((univ.erase (0 : Fin 4 → Fin W.quadCount → ZMod 2)).biUnion kerSet).card : ℝ) := by
        exact_mod_cast hbad_le
    _ ≤ ∑ μ ∈ univ.erase (0 : Fin 4 → Fin W.quadCount → ZMod 2), ((kerSet μ).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _μ ∈ univ.erase (0 : Fin 4 → Fin W.quadCount → ZMod 2),
          ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) * (2 : ℝ) ^ (-(r : ℝ)) :=
        Finset.sum_le_sum fun μ hμ => W.card_polarQuadKer_le hr μ (mem_erase.mp hμ).left
    _ ≤ ∑ _μ : Fin 4 → Fin W.quadCount → ZMod 2,
          ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) * (2 : ℝ) ^ (-(r : ℝ)) :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity
    _ = (2 : ℝ) ^ (4 * W.quadCount) * ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) *
          (2 : ℝ) ^ (-(r : ℝ)) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_fin, Fintype.card_fin, ZMod.card, ← pow_mul, mul_comm W.quadCount 4]
        push_cast
        ring

/-- Two-point bilinear closure helper: if `a, b, s, t ∈ W.dir` satisfy polar vanishing across all
four cross-pairs `(a, b), (a, t), (s, b), (s, t)`, then `(! [a, a + s] i, ![b, b + t] j) ∈ B(W)`
for all `i, j : Fin 2`. -/
private theorem mem_bilinVariety_shift_pair (W : QuadraticVariety n) {a b s t : Fin n → ZMod 2}
    (ha : a ∈ W.dir) (hb : b ∈ W.dir) (hs : s ∈ W.dir) (ht : t ∈ W.dir)
    (hab : ∀ k, quadPolarForm (W.quads k) a b = 0)
    (hat : ∀ k, quadPolarForm (W.quads k) a t = 0)
    (hsb : ∀ k, quadPolarForm (W.quads k) s b = 0)
    (hst : ∀ k, quadPolarForm (W.quads k) s t = 0) :
    ∀ i j : Fin 2, (![a, a + s] i, ![b, b + t] j) ∈ W.bilinVariety := fun i j => by
  rw [mem_bilinVariety]
  fin_cases i <;> fin_cases j
  · exact ⟨ha, hb, hab⟩
  · exact ⟨ha, W.dir.add_mem hb ht, fun k => by
      change quadPolarForm (W.quads k) a (b + t) = 0
      rw [quadPolarForm_add_right (W.quads_deg k), hab k, hat k, add_zero]⟩
  · exact ⟨W.dir.add_mem ha hs, hb, fun k => by
      change quadPolarForm (W.quads k) (a + s) b = 0
      rw [quadPolarForm_add_left (W.quads_deg k), hab k, hsb k, add_zero]⟩
  · exact ⟨W.dir.add_mem ha hs, W.dir.add_mem hb ht, fun k => by
      change quadPolarForm (W.quads k) (a + s) (b + t) = 0
      rw [quadPolarForm_add_left (W.quads_deg k),
        quadPolarForm_add_right (W.quads_deg k) a b t,
        quadPolarForm_add_right (W.quads_deg k) s b t, hab k, hat k, hsb k, hst k]
      simp⟩

/-- Reverse direction of Lemma D.11's 11-equation fibre characterization: solving the 11
quadratic/bilinear equations implies `(x, x+h₁, y, y+h₂, z, z+h₃) ∈ K(W)`. -/
private theorem mem_sextupleSet_of_fibre_eqs (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {c : GowersCube3 n} (hc : c ∈ W.cubes) (x y : W.dir)
    (hx0 : ∀ k, W.quads k x.val + W.rhs k = 0)
    (hy0 : ∀ k, W.quads k y.val + W.rhs k = 0)
    (bxy : ∀ k, quadPolarForm (W.quads k) x.val y.val = 0)
    (bxz : ∀ k, quadPolarForm (W.quads k) x.val (c.root + x.val + y.val) = 0)
    (byz : ∀ k, quadPolarForm (W.quads k) y.val (c.root + x.val + y.val) = 0)
    (bh1y : ∀ k, quadPolarForm (W.quads k) c.step1 y.val = 0)
    (bh1z : ∀ k, quadPolarForm (W.quads k) c.step1 (c.root + x.val + y.val) = 0)
    (bxh2 : ∀ k, quadPolarForm (W.quads k) x.val c.step2 = 0)
    (bh2z : ∀ k, quadPolarForm (W.quads k) c.step2 (c.root + x.val + y.val) = 0)
    (bxh3 : ∀ k, quadPolarForm (W.quads k) x.val c.step3 = 0)
    (byh3 : ∀ k, quadPolarForm (W.quads k) y.val c.step3 = 0) :
    (![x.val, x.val + c.step1], ![y.val, y.val + c.step2],
      ![c.root + x.val + y.val, c.root + x.val + y.val + c.step3]) ∈ W.sextupleSet := by
  let z : Fin n → ZMod 2 := c.root + x.val + y.val
  have h0' := (mem_carrier W 0).mp h0
  rcases (mem_cubes W c).mp hc with ⟨hu, hu1, hu2, hu3, _, _, _, _⟩
  have hu_dir : c.root ∈ W.dir := W.mem_dir_of_mem_carrier h0 hu
  have hstep_dir : ∀ s, c.root + s ∈ W.carrier → s ∈ W.dir := fun s hus => by
    have h := W.dir.add_mem (W.mem_dir_of_mem_carrier h0 hus) hu_dir
    have heq : c.root + s + c.root = s := by
      ext i
      simp only [Pi.add_apply]
      linear_combination CharTwo.add_self_eq_zero (c.root i)
    rwa [heq] at h
  have hh1_dir : c.step1 ∈ W.dir := hstep_dir _ hu1
  have hh2_dir : c.step2 ∈ W.dir := hstep_dir _ hu2
  have hh3_dir : c.step3 ∈ W.dir := hstep_dir _ hu3
  have hz_dir : z ∈ W.dir := W.dir.add_mem (W.dir.add_mem hu_dir x.property) y.property
  have h2z : (2 : ZMod 2) = 0 := by decide
  have hq_u : ∀ k, W.quads k c.root + W.rhs k = 0 := (W.mem_carrier_iff_quads h0 hu_dir).mp hu
  have hz0 : ∀ k, W.quads k z + W.rhs k = 0 := fun k => by
    have h1 := quad_add_eq (W.quads k) c.root (x.val + y.val)
    have h2 := quad_add_eq (W.quads k) x.val y.val
    have h3 : quadPolarForm (W.quads k) c.root (x.val + y.val) = 0 := by
      have hcz : c.root = x.val + y.val + z := by
        ext i
        simp only [z, Pi.add_apply]
        linear_combination -CharTwo.add_self_eq_zero (x.val i) - CharTwo.add_self_eq_zero (y.val i)
      rw [hcz, quadPolarForm_add_left (W.quads_deg k), quadPolarForm_self (W.quads k), zero_add,
        quadPolarForm_add_right (W.quads_deg k), quadPolarForm_symm, bxz k,
        quadPolarForm_symm, byz k, add_zero]
    have hz_eq : z = c.root + (x.val + y.val) := by simp only [z, add_assoc]
    rw [hz_eq, h1, h2, h3, h0'.right k, bxy k]
    linear_combination hq_u k + hx0 k + hy0 k
  have hshift_W : ∀ (a s : Fin n → ZMod 2), a ∈ W.dir → s ∈ W.dir →
      (∀ k, W.quads k a + W.rhs k = 0) → c.root + s ∈ W.carrier →
      (∀ k, quadPolarForm (W.quads k) (c.root + a) s = 0) → a + s ∈ W.carrier :=
    fun a s ha hs haW hus hdiff =>
      (W.mem_carrier_iff_quads h0 (W.dir.add_mem ha hs)).mpr fun k => by
      have hus' := (W.mem_carrier_iff_quads h0 (W.dir.add_mem hu_dir hs)).mp hus k
      rw [quad_add_eq (W.quads k) c.root s, h0'.right k] at hus'
      rw [quad_add_eq (W.quads k) a s, h0'.right k]
      have hpol := hdiff k
      rw [quadPolarForm_add_left (W.quads_deg k)] at hpol
      linear_combination hus' + haW k - hq_u k + hpol - quadPolarForm (W.quads k) c.root s * h2z
  have hx1W : x.val + c.step1 ∈ W.carrier :=
    hshift_W x.val c.step1 x.property hh1_dir hx0 hu1 fun k => by
      have heq : c.root + x.val = y.val + z := by
        ext i
        simp only [z, Pi.add_apply]
        linear_combination -CharTwo.add_self_eq_zero (y.val i)
      rw [heq, quadPolarForm_add_left (W.quads_deg k), quadPolarForm_symm, bh1y k,
        quadPolarForm_symm, bh1z k, add_zero]
  have hy1W : y.val + c.step2 ∈ W.carrier :=
    hshift_W y.val c.step2 y.property hh2_dir hy0 hu2 fun k => by
      have heq : c.root + y.val = x.val + z := by
        ext i
        simp only [z, Pi.add_apply]
        linear_combination -CharTwo.add_self_eq_zero (x.val i)
      rw [heq, quadPolarForm_add_left (W.quads_deg k), bxh2 k, quadPolarForm_symm, bh2z k, add_zero]
  have hz1W : z + c.step3 ∈ W.carrier :=
    hshift_W z c.step3 hz_dir hh3_dir hz0 hu3 fun k => by
      have heq : c.root + z = x.val + y.val := by
        ext i
        simp only [z, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (c.root i)
      rw [heq, quadPolarForm_add_left (W.quads_deg k), bxh3 k, byh3 k, add_zero]
  let cvec : Fin 4 → W.dir
    | 0 => ⟨c.root, hu_dir⟩ | 1 => ⟨c.step1, hh1_dir⟩
    | 2 => ⟨c.step2, hh2_dir⟩ | 3 => ⟨c.step3, hh3_dir⟩
  have h7 := (mem_cubes_iff_seven_eqs W h0 cvec).mp hc
  dsimp only [cvec] at h7
  rw [mem_sextupleSet]
  refine ⟨fun i => match i with | 0 => (W.mem_carrier_iff_quads h0 x.property).mpr hx0 | 1 => hx1W,
    fun j => match j with | 0 => (W.mem_carrier_iff_quads h0 y.property).mpr hy0 | 1 => hy1W,
    fun l => match l with | 0 => (W.mem_carrier_iff_quads h0 hz_dir).mpr hz0 | 1 => hz1W,
    mem_bilinVariety_shift_pair W x.property y.property hh1_dir hh2_dir bxy bxh2 bh1y
      h7.right.right.right.right.left,
    mem_bilinVariety_shift_pair W x.property hz_dir hh1_dir hh3_dir bxz bxh3 bh1z
      h7.right.right.right.right.right.left,
    mem_bilinVariety_shift_pair W y.property hz_dir hh2_dir hh3_dir byz byh3 bh2z
      h7.right.right.right.right.right.right⟩

/-- **Lemma D.11 (`lem:fibre-count`, characterization of fibres)**: for any cube `c ∈ Ω(W)`
(with `0 ∈ W`), membership of `(x, x + h₁, y, y + h₂, z, z + h₃)` (`z = u + x + y`) in `K(W)` is
equivalent to the 11 quadratic/bilinear equations of Eqs. `eq:quadsys`–`eq:bilsys2`. -/
private theorem mem_sextupleSet_fibre_iff (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    {c : GowersCube3 n} (hc : c ∈ W.cubes) (x y : W.dir) :
    (![x.val, x.val + c.step1], ![y.val, y.val + c.step2],
        ![c.root + x.val + y.val, c.root + x.val + y.val + c.step3]) ∈ W.sextupleSet ↔
      (∀ k, W.quads k x.val + W.rhs k = 0) ∧
      (∀ k, W.quads k y.val + W.rhs k = 0) ∧
      (∀ k, quadPolarForm (W.quads k) x.val y.val = 0) ∧
      (∀ k, quadPolarForm (W.quads k) x.val (c.root + x.val + y.val) = 0) ∧
      (∀ k, quadPolarForm (W.quads k) y.val (c.root + x.val + y.val) = 0) ∧
      (∀ k, quadPolarForm (W.quads k) c.step1 y.val = 0) ∧
      (∀ k, quadPolarForm (W.quads k) c.step1 (c.root + x.val + y.val) = 0) ∧
      (∀ k, quadPolarForm (W.quads k) x.val c.step2 = 0) ∧
      (∀ k, quadPolarForm (W.quads k) c.step2 (c.root + x.val + y.val) = 0) ∧
      (∀ k, quadPolarForm (W.quads k) x.val c.step3 = 0) ∧
      (∀ k, quadPolarForm (W.quads k) y.val c.step3 = 0) := by
  constructor
  · intro ht
    rcases (mem_sextupleSet W _ _ _).mp ht with ⟨hx, hy, _, hxy, hxz, hyz⟩
    have hx0 := (W.mem_carrier_iff_quads h0 x.property).mp (hx 0)
    have hy0 := (W.mem_carrier_iff_quads h0 y.property).mp (hy 0)
    have bxy := ((mem_bilinVariety W _ _).mp (hxy 0 0)).right.right
    have bxz := ((mem_bilinVariety W _ _).mp (hxz 0 0)).right.right
    have byz := ((mem_bilinVariety W _ _).mp (hyz 0 0)).right.right
    have bx1y := ((mem_bilinVariety W _ _).mp (hxy 1 0)).right.right
    have bx1z := ((mem_bilinVariety W _ _).mp (hxz 1 0)).right.right
    have bxy1 := ((mem_bilinVariety W _ _).mp (hxy 0 1)).right.right
    have by1z := ((mem_bilinVariety W _ _).mp (hyz 1 0)).right.right
    have bxz1 := ((mem_bilinVariety W _ _).mp (hxz 0 1)).right.right
    have byz1 := ((mem_bilinVariety W _ _).mp (hyz 0 1)).right.right
    simp only [Matrix.cons_val_zero] at bxy bxz byz
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at bx1y bx1z bxy1 by1z bxz1 byz1
    have hshift_l : ∀ (a b d : Fin n → ZMod 2),
        (∀ k, quadPolarForm (W.quads k) a d = 0) →
        (∀ k, quadPolarForm (W.quads k) (a + b) d = 0) →
        ∀ k, quadPolarForm (W.quads k) b d = 0 := fun a b d h1 h2 k => by
      have h := h2 k
      rw [quadPolarForm_add_left (W.quads_deg k), h1 k, zero_add] at h
      exact h
    have hshift_r : ∀ (a b d : Fin n → ZMod 2),
        (∀ k, quadPolarForm (W.quads k) a b = 0) →
        (∀ k, quadPolarForm (W.quads k) a (b + d) = 0) →
        ∀ k, quadPolarForm (W.quads k) a d = 0 := fun a b d h1 h2 k => by
      have h := h2 k
      rw [quadPolarForm_add_right (W.quads_deg k), h1 k, zero_add] at h
      exact h
    exact ⟨hx0, hy0, bxy, bxz, byz, hshift_l _ _ _ bxy bx1y, hshift_l _ _ _ bxz bx1z,
      hshift_r _ _ _ bxy bxy1, hshift_l _ _ _ byz by1z,
      hshift_r _ _ _ bxz bxz1, hshift_r _ _ _ byz byz1⟩
  · rintro ⟨hx0, hy0, bxy, bxz, byz, bh1y, bh1z, bxh2, bh2z, bxh3, byh3⟩
    exact mem_sextupleSet_of_fibre_eqs W h0 hc x y
      hx0 hy0 bxy bxz byz bh1y bh1z bxh2 bh2z bxh3 byh3

/-- The 11-equation residual system `fibreEqs W c xy` characterizing the fibre `Ψ⁻¹(c) ∩ K(W)`. -/
private def fibreEqs (W : QuadraticVariety n) (c : GowersCube3 n) (xy : Fin 2 → W.dir) :
    Fin 11 → Fin W.quadCount → ZMod 2
  | 0 => fun k => W.quads k (xy 0).val + W.rhs k
  | 1 => fun k => W.quads k (xy 1).val + W.rhs k
  | 2 => fun k => quadPolarForm (W.quads k) (xy 0).val (xy 1).val
  | 3 => fun k => quadPolarForm (W.quads k) (xy 0).val (c.root + (xy 0).val + (xy 1).val)
  | 4 => fun k => quadPolarForm (W.quads k) (xy 1).val (c.root + (xy 0).val + (xy 1).val)
  | 5 => fun k => quadPolarForm (W.quads k) c.step1 (xy 1).val
  | 6 => fun k => quadPolarForm (W.quads k) c.step1 (c.root + (xy 0).val + (xy 1).val)
  | 7 => fun k => quadPolarForm (W.quads k) (xy 0).val c.step2
  | 8 => fun k => quadPolarForm (W.quads k) c.step2 (c.root + (xy 0).val + (xy 1).val)
  | 9 => fun k => quadPolarForm (W.quads k) (xy 0).val c.step3
  | 10 => fun k => quadPolarForm (W.quads k) (xy 1).val c.step3

/-- Bijection equating the fibre `|Ψ⁻¹(c) ∩ K(W)|` with pairs `(x, y) ∈ (W.dir)²` whose
reconstructed sextuple lies in `K(W)`. -/
private theorem card_fibre_eq_card_pair_filter (W : QuadraticVariety n) [Fintype W.dir]
    (h0 : 0 ∈ W.carrier) (c : GowersCube3 n)
    [DecidablePred fun xy : Fin 2 → W.dir =>
      (![(xy 0).val, (xy 0).val + c.step1], ![(xy 1).val, (xy 1).val + c.step2],
        ![c.root + (xy 0).val + (xy 1).val,
          c.root + (xy 0).val + (xy 1).val + c.step3]) ∈ W.sextupleSet] :
    (W.sextupleSet.filter fun t => cubeParamMap t = c).card =
      (univ.filter fun xy : Fin 2 → W.dir =>
        (![(xy 0).val, (xy 0).val + c.step1], ![(xy 1).val, (xy 1).val + c.step2],
          ![c.root + (xy 0).val + (xy 1).val,
            c.root + (xy 0).val + (xy 1).val + c.step3]) ∈ W.sextupleSet).card := by
  classical
  refine Finset.card_bij
    (fun t ht => by
      rcases t with ⟨x, y, z⟩
      have hts := (mem_sextupleSet W x y z).mp (mem_filter.mp ht).left
      exact ![⟨x 0, W.mem_dir_of_mem_carrier h0 (hts.left 0)⟩,
        ⟨y 0, W.mem_dir_of_mem_carrier h0 (hts.right.left 0)⟩])
    (fun t ht => by
      rcases t with ⟨x, y, z⟩
      rcases mem_filter.mp ht with ⟨hts, hΨ⟩
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have hr := congrArg GowersCube3.root hΨ
      have hs1 := congrArg GowersCube3.step1 hΨ
      have hs2 := congrArg GowersCube3.step2 hΨ
      have hs3 := congrArg GowersCube3.step3 hΨ
      have hz0 : c.root + x 0 + y 0 = z 0 := by
        rw [← hr]
        ext i
        simp only [cubeParamMap, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (x 0 i) + CharTwo.add_self_eq_zero (y 0 i)
      have hx1 : x 0 + c.step1 = x 1 := by
        rw [← hs1]
        ext i
        simp only [cubeParamMap, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (x 0 i)
      have hy1 : y 0 + c.step2 = y 1 := by
        rw [← hs2]
        ext i
        simp only [cubeParamMap, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (y 0 i)
      have hz1 : c.root + x 0 + y 0 + c.step3 = z 1 := by
        rw [hz0, ← hs3]
        ext i
        simp only [cubeParamMap, Pi.add_apply]
        linear_combination CharTwo.add_self_eq_zero (z 0 i)
      have hteq : (![x 0, x 0 + c.step1], ![y 0, y 0 + c.step2],
          ![c.root + x 0 + y 0, c.root + x 0 + y 0 + c.step3]) = (x, y, z) :=
        Prod.ext (funext fun i => match i with | 0 => rfl | 1 => hx1)
          (Prod.ext (funext fun i => match i with | 0 => rfl | 1 => hy1)
            (funext fun i => match i with | 0 => hz0 | 1 => hz1))
      simpa [hteq] using hts)
    (fun t₁ ht₁ t₂ ht₂ h =>
      eq_of_cubeParamMap_eq (congrArg Subtype.val (congrFun h 0))
        (congrArg Subtype.val (congrFun h 1))
        ((mem_filter.mp ht₁).right.trans (mem_filter.mp ht₂).right.symm))
    (fun xy hxy => ⟨(![(xy 0).val, (xy 0).val + c.step1], ![(xy 1).val, (xy 1).val + c.step2],
        ![c.root + (xy 0).val + (xy 1).val, c.root + (xy 0).val + (xy 1).val + c.step3]),
      mem_filter.mpr ⟨(mem_filter.mp hxy).right, by
        cases c
        simp only [cubeParamMap, Matrix.cons_val_zero, Matrix.cons_val_one]
        congr 1
        · ext i
          simp only [Pi.add_apply]
          linear_combination CharTwo.add_self_eq_zero ((xy 0).val i) +
            CharTwo.add_self_eq_zero ((xy 1).val i)
        · ext i
          simp only [Pi.add_apply]
          linear_combination CharTwo.add_self_eq_zero ((xy 0).val i)
        · ext i
          simp only [Pi.add_apply]
          linear_combination CharTwo.add_self_eq_zero ((xy 1).val i)
        · ext i
          simp only [Pi.add_apply]
          linear_combination CharTwo.add_self_eq_zero (_ + (xy 0).val i + (xy 1).val i)⟩,
      funext fun i => by fin_cases i <;> rfl⟩)

/-- Character-sum representation of `|Ψ⁻¹(c) ∩ K(W)| / |W.dir|²` via `fibreEqs`. -/
private theorem card_fibre_div_eq_expect (W : QuadraticVariety n) [Fintype W.dir]
    (h0 : 0 ∈ W.carrier) {c : GowersCube3 n} (hc : c ∈ W.cubes) :
    (((W.sextupleSet.filter fun t => cubeParamMap t = c).card : ℝ) /
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) : ℂ) =
    𝔼 α : Fin 11 → Fin W.quadCount → ZMod 2, 𝔼 xy : Fin 2 → W.dir,
      zmod2SignC (∑ a : Fin 11, ∑ k : Fin W.quadCount, α a k * fibreEqs W c xy a k) := by
  classical
  rw [card_fibre_eq_card_pair_filter W h0 c]
  refine card_filter_dir_div_eq_expect W (fibreEqs W c) _ fun xy => ?_
  rw [mem_sextupleSet_fibre_iff W h0 hc (xy 0) (xy 1)]
  exact ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7, h 8, h 9, h 10⟩,
    fun ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ a => by fin_cases a <;> assumption⟩

/-- Algebraic decomposition of a linear combination of the 11 fibre equations into a 2-block
quadratic polynomial `blockQuadPoly`, a linear functional `L`, and a constant `c0`. -/
private theorem fibreEqs_linComb_eq_blockQuadPoly (W : QuadraticVariety n) (c : GowersCube3 n)
    (α : Fin 11 → Fin W.quadCount → ZMod 2) :
    let cDiag : Fin 2 → Fin W.quadCount → ZMod 2 := ![α 0, α 1]
    let cOff : Fin 2 → Fin 2 → Fin W.quadCount → ZMod 2 :=
      fun i j => if i = 0 ∧ j = 1 then α 2 + α 3 + α 4 else 0
    ∃ (L : (Fin 2 → W.dir) →ₗ[ZMod 2] ZMod 2) (c0 : ZMod 2),
      (∀ v : W.dir,
        L ![v, 0] =
          (∑ k, α 3 k * quadPolarForm (W.quads k) c.root v.val) +
          (∑ k, α 6 k * quadPolarForm (W.quads k) c.step1 v.val) +
          (∑ k, (α 7 k + α 8 k) * quadPolarForm (W.quads k) c.step2 v.val) +
          (∑ k, α 9 k * quadPolarForm (W.quads k) c.step3 v.val)) ∧
      (∀ v : W.dir,
        L ![0, v] =
          (∑ k, α 4 k * quadPolarForm (W.quads k) c.root v.val) +
          (∑ k, (α 5 k + α 6 k) * quadPolarForm (W.quads k) c.step1 v.val) +
          (∑ k, α 8 k * quadPolarForm (W.quads k) c.step2 v.val) +
          (∑ k, α 10 k * quadPolarForm (W.quads k) c.step3 v.val)) ∧
      ∀ xy : Fin 2 → W.dir,
        (∑ a : Fin 11, ∑ k : Fin W.quadCount, α a k * fibreEqs W c xy a k) =
          blockQuadPoly W.dir W.quads cDiag cOff xy + L xy + c0 := by
  intro cDiag cOff
  have hz0 : ∀ k v, quadPolarForm (W.quads k) v 0 = 0 := fun k v => by
    rw [quadPolarForm_symm]
    exact isAltSymBilin_zero_left (quadPolarForm_isAltSymBilin (W.quads_deg k)) v
  let Lx : W.dir →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x =>
        (∑ k, α 3 k * quadPolarForm (W.quads k) c.root x.val) +
        (∑ k, α 6 k * quadPolarForm (W.quads k) c.step1 x.val) +
        (∑ k, (α 7 k + α 8 k) * quadPolarForm (W.quads k) c.step2 x.val) +
        (∑ k, α 9 k * quadPolarForm (W.quads k) c.step3 x.val)
      map_add' := fun u v => by
        simp only [Submodule.coe_add, quadPolarForm_add_right (W.quads_deg _), mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun a u => by rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp [hz0] }
  let Ly : W.dir →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun y =>
        (∑ k, α 4 k * quadPolarForm (W.quads k) c.root y.val) +
        (∑ k, (α 5 k + α 6 k) * quadPolarForm (W.quads k) c.step1 y.val) +
        (∑ k, α 8 k * quadPolarForm (W.quads k) c.step2 y.val) +
        (∑ k, α 10 k * quadPolarForm (W.quads k) c.step3 y.val)
      map_add' := fun u v => by
        simp only [Submodule.coe_add, quadPolarForm_add_right (W.quads_deg _), mul_add,
          Finset.sum_add_distrib]
        ring
      map_smul' := fun a u => by rcases ZMod.eq_zero_or_one a with rfl | rfl <;> simp [hz0] }
  let L : (Fin 2 → W.dir) →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun xy => Lx (xy 0) + Ly (xy 1)
      map_add' := fun a b => by
        simp only [Pi.add_apply, map_add]
        ring
      map_smul' := fun s a => by
        simp only [Pi.smul_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  let c0 : ZMod 2 :=
    (∑ k, α 0 k * W.rhs k) + (∑ k, α 1 k * W.rhs k) +
    (∑ k, α 6 k * quadPolarForm (W.quads k) c.step1 c.root) +
    (∑ k, α 8 k * quadPolarForm (W.quads k) c.step2 c.root)
  refine ⟨L, c0, fun v => by simp [L, Lx], fun v => by simp [L, Ly], fun xy => ?_⟩
  have hlt0 : (univ.filter fun j : Fin 2 => (0 : Fin 2) < j) = {1} := by decide
  have hlt1 : (univ.filter fun j : Fin 2 => (1 : Fin 2) < j) = ∅ := by decide
  have h11 : ∀ f : Fin 11 → ZMod 2, (∑ a : Fin 11, f a) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := fun f => by
    simp [Fin.sum_univ_succ]
    ring
  have hpol3 : ∀ k, quadPolarForm (W.quads k) (xy 0).val (c.root + (xy 0).val + (xy 1).val) =
      quadPolarForm (W.quads k) c.root (xy 0).val +
        quadPolarForm (W.quads k) (xy 0).val (xy 1).val := fun k => by
    rw [quadPolarForm_add_right (W.quads_deg k), quadPolarForm_add_right (W.quads_deg k),
      quadPolarForm_self (W.quads k), add_zero, quadPolarForm_symm (W.quads k) _ c.root]
  have hpol4 : ∀ k, quadPolarForm (W.quads k) (xy 1).val (c.root + (xy 0).val + (xy 1).val) =
      quadPolarForm (W.quads k) c.root (xy 1).val +
        quadPolarForm (W.quads k) (xy 0).val (xy 1).val := fun k => by
    rw [quadPolarForm_add_right (W.quads_deg k), quadPolarForm_add_right (W.quads_deg k),
      quadPolarForm_self (W.quads k), add_zero, quadPolarForm_symm (W.quads k) _ c.root,
      quadPolarForm_symm (W.quads k) (xy 1).val (xy 0).val]
  have hpol6 : ∀ k, quadPolarForm (W.quads k) c.step1 (c.root + (xy 0).val + (xy 1).val) =
      quadPolarForm (W.quads k) c.step1 c.root + quadPolarForm (W.quads k) c.step1 (xy 0).val +
      quadPolarForm (W.quads k) c.step1 (xy 1).val := fun k => by
    rw [quadPolarForm_add_right (W.quads_deg k), quadPolarForm_add_right (W.quads_deg k)]
  have hpol8 : ∀ k, quadPolarForm (W.quads k) c.step2 (c.root + (xy 0).val + (xy 1).val) =
      quadPolarForm (W.quads k) c.step2 c.root + quadPolarForm (W.quads k) c.step2 (xy 0).val +
      quadPolarForm (W.quads k) c.step2 (xy 1).val := fun k => by
    rw [quadPolarForm_add_right (W.quads_deg k), quadPolarForm_add_right (W.quads_deg k)]
  simp only [h11, fibreEqs, hpol3, hpol4, hpol6, hpol8,
    quadPolarForm_symm (W.quads _) (xy 0).val c.step2,
    quadPolarForm_symm (W.quads _) (xy 0).val c.step3,
    quadPolarForm_symm (W.quads _) (xy 1).val c.step3,
    blockQuadPoly, Fin.sum_univ_two, hlt0, hlt1, Finset.sum_singleton, Finset.sum_empty,
    add_zero, cDiag, cOff, L, Lx, Ly, c0, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, and_self, ite_true, Pi.add_apply,
    mul_add, add_mul, Finset.sum_add_distrib]
  ring

/-- Every nonzero character `α ≠ 0` of `fibreEqs W c` on a good cube `c ∈ Ω(W) \ Ω_bad` has bias
at most `2 ^ (-r / 2)`. -/
private theorem norm_expect_fibreEqs_le (W : QuadraticVariety n) [Fintype W.dir] {r : ℕ}
    (hr : W.RankAtLeast r) {c : GowersCube3 n} (hc : c ∈ W.cubes) (hgood : c ∉ W.badCubes)
    (α : Fin 11 → Fin W.quadCount → ZMod 2) (hα : α ≠ 0) :
    ‖𝔼 xy : Fin 2 → W.dir,
      zmod2SignC (∑ a : Fin 11, ∑ k : Fin W.quadCount, α a k * fibreEqs W c xy a k)‖ ≤
      (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  have hnot_dep : ∀ μ : Fin 4 → Fin W.quadCount → ZMod 2,
      (∀ v ∈ W.dir,
        (∑ k, μ 0 k * quadPolarForm (W.quads k) c.root v) +
        (∑ k, μ 1 k * quadPolarForm (W.quads k) c.step1 v) +
        (∑ k, μ 2 k * quadPolarForm (W.quads k) c.step2 v) +
        (∑ k, μ 3 k * quadPolarForm (W.quads k) c.step3 v) = 0) → μ = 0 := fun μ hdep => by
    by_contra hne
    exact hgood (mem_filter.mpr ⟨hc, μ, hne, hdep⟩)
  let cDiag : Fin 2 → Fin W.quadCount → ZMod 2 := ![α 0, α 1]
  let cOff : Fin 2 → Fin 2 → Fin W.quadCount → ZMod 2 :=
    fun i j => if i = 0 ∧ j = 1 then α 2 + α 3 + α 4 else 0
  obtain ⟨L, c0, hLx, hLy, hPeq⟩ := fibreEqs_linComb_eq_blockQuadPoly W c α
  change ∀ xy : Fin 2 → W.dir,
    (∑ a : Fin 11, ∑ k : Fin W.quadCount, α a k * fibreEqs W c xy a k) =
      blockQuadPoly W.dir W.quads cDiag cOff xy + L xy + c0 at hPeq
  by_cases hnz : (∃ i, cDiag i ≠ 0) ∨ (∃ i j, i < j ∧ cOff i j ≠ 0)
  · simpa only [hPeq] using norm_expect_block_quad_phase_le W.dir W.quads W.quads_deg hr
      cDiag cOff hnz L c0
  · push Not at hnz
    have hα0 : α 0 = 0 := hnz.left 0
    have hα1 : α 1 = 0 := hnz.left 1
    have hα234 : α 2 + α 3 + α 4 = 0 := by simpa [cOff] using hnz.right 0 1 (by decide)
    have hblk0 : ∀ xy : Fin 2 → W.dir, blockQuadPoly W.dir W.quads cDiag cOff xy = 0 := fun xy => by
      simp [blockQuadPoly, hnz.left, cOff, hα234]
    have hL_nz : L ≠ 0 := by
      intro hL0
      let μx : Fin 4 → Fin W.quadCount → ZMod 2
        | 0 => α 3 | 1 => α 6 | 2 => α 7 + α 8 | 3 => α 9
      let μy : Fin 4 → Fin W.quadCount → ZMod 2
        | 0 => α 4 | 1 => α 5 + α 6 | 2 => α 8 | 3 => α 10
      have hμx := hnot_dep μx fun v hv => by
        have h := DFunLike.congr_fun hL0 ![⟨v, hv⟩, 0]
        rw [hLx ⟨v, hv⟩] at h
        simpa [μx] using h
      have hμy := hnot_dep μy fun v hv => by
        have h := DFunLike.congr_fun hL0 ![0, ⟨v, hv⟩]
        rw [hLy ⟨v, hv⟩] at h
        simpa [μy] using h
      have hα3 : α 3 = 0 := congrFun hμx 0
      have hα6 : α 6 = 0 := congrFun hμx 1
      have hα78 : α 7 + α 8 = 0 := congrFun hμx 2
      have hα9 : α 9 = 0 := congrFun hμx 3
      have hα4 : α 4 = 0 := congrFun hμy 0
      have hα56 : α 5 + α 6 = 0 := congrFun hμy 1
      have hα8 : α 8 = 0 := congrFun hμy 2
      have hα10 : α 10 = 0 := congrFun hμy 3
      have hα2 : α 2 = 0 := by simpa [hα3, hα4] using hα234
      have hα5 : α 5 = 0 := by simpa [hα6] using hα56
      have hα7 : α 7 = 0 := by simpa [hα8] using hα78
      exact hα (funext fun a => by fin_cases a <;> assumption)
    have hzero : (𝔼 xy : Fin 2 → W.dir,
        zmod2SignC (∑ a : Fin 11, ∑ k : Fin W.quadCount, α a k * fibreEqs W c xy a k)) = 0 := by
      simp_rw [hPeq, hblk0, zero_add, zmod2SignC_add, ← Finset.expect_mul,
        expect_zmod2SignC_linearMap_of_ne_zero hL_nz, zero_mul]
    rw [hzero, norm_zero]
    positivity

/-- **Lemma D.11 (`lem:fibre-count`, good-fibre uniformity)**: for every good cube
`c ∈ Ω(W) \ Ω_bad`, `|(|Ψ⁻¹(c) ∩ K(W)| / |W.dir|²) - 2 ^ (-11 d₂)| ≤ 2 ^ (-r / 2)`. -/
theorem card_fibre_good_sub_le (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier) {r : ℕ}
    (hr : W.RankAtLeast r) {c : GowersCube3 n} (hc : c ∈ W.cubes) (hgood : c ∉ W.badCubes) :
    |((W.sextupleSet.filter fun t => cubeParamMap t = c).card : ℝ) /
        ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) -
      (2 : ℝ) ^ (-(11 * (W.quadCount : ℝ)))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let P : (Fin 11 → Fin W.quadCount → ZMod 2) → (Fin 2 → W.dir) → ZMod 2 := fun α xy =>
    ∑ a : Fin 11, ∑ k : Fin W.quadCount, α a k * fibreEqs W c xy a k
  have hzero_term : (𝔼 xy : Fin 2 → W.dir, zmod2SignC (P 0 xy)) = 1 := by simp [P]
  have hcard : ((Fintype.card (Fin 11 → Fin W.quadCount → ZMod 2) : ℂ))⁻¹ =
      (((2 : ℝ) ^ (-(11 * (W.quadCount : ℝ))) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    congr 1
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ZMod.card,
      ← pow_mul, mul_comm W.quadCount 11, Real.rpow_neg (by positivity),
      show (11 * (W.quadCount : ℝ)) = ((11 * W.quadCount : ℕ) : ℝ) by push_cast; rfl,
      Real.rpow_natCast]
    push_cast
    rfl
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_pow, card_fibre_div_eq_expect W h0 hc]
  have hdiff :
      (𝔼 α : Fin 11 → Fin W.quadCount → ZMod 2, 𝔼 xy : Fin 2 → W.dir, zmod2SignC (P α xy)) -
        (((2 : ℝ) ^ (-(11 * (W.quadCount : ℝ))) : ℝ) : ℂ) =
      (Fintype.card (Fin 11 → Fin W.quadCount → ZMod 2) : ℂ)⁻¹ *
        ∑ α ∈ univ.erase 0, 𝔼 xy : Fin 2 → W.dir, zmod2SignC (P α xy) := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
      ← Finset.add_sum_erase _ _ (mem_univ 0), hzero_term, mul_add, mul_one, ← hcard]
    ring
  have hP_def : ∀ α xy, (∑ a : Fin 11, ∑ k : Fin W.quadCount, α a k * fibreEqs W c xy a k) =
      P α xy := fun _ _ => rfl
  simp_rw [hP_def]
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α hα =>
    W.norm_expect_fibreEqs_le hr hc hgood α (mem_erase.mp hα).left) (by positivity)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have hle1 : ((Fintype.card (Fin 11 → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
      ((univ.erase (0 : Fin 11 → Fin W.quadCount → ZMod 2)).card : ℝ) ≤ 1 := by
    rw [inv_mul_le_one₀ (Nat.cast_pos.mpr Fintype.card_pos)]
    exact_mod_cast (Finset.card_erase_le (s := (univ : Finset (Fin 11 → Fin W.quadCount → ZMod 2))))
  calc _ = (((Fintype.card (Fin 11 → Fin W.quadCount → ZMod 2) : ℝ))⁻¹ *
          ((univ.erase (0 : Fin 11 → Fin W.quadCount → ZMod 2)).card : ℝ)) *
          (2 : ℝ) ^ (-(r : ℝ) / 2) := by ring
    _ ≤ 1 * (2 : ℝ) ^ (-(r : ℝ) / 2) := mul_le_mul_of_nonneg_right hle1 (by positivity)
    _ = (2 : ℝ) ^ (-(r : ℝ) / 2) := one_mul _

/-- **Lemma D.11 (`lem:fibre-count`, worst-case fibre upper bound)**: for every `c ∈ Ω(W)`,
`|Ψ⁻¹(c) ∩ K(W)| ≤ |B(W) ∩ (W × W)|`. -/
theorem card_fibre_le_bilinVariety_inter (W : QuadraticVariety n) (c : GowersCube3 n) :
    (W.sextupleSet.filter fun t => cubeParamMap t = c).card ≤
      (W.bilinVariety.filter fun p => p.fst ∈ W.carrier ∧ p.snd ∈ W.carrier).card := by
  refine Finset.card_le_card_of_injOn (fun t => (t.fst 0, t.snd.fst 0))
    (fun t ht => by
      rcases t with ⟨x, y, z⟩
      have hts := (mem_sextupleSet W x y z).mp (mem_filter.mp ht).left
      exact mem_filter.mpr ⟨hts.right.right.right.left 0 0, hts.left 0, hts.right.left 0⟩)
    (fun t₁ ht₁ t₂ ht₂ h =>
      eq_of_cubeParamMap_eq (congrArg Prod.fst h) (congrArg Prod.snd h)
        ((mem_filter.mp ht₁).right.trans (mem_filter.mp ht₂).right.symm))

end QuadraticVariety

/-! ### Moment Counts `M₁₃`, `M₂₃`, Local `U³(W)` Identity, and Rooted Expectation `Φ_W` -/

/-- Five-equation residual system characterizing
`M₁₃ = {(a, c₀, c₁) ∈ W³ : (a, c₀), (a, c₁) ∈ B(W)}`. -/
private def moment13Eqs {n : ℕ} (W : QuadraticVariety n) (x : Fin 3 → W.dir) :
    Fin 5 → Fin W.quadCount → ZMod 2
  | 0 => fun k => W.quads k (x 0).val + W.rhs k
  | 1 => fun k => W.quads k (x 1).val + W.rhs k
  | 2 => fun k => W.quads k (x 2).val + W.rhs k
  | 3 => fun k => quadPolarForm (W.quads k) (x 0).val (x 1).val
  | 4 => fun k => quadPolarForm (W.quads k) (x 0).val (x 2).val

/-- Character-sum representation of the normalized moment count `M₁₃`. -/
private theorem card_moment13_div_eq_expect {n : ℕ} (W : QuadraticVariety n) [Fintype W.dir]
    (h0 : 0 ∈ W.carrier) :
    ((((univ : Finset (W.carrier × W.carrier × W.carrier)).filter fun (a, c₀, c₁) =>
        (a.val, c₀.val) ∈ W.bilinVariety ∧ (a.val, c₁.val) ∈ W.bilinVariety).card : ℝ) /
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 3) : ℂ) =
    𝔼 c : Fin 5 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 3 → W.dir,
      zmod2SignC (∑ a : Fin 5, ∑ k : Fin W.quadCount, c a k * moment13Eqs W x a k) := by
  classical
  have hbij : ((univ : Finset (W.carrier × W.carrier × W.carrier)).filter fun (a, c₀, c₁) =>
        (a.val, c₀.val) ∈ W.bilinVariety ∧ (a.val, c₁.val) ∈ W.bilinVariety).card =
      (univ.filter fun x : Fin 3 → W.dir =>
        (x 0).val ∈ W.carrier ∧ (x 1).val ∈ W.carrier ∧ (x 2).val ∈ W.carrier ∧
        ((x 0).val, (x 1).val) ∈ W.bilinVariety ∧ ((x 0).val, (x 2).val) ∈ W.bilinVariety).card :=
    Finset.card_bij
      (fun t _ => ![⟨t.fst.val, W.mem_dir_of_mem_carrier h0 t.fst.property⟩,
                    ⟨t.snd.fst.val, W.mem_dir_of_mem_carrier h0 t.snd.fst.property⟩,
                    ⟨t.snd.snd.val, W.mem_dir_of_mem_carrier h0 t.snd.snd.property⟩])
      (fun t ht => by
        rcases (mem_filter.mp ht).right with ⟨b1, b2⟩
        exact mem_filter.mpr
          ⟨mem_univ _, t.fst.property, t.snd.fst.property, t.snd.snd.property, b1, b2⟩)
      (fun _ _ _ _ h => Prod.ext (Subtype.ext (congrArg (fun f => (f 0).val) h))
        (Prod.ext (Subtype.ext (congrArg (fun f => (f 1).val) h))
          (Subtype.ext (congrArg (fun f => (f 2).val) h))))
      (fun x hx => by
        rcases (mem_filter.mp hx).right with ⟨h1, h2, h3, b1, b2⟩
        exact ⟨(⟨(x 0).val, h1⟩, ⟨(x 1).val, h2⟩, ⟨(x 2).val, h3⟩),
          mem_filter.mpr ⟨mem_univ _, b1, b2⟩, funext fun i => by fin_cases i <;> rfl⟩)
  rw [hbij]
  refine QuadraticVariety.card_filter_dir_div_eq_expect W (moment13Eqs W) _ fun x => ?_
  rw [W.mem_carrier_iff_quads h0 (x 0).property, W.mem_carrier_iff_quads h0 (x 1).property,
    W.mem_carrier_iff_quads h0 (x 2).property,
    QuadraticVariety.mem_bilinVariety, QuadraticVariety.mem_bilinVariety]
  simp only [(x 0).property, (x 1).property, (x 2).property, true_and]
  exact ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4⟩,
    fun ⟨h1, h2, h3, b12, b13⟩ a => by fin_cases a <;> assumption⟩

/-- Moment count `M₁₃` of Eq. (2896): `|{(a, c₀, c₁) ∈ W³ : (a, c₀), (a, c₁) ∈ B(W)}| / |V|³`
is within `2 ^ (-r / 2)` of `2 ^ (-5 d₂)`. -/
theorem card_moment13_sub_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) :
    |(((univ : Finset (W.carrier × W.carrier × W.carrier)).filter fun (a, c₀, c₁) =>
        (a.val, c₀.val) ∈ W.bilinVariety ∧ (a.val, c₁.val) ∈ W.bilinVariety).card : ℝ) /
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 3) -
      (2 : ℝ) ^ (-(5 * (W.quadCount : ℝ)))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let P : (Fin 5 → Fin W.quadCount → ZMod 2) → (Fin 3 → W.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin 5, ∑ k : Fin W.quadCount, c a k * moment13Eqs W x a k
  have hsys := QuadraticVariety.norm_expect_block_system_sub_le (s := 5) (m := 3) W hr P
    (fun _ => by simp [P]) (fun c hc => by
      let cOff : Fin 3 → Fin 3 → Fin W.quadCount → ZMod 2 := fun i j =>
        if i = 0 ∧ j = 1 then c 3 else if i = 0 ∧ j = 2 then c 4 else 0
      refine ⟨![c 0, c 1, c 2], cOff, 0,
        (∑ k, c 0 k * W.rhs k) + (∑ k, c 1 k * W.rhs k) + (∑ k, c 2 k * W.rhs k), ?_, fun x => ?_⟩
      · by_cases h0c : c 0 ≠ 0
        · exact Or.inl ⟨0, h0c⟩
        · by_cases h1c : c 1 ≠ 0
          · exact Or.inl ⟨1, h1c⟩
          · by_cases h2c : c 2 ≠ 0
            · exact Or.inl ⟨2, h2c⟩
            · by_cases h3c : c 3 ≠ 0
              · exact Or.inr ⟨0, 1, by decide, by simp [cOff, h3c]⟩
              · push Not at h0c h1c h2c h3c
                have h4c : c 4 ≠ 0 := fun h4 => hc (funext fun i => by fin_cases i <;> assumption)
                exact Or.inr ⟨0, 2, by decide, by simpa [cOff] using h4c⟩
      · have hf0 : (univ.filter fun j : Fin 3 => (0 : Fin 3) < j) = {1, 2} := by decide
        have hf1 : (univ.filter fun j : Fin 3 => (1 : Fin 3) < j) = {2} := by decide
        have hf2 : (univ.filter fun j : Fin 3 => (2 : Fin 3) < j) = ∅ := by decide
        have hsum5 : ∀ f : Fin 5 → ZMod 2, (∑ a : Fin 5, f a) =
            f 0 + f 1 + f 2 + f 3 + f 4 := fun f => by rw [Fin.sum_univ_five]
        have hc0 : (![c 0, c 1, c 2] : Fin 3 → Fin W.quadCount → ZMod 2) 0 = c 0 := rfl
        have hc1 : (![c 0, c 1, c 2] : Fin 3 → Fin W.quadCount → ZMod 2) 1 = c 1 := rfl
        have hc2 : (![c 0, c 1, c 2] : Fin 3 → Fin W.quadCount → ZMod 2) 2 = c 2 := rfl
        simp only [P, hsum5, moment13Eqs, blockQuadPoly, Fin.sum_univ_three, hc0, hc1, hc2,
          hf0, hf1, hf2, LinearMap.zero_apply, add_zero, Finset.sum_insert, Finset.mem_singleton,
          Fin.reduceEq, not_false_eq_true, Finset.sum_singleton, cOff,
          true_and, false_and, ite_true, ite_false, Pi.zero_apply, zero_mul, sum_const_zero,
          mul_add, Finset.sum_add_distrib]
        ring)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_pow, card_moment13_div_eq_expect W h0]
  simpa [P] using hsys

/-- Eight-equation residual system characterizing `M₂₃`. -/
private def moment23Eqs {n : ℕ} (W : QuadraticVariety n) (x : Fin 4 → W.dir) :
    Fin 8 → Fin W.quadCount → ZMod 2
  | 0 => fun k => W.quads k (x 0).val + W.rhs k
  | 1 => fun k => W.quads k (x 1).val + W.rhs k
  | 2 => fun k => W.quads k (x 2).val + W.rhs k
  | 3 => fun k => W.quads k (x 3).val + W.rhs k
  | 4 => fun k => quadPolarForm (W.quads k) (x 0).val (x 2).val
  | 5 => fun k => quadPolarForm (W.quads k) (x 0).val (x 3).val
  | 6 => fun k => quadPolarForm (W.quads k) (x 1).val (x 2).val
  | 7 => fun k => quadPolarForm (W.quads k) (x 1).val (x 3).val

/-- Character-sum representation of the normalized moment count `M₂₃`. -/
private theorem card_moment23_div_eq_expect {n : ℕ} (W : QuadraticVariety n) [Fintype W.dir]
    (h0 : 0 ∈ W.carrier) :
    ((((univ : Finset ((W.carrier × W.carrier) × (W.carrier × W.carrier))).filter
        fun ((b₀, b₁), (c₀, c₁)) =>
        (b₀.val, c₀.val) ∈ W.bilinVariety ∧ (b₀.val, c₁.val) ∈ W.bilinVariety ∧
        (b₁.val, c₀.val) ∈ W.bilinVariety ∧ (b₁.val, c₁.val) ∈ W.bilinVariety).card : ℝ) /
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) : ℂ) =
    𝔼 c : Fin 8 → Fin W.quadCount → ZMod 2, 𝔼 x : Fin 4 → W.dir,
      zmod2SignC (∑ a : Fin 8, ∑ k : Fin W.quadCount, c a k * moment23Eqs W x a k) := by
  classical
  have hbij : ((univ : Finset ((W.carrier × W.carrier) × (W.carrier × W.carrier))).filter
        fun ((b₀, b₁), (c₀, c₁)) =>
        (b₀.val, c₀.val) ∈ W.bilinVariety ∧ (b₀.val, c₁.val) ∈ W.bilinVariety ∧
        (b₁.val, c₀.val) ∈ W.bilinVariety ∧ (b₁.val, c₁.val) ∈ W.bilinVariety).card =
      (univ.filter fun x : Fin 4 → W.dir =>
        (x 0).val ∈ W.carrier ∧ (x 1).val ∈ W.carrier ∧ (x 2).val ∈ W.carrier ∧
        (x 3).val ∈ W.carrier ∧
        ((x 0).val, (x 2).val) ∈ W.bilinVariety ∧ ((x 0).val, (x 3).val) ∈ W.bilinVariety ∧
        ((x 1).val, (x 2).val) ∈ W.bilinVariety ∧ ((x 1).val, (x 3).val) ∈ W.bilinVariety).card :=
    Finset.card_bij
      (fun t _ => ![⟨t.fst.fst.val, W.mem_dir_of_mem_carrier h0 t.fst.fst.property⟩,
                    ⟨t.fst.snd.val, W.mem_dir_of_mem_carrier h0 t.fst.snd.property⟩,
                    ⟨t.snd.fst.val, W.mem_dir_of_mem_carrier h0 t.snd.fst.property⟩,
                    ⟨t.snd.snd.val, W.mem_dir_of_mem_carrier h0 t.snd.snd.property⟩])
      (fun t ht => by
        rcases (mem_filter.mp ht).right with ⟨b1, b2, b3, b4⟩
        exact mem_filter.mpr ⟨mem_univ _, t.fst.fst.property, t.fst.snd.property,
          t.snd.fst.property, t.snd.snd.property, b1, b2, b3, b4⟩)
      (fun _ _ _ _ h => Prod.ext
        (Prod.ext (Subtype.ext (congrArg (fun f => (f 0).val) h))
          (Subtype.ext (congrArg (fun f => (f 1).val) h)))
        (Prod.ext (Subtype.ext (congrArg (fun f => (f 2).val) h))
          (Subtype.ext (congrArg (fun f => (f 3).val) h))))
      (fun x hx => by
        rcases (mem_filter.mp hx).right with ⟨h0, h1, h2, h3, b1, b2, b3, b4⟩
        exact ⟨((⟨(x 0).val, h0⟩, ⟨(x 1).val, h1⟩), (⟨(x 2).val, h2⟩, ⟨(x 3).val, h3⟩)),
          mem_filter.mpr ⟨mem_univ _, b1, b2, b3, b4⟩, funext fun i => by fin_cases i <;> rfl⟩)
  rw [hbij]
  refine QuadraticVariety.card_filter_dir_div_eq_expect W (moment23Eqs W) _ fun x => ?_
  rw [W.mem_carrier_iff_quads h0 (x 0).property, W.mem_carrier_iff_quads h0 (x 1).property,
    W.mem_carrier_iff_quads h0 (x 2).property, W.mem_carrier_iff_quads h0 (x 3).property,
    QuadraticVariety.mem_bilinVariety, QuadraticVariety.mem_bilinVariety,
    QuadraticVariety.mem_bilinVariety, QuadraticVariety.mem_bilinVariety]
  simp only [(x 0).property, (x 1).property, (x 2).property, (x 3).property, true_and]
  exact ⟨fun h => ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩,
    fun ⟨h0, h1, h2, h3, b02, b03, b12, b13⟩ a => by fin_cases a <;> assumption⟩

/-- Moment count `M₂₃` of Eq. (2899):
`|{(b₀, b₁, c₀, c₁) ∈ W⁴ : ∀ i j, (bᵢ, cⱼ) ∈ B(W)}| / |V|⁴` is within `2 ^ (-r / 2)` of
`2 ^ (-8 d₂)`. -/
theorem card_moment23_sub_le {n r : ℕ} (W : QuadraticVariety n) (h0 : 0 ∈ W.carrier)
    (hr : W.RankAtLeast r) :
    |(((univ : Finset ((W.carrier × W.carrier) × (W.carrier × W.carrier))).filter
        fun ((b₀, b₁), (c₀, c₁)) =>
        (b₀.val, c₀.val) ∈ W.bilinVariety ∧ (b₀.val, c₁.val) ∈ W.bilinVariety ∧
        (b₁.val, c₀.val) ∈ W.bilinVariety ∧ (b₁.val, c₁.val) ∈ W.bilinVariety).card : ℝ) /
      ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 4) -
      (2 : ℝ) ^ (-(8 * (W.quadCount : ℝ)))| ≤ (2 : ℝ) ^ (-(r : ℝ) / 2) := by
  classical
  let P : (Fin 8 → Fin W.quadCount → ZMod 2) → (Fin 4 → W.dir) → ZMod 2 := fun c x =>
    ∑ a : Fin 8, ∑ k : Fin W.quadCount, c a k * moment23Eqs W x a k
  have hsys := QuadraticVariety.norm_expect_block_system_sub_le (s := 8) (m := 4) W hr P
    (fun _ => by simp [P]) (fun c hc => by
      let cOff : Fin 4 → Fin 4 → Fin W.quadCount → ZMod 2 := fun i j =>
        if i = 0 ∧ j = 2 then c 4 else if i = 0 ∧ j = 3 then c 5
        else if i = 1 ∧ j = 2 then c 6 else if i = 1 ∧ j = 3 then c 7 else 0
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
                · exact Or.inr ⟨0, 2, by decide, by simp [cOff, h4c]⟩
                · by_cases h5c : c 5 ≠ 0
                  · exact Or.inr ⟨0, 3, by decide, by simp [cOff, h5c]⟩
                  · by_cases h6c : c 6 ≠ 0
                    · exact Or.inr ⟨1, 2, by decide, by simp [cOff, h6c]⟩
                    · push Not at h0c h1c h2c h3c h4c h5c h6c
                      have h7c : c 7 ≠ 0 :=
                        fun h7 => hc (funext fun i => by fin_cases i <;> assumption)
                      exact Or.inr ⟨1, 3, by decide, by simpa [cOff] using h7c⟩
      · have hf0 : (univ.filter fun j : Fin 4 => (0 : Fin 4) < j) = {1, 2, 3} := by decide
        have hf1 : (univ.filter fun j : Fin 4 => (1 : Fin 4) < j) = {2, 3} := by decide
        have hf2 : (univ.filter fun j : Fin 4 => (2 : Fin 4) < j) = {3} := by decide
        have hf3 : (univ.filter fun j : Fin 4 => (3 : Fin 4) < j) = ∅ := by decide
        have hsum8 : ∀ f : Fin 8 → ZMod 2, (∑ a : Fin 8, f a) =
            f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := fun f => by rw [Fin.sum_univ_eight]
        have hc0 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 0 = c 0 := rfl
        have hc1 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 1 = c 1 := rfl
        have hc2 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 2 = c 2 := rfl
        have hc3 : (![c 0, c 1, c 2, c 3] : Fin 4 → Fin W.quadCount → ZMod 2) 3 = c 3 := rfl
        simp only [P, hsum8, moment23Eqs, blockQuadPoly, Fin.sum_univ_four, hc0, hc1, hc2, hc3,
          hf0, hf1, hf2, hf3, LinearMap.zero_apply, add_zero, Finset.sum_insert,
          Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
          Finset.sum_singleton, cOff, true_and, false_and, ite_true, ite_false,
          Pi.zero_apply, zero_mul, sum_const_zero, mul_add, Finset.sum_add_distrib]
        ring)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, Complex.ofReal_div,
    Complex.ofReal_pow, card_moment23_div_eq_expect W h0]
  simpa [P] using hsys

/-- Exact cube-average identity for the local `U³(W)` norm (Eq. `eq:relative-as-cubes`):
`‖f‖_{U³(W)}⁸ * |Ω(W)| = ‖∑_{c ∈ Ω(W)} ∏_{ω ∈ {0,1}³} C^{|ω|} f(c_ω)‖`. -/
theorem localGowersU3_pow_eight_mul_cubes {n : ℕ} (W : QuadraticVariety n)
    (f : (Fin n → ZMod 2) → ℂ) (hΩ : 0 < W.cubes.card) :
    localGowersU3 W f ^ 8 * (W.cubes.card : ℝ) =
      ‖∑ c ∈ W.cubes,
        f c.root * conj (f (c.root + c.step1)) * conj (f (c.root + c.step2)) *
        f (c.root + c.step1 + c.step2) * conj (f (c.root + c.step3)) *
        f (c.root + c.step1 + c.step3) * f (c.root + c.step2 + c.step3) *
        conj (f (c.root + c.step1 + c.step2 + c.step3))‖ := by
  classical
  unfold localGowersU3
  rw [div_pow, gowersNorm_three_indicator_pow_eight W]
  have hpow := gowersNorm_pow_two_pow 3 (fun x => f x * indicatorC W.carrier x)
  rw [show (2 : ℕ) ^ 3 = 8 by decide] at hpow
  rw [hpow, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  rw [← mul_div_assoc, mul_comm _ (W.cubes.card : ℝ), mul_div_assoc]
  rw [gowersNormPow_eq 3]
  have hcard : ((Fintype.card (Fin n → ZMod 2) : ℂ) ^ (3 + 1)) =
      (((2 : ℝ) ^ (4 * n) : ℝ) : ℂ) := by
    simp only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat]
    push_cast
    rw [← pow_mul, mul_comm n 4]
  rw [hcard, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hsum_eq :
      (∑ h : Fin 3 → (Fin n → ZMod 2), ∑ u : Fin n → ZMod 2,
        iterMulDeriv h (fun x => f x * indicatorC W.carrier x) u) =
      conj (∑ c ∈ W.cubes,
        f c.root * conj (f (c.root + c.step1)) * conj (f (c.root + c.step2)) *
        f (c.root + c.step1 + c.step2) * conj (f (c.root + c.step3)) *
        f (c.root + c.step1 + c.step3) * f (c.root + c.step2 + c.step3) *
        conj (f (c.root + c.step1 + c.step2 + c.step3))) := by
    rw [map_sum]
    have hpt : ∀ (h : Fin 3 → (Fin n → ZMod 2)) (u : Fin n → ZMod 2),
        iterMulDeriv h (fun x => f x * indicatorC W.carrier x) u =
        if (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes then
          conj (f u * conj (f (u + h 0)) * conj (f (u + h 1)) * f (u + h 0 + h 1) *
            conj (f (u + h 2)) * f (u + h 0 + h 2) * f (u + h 1 + h 2) *
            conj (f (u + h 0 + h 1 + h 2)))
        else 0 := fun h u => by
      have hconj_ind : ∀ z, conj (indicatorC W.carrier z) = indicatorC W.carrier z := fun z => by
        unfold indicatorC
        split_ifs <;> simp
      simp only [iterMulDeriv_succ, iterMulDeriv_zero, mulDeriv_apply, map_mul, hconj_ind]
      have hf1 : (Fin.succ (0 : Fin 2)) = (1 : Fin 3) := rfl
      have hf2 : (Fin.succ (0 : Fin 1)).succ = (2 : Fin 3) := rfl
      rw [hf1, hf2]
      by_cases hc : (⟨u, h 0, h 1, h 2⟩ : QuadraticVariety.GowersCube3 n) ∈ W.cubes
      · rw [ite_eq_left hc]
        rcases (QuadraticVariety.mem_cubes W _).mp hc with
          ⟨h000, h100, h010, h001, h110, h101, h011, h111⟩
        simp only [indicatorC, h000, h100, h010, h001, h110, h101, h011, h111, ite_true, mul_one,
          Complex.conj_conj]
        ring
      · rw [ite_eq_right hc]
        rw [QuadraticVariety.mem_cubes] at hc
        by_cases h000 : u ∈ W.carrier
        · by_cases h100 : u + h 0 ∈ W.carrier
          · by_cases h010 : u + h 1 ∈ W.carrier
            · by_cases h001 : u + h 2 ∈ W.carrier
              · by_cases h110 : u + h 0 + h 1 ∈ W.carrier
                · by_cases h101 : u + h 0 + h 2 ∈ W.carrier
                  · by_cases h011 : u + h 1 + h 2 ∈ W.carrier
                    · have h111 : u + h 0 + h 1 + h 2 ∉ W.carrier :=
                        fun h' => hc ⟨h000, h100, h010, h001, h110, h101, h011, h'⟩
                      simp [indicatorC, h111]
                    · simp [indicatorC, h011]
                  · simp [indicatorC, h101]
                · simp [indicatorC, h110]
              · simp [indicatorC, h001]
            · simp [indicatorC, h010]
          · simp [indicatorC, h100]
        · simp [indicatorC, h000]
    simp_rw [hpt]
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => ⟨p.snd, p.fst 0, p.fst 1, p.fst 2⟩)
      (fun p hp => (mem_filter.mp hp).right)
      (fun p₁ _ p₂ _ h => by
        cases p₁
        cases p₂
        have hr := congrArg QuadraticVariety.GowersCube3.root h
        have hs1 := congrArg QuadraticVariety.GowersCube3.step1 h
        have hs2 := congrArg QuadraticVariety.GowersCube3.step2 h
        have hs3 := congrArg QuadraticVariety.GowersCube3.step3 h
        exact Prod.ext (funext fun i => by fin_cases i <;> assumption) hr)
      (fun c hc => ⟨(![c.step1, c.step2, c.step3], c.root),
        mem_filter.mpr ⟨mem_univ _, by simpa using hc⟩, rfl⟩)
      (fun _ _ => rfl)
  rw [hsum_eq, RCLike.norm_conj]
  ring

/-- The norm of a product of eight `1`-bounded complex numbers is at most `1`. -/
private theorem norm_prod_eight_le_one {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ : ℂ}
    (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) (h₃ : ‖a₃‖ ≤ 1) (h₄ : ‖a₄‖ ≤ 1)
    (h₅ : ‖a₅‖ ≤ 1) (h₆ : ‖a₆‖ ≤ 1) (h₇ : ‖a₇‖ ≤ 1) (h₈ : ‖a₈‖ ≤ 1) :
    ‖a₁ * a₂ * a₃ * a₄ * a₅ * a₆ * a₇ * a₈‖ ≤ 1 := by
  have hmul : ∀ {x y : ℂ}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖x * y‖ ≤ 1 := fun hx hy => by
    rw [norm_mul]
    exact (mul_le_mul hx hy (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  exact hmul (hmul (hmul (hmul (hmul (hmul (hmul h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈

/-- Every `1`-bounded function on `W.carrier` has 8-corner alternating cube product of norm `≤ 1`
on every `c ∈ W.cubes`. -/
theorem norm_cube_prod_le_one {n : ℕ} (W : QuadraticVariety n) {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x ∈ W.carrier, ‖f x‖ ≤ 1) {c : QuadraticVariety.GowersCube3 n} (hc : c ∈ W.cubes) :
    ‖f c.root * conj (f (c.root + c.step1)) * conj (f (c.root + c.step2)) *
      f (c.root + c.step1 + c.step2) * conj (f (c.root + c.step3)) *
      f (c.root + c.step1 + c.step3) * f (c.root + c.step2 + c.step3) *
      conj (f (c.root + c.step1 + c.step2 + c.step3))‖ ≤ 1 := by
  rcases (QuadraticVariety.mem_cubes W c).mp hc with
    ⟨h000, h100, h010, h001, h110, h101, h011, h111⟩
  exact norm_prod_eight_le_one (hf _ h000) (by simpa using hf _ h100)
    (by simpa using hf _ h010) (hf _ h110) (by simpa using hf _ h001)
    (hf _ h101) (hf _ h011) (by simpa using hf _ h111)

/-- `1`-bounded functions have `localGowersU3 W f ≤ 1`. -/
theorem localGowersU3_le_one {n : ℕ} (W : QuadraticVariety n) {f : (Fin n → ZMod 2) → ℂ}
    (hf : ∀ x ∈ W.carrier, ‖f x‖ ≤ 1) :
    localGowersU3 W f ≤ 1 := by
  by_cases hΩ : 0 < W.cubes.card
  · have h8 := localGowersU3_pow_eight_mul_cubes W f hΩ
    have hsum_le : ‖∑ c ∈ W.cubes,
        f c.root * conj (f (c.root + c.step1)) * conj (f (c.root + c.step2)) *
        f (c.root + c.step1 + c.step2) * conj (f (c.root + c.step3)) *
        f (c.root + c.step1 + c.step3) * f (c.root + c.step2 + c.step3) *
        conj (f (c.root + c.step1 + c.step2 + c.step3))‖ ≤ (W.cubes.card : ℝ) := by
      refine (norm_sum_le _ _).trans
        ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun c hc => ?_).trans (by simp))
      exact norm_cube_prod_le_one W hf hc
    have hpow_le : localGowersU3 W f ^ 8 ≤ 1 ^ 8 := by
      have hpos : (0 : ℝ) < (W.cubes.card : ℝ) := Nat.cast_pos.mpr hΩ
      nlinarith
    exact le_of_pow_le_pow_left₀ (by decide : 8 ≠ 0) zero_le_one hpow_le
  · have hΩ0 : W.cubes.card = 0 := Nat.eq_zero_of_not_pos hΩ
    have hden0 : gowersNorm 3 (indicatorC W.carrier) = 0 := by
      have h8 := gowersNorm_three_indicator_pow_eight W
      rw [hΩ0, Nat.cast_zero, zero_div] at h8
      exact eq_zero_of_pow_eq_zero h8
    unfold localGowersU3
    rw [hden0, div_zero]
    exact zero_le_one

/-- Normalized bilinear weight `μ_B(x, y) = (|V|² / |B(W)|) · 1_{B(W)}(x, y)` relative to
`W.dir`. -/
@[expose] noncomputable def bilinWeight {n : ℕ} (W : QuadraticVariety n)
    (x y : Fin n → ZMod 2) : ℝ :=
  if (x, y) ∈ W.bilinVariety then
    ((2 ^ Module.finrank (ZMod 2) W.dir : ℝ) ^ 2) / (W.bilinVariety.card : ℝ)
  else 0

/-- Rooted bilinearly weighted 7-point expectation `Φ_W((F_ν))` of Eq. `eq:defPhiW`. -/
@[expose] noncomputable def rootedVarietyExpect {n : ℕ} (W : QuadraticVariety n)
    (fs : Fin 7 → (Fin n → ZMod 2) → ℂ) : ℂ :=
  𝔼 a : W.carrier, 𝔼 b : W.carrier, 𝔼 c : W.carrier,
    (bilinWeight W a.val b.val : ℂ) * (bilinWeight W a.val c.val : ℂ) *
    (bilinWeight W b.val c.val : ℂ) *
    fs 0 a.val * fs 1 b.val * fs 2 c.val *
    fs 3 (a.val + b.val) * fs 4 (a.val + c.val) * fs 5 (b.val + c.val) *
    fs 6 (a.val + b.val + c.val)

end Cslib.BooleanAnalysis.QuadraticBogolyubov
